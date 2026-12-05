//! §13.4.3 + §6.20.2: constant functions returning unpacked-array typedefs and
//! parameters/localparams whose unpacked dimensions come from a typedef alias.
//!
//! Covers:
//! 1. Constant function returning an unpacked-array typedef via assignment
//!    pattern (`return '{...}`), local array variable (`return a`), and
//!    indexed function-name assignment (`fname[i] = ...`).
//! 2. Module/instance `localparam`/`parameter` whose unpacked dimensions live
//!    on a `typedef` (fixed or parameter-derived bounds), initialized by an
//!    assignment pattern or a constant function call.
//! 3. Passing such a typedef-array `localparam` into a child instance's
//!    unpacked-array parameter and branching on `LW[i] < DW` in a generate
//!    loop (both as explicit sources and when adopted from a `-y` library).

fn elaborate(src: &str) -> xezim_core::ElaboratedModule {
    xezim_core::parse_and_elaborate_multi(&[src.to_string()], Some("top"), &[], &["top.sv".into()], &[])
        .unwrap_or_else(|e| panic!("{e}\n{src}"))
        .1
}

#[test]
fn const_fn_unpacked_array_return_forms() {
    let src = "\
module top;
  typedef int links_t [1:0];
  function automatic links_t f_pat();
    return '{64, 32};
  endfunction
  function automatic links_t f_var();
    links_t a;
    a[0] = 32;
    a[1] = 64;
    return a;
  endfunction
  function automatic links_t f_name();
    f_name[0] = 32;
    f_name[1] = 64;
  endfunction
  localparam links_t L_DIRECT = '{64, 32};
  localparam links_t L_PAT = f_pat();
  localparam links_t L_VAR = f_var();
  localparam links_t L_NAME = f_name();
endmodule
";
    let m = elaborate(src);
    for prefix in ["L_DIRECT", "L_PAT", "L_VAR", "L_NAME"] {
        assert_eq!(
            m.parameters.get(&format!("{prefix}[0]")).and_then(|v| v.to_u64()),
            Some(32),
            "{prefix}[0]"
        );
        assert_eq!(
            m.parameters.get(&format!("{prefix}[1]")).and_then(|v| v.to_u64()),
            Some(64),
            "{prefix}[1]"
        );
    }
}

#[test]
fn param_derived_typedef_array_const_fn_controls_generate_branch() {
    let child = "\
module arrgen #(parameter int NSRC = 1, parameter int DW = 32,
                parameter int LW [NSRC-1:0] = '{default: 0});
  for (genvar i = 0; i < NSRC; i++) begin : g
    if (LW[i] < DW) begin : g_up
      wire [63:0] w_up;
    end else begin : g_no
      wire [31:0] w_no;
    end
  end
endmodule
";
    let mid = "\
module arrfn #(parameter int NSRC = 1, parameter int DW = 32);
  localparam int MIN1 = NSRC < 1 ? 1 : NSRC;
  typedef int links_t [MIN1-1:0];
  function automatic links_t f_links();
    for (integer i = 0; i < MIN1; i++) begin
      if (DW > 32) f_links[i] = 64;
      else f_links[i] = 32;
    end
  endfunction
  localparam links_t LW = f_links();
  arrgen #(.NSRC(NSRC), .DW(DW), .LW(LW)) u();
endmodule
";
    let top = "\
module top;
  arrfn #(.NSRC(1), .DW(32)) u_inst();
endmodule
";
    let full = format!("{child}{mid}{top}");
    let m = elaborate(&full);
    assert_eq!(
        m.parameters.get("u_inst.LW[0]").and_then(|v| v.to_u64()),
        Some(32),
        "u_inst.LW[0] in instance context"
    );
    assert_eq!(
        m.parameters.get("u_inst.u.LW[0]").and_then(|v| v.to_u64()),
        Some(32),
        "u_inst.u.LW[0] forwarded to child"
    );
    assert!(
        m.signals.contains_key("u_inst.u.g[0].g_no.w_no"),
        "expected g_no branch when LW[0] == DW == 32"
    );
    assert!(
        !m.signals.contains_key("u_inst.u.g[0].g_up.w_up"),
        "unexpected g_up branch when LW[0] == DW == 32"
    );

    // Same hierarchy when `arrfn` and `arrgen` are adopted from a `-y` library.
    let dir = std::path::PathBuf::from(env!("CARGO_TARGET_TMPDIR"))
        .join("const_fn_unpacked_array_return_lib");
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("arrgen.sv"), child).unwrap();
    std::fs::write(dir.join("arrfn.sv"), mid).unwrap();
    xezim_core::set_library_cli(xezim_core::LibraryCli {
        lib_dirs: vec![dir.display().to_string()],
        ..Default::default()
    });
    let m_lib = elaborate(top);
    xezim_core::set_library_cli(xezim_core::LibraryCli::default());
    assert_eq!(
        m_lib.parameters.get("u_inst.LW[0]").and_then(|v| v.to_u64()),
        Some(32)
    );
    assert!(m_lib.signals.contains_key("u_inst.u.g[0].g_no.w_no"));
    assert!(!m_lib.signals.contains_key("u_inst.u.g[0].g_up.w_up"));
}

#[test]
fn const_fn_2d_packed_array_typedef_indexed_return() {
    let src = "\
module xpt #(parameter int N0 = 0, parameter int N1 = 1, parameter int N2 = 1,
             parameter int N5 = 1, parameter int N6 = 1);
  localparam int TOTAL = N0 + N1 + N2 + N5 + N6;
  localparam int DEST_W = 7;
  typedef int subids1_t [0:0];
  function automatic subids1_t f_sub0(); f_sub0[0] = 0; endfunction
  function automatic subids1_t f_sub1(); f_sub1[0] = 1; endfunction
  localparam subids1_t SUB1 = f_sub0();
  localparam subids1_t SUB2 = f_sub1();
  localparam subids1_t SUB5 = f_sub0();
  localparam subids1_t SUB6 = f_sub1();

  typedef bit [TOTAL-1:0][DEST_W-1:0] slc_dests_t;
  function automatic slc_dests_t f_slc_dest();
    for (integer i = 0; i < N1; i++)
      f_slc_dest[i] = {3'b001, 4'(SUB1[i])};
    for (integer i = 0; i < N2; i++)
      f_slc_dest[i + N1] = {3'b010, 4'(SUB2[i])};
    for (integer i = 0; i < N5; i++)
      f_slc_dest[i + N1 + N2] = {3'b101, 4'(SUB5[i])};
    for (integer i = 0; i < N6; i++)
      f_slc_dest[i + N1 + N2 + N5] = {3'b110, 4'(SUB6[i])};
  endfunction
  localparam [TOTAL-1:0][DEST_W-1:0] SLICE_DESTS = f_slc_dest();
endmodule

module top;
  xpt #(.N0(0), .N1(1), .N2(1), .N5(1), .N6(1)) u_xpt();
endmodule
";
    let m = elaborate(src);
    // Elements: [0]=7'h10, [1]=7'h21, [2]=7'h50, [3]=7'h61
    // Packed 28-bit vector: (0x61 << 21) | (0x50 << 14) | (0x21 << 7) | 0x10 = 0x0c341090
    let got = m
        .parameters
        .get("u_xpt.SLICE_DESTS")
        .and_then(|v| v.to_u64());
    let want = (0x61u64 << 21) | (0x50u64 << 14) | (0x21u64 << 7) | 0x10u64;
    assert_eq!(got, Some(want), "SLICE_DESTS={got:#x?} want={want:#x}");
}

#[test]
fn const_fn_unpacked_array_default_pattern_assign_and_child_forward() {
    let src = "\
module ring #(
  parameter int NUM_SRCS = 3,
  parameter int NUM_SNKS = 2,
  parameter int SNK_SUBIDS [NUM_SNKS-1:0] = '{default: 0},
  parameter bit [NUM_SRCS-1:0] SNK_SRC_MASK [NUM_SNKS-1:0] = '{default: '1}
) ();
endmodule

module resp_node #(
  parameter int NUM_MSTS = 1,
  parameter int HAS_MND = 1,
  parameter int MND_SUBID = 11,
  parameter int MST_SUBIDS [0:0] = '{6}
) ();
  localparam int NUM_RESP_SRCS = 2 * NUM_MSTS + HAS_MND;
  localparam int NUM_RESP_SNKS = NUM_MSTS + HAS_MND;
  localparam bit [NUM_RESP_SNKS-1:0] SNK_MND_MASK = 2'b01;
  localparam bit [NUM_RESP_SNKS-1:0] SNK_MST_MASK = 2'b10;
  localparam bit [NUM_RESP_SRCS-1:0] SRC_MND_MASK = 3'b001;
  localparam bit [NUM_RESP_SRCS-1:0] SRC_MST_MASK = 3'b110;

  typedef int resp_snk_subid_t [NUM_RESP_SNKS-1:0];
  typedef bit [NUM_RESP_SRCS-1:0] resp_snk_src_mask_t [NUM_RESP_SNKS-1:0];

  function automatic resp_snk_subid_t f_resp_snk_subids();
    int snk_id;
    snk_id = 0;
    f_resp_snk_subids = '{default: 0};
    if (HAS_MND) begin
      f_resp_snk_subids[snk_id] = MND_SUBID;
      snk_id++;
    end
    for (integer i = 0; i < NUM_MSTS; i++) begin
      f_resp_snk_subids[snk_id] = MST_SUBIDS[i];
      snk_id++;
    end
  endfunction

  function automatic resp_snk_src_mask_t f_resp_snk_src_mask();
    f_resp_snk_src_mask = '{default: 0};
    for (integer resp_snk = 0; resp_snk < NUM_RESP_SNKS; resp_snk++) begin
      f_resp_snk_src_mask[resp_snk] = (NUM_RESP_SRCS'(1) << NUM_RESP_SRCS) - NUM_RESP_SRCS'(1);
      if (SNK_MST_MASK[resp_snk]) begin
        f_resp_snk_src_mask[resp_snk] = f_resp_snk_src_mask[resp_snk] & ~SRC_MST_MASK;
      end
    end
  endfunction

  localparam resp_snk_subid_t RESP_SNK_SUBIDS = f_resp_snk_subids();
  localparam resp_snk_src_mask_t RESP_SNK_SRC_MASK = f_resp_snk_src_mask();

  ring #(
    .NUM_SRCS(NUM_RESP_SRCS),
    .NUM_SNKS(NUM_RESP_SNKS),
    .SNK_SUBIDS(RESP_SNK_SUBIDS),
    .SNK_SRC_MASK(RESP_SNK_SRC_MASK)
  ) u_ring ();
endmodule

module top;
  resp_node u_resp ();
endmodule
";
    let m = elaborate(src);
    assert_eq!(
        m.parameters.get("u_resp.RESP_SNK_SUBIDS[0]").and_then(|v| v.to_u64()),
        Some(11)
    );
    assert_eq!(
        m.parameters.get("u_resp.RESP_SNK_SUBIDS[1]").and_then(|v| v.to_u64()),
        Some(6)
    );
    assert_eq!(
        m.parameters.get("u_resp.RESP_SNK_SRC_MASK[0]").and_then(|v| v.to_u64()),
        Some(7)
    );
    assert_eq!(
        m.parameters.get("u_resp.RESP_SNK_SRC_MASK[1]").and_then(|v| v.to_u64()),
        Some(1)
    );
    assert_eq!(
        m.parameters.get("u_resp.u_ring.SNK_SUBIDS[0]").and_then(|v| v.to_u64()),
        Some(11)
    );
    assert_eq!(
        m.parameters.get("u_resp.u_ring.SNK_SUBIDS[1]").and_then(|v| v.to_u64()),
        Some(6)
    );
    assert_eq!(
        m.parameters.get("u_resp.u_ring.SNK_SRC_MASK[0]").and_then(|v| v.to_u64()),
        Some(7)
    );
    assert_eq!(
        m.parameters.get("u_resp.u_ring.SNK_SRC_MASK[1]").and_then(|v| v.to_u64()),
        Some(1)
    );
}

#[test]
fn const_fn_element_bit_select_writes_and_reads() {
    // §7.4.2 + §11.5.1: `f[i][j]` on an unpacked-array return variable or
    // local whose ELEMENT is a packed vector — element `i`, bit `j` of it.
    let src = "\
module top;
  typedef bit [2:0] mask_t [1:0];
  function automatic mask_t f_oddeven();
    for (integer snk = 0; snk < 2; snk++)
      for (integer src = 0; src < 3; src++)
        f_oddeven[snk][src] = (snk == 0) ? 1'b1 : 1'b0;
  endfunction
  function automatic mask_t f_from_local();
    mask_t a;
    a = '{default: 3'b000};
    for (integer snk = 0; snk < 2; snk++)
      for (integer src = 0; src < 3; src++)
        a[snk][src] = (snk == 1);
    f_from_local = a;
  endfunction
  localparam mask_t M_RET = f_oddeven();
  localparam mask_t M_LOC = f_from_local();
endmodule
";
    let m = elaborate(src);
    assert_eq!(
        m.parameters.get("M_RET[0]").and_then(|v| v.to_u64()),
        Some(0b111)
    );
    assert_eq!(
        m.parameters.get("M_RET[1]").and_then(|v| v.to_u64()),
        Some(0b000)
    );
    assert_eq!(
        m.parameters.get("M_LOC[0]").and_then(|v| v.to_u64()),
        Some(0b000)
    );
    assert_eq!(
        m.parameters.get("M_LOC[1]").and_then(|v| v.to_u64()),
        Some(0b111)
    );
}

#[test]
fn const_fn_unpacked_array_formal_index_chain() {
    // §7.4.2 / §13.4: an unpacked-array FORMAL bound element-wise from the
    // packed whole of its actual, read through an index chain
    // (`m[snk][src]`), plus a parameter element read as `P[snk][0]`.
    let ring = "\
module ring #(
  parameter int NUM_SRCS = 3,
  parameter int NUM_SNKS = 2,
  parameter bit [NUM_SRCS-1:0] SNK_SRC_MASK [NUM_SNKS-1:0] = '{default: '1},
  parameter int SNK_SUBIDS [NUM_SNKS-1:0] = '{default: 0}
) ();
  localparam bit [NUM_SRCS-1:0] ODD_SRCS  = 3'b101;
  localparam bit [NUM_SRCS-1:0] EVEN_SRCS = 3'b011;
  localparam ODD_EVEN_SPLIT = 1;

  typedef bit [NUM_SRCS-1:0] snk_src_mask_t [NUM_SNKS-1:0];
  typedef bit [NUM_SNKS-1:0] src_snk_mask_t [NUM_SRCS-1:0];

  function automatic snk_src_mask_t f_snk_src_mask_apply_oddeven();
    for (integer snk = 0; snk < NUM_SNKS; snk++) begin
      for (integer src = 0; src < NUM_SRCS; src++) begin
        f_snk_src_mask_apply_oddeven[snk][src] = SNK_SRC_MASK[snk][src]
                                               & (  (ODD_SRCS [src] &  SNK_SUBIDS[snk][0])
                                                  | (EVEN_SRCS[src] & ~SNK_SUBIDS[snk][0])
                                                  | ~ODD_EVEN_SPLIT);
      end
    end
  endfunction

  function automatic src_snk_mask_t f_transpose_snk_src(snk_src_mask_t m);
    for (integer snk = 0; snk < NUM_SNKS; snk++) begin
      for (integer src = 0; src < NUM_SRCS; src++) begin
        f_transpose_snk_src[src][snk] = m[snk][src];
      end
    end
  endfunction

  localparam snk_src_mask_t SNK_SRC_MASK_ODDEVEN = f_snk_src_mask_apply_oddeven();
  localparam src_snk_mask_t SRC_SNK_MASK = f_transpose_snk_src(SNK_SRC_MASK_ODDEVEN);
endmodule
";
    let top = "\
module top;
  ring #(.SNK_SRC_MASK('{3'b111, 3'b001}), .SNK_SUBIDS('{11, 6})) u();
endmodule
";
    let m = elaborate(&format!("{ring}{top}"));
    // §10.9: a pattern's FIRST item goes to the LEFT bound, so the override
    // sets SNK_SRC_MASK[1]=3'b111 / [0]=3'b001 and SNK_SUBIDS[1]=11 / [0]=6.
    // snk0 (SUBID 6, even): 3'b001 & EVEN_SRCS      = 3'b001
    // snk1 (SUBID 11, odd): 3'b111 & ODD_SRCS       = 3'b101
    assert_eq!(
        m.parameters.get("u.SNK_SRC_MASK_ODDEVEN[0]").and_then(|v| v.to_u64()),
        Some(0b001)
    );
    assert_eq!(
        m.parameters.get("u.SNK_SRC_MASK_ODDEVEN[1]").and_then(|v| v.to_u64()),
        Some(0b101)
    );
    // SRC_SNK_MASK[src][snk] = SNK_SRC_MASK_ODDEVEN[snk][src], so each
    // element's bit `snk` is bit `src` of SNK_SRC_MASK_ODDEVEN[snk]:
    //   src0: snk0 = 001[0] = 1, snk1 = 101[0] = 1 -> 2'b11
    //   src1: snk0 = 001[1] = 0, snk1 = 101[1] = 0 -> 2'b00
    //   src2: snk0 = 001[2] = 0, snk1 = 101[2] = 1 -> 2'b10
    assert_eq!(
        m.parameters.get("u.SRC_SNK_MASK[0]").and_then(|v| v.to_u64()),
        Some(0b11)
    );
    assert_eq!(
        m.parameters.get("u.SRC_SNK_MASK[1]").and_then(|v| v.to_u64()),
        Some(0b00)
    );
    assert_eq!(
        m.parameters.get("u.SRC_SNK_MASK[2]").and_then(|v| v.to_u64()),
        Some(0b10)
    );
}
