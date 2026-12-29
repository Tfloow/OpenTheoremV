"""Unit tests for TheoremV multi-HDL hierarchy-preserving RTL-to-Lean compiler."""

from __future__ import annotations

from pathlib import Path

from compiler.dep_analysis import analyze_design
from compiler.frontend import elaborate_to_yosys_json
from compiler.ir import parse_yosys_json
from compiler.lean_emitter import emit_design_lean

REPO_ROOT = Path(__file__).resolve().parent.parent


def test_false_loop_per_output_splitting():
    """Verify Fig. 4 false combinational loop is resolved without flattening."""
    raw, _ = elaborate_to_yosys_json(
        [REPO_ROOT / "benchmarks/phase1/false_loop_hier.v"],
        top="false_loop_hier",
        flatten=False,
    )
    design = parse_yosys_json(raw, top="false_loop_hier")
    mod_order, analyses = analyze_design(design)

    # Hierarchy preserved: const_adder appears before false_loop_hier
    assert "const_adder" in mod_order
    assert "false_loop_hier" in mod_order
    assert mod_order.index("const_adder") < mod_order.index("false_loop_hier")

    # Port-level dependency analysis proves `x` does NOT depend on `a` or `b`
    ca_ana = analyses["const_adder"]
    assert ca_ana.output_input_deps["x"] == set()
    assert ca_ana.output_input_deps["y"] == {"a", "b"}

    # Emitted Lean preserves const_adder namespace and reuses it across u1 and u2
    lean_src = emit_design_lean(design, "TheoremV.Test.FalseLoop")
    assert "namespace Const_adder" in lean_src
    assert "Const_adder.out_x" in lean_src
    assert "Const_adder.out_y" in lean_src


def test_vhdl_frontend_elaboration():
    """Verify GHDL -> Yosys -> Lean 4 compilation on VHDL-2008 design."""
    raw, _ = elaborate_to_yosys_json(
        [REPO_ROOT / "benchmarks/phase1/mac_vhdl.vhd"],
        top="mac_vhdl",
        flatten=False,
    )
    design = parse_yosys_json(raw, top="mac_vhdl")
    lean_src = emit_design_lean(design, "TheoremV.Test.MacVhdl")
    assert "namespace Mac_vhdl" in lean_src
    assert "def outputs" in lean_src
    assert "def step" in lean_src
