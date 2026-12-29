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


def test_aldff_cell_emission():
    """Verify `$aldff` (asynchronous load DFF) emits valid Lean next-state logic."""
    raw = {
        "modules": {
            "aldff_mod": {
                "ports": {
                    "clk": {"direction": "input", "bits": [2]},
                    "aload": {"direction": "input", "bits": [3]},
                    "ad": {"direction": "input", "bits": [4, 5, 6, 7]},
                    "d": {"direction": "input", "bits": [8, 9, 10, 11]},
                    "q": {"direction": "output", "bits": [12, 13, 14, 15]},
                },
                "cells": {
                    "$aldff_0": {
                        "type": "$aldff",
                        "parameters": {
                            "WIDTH": "00000000000000000000000000000100",
                            "CLK_POLARITY": "1",
                            "ALOAD_POLARITY": "1",
                        },
                        "port_directions": {
                            "CLK": "input",
                            "ALOAD": "input",
                            "AD": "input",
                            "D": "input",
                            "Q": "output",
                        },
                        "connections": {
                            "CLK": [2],
                            "ALOAD": [3],
                            "AD": [4, 5, 6, 7],
                            "D": [8, 9, 10, 11],
                            "Q": [12, 13, 14, 15],
                        },
                    }
                },
                "netnames": {},
            }
        }
    }
    design = parse_yosys_json(raw, top="aldff_mod")
    lean_src = emit_design_lean(design, "TheoremV.Test.AldffMod")
    assert "namespace Aldff_mod" in lean_src
    assert "(if (inp.aload) == 1#1 then (inp.ad) else (inp.d))" in lean_src
