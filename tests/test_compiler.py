"""Unit tests for TheoremV multi-HDL hierarchy-preserving RTL-to-Lean compiler."""

from __future__ import annotations

import subprocess
import time
from pathlib import Path

import pytest

from compiler.cell_registry import COMB_CELL_EMITTERS, DFF_CELL_EMITTERS
from compiler.dep_analysis import analyze_design
from compiler.frontend import elaborate_to_yosys_json
from compiler.ir import COMB_CELL_TYPES, DFF_CELL_TYPES, parse_yosys_json
from compiler.lean_emitter import (
    compile_rtl_to_lean_package,
    emit_design_lean,
    emit_design_lean_package,
)
from verification.proof_audit import has_lake, lean_env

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


def test_cell_registry_single_source_of_truth():
    """IR cell sets must be derived directly from emitter registries with no overlap."""
    assert COMB_CELL_TYPES == frozenset(COMB_CELL_EMITTERS.keys())
    assert DFF_CELL_TYPES == frozenset(DFF_CELL_EMITTERS.keys())
    assert COMB_CELL_TYPES.isdisjoint(DFF_CELL_TYPES)


def test_unregistered_cell_points_to_cell_registry():
    """Unsupported Yosys cells fail early with an actionable error naming compiler/cell_registry.py."""
    raw = {
        "modules": {
            "bad_mod": {
                "ports": {
                    "a": {"direction": "input", "bits": [2]},
                    "y": {"direction": "output", "bits": [3]},
                },
                "cells": {
                    "$unknown_0": {
                        "type": "$fake_unsupported_cell",
                        "parameters": {},
                        "port_directions": {"A": "input", "Y": "output"},
                        "connections": {"A": [2], "Y": [3]},
                    }
                },
                "netnames": {},
            }
        }
    }
    design = parse_yosys_json(raw, top="bad_mod")
    with pytest.raises(NotImplementedError, match=r"compiler/cell_registry\.py"):
        emit_design_lean(design, "TheoremV.Test.BadMod")


@pytest.mark.parametrize(
    ("rtl_rel", "top", "generated_rel"),
    [
        ("benchmarks/phase1/alu32.v", "alu32", "lean/TheoremV/Generated/Alu32.lean"),
        ("benchmarks/phase1/acc_fsm.sv", "acc_fsm", "lean/TheoremV/Generated/Acc_fsm.lean"),
        ("benchmarks/phase1/false_loop_hier.v", "false_loop_hier", "lean/TheoremV/Generated/False_loop_hier.lean"),
        ("benchmarks/phase1/mac_vhdl.vhd", "mac_vhdl", "lean/TheoremV/Generated/Mac_vhdl.lean"),
    ],
)
def test_phase1_benchmarks_emit_deterministically(rtl_rel: str, top: str, generated_rel: str):
    """Compiled Lean output matches checked-in generated models deterministically."""
    raw, _ = elaborate_to_yosys_json([REPO_ROOT / rtl_rel], top=top, flatten=False)
    design = parse_yosys_json(raw, top=top)
    mod_camel = top[0].upper() + top[1:]
    emitted = emit_design_lean(design, f"TheoremV.Generated.{mod_camel}")
    expected = (REPO_ROOT / generated_rel).read_text(encoding="utf-8")
    assert emitted == expected


def test_verilog_defines_and_include_dirs(tmp_path: Path):
    """Verify `-D` (`defines`) and `-I` (`include_dirs`) preprocessing in `elaborate_to_yosys_json`."""
    inc_dir = tmp_path / "include"
    inc_dir.mkdir()
    (inc_dir / "widths.vh").write_text("`define DATA_W 8\n", encoding="utf-8")

    rtl_file = tmp_path / "preproc_mod.v"
    rtl_file.write_text(
        '`include "widths.vh"\n'
        "module preproc_mod(\n"
        "  input  [`DATA_W-1:0] a,\n"
        "  output [`DATA_W-1:0] y\n"
        ");\n"
        "`ifdef USE_INVERT\n"
        "  assign y = ~a;\n"
        "`else\n"
        "  assign y = a + `ADD_CONST;\n"
        "`endif\n"
        "endmodule\n",
        encoding="utf-8",
    )

    raw_inv, _ = elaborate_to_yosys_json(
        [rtl_file],
        top="preproc_mod",
        include_dirs=[inc_dir],
        defines=["USE_INVERT"],
    )
    design_inv = parse_yosys_json(raw_inv, top="preproc_mod")
    lean_inv = emit_design_lean(design_inv, "TheoremV.Test.PreprocInv")
    assert "yosysNot" in lean_inv
    assert "yosysAdd" not in lean_inv

    raw_add, _ = elaborate_to_yosys_json(
        [rtl_file],
        top="preproc_mod",
        include_dirs=[inc_dir],
        defines=["-DADD_CONST=8'd5"],
    )
    design_add = parse_yosys_json(raw_add, top="preproc_mod")
    lean_add = emit_design_lean(design_add, "TheoremV.Test.PreprocAdd")
    assert "yosysAdd" in lean_add
    assert "yosysNot" not in lean_add


def test_emit_design_lean_package_and_on_demand_port_outs(tmp_path: Path):
    """Verify per-module package emission, barrel re-exports, and on-demand `out_<port>`."""
    out_dir = tmp_path / "FalseLoopPkg"
    barrel, mod_paths, _design = compile_rtl_to_lean_package(
        [REPO_ROOT / "benchmarks/phase1/false_loop_hier.v"],
        top="false_loop_hier",
        out_dir=out_dir,
        root_namespace="TheoremV.Test.FalseLoopPkg",
    )

    assert barrel == tmp_path / "FalseLoopPkg.lean"
    assert barrel.is_file()
    names = [p.name for p in mod_paths]
    assert names == ["Const_adder.lean", "False_loop_hier.lean"]

    const_src = (out_dir / "Const_adder.lean").read_text(encoding="utf-8")
    top_src = (out_dir / "False_loop_hier.lean").read_text(encoding="utf-8")
    barrel_src = barrel.read_text(encoding="utf-8")

    # Child module emits out_x and out_y because parent calls them
    assert "def out_x " in const_src
    assert "def out_y " in const_src
    # Top module is not instantiated by any parent -> omits redundant out_<port> by default
    assert "def out_acc_out " not in top_src
    assert "def out_y1 " not in top_src
    assert "def out_y2 " not in top_src
    assert "def outputs " in top_src
    assert "import TheoremV.Test.FalseLoopPkg.Const_adder" in top_src
    assert "import TheoremV.Test.FalseLoopPkg.Const_adder" in barrel_src
    assert "import TheoremV.Test.FalseLoopPkg.False_loop_hier" in barrel_src

    # Explicit emit_all_port_outs=True restores top-level out_<port>
    out_dir_all = tmp_path / "FalseLoopAll"
    _, _, _ = compile_rtl_to_lean_package(
        [REPO_ROOT / "benchmarks/phase1/false_loop_hier.v"],
        top="false_loop_hier",
        out_dir=out_dir_all,
        root_namespace="TheoremV.Test.FalseLoopAll",
        emit_all_port_outs=True,
    )
    top_all_src = (out_dir_all / "False_loop_hier.lean").read_text(encoding="utf-8")
    assert "def out_acc_out " in top_all_src
    assert "def out_y1 " in top_all_src
    assert "def out_y2 " in top_all_src


@pytest.fixture(scope="module")
def built_theoremv_runtime() -> None:
    """Ensure `TheoremV.Runtime` is built before standalone `lake env lean` checks."""
    if not has_lake():
        return
    res = subprocess.run(
        ["lake", "build", "TheoremV.Runtime"],
        cwd=REPO_ROOT / "lean",
        env=lean_env(),
        capture_output=True,
        text=True,
        timeout=60,
    )
    assert res.returncode == 0, f"lake build TheoremV.Runtime failed:\n{res.stdout}\n{res.stderr}"


def test_large_struct_skips_repr_decidable_eq_and_elaborates_fast(tmp_path: Path, built_theoremv_runtime: None):
    """Structs with > 32 fields (and parent States wrapping them) derive `Inhabited` only."""
    n_regs = 40
    reg_decls = "\n".join(f"  reg [7:0] r{i};" for i in range(n_regs))
    reg_upd = "\n".join(f"    r{i} <= d + 8'd{i};" for i in range(n_regs))
    xor_terms = " ^ ".join(f"r{i}" for i in range(n_regs))

    rtl_file = tmp_path / "large_state.v"
    rtl_file.write_text(
        "module big_child(input clk, input [7:0] d, output [7:0] y);\n"
        f"{reg_decls}\n"
        "  always @(posedge clk) begin\n"
        f"{reg_upd}\n"
        "  end\n"
        f"  assign y = {xor_terms};\n"
        "endmodule\n"
        "module wrapper_top(input clk, input [7:0] d, output [7:0] y);\n"
        "  big_child u0(.clk(clk), .d(d), .y(y));\n"
        "endmodule\n",
        encoding="utf-8",
    )

    raw, _ = elaborate_to_yosys_json([rtl_file], top="wrapper_top", flatten=False)
    design = parse_yosys_json(raw, top="wrapper_top")
    lean_src = emit_design_lean(design, "TheoremV.Test.LargeState", emit_all_port_outs=False)

    # Big_child.State (> 32 fields) and Wrapper_top.State (wraps Big_child.State) must omit Repr/DecidableEq
    assert "namespace Big_child" in lean_src
    assert "namespace Wrapper_top" in lean_src
    # Input/Output have 1 field -> still derive Repr, DecidableEq, Inhabited; States derive Inhabited only
    assert lean_src.count("  deriving Inhabited\n") == 2

    if has_lake():
        lean_file = tmp_path / "LargeState.lean"
        lean_file.write_text(lean_src, encoding="utf-8")
        t0 = time.perf_counter()
        res = subprocess.run(
            ["lake", "env", "lean", str(lean_file)],
            cwd=REPO_ROOT / "lean",
            env=lean_env(),
            capture_output=True,
            text=True,
            timeout=30,
        )
        elapsed = time.perf_counter() - t0
        assert res.returncode == 0, f"Lean elaboration failed:\n{res.stdout}\n{res.stderr}"
        assert elapsed < 15.0, f"Large-struct elaboration too slow: {elapsed:.2f}s"


def test_long_comb_chain_uses_bounded_let_chunking_and_elaborates(tmp_path: Path, built_theoremv_runtime: None):
    """Combinational cones > `max_let_chunk` split into bounded helper defs and elaborate cleanly."""
    n_stages = 150
    wires = "\n".join(f"  wire [7:0] w{i};" for i in range(n_stages + 1))
    assigns = "\n".join(f"  assign w{i + 1} = w{i} + 8'd{(i % 7) + 1};" for i in range(n_stages))
    rtl_file = tmp_path / "deep_chain.v"
    rtl_file.write_text(
        "module deep_chain(input [7:0] a, output [7:0] y);\n"
        f"{wires}\n"
        "  assign w0 = a;\n"
        f"{assigns}\n"
        f"  assign y = w{n_stages};\n"
        "endmodule\n",
        encoding="utf-8",
    )

    out_dir = tmp_path / "DeepChainPkg"
    _barrel, mod_paths, _design = compile_rtl_to_lean_package(
        [rtl_file],
        top="deep_chain",
        out_dir=out_dir,
        root_namespace="TheoremV.Test.DeepChainPkg",
    )
    mod_src = mod_paths[0].read_text(encoding="utf-8")
    assert "private structure _Chunk_outputs_0" in mod_src
    assert "private def _evalChunk_outputs_0" in mod_src

    if has_lake():
        res = subprocess.run(
            ["lake", "env", "lean", str(mod_paths[0])],
            cwd=REPO_ROOT / "lean",
            env=lean_env(),
            capture_output=True,
            text=True,
            timeout=30,
        )
        assert res.returncode == 0, f"Chunked Lean elaboration failed:\n{res.stdout}\n{res.stderr}"
