"""Unit & differential tests for the C/C++-to-Lean translator (`verification/c_ref_translator.py`).

Covers:
- Implicit C integer promotions, signed/unsigned shifts, and explicit width coercions
- Forward-only `goto`/`label` DAG lowering into reverse-topological `let` continuations
- Bounded `for` loops (`List.foldl`) and `sc_int<W>` C++ lowering (NVDLA CMAC kernel style)
- `CRefSpec` adherence to the unified `RefSpec` Protocol
- Bit-exact Native SoftFloat 3e (RISCV, tininess after rounding) <-> Lean `SoftFloatF32Add`
  differential validation across the full IEEE-754 corner-case matrix + random vectors
"""

from __future__ import annotations

import subprocess
from pathlib import Path

import pytest

from verification.c_ref_translator import (
    CRefSpec,
    make_softfloat_f32_ref_spec,
    translate_c_ref_to_lean,
    validate_lean_ref_against_native,
)
from verification.proof_audit import has_lake, lean_env
from verification.ref_translator import PortSpec, RefSpec
from verification.softfloat_oracle import (
    SOFTFLOAT_DIR,
    eval_softfloat_batch,
    generate_f32_binary_test_vectors,
)

REPO_ROOT = Path(__file__).resolve().parent.parent


def test_c_implicit_promotions_signed_shift_and_forward_goto(tmp_path: Path):
    """Verify implicit casts, signed right-shift, and forward `goto` lowering compile and match C."""
    c_file = tmp_path / "sample_ops.c"
    c_file.write_text(
        "#include <stdint.h>\n"
        "uint32_t sample_ops(uint32_t a, uint32_t b) {\n"
        "    int32_t sa = (int32_t)a;\n"
        "    int32_t shifted = sa >> 2;\n"
        "    uint32_t res = 0;\n"
        "    if (b == 0) {\n"
        "        res = (uint32_t)shifted;\n"
        "        goto done;\n"
        "    }\n"
        "    res = ((uint32_t)shifted) + b;\n"
        "done:\n"
        "    return res ^ 0x55u;\n"
        "}\n",
        encoding="utf-8",
    )

    spec = CRefSpec(
        name="sample_ops",
        sources=(c_file,),
        entry_c_fn="sample_ops",
        inputs=(PortSpec("a", 32), PortSpec("b", 32)),
        outputs=(PortSpec("res", 32),),
        lean_module="TheoremV.TestSampleOps",
        lean_namespace="TheoremV.TestSampleOps",
    )
    assert isinstance(spec, RefSpec)
    lean_code = translate_c_ref_to_lean(spec)
    assert "BitVec.sshiftRight" in lean_code
    assert "let _lbl_done" in lean_code
    assert "StateM" not in lean_code

    if has_lake():
        lean_file = tmp_path / "TestSampleOps.lean"
        # Append #eval check for negative signed shift + goto branch
        lean_file.write_text(
            lean_code
            + "\nexample : TheoremV.TestSampleOps.eval { a := 0xFFFFFFFC#32, b := 0#32 } = { res := (0xFFFFFFFF#32 ^^^ 0x55#32) } := by native_decide\n",
            encoding="utf-8",
        )
        res = subprocess.run(
            ["lake", "env", "lean", str(lean_file)],
            cwd=REPO_ROOT / "lean",
            env=lean_env(),
            capture_output=True,
            text=True,
            timeout=30,
        )
        assert res.returncode == 0, f"Lean check failed:\n{res.stdout}\n{res.stderr}"


def test_cpp_bounded_for_loop_and_sc_int_lowering(tmp_path: Path):
    """Verify bounded `for` loop (`List.foldl`) and `sc_int<W>` shim lowering for NVDLA CMAC."""
    shim = tmp_path / "sc_shim.h"
    shim.write_text(
        "#pragma once\n"
        "#include <stdint.h>\n"
        "template <int W> struct sc_int {\n"
        "  int32_t v;\n"
        "  sc_int(int32_t x = 0) : v(x) {}\n"
        "  operator int32_t() const { return v; }\n"
        "};\n",
        encoding="utf-8",
    )
    cpp_file = tmp_path / "mac_loop.cpp"
    cpp_file.write_text(
        '#include "sc_shim.h"\n'
        "int32_t mac_sum(int32_t a, int32_t b) {\n"
        "    int32_t acc = 0;\n"
        "    for (int i = 0; i < 4; i++) {\n"
        "        acc += (a + i) * b;\n"
        "    }\n"
        "    return acc;\n"
        "}\n",
        encoding="utf-8",
    )

    spec = CRefSpec(
        name="mac_sum",
        sources=(cpp_file,),
        entry_c_fn="mac_sum",
        inputs=(PortSpec("a", 32), PortSpec("b", 32)),
        outputs=(PortSpec("acc", 32),),
        lean_module="TheoremV.TestMacSum",
        lean_namespace="TheoremV.TestMacSum",
        include_dirs=(tmp_path,),
        is_cpp=True,
    )
    lean_code = translate_c_ref_to_lean(spec)
    assert "(List.range 4).foldl" in lean_code

    if has_lake():
        lean_file = tmp_path / "TestMacSum.lean"
        # a=1, b=2 -> (1+2+3+4)*2 = 20
        lean_file.write_text(
            lean_code
            + "\nexample : TheoremV.TestMacSum.eval { a := 1#32, b := 2#32 } = { acc := 20#32 } := by native_decide\n",
            encoding="utf-8",
        )
        res = subprocess.run(
            ["lake", "env", "lean", str(lean_file)],
            cwd=REPO_ROOT / "lean",
            env=lean_env(),
            capture_output=True,
            text=True,
            timeout=30,
        )
        assert res.returncode == 0, f"Lean check failed:\n{res.stdout}\n{res.stderr}"


def test_softfloat_f32_add_native_vs_lean_differential_gate():
    """Bit-exact agreement between native SoftFloat 3e (RISCV) and Lean `SoftFloatF32Add`."""
    if not (SOFTFLOAT_DIR / "source" / "f32_add.c").is_file():
        pytest.skip("third_party/berkeley-softfloat-3 submodule not initialized")
    if not has_lake():
        pytest.skip("lake not installed")

    spec = make_softfloat_f32_ref_spec("add")
    assert isinstance(spec, RefSpec)
    # Smoke-check single-vector RefSpec.eval_native
    smoke = spec.eval_native({"a": 0x3F800000, "b": 0x3F800000, "rm": 0})
    assert smoke == {"result": 0x40000000, "fflags": 0x00}

    # Full 17x17x5 IEEE-754 corner matrix (1,445) + 100,000 random/boundary vectors (Hard Exit Gate 3.2)
    vectors = generate_f32_binary_test_vectors(num_random=100_000, seed=123)
    native_out = eval_softfloat_batch("add", vectors)
    res = validate_lean_ref_against_native(
        spec,
        REPO_ROOT / "lean-phase3",
        vectors,
        native_out,
    )
    assert res.passed, f"SoftFloatF32Add mismatch: {res.first_mismatch}"
    assert res.tested_vectors == len(vectors)
    assert res.mismatches == 0


def test_const_lookup_table_for_step_goto_decl_and_sc_int(tmp_path: Path):
    """Regression tests for ArrayToPointerDecay LUTs, step!=1 for-loops, goto over DeclStmt, and C++ sc_int<W>."""
    # 1. static const lookup table
    lut_c = tmp_path / "lut.c"
    lut_c.write_text(
        "#include <stdint.h>\n"
        "static const uint8_t my_lut[4] = { 10, 20, 30, 40 };\n"
        "uint8_t lookup(uint8_t i) { return my_lut[i & 3]; }\n",
        encoding="utf-8",
    )
    lut_code = translate_c_ref_to_lean(
        CRefSpec("lut", (lut_c,), "lookup", (PortSpec("i", 8),), (PortSpec("y", 8),), "TheoremV.TestLut", "TheoremV.TestLut")
    )
    assert ".getD" in lut_code

    # 2. for-loop with step != 1
    step_c = tmp_path / "step2.c"
    step_c.write_text(
        "#include <stdint.h>\n"
        "uint32_t sum_even(uint32_t n) {\n"
        "    uint32_t s = 0;\n"
        "    for (uint32_t i = 0; i < 6; i += 2) { s += i; }\n"
        "    return s + n;\n"
        "}\n",
        encoding="utf-8",
    )
    step_code = translate_c_ref_to_lean(
        CRefSpec("sum_even", (step_c,), "sum_even", (PortSpec("n", 32),), (PortSpec("y", 32),), "TheoremV.TestStep2", "TheoremV.TestStep2")
    )
    assert "(List.range 3).foldl" in step_code

    # 3. goto jumping over later DeclStmt
    goto_c = tmp_path / "goto_decl.c"
    goto_c.write_text(
        "#include <stdint.h>\n"
        "uint32_t f(uint32_t a) {\n"
        "    uint32_t r = a;\n"
        "    if (a == 0) goto done;\n"
        "    uint32_t extra = a + 1;\n"
        "    r = extra;\n"
        "done:\n"
        "    return r;\n"
        "}\n",
        encoding="utf-8",
    )
    goto_code = translate_c_ref_to_lean(
        CRefSpec("goto_decl", (goto_c,), "f", (PortSpec("a", 32),), (PortSpec("r", 32),), "TheoremV.TestGotoDecl", "TheoremV.TestGotoDecl")
    )

    # 4. real C++ sc_int<W> + continue inside bounded for loop
    shim = tmp_path / "sc_shim2.h"
    shim.write_text(
        "#pragma once\n#include <stdint.h>\n"
        "template <int W> struct sc_int {\n"
        "  int32_t v;\n"
        "  sc_int(int32_t x = 0) : v(x) {}\n"
        "  operator int32_t() const { return v; }\n"
        "  sc_int<W>& operator=(int32_t x) { v = x; return *this; }\n"
        "};\n",
        encoding="utf-8",
    )
    sc_cpp = tmp_path / "real_sc_int.cpp"
    sc_cpp.write_text(
        '#include "sc_shim2.h"\n'
        "int32_t mac_sc(int32_t a, int32_t b) {\n"
        "  sc_int<8> da = a; sc_int<8> wt = b; sc_int<22> acc = 0;\n"
        "  for (int i = 0; i < 4; i++) { if (i == 2) continue; acc = acc + da * wt; }\n"
        "  return acc;\n"
        "}\n",
        encoding="utf-8",
    )
    sc_code = translate_c_ref_to_lean(
        CRefSpec("mac_sc", (sc_cpp,), "mac_sc", (PortSpec("a", 32), PortSpec("b", 32)), (PortSpec("acc", 32),), "TheoremV.TestSc", "TheoremV.TestSc", include_dirs=(tmp_path,), is_cpp=True)
    )

    if has_lake():
        checks = [
            ("TestLut.lean", lut_code + "\nexample : TheoremV.TestLut.eval { i := 2#8 } = { y := 30#8 } := by native_decide\n"),
            ("TestStep2.lean", step_code + "\nexample : TheoremV.TestStep2.eval { n := 0#32 } = { y := 6#32 } := by native_decide\n"),
            ("TestGotoDecl.lean", goto_code + "\nexample : TheoremV.TestGotoDecl.eval { a := 0#32 } = { r := 0#32 } := by native_decide\nexample : TheoremV.TestGotoDecl.eval { a := 5#32 } = { r := 6#32 } := by native_decide\n"),
            ("TestSc.lean", sc_code + "\nexample : TheoremV.TestSc.eval { a := 3#32, b := 4#32 } = { acc := 36#32 } := by native_decide\n"),
        ]
        for fname, content in checks:
            lf = tmp_path / fname
            lf.write_text(content, encoding="utf-8")
            res = subprocess.run(
                ["lake", "env", "lean", str(lf)],
                cwd=REPO_ROOT / "lean",
                env=lean_env(),
                capture_output=True,
                text=True,
                timeout=30,
            )
            assert res.returncode == 0, f"{fname} failed:\n{res.stdout}\n{res.stderr}"


def test_softfloat_f32_div_and_fma_translate_cleanly():
    """SoftFloat 3e `f32_div` (const LUTs) and `f32_mulAdd` (nested LabelStmt) translate cleanly."""
    if not (SOFTFLOAT_DIR / "source" / "f32_div.c").is_file():
        pytest.skip("third_party/berkeley-softfloat-3 submodule not initialized")
    for op in ("div", "fma"):
        spec = make_softfloat_f32_ref_spec(op)
        code = translate_c_ref_to_lean(spec)
        assert f"def eval" in code
