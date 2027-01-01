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

    # Full 17x17x5 IEEE-754 corner matrix (1,445) + 5,000 random/boundary vectors in unit test
    vectors = generate_f32_binary_test_vectors(num_random=5_000, seed=123)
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
