"""Unit tests for Python-to-Lean 4 golden reference translation (Phase 2, M2.1)."""

from __future__ import annotations

from pathlib import Path

import pytest

from benchmarks.phase2.refs import RESTORING_DIV_REF_SPEC, SHIFT_ADD_MUL_REF_SPEC
from verification.ref_translator import PortSpec, PythonRefSpec, translate_python_ref_to_lean


def test_translate_shift_add_mul_ref_to_lean(tmp_path: Path):
    out = tmp_path / "ShiftAddMul.lean"
    code = translate_python_ref_to_lean(SHIFT_ADD_MUL_REF_SPEC, out_lean=out)
    assert out.exists()
    assert "namespace TheoremV.Ref.ShiftAddMul" in code
    assert "a : BitVec 8" in code
    assert "b : BitVec 8" in code
    assert "product : BitVec 16" in code
    assert "def eval (inp : Input) : Output :=" in code
    assert "BitVec.ofNat 16" in code


def test_translate_restoring_div_ref_with_branch(tmp_path: Path):
    out = tmp_path / "RestoringDiv.lean"
    code = translate_python_ref_to_lean(RESTORING_DIV_REF_SPEC, out_lean=out)
    assert out.exists()
    assert "namespace TheoremV.Ref.RestoringDiv" in code
    assert "if ((divisor) == (0)) then" in code
    assert "quotient := BitVec.ofNat 8 (255)" in code
    assert "quotient := BitVec.ofNat 8 (q)" in code
    assert "remainder := BitVec.ofNat 8 (r)" in code


def test_translate_rejects_mismatched_parameter_names():
    def bad_ref(x: int, y: int) -> dict[str, int]:
        return {"product": x * y}

    spec = PythonRefSpec(
        name="bad",
        func=bad_ref,
        inputs=(PortSpec("a", 8), PortSpec("b", 8)),
        outputs=(PortSpec("product", 16),),
        lean_module="TheoremV.Ref.Bad",
        lean_namespace="TheoremV.Ref.Bad",
    )
    with pytest.raises(ValueError, match="do not match declared inputs"):
        translate_python_ref_to_lean(spec)
