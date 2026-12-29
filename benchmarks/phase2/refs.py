"""Python golden reference models for Phase 2 controlled benchmarks (M2.1 & M2.4)."""

from __future__ import annotations

from typing import Dict

from verification.ref_translator import PortSpec, PythonRefSpec


def shift_add_mul_ref(a: int, b: int) -> Dict[str, int]:
    """Golden reference for 8-bit unsigned multiplication."""
    prod = a * b
    return {"product": prod}


def restoring_div_ref(dividend: int, divisor: int) -> Dict[str, int]:
    """Golden reference for 8-bit unsigned division (RISC-V DIVU/REMU div-by-zero semantics)."""
    if divisor == 0:
        return {"quotient": 255, "remainder": dividend}
    else:
        q = dividend // divisor
        r = dividend % divisor
        return {"quotient": q, "remainder": r}


SHIFT_ADD_MUL_REF_SPEC = PythonRefSpec(
    name="shift_add_mul",
    func=shift_add_mul_ref,
    inputs=(PortSpec("a", 8), PortSpec("b", 8)),
    outputs=(PortSpec("product", 16),),
    lean_module="TheoremV.Ref.ShiftAddMul",
    lean_namespace="TheoremV.Ref.ShiftAddMul",
    entry_fn="eval",
)

RESTORING_DIV_REF_SPEC = PythonRefSpec(
    name="restoring_div",
    func=restoring_div_ref,
    inputs=(PortSpec("dividend", 8), PortSpec("divisor", 8)),
    outputs=(PortSpec("quotient", 8), PortSpec("remainder", 8)),
    lean_module="TheoremV.Ref.RestoringDiv",
    lean_namespace="TheoremV.Ref.RestoringDiv",
    entry_fn="eval",
)
