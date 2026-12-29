"""Behavioral tests for translator differential-validation soundness invariants."""

from __future__ import annotations

import pytest

from verification.cocotb_runner import _read_signal_int
from verification.diff_validator import (
    MIN_SOUNDNESS_CYCLES,
    ValidationResult,
    generate_vectors,
)


class _FakeLogicValue:
    """Minimal stand-in for cocotb LogicArray values (resolvable ints vs X/Z/U)."""

    def __init__(self, raw: str) -> None:
        self._raw = raw

    def __int__(self) -> int:
        if any(c in self._raw.lower() for c in ("x", "z", "u")):
            raise ValueError(f"Unresolvable logic value: {self._raw}")
        return int(self._raw, 2)

    def __str__(self) -> str:
        return self._raw

    def __repr__(self) -> str:
        return f"_FakeLogicValue({self._raw!r})"


class _FakeSignal:
    def __init__(self, raw: str) -> None:
        self.value = _FakeLogicValue(raw)


@pytest.mark.parametrize("raw", ["x", "z", "u", "10x1", "00z0", "UUUU"])
def test_post_reset_unknown_bits_are_rejected(raw: str):
    """Real past mistake (34cb170): X/Z/U outputs must NEVER be coerced to 0 post-reset."""
    sig = _FakeSignal(raw)
    with pytest.raises(AssertionError, match=r"Unresolved X/Z/U"):
        _read_signal_int(sig, allow_unknown=False, port_name="y", cycle=5)


def test_warmup_unknown_bits_are_allowed_and_coerced():
    """During pre-reset warmup only, unresolved X/Z/U bits coerce to 0."""
    assert _read_signal_int(_FakeSignal("10x1"), allow_unknown=True, port_name="y", cycle=0) == 0b1001
    assert _read_signal_int(_FakeSignal("1011"), allow_unknown=False, port_name="y", cycle=5) == 0b1011


def _make_result(*, num_cycles: int, mismatches: int) -> ValidationResult:
    return ValidationResult(
        top="dut",
        hdl_kind="Verilog",
        simulator="verilator",
        num_cycles=num_cycles,
        warmup_cycles=2,
        total_cycles=num_cycles + 2,
        mismatches=mismatches,
        first_mismatch=None if mismatches == 0 else {"cycle": 2},
        modules_preserved=["dut"],
        compile_s=0.1,
        lean_build_s=0.5,
        lean_exec_s=0.2,
        sim_exec_s=0.3,
        lean_file="lean/TheoremV/Generated/Dut.lean",
    )


def test_soundness_gate_rejects_cycle_shortfall_and_mismatches():
    """Real past mistake (34cb170): 9,998 post-reset cycles must FAIL the >= 10,000 gate."""
    assert MIN_SOUNDNESS_CYCLES == 10_000
    assert not _make_result(num_cycles=9_998, mismatches=0).passed_soundness_gate
    assert not _make_result(num_cycles=10_000, mismatches=1).passed_soundness_gate
    assert _make_result(num_cycles=10_000, mismatches=0).passed_soundness_gate


def test_generate_vectors_holds_reset_and_respects_widths():
    vecs = generate_vectors(
        input_widths=[("rst", 1), ("a", 4), ("b", 8)],
        num_cycles=100,
        reset_port="rst",
        reset_active_high=True,
        seed=42,
    )
    assert len(vecs) == 100
    assert vecs[0][0] == 1
    assert vecs[1][0] == 1
    for rst, a, b in vecs:
        assert 0 <= rst <= 1
        assert 0 <= a < (1 << 4)
        assert 0 <= b < (1 << 8)
