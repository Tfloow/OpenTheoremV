"""XiangShan Fudian single-precision (`f32`) `FADD` benchmark definition (Phase 3, Step 3.3).

Defines the `VerificationTask`, default token cap (`10_000_000` per Decision D2),
and three-way validation / `sby`+Z3 baseline helpers for `FADD(8, 24)` verified
against Berkeley SoftFloat 3e (`SPECIALIZE_TYPE=RISCV`, tininess after rounding).
"""

from __future__ import annotations

from pathlib import Path
from typing import Dict

from agent.models import TransactionProtocol, VerificationTask
from verification.c_ref_translator import make_softfloat_f32_ref_spec
from verification.fudian_cocotb_oracle import (
    ThreeWayValidationResult,
    validate_fudian_comb_three_way,
)
from verification.ref_translator import PortSpec

REPO_ROOT = Path(__file__).resolve().parents[2]
FADD_RTL = REPO_ROOT / "benchmarks" / "phase3" / "generated_rtl" / "FADD.v"
LEAN_PHASE3_DIR = REPO_ROOT / "lean-phase3"
DEFAULT_FADD_MAX_TOKENS = 10_000_000  # Decision D2 (`paper.md` Table II: 2.39M)


def fadd_input_filter(row: Dict[str, int]) -> bool:
    """Valid RISC-V dynamic rounding modes: `rm ∈ {0, 1, 2, 3, 4}`."""
    return 0 <= row["rm"] < 5


def make_fudian_fadd_task() -> VerificationTask:
    """Build the `VerificationTask` for XiangShan Fudian `FADD(8, 24)`."""
    ref_spec = make_softfloat_f32_ref_spec("add")
    protocol = TransactionProtocol(
        clock_port=None,
        reset_port=None,
        reset_active_high=True,
        start_port=None,
        done_port=None,
        latency_cycles=0,
        operand_ports=(PortSpec("a", 32), PortSpec("b", 32), PortSpec("rm", 3)),
        result_ports=(PortSpec("result", 32), PortSpec("fflags", 5)),
        rtl_input_order=("clock", "reset", "io_a", "io_b", "io_rm"),
        rtl_output_order=("io_result", "io_fflags"),
        mode="combinational",
        precondition_lean="inp.rm.toNat < 5",
    )
    return VerificationTask(
        task_id="fudian_fadd_f32",
        rtl_files=(FADD_RTL,),
        top="FADD",
        protocol=protocol,
        ref_spec=ref_spec,
        duv_wrapper_fn="duv_eval",
        duv_lean_module="TheoremVPhase3.Generated.FudianFadd",
        duv_lean_namespace="TheoremVPhase3.Generated.FudianFadd.FADD",
        proof_namespace="TheoremVPhase3.Proofs.FudianFadd",
        soundness_cycles=10_000,
        lean_lib_name="TheoremVPhase3",
        input_filter=fadd_input_filter,
        use_lean_package=True,
    )


def run_fudian_fadd_three_way_gate(
    *,
    rtl_random_vectors: int = 10_000,
    ref_random_vectors: int = 100_000,
    seed: int = 42,
) -> ThreeWayValidationResult:
    """Execute the full three-way differential gate for `FADD(8, 24)`."""
    task = make_fudian_fadd_task()
    return validate_fudian_comb_three_way(
        rtl_file=FADD_RTL,
        top=task.top,
        op="add",
        ref_spec=task.ref_spec,  # type: ignore[arg-type]
        duv_module=task.duv_lean_module,
        duv_namespace=task.duv_lean_namespace,
        lean_dir=LEAN_PHASE3_DIR,
        rtl_random_vectors=rtl_random_vectors,
        ref_random_vectors=ref_random_vectors,
        seed=seed,
    )
