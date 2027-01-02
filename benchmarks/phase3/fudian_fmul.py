"""XiangShan Fudian single-precision (`f32`) `FMUL` benchmark definition (Phase 3, Step 3.4).

Defines the `VerificationTask` (supporting both hierarchical `flatten=False` and
flattened `flatten=True` elaboration for the §IV-B(d) hierarchy ablation), default
token cap (`10_000_000` per Decision D2), and three-way differential validation
entrypoint for `FMUL(8, 24)` verified against Berkeley SoftFloat 3e
(`SPECIALIZE_TYPE=RISCV`, tininess after rounding).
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
FMUL_RTL = REPO_ROOT / "benchmarks" / "phase3" / "generated_rtl" / "FMUL.v"
LEAN_PHASE3_DIR = REPO_ROOT / "lean-phase3"
DEFAULT_FMUL_MAX_TOKENS = 10_000_000  # Decision D2 (`paper.md` Table II: 6.94M)


def fmul_input_filter(row: Dict[str, int]) -> bool:
    """Valid RISC-V dynamic rounding modes: `rm ∈ {0, 1, 2, 3, 4}`."""
    return 0 <= row["rm"] < 5


def make_fudian_fmul_task(*, flatten: bool = False) -> VerificationTask:
    """Build the `VerificationTask` for XiangShan Fudian `FMUL(8, 24)`.

    Parameters
    ----------
    flatten:
        When `False` (default), preserves the 11-module RTL hierarchy (`C22`,
        `C32`, `C53`, `Multiplier`, `CLZ`, `FMUL_s1..s3`, `RoundingUnit`,
        `TininessRounder`, `FMUL`) as a multi-file Lean package. When `True`,
        flattens via Yosys `flatten -noscopeinfo` into a single `FMUL` module
        for the hierarchy-preservation ablation (`paper.pdf` §IV-B(d)).
    """
    ref_spec = make_softfloat_f32_ref_spec("mul")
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
    if flatten:
        duv_module = "TheoremVPhase3.Generated.FudianFmulFlat"
        duv_namespace = "TheoremVPhase3.Generated.FudianFmulFlat.FMUL"
        proof_namespace = "TheoremVPhase3.Proofs.FudianFmulFlat"
        task_id = "fudian_fmul_f32_flat"
    else:
        duv_module = "TheoremVPhase3.Generated.FudianFmul"
        duv_namespace = "TheoremVPhase3.Generated.FudianFmul.FMUL"
        proof_namespace = "TheoremVPhase3.Proofs.FudianFmul"
        task_id = "fudian_fmul_f32"
    return VerificationTask(
        task_id=task_id,
        rtl_files=(FMUL_RTL,),
        top="FMUL",
        protocol=protocol,
        ref_spec=ref_spec,
        duv_wrapper_fn="duv_eval",
        duv_lean_module=duv_module,
        duv_lean_namespace=duv_namespace,
        proof_namespace=proof_namespace,
        soundness_cycles=10_000,
        lean_lib_name="TheoremVPhase3",
        input_filter=fmul_input_filter,
        use_lean_package=not flatten,
        flatten=flatten,
    )


def run_fudian_fmul_three_way_gate(
    *,
    rtl_random_vectors: int = 10_000,
    ref_random_vectors: int = 100_000,
    seed: int = 42,
    flatten: bool = False,
) -> ThreeWayValidationResult:
    """Execute the full three-way differential gate for `FMUL(8, 24)`."""
    task = make_fudian_fmul_task(flatten=flatten)
    return validate_fudian_comb_three_way(
        rtl_file=FMUL_RTL,
        top=task.top,
        op="mul",
        ref_spec=task.ref_spec,  # type: ignore[arg-type]
        duv_module=task.duv_lean_module,
        duv_namespace=task.duv_lean_namespace,
        lean_dir=LEAN_PHASE3_DIR,
        rtl_random_vectors=rtl_random_vectors,
        ref_random_vectors=ref_random_vectors,
        seed=seed,
    )
