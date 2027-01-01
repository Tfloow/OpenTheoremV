"""Native Berkeley SoftFloat 3e (RISC-V) batch oracle and IEEE-754 f32 test corpus.

Compiles pinned `third_party/berkeley-softfloat-3` (`SPECIALIZE_TYPE=RISCV`,
`softfloat_detectTininess = softfloat_tininess_afterRounding`) into a cached
native C binary for bit-exact differential validation of both:
1. Auto-translated Lean 4 SoftFloat REF models (`verification/c_ref_translator.py`).
2. XiangShan Fudian RTL via cocotb + Verilator (Steps 3.3-3.7).
"""

from __future__ import annotations

import itertools
import random
import subprocess
from pathlib import Path
from typing import Dict, List, Literal, Sequence

from agent.diff_filter import IEEE754_F32_CORNERS

REPO_ROOT = Path(__file__).resolve().parent.parent
SOFTFLOAT_DIR = REPO_ROOT / "third_party" / "berkeley-softfloat-3"
ORACLE_CACHE_DIR = REPO_ROOT / "third_party" / ".build" / "softfloat_riscv"
RISCV_ROUNDING_MODES = (0, 1, 2, 3, 4)  # RNE, RTZ, RDN, RUP, RMM

SoftFloatF32Op = Literal["add", "mul", "div", "fma"]

_ORACLE_C_SRC = r"""
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include "softfloat.h"

static inline float32_t u32_to_f32(uint32_t u) {
    float32_t f;
    f.v = u;
    return f;
}

int main(void) {
    softfloat_detectTininess = softfloat_tininess_afterRounding;
    char op[16];
    while (scanf("%15s", op) == 1) {
        uint32_t a = 0, b = 0, c = 0, rm = 0;
        float32_t res;
        res.v = 0;
        if (strcmp(op, "fma") == 0) {
            if (scanf("%x %x %x %u", &a, &b, &c, &rm) != 4) break;
            softfloat_roundingMode = (uint_fast8_t)rm;
            softfloat_exceptionFlags = 0;
            res = f32_mulAdd(u32_to_f32(a), u32_to_f32(b), u32_to_f32(c));
        } else {
            if (scanf("%x %x %u", &a, &b, &rm) != 3) break;
            softfloat_roundingMode = (uint_fast8_t)rm;
            softfloat_exceptionFlags = 0;
            if (strcmp(op, "add") == 0) {
                res = f32_add(u32_to_f32(a), u32_to_f32(b));
            } else if (strcmp(op, "mul") == 0) {
                res = f32_mul(u32_to_f32(a), u32_to_f32(b));
            } else if (strcmp(op, "div") == 0) {
                res = f32_div(u32_to_f32(a), u32_to_f32(b));
            } else {
                fprintf(stderr, "Unknown op: %s\n", op);
                return 2;
            }
        }
        printf("%08x %02x\n", (unsigned)res.v, (unsigned)(softfloat_exceptionFlags & 0x1Fu));
    }
    return 0;
}
"""


def build_softfloat_oracle(
    softfloat_dir: Path = SOFTFLOAT_DIR,
    cache_dir: Path = ORACLE_CACHE_DIR,
    *,
    force_rebuild: bool = False,
) -> Path:
    """Compile pinned SoftFloat 3e (`SPECIALIZE_TYPE=RISCV`) and the native batch oracle binary."""
    cache_dir.mkdir(parents=True, exist_ok=True)
    oracle_bin = cache_dir / "softfloat_batch_oracle"
    if oracle_bin.is_file() and not force_rebuild:
        return oracle_bin

    build_dir = softfloat_dir / "build" / "Linux-x86_64-GCC"
    if not build_dir.is_dir():
        raise FileNotFoundError(
            f"SoftFloat 3e build directory not found at {build_dir}. "
            "Run `git submodule update --init third_party/berkeley-softfloat-3`."
        )

    softfloat_a = build_dir / "softfloat.a"
    if not softfloat_a.is_file() or force_rebuild:
        res = subprocess.run(
            ["make", "SPECIALIZE_TYPE=RISCV", "-j4", "softfloat.a"],
            cwd=build_dir,
            capture_output=True,
            text=True,
            timeout=120,
        )
        if res.returncode != 0:
            raise RuntimeError(
                f"Failed to build SoftFloat 3e `softfloat.a`:\nSTDOUT:\n{res.stdout}\nSTDERR:\n{res.stderr}"
            )

    oracle_c = cache_dir / "softfloat_batch_oracle.c"
    oracle_c.write_text(_ORACLE_C_SRC, encoding="utf-8")

    cc_res = subprocess.run(
        [
            "gcc",
            "-O2",
            "-I",
            str(softfloat_dir / "source" / "include"),
            str(oracle_c),
            str(softfloat_a),
            "-o",
            str(oracle_bin),
        ],
        capture_output=True,
        text=True,
        timeout=60,
    )
    if cc_res.returncode != 0:
        raise RuntimeError(
            f"Failed to compile SoftFloat batch oracle:\nSTDOUT:\n{cc_res.stdout}\nSTDERR:\n{cc_res.stderr}"
        )
    return oracle_bin


def _random_boundary_f32(rng: random.Random) -> int:
    """Sample an f32 word biased toward subnormal, cancellation, and overflow exponent boundaries."""
    sign = rng.getrandbits(1) << 31
    bucket = rng.randrange(4)
    if bucket == 0:
        exp = rng.choice((0, 1, 2, 126, 127, 128, 253, 254, 255))
    elif bucket == 1:
        exp = rng.randrange(0, 256)
    elif bucket == 2:
        # Near-boundary mantissas (0, 1, all-ones, half-ulp)
        exp = rng.randrange(0, 255)
        frac = rng.choice((0, 1, 2, 0x3FFFFF, 0x400000, 0x7FFFFE, 0x7FFFFF))
        return sign | (exp << 23) | frac
    else:
        return rng.getrandbits(32)
    frac = rng.getrandbits(23)
    return sign | (exp << 23) | frac


def generate_f32_binary_test_vectors(
    num_random: int = 100_000,
    seed: int = 42,
) -> List[Dict[str, int]]:
    """Generate the full 17x17x5 IEEE-754 corner-case matrix plus `num_random` vectors."""
    vectors: List[Dict[str, int]] = []
    for a, b, rm in itertools.product(IEEE754_F32_CORNERS, IEEE754_F32_CORNERS, RISCV_ROUNDING_MODES):
        vectors.append({"a": a, "b": b, "rm": rm})

    rng = random.Random(seed)
    for i in range(num_random):
        if i % 4 == 0:
            # Close-exponent pair to stress catastrophic cancellation & subnormal rounding
            a = _random_boundary_f32(rng)
            exp_a = (a >> 23) & 0xFF
            delta = rng.randint(-3, 3)
            exp_b = max(0, min(255, exp_a + delta))
            b = (rng.getrandbits(1) << 31) | (exp_b << 23) | rng.getrandbits(23)
        elif i % 4 == 1:
            a = _random_boundary_f32(rng)
            b = _random_boundary_f32(rng)
        else:
            a = rng.getrandbits(32)
            b = rng.getrandbits(32)
        rm = RISCV_ROUNDING_MODES[rng.randrange(len(RISCV_ROUNDING_MODES))]
        vectors.append({"a": a, "b": b, "rm": rm})
    return vectors


def eval_softfloat_batch(
    op: SoftFloatF32Op,
    vectors: Sequence[Dict[str, int]],
    *,
    softfloat_dir: Path = SOFTFLOAT_DIR,
    cache_dir: Path = ORACLE_CACHE_DIR,
) -> List[Dict[str, int]]:
    """Evaluate a batch of f32 vectors against the native SoftFloat 3e RISCV oracle."""
    if not vectors:
        return []
    oracle_bin = build_softfloat_oracle(softfloat_dir=softfloat_dir, cache_dir=cache_dir)
    if op == "fma":
        stdin_lines = [
            f"fma {v['a']:08x} {v['b']:08x} {v['c']:08x} {v['rm']}"
            for v in vectors
        ]
    else:
        stdin_lines = [
            f"{op} {v['a']:08x} {v['b']:08x} {v['rm']}"
            for v in vectors
        ]
    proc = subprocess.run(
        [str(oracle_bin)],
        input="\n".join(stdin_lines) + "\n",
        capture_output=True,
        text=True,
        timeout=60,
    )
    if proc.returncode != 0:
        raise RuntimeError(
            f"SoftFloat native oracle failed (rc={proc.returncode}):\n{proc.stderr}"
        )
    out_lines = [ln.strip() for ln in proc.stdout.splitlines() if ln.strip()]
    if len(out_lines) != len(vectors):
        raise RuntimeError(
            f"SoftFloat oracle output count mismatch: expected {len(vectors)}, got {len(out_lines)}"
        )
    results: List[Dict[str, int]] = []
    for ln in out_lines:
        res_hex, flags_hex = ln.split()
        results.append({"result": int(res_hex, 16), "fflags": int(flags_hex, 16)})
    return results


def eval_softfloat_one(
    op: SoftFloatF32Op,
    inputs: Dict[str, int],
    *,
    softfloat_dir: Path = SOFTFLOAT_DIR,
    cache_dir: Path = ORACLE_CACHE_DIR,
) -> Dict[str, int]:
    """Evaluate a single f32 vector against native SoftFloat 3e (used by `CRefSpec.eval_native`)."""
    return eval_softfloat_batch(op, [inputs], softfloat_dir=softfloat_dir, cache_dir=cache_dir)[0]
