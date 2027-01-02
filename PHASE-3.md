# Phase 3 Implementation & Verification Guide (Paper Tier-1 Datapaths)

- **Repository baseline:** `7a884b2` (branch `phase-3`)
- **Paper reference:** *QiMeng-TheoremV* (`paper.pdf` / `paper.md`, Sections III–IV, Figs. 1, 3, 4, Tables II–III)
- **Target benchmarks:**
  1. XiangShan Fudian single-precision (`f32`) FPU units — `fadd`, `fmul`, `fdiv`, `fma` — verified against **Berkeley SoftFloat 3e** (`SPECIALIZE_TYPE=RISCV`, tininess detected *after* rounding).
  2. NVIDIA NVDLA **int8 `CMAC`** datapath verified against the official **NVDLA C++** reference (`cmod/cmac`).
- **Host envelope:** 16 CPU cores, 14 GiB usable RAM, 8 GiB swap (per `reproduction-plan.md`).

Every step in this guide is structured as a **vertical slice** with hard, machine-checked exit gates (three-way differential validation, Lean 4 kernel & `#print axioms` audit, unit/integration tests, and strict Sphinx/repo hygiene). No step begins until the previous step's exit gate is green.

---

## 1. Locked Product, Policy & Architecture Decisions (D1–D9)

All policy/product choices (D1–D4) and Step 3.1/3.2 architectural decisions (D5–D9) are locked and reflected across Steps 3.0–3.8 below:

| # | Decision | Selected Option | Implementation Impact |
| :--- | :--- | :--- | :--- |
| **D1** | **Upstream source provenance & licensing** | **Git submodules** (initialized in **Step 3.2**) | Pin `OpenXiangShan/fudian` (`e1bd4695ca7beb36a5ce7357e9527ad9e95b9ec1`), `ucb-bar/berkeley-softfloat-3` (`c7108fe3ed4138751b141840b1cc359af0f1d445`), and `nvdla/hw` (`8e06b1b9d85aab65b40d43d08eec5ea4681ff715`) as git submodules under `third_party/` (using sparse checkout guidance for `nvdla/hw` if desired) at the start of **Step 3.2** so Exit Gate 3.2 runs against real SoftFloat 3e. Track upstream licenses in `third_party/README.md`: Fudian (Mulan PSL v2), SoftFloat 3e (BSD-3-Clause), NVDLA (NVDLA Open Hardware License). |
| **D2** | **Live LLM token & wall-clock budget per benchmark** | **`10M` tokens max initially** for `fadd` and `fmul` | Grounded in `paper.md` Table II (`fadd`: `2.39M`, `fmul`: `6.94M`). Enforce a configurable `--max-tokens` guard in `scripts/verify_phase3.py` defaulting to `10_000_000` for `fadd` and `fmul`; re-calibrate budgets for `CMAC` (`9.31M` in paper) and `fdiv` (`12.42M` in paper) after `fadd`/`fmul` complete. |
| **D3** | **`fma` local 14 GiB RAM policy** | **Deferred to a separate follow-up step** | `fma` (`170,923` proof LoC / `5,605` theorems / `63.61M` tokens in `paper.md` Tables II–III) is moved out of the core Phase 3 exit gate into a standalone post-Phase 3 scale-proof step (**Step 3.7**, intended as the capstone proof that the tool scales on a 32 GiB host). Core Phase 3 completes `fadd`, `fmul`, `CMAC`, and `fdiv`. |
| **D4** | **External `Rtl2lean` Table II baseline** | **Optional (not mandatory)** | Not required for Phase 3 sign-off. Document `Rtl2lean` omission in `AGENTS.md` when absent; optionally support running it via an explicit flag (`--include-rtl2lean`) if reproducing the full `paper.md` Table II column later. |
| **D5** | **Native `diff_filter` execution (`agent/diff_filter.py`)** | **`lean --run` for `< 10k`, Lake-managed `lean_exe` for `>= 10k`** | Keeps fast `lake env lean --run` for small test batches (`< 10,000` samples) and uses a dedicated Lake `lean_exe` target for `>= 10,000` samples so Mathlib / `TheoremVPhase3` imports link cleanly with zero custom `leanc` flags. |
| **D6** | **Preconditions (`Pre inp`) & `RefSpec` unification** | **Optional `precondition_lean` + `RefSpec` Protocol** | Single `precondition_lean: Optional[str]` on `TransactionProtocol` + optional Python input filter/generator for `diff_filter`, with one shared `format_theorem_binders` helper across `proof_audit.py`, `orchestrator.py`, and `llm_backend.py`. Both `PythonRefSpec` and `CRefSpec` implement a `RefSpec` Protocol (`translate_to_lean`, `eval_native`) so `orchestrator.py` and `bug_replay.py` never `isinstance`-branch. |
| **D7** | **Variable-latency `handshake` wrapper (`FDIV`)** | **`Option Ref.Output` wrapper** | `DuvWrapper.eval : Ref.Input → Option Ref.Output` returns `some out` when `out_valid == 1#1` within `max_cycles`, else `none`; REF is lifted via `some (REF.eval inp)` so a single theorem `DUV.eval inp = some (REF.eval inp)` proves both bounded termination and value equivalence. |
| **D8** | **C/C++-to-Lean lowering (`verification/c_ref_translator.py`)** | **Pure explicit `(val, flags)` + forward-DAG `let` continuations + multi-file call-graph bundle** | No `StateM` monad: `roundingMode` and `detectTininess` are read-only parameters, `flags : BitVec 5` is threaded explicitly in `(val, flags)` tuples so `simp`/`bv_decide` unfold cleanly. Forward `goto`/`label` DAGs lower to local `let` continuations in reverse topological order. Multi-file C bundles resolve the transitive call graph from `entry_c_fn` (handling `union ui32_f32`, `struct exp16_sig32`, inline headers, and `static const` lookup tables like `softfloat_countLeadingZeros8[256]`). |
| **D9** | **Multi-library proof audit & prompts (`proof_audit.py`, `llm_backend.py`)** | **Generalized `TheoremVPhase3` support** | Generalize `LRAT_AXIOM_RE` in `verification/proof_audit.py` to allow `TheoremVPhase3.*` alongside `TheoremV.*`, parameterize `audit_all_proofs(..., lib_name="TheoremV")`, and parameterize canonical proof-dir paths in `agent/llm_backend.py` prompts. |

---

## 2. Empirical Prototyping Findings & Architecture Recommendations

All five experiments below were executed against commit `7a884b2` in an isolated scratch workspace (without modifying `lean/` or interfering with your active Phase 2 run).

### Experiment 1 — Upstream RTL Elaboration, Yosys Cell Census & Lean RSS Profile

Pinned upstream commits inspected:
- `ucb-bar/berkeley-softfloat-3` @ `c7108fe3ed4138751b141840b1cc359af0f1d445`
- `nvdla/hw` @ `8e06b1b9d85aab65b40d43d08eec5ea4681ff715`
- `OpenXiangShan/fudian` @ `e1bd4695ca7beb36a5ce7357e9527ad9e95b9ec1`

**Measured results on real NVDLA CMAC RTL:**

| Target | Yosys Time | Yosys Peak RSS | Modules | Unsupported Cells | Emitted Lean LoC | Lean Typecheck |
| :--- | ---: | ---: | ---: | ---: | ---: | :--- |
| `NV_NVDLA_CMAC_CORE_mac` | `1.19s` | `81 MiB` | `15` | `0` (`$mux`: 1113, `$add`: 704, `$and`: 549, `$not`: 295, `$sub`: 192, `$or`: 189, `$dff`: 158, `$adff`: 38, `$pmux`: 2, …) | `9,424` (1.1 MB) | **TIMEOUT @ 60s** (`916 MiB` RSS; reached L3,688 with 0 errors) |
| Full `NV_NVDLA_cmac` | `20.42s` | `381 MiB` | `27` | `0` (`$and`: 9609, `$mux`: 8865, `$or`: 5841, `$dff`: 3864, `$add`: 704, `$adff`: 122, `$shl`: 128, `$pmux`: 4, …) | `67,790` (7.2 MB) | Not run (blocked by same monolithic-file bottleneck) |

**Three critical discoveries from Experiment 1:**
1. **Preprocessor flags required (`compiler/frontend.py` gap):** Without `-DDESIGNWARE_NOEXIST`, NVDLA RTL instantiates proprietary Synopsys `DW_minmax` / `DW02_tree` and Yosys fails. Passing `-DDESIGNWARE_NOEXIST -DPRAND_OFF -I<nvdla>/vmod/include` selects open-source `NV_DW_minmax` / `NV_DW02_tree` and yields **0 unsupported cells**. `compiler/frontend.py` must add `defines` (`-D`) and `include_dirs` (`-I`) parameters.
2. **Monolithic Lean emission bottleneck (`compiler/lean_emitter.py` gap):** `NvdlaCmacMac.lean` timed out in `lean` at 60s for three concrete reasons observed in the generated file:
   - All 15–27 modules are dumped into a **single `.lean` file** instead of one file per RTL module (preventing parallel `lake build` and `.olean` caching).
   - `compiler/lean_emitter.py` unconditionally emits **96 `out_<port>` functions** alongside `outputs` and `step` even for acyclic modules, duplicating combinational cones (full `NV_NVDLA_cmac` ballooned to `67,790` LoC vs. `35,320` LoC in `paper.md` Table III).
   - Every `Input`/`State`/`Output` struct emits `deriving Repr, DecidableEq, Inhabited` — `NV_NVDLA_CMAC_CORE_mac.State` has **251 fields**, causing O(N²) elaborator blowup in Lean 4 right around line 3,688.
3. **Fudian RTL architecture (`OpenXiangShan/fudian@e1bd469`):**
   - Chisel/Mill project (`mill -i fudian.tests.runMain fudian.Generator --fu <FADD|FMUL|FDIV|FCMA> --ftype 32`). Neither `java` nor `mill` is installed locally yet.
   - `fudian/Makefile` confirms the exact IEEE-754 specification: `SPECIALIZE_TYPE=RISCV`, `-tininessafter -exact`, 5 RISC-V rounding modes (`RNE`, `RTZ`, `RDN`, `RUP`, `RMM`).
   - `FADD(8,24)`, `FMUL(8,24)`, and `FCMA(8,24)` are fixed-latency/combinational pipelines (`a, b[, c], rm → result, fflags`), whereas **`FDIV(8,24)` is a 6-state variable-latency radix-4 SRT FSM** (`s_idle → s_pre_0 → s_pre_1 → s_iter → s_post_0 → s_finish`) with `in_valid`/`in_ready`/`out_valid`/`out_ready` handshakes (skipping `s_pre_0` for normal operands). This requires extending `TransactionProtocol` in `agent/models.py` beyond fixed `latency_cycles`.

**Recommendation:** Fix `compiler/frontend.py` (`-D`/`-I` flags) and `compiler/lean_emitter.py` (multi-file per-module emission, on-demand `out_<port>`, no `deriving Repr, DecidableEq` on structs with `> 32` fields) in **Step 3.0** before attempting any Tier-1 proofs.

---

### Experiment 2 — Mathlib `v4.29.0` & Lake Target Isolation

Tested in an isolated Lake project requiring `mathlib @ v4.29.0` (`8a178386ffc0f5fef0b77738bb5449d50efeea95`):

| Operation | Wall Time | Peak RSS | Disk / Jobs |
| :--- | ---: | ---: | :--- |
| `lake update` (`mathlib` + `batteries`/`aesop`/`Qq`/etc.) | `14m 03s` | `969 MiB` | `7.5 GiB` `.lake/` |
| `lake build CoreLib` (no Mathlib import) | `12.34s` (`4.2s` Lean) | `759 MiB` | `3` jobs |
| `lake exe cache get Mathlib.Data.Int.Bitwise Mathlib.Tactic.Ring` | `1m 30s` | `766 MiB` | Targeted `.olean` fetch |
| `lake build Phase3Lib` (importing `Int.Bitwise`, `Tactic.Ring`) | `27.75s` | `1.87 GiB` | `732` jobs |

**Recommendation:** **Do NOT add `mathlib` to `lean/lakefile.toml`.** Doing so would force every clean CI run (`.github/workflows/ci.yml`) to spend 14 minutes and 7.5 GiB cloning Mathlib just to run `scripts/check.py --require-lean` for Phases 0–2. Instead, create a dedicated **`lean-phase3/`** Lake workspace that:
- Depends on `../lean` (local path dependency for `TheoremV.Runtime`) and `mathlib @ v4.29.0`,
- Uses targeted `lake exe cache get <modules>` (27.75s build, `1.87 GiB` peak RSS — well inside the 14 GiB RAM envelope),
- Keeps `lean/` and `scripts/check.py --require-lean` fast (< 15s) while adding a `--phase3` flag (or separate CI workflow) for `lean-phase3/`.

---

### Experiment 3 — C/C++-to-Lean Translator Prototyping (SoftFloat 3e & NVDLA C++)

Tested with installed `clang 18.1.3` and `gcc 13.3.0`:
- **`clang -fsyntax-only -Xclang -ast-dump=json`** parsed SoftFloat 3e `f32_add.c` (with `-DSOFTFLOAT_FAST_INT64 -DSOFTFLOAT_ROUND_ODD -DINLINE_LEVEL=5 -I.../include -I.../RISCV`) in **`0.29s`**, **`81 MiB` RSS**, **0 errors**.
- **AST construct census across all 7 core `f32` SoftFloat files** (`f32_add.c`, `s_addMagsF32.c`, `s_subMagsF32.c`, `s_roundPackToF32.c`, `f32_mul.c`, `f32_div.c`, `f32_mulAdd.c`):
  - **Loops:** `0` (`while: 0, for: 0, switch: 0`).
  - **Control flow:** `38` `GotoStmt` + `15` `LabelStmt` (strictly forward DAG jumps to `propagateNaN`, `roundAndPack`, `uiZ`, `zero`, `infinity`).
  - **Type coercions:** `451` `ImplicitCastExpr` + `54` `CStyleCastExpr` (implicit C integer promotions & signedness conversions).
- **Native SoftFloat 3e (`SPECIALIZE_TYPE=RISCV`) oracle:** `make SPECIALIZE_TYPE=RISCV -j4 softfloat.a` compiled in **`3.18s`**, **`57 MiB` RSS** (`532 KiB` static library) and verified all 5 smoke vectors (canonical qNaN `0x7fc00000` + `fflags=0x10`, `±0.0` under `RNE`/`RDN`, overflow `0x7f800000` + `OF|NX`).
- **NVDLA C++ (`cmod/cmac/NV_NVDLA_cmac.h`):** The core int8 MAC kernel (`NvdlaMacCell::calculation_int8`) is ~100 lines using `sc_int<W>` (fixed-width signed integer template, directly isomorphic to signed `BitVec W`) and `uint64_t*` bitmasks. With a ~25-line C++ shim header for `sc_int<W>`, `clang -Xclang -ast-dump=json` parses it cleanly AND `g++` compiles it into a standalone native oracle without installing SystemC.

**Recommendation:** Build **`verification/c_ref_translator.py`** on **`clang -Xclang -ast-dump=json`** (zero extra Python dependencies; exact C/C++ type resolution on all 451 implicit casts), per **Decision D8**:
- Resolve the transitive multi-file C call graph reachable from `entry_c_fn` (handling `union ui32_f32`, `struct exp16_sig32`, inline headers, and `static const` lookup tables such as `softfloat_countLeadingZeros8[256]`).
- Thread SoftFloat state purely and explicitly (read-only `rm`/`detectTininess` parameters + explicit `(val, flags : BitVec 5)` return tuples, no `StateM` monad) so `simp` and `bv_decide` unfold terms directly, and lower forward-only `goto`/`label` DAGs into local Lean `let` continuations in reverse topological order.
- Lower `NvdlaMacCell::calculation_int8` bounded `for` loops and `sc_int<W>` operations into pure `BitVec W` `List.foldl` / `Fin.foldl` expressions.
- Enforce a mandatory **native C/C++ binary ↔ Lean REF differential gate** on every translated model.

---

### Experiment 4 — High-Throughput Lean Differential Filter Benchmark

Measured on 100k and 1M `BitVec 32` samples (`BenchFilter.lean`):

| Execution Mode | Compile Time / RSS | 100k Samples Time / RSS | 1M Samples Time / RSS |
| :--- | :--- | :--- | :--- |
| **Mode A: `lean --run`** (current `agent/diff_filter.py`) | n/a | `0.78s` / `452 MiB` | `3.70s` / `452 MiB` |
| **Mode B: `lean -c` + `leanc -O2`** (ahead-of-time native binary) | `0.06s` / `87 MiB` | **`< 0.01s`** / **`1.07 MiB`** | **`< 0.01s`** / **`1.08 MiB`** |

**Recommendation:** Upgrade `agent/diff_filter.py` (per **Decision D5**) to keep `lake env lean --run` for `< 10_000` samples and compile filter harnesses via a Lake-managed `lean_exe` target when `sample_count >= 10_000` (so Mathlib and `TheoremVPhase3` imports link automatically with zero brittle `leanc` flags). This achieves **>370× speedup** and **>400× lower runtime RAM**, making 1,000,000-sample IEEE-754 speculated-IR filtering (`paper.md` §IV-C) practical in seconds.

---

### Experiment 5 — Phase 2 Live-Prover `AUDIT_FAILED` Diagnosis

Inspected `benchmarks/phase2/runs/20261230_104626_7634721a/verification_report.json`:
- **Exact root cause:** Both `AUDIT_FAILED` tasks (`shift_add_mul_verilog` with 4 edges `DUV ≡ IR_sub_4 ≡ IR_sub_3 ≡ IR1 ≡ REF`, and `shift_add_mul_vhdl` with 3 edges `DUV ≡ IR_sub_3 ≡ IR1 ≡ REF`) failed **solely at `EndToEnd.lean` composition** with:
  ```text
  error: Application type mismatch: The argument Eq.trans ... in the application `Eq.trans Eq.trans`
  ```
  All individual edge proofs succeeded with 0 `sorry`; the old emitter omitted parentheses around `Eq.trans` when `len(edges) >= 3`.
- **Current status:** Already fixed in `agent/orchestrator.py:168` (`Eq.trans ({chain_expr}) h{idx}`) and regression-tested in `tests/test_pr2_edge_cases.py`.
- **Remaining Phase 3 orchestrator gaps to address in Step 3.1:**
  1. `VerificationTask.ref_spec` (`agent/models.py`) is currently typed to `PythonRefSpec`; generalize to a `RefSpec` union/protocol supporting `CRefSpec` (SoftFloat / NVDLA C++).
  2. `TransactionProtocol` (`agent/models.py`) assumes fixed `latency_cycles`; add `handshake` mode (`in_valid`/`in_ready`/`out_valid`/`out_ready`, `max_cycles`) for `FDIV` and `combinational` mode (`latency_cycles = 0`, `clock_port = None`) for combinational Fudian variants.
  3. Support **preconditioned** end-to-end theorems (`∀ inp, Pre inp → DUV.eval inp = REF.eval inp`, e.g., valid RISC-V rounding mode `inp.rm < 5#3` or CMAC `cfg_precision == INT8`) in `_emit_composition_lean` and `verification/proof_audit.py`.
  4. Decouple `audit_all_proofs` build-time gates (currently hardcoded to `15s` in `verify_phase0_1.py`, `60s` in `verify_phase2.py`, `180s` in `check.py`) so Phase 3 builds have per-module timeouts up to `3600s` (matching `paper.md` §IV-A(c)).

---

## 3. Step-by-Step Phase 3 Implementation Ladder

Follow Steps **3.0 → 3.6 → 3.8** strictly in order to complete core Phase 3 (`fadd`, `fmul`, `CMAC`, `fdiv`). **Step 3.7 (`fma`)** is deferred as a separate follow-up scale proof (per Decision D3). Every step ends with a **Hard Exit Gate**; commit atomically on branch `phase-3` (with a `CHANGELOG.md` entry in `<DD-MM-YYYY HH:MM>: ...` format per `AGENTS.md`) only after all gate checks pass.

---

### Step 3.0 — Compiler Scalability & Frontend Hardening

**Goal:** Make `compiler/` handle real production Verilog (NVDLA CMAC's 27 modules and Chisel-emitted Fudian) cleanly within seconds and < 1 GiB RAM.

**Files to modify / add:**
- `compiler/frontend.py`: add optional `defines: Sequence[str] = ()` (`-D...`) and `include_dirs: Sequence[Path] = ()` (`-I...`) to `elaborate_to_yosys_json` and `compile_rtl_to_lean`.
- `compiler/lean_emitter.py`:
  - Add `emit_design_lean_package(design, root_namespace, out_dir)` emitting **one `.lean` file per RTL module** (`<out_dir>/<Module>.lean`) plus a barrel `<out_dir>.lean` re-exporting them, while keeping `emit_design_lean` backwards-compatible for Phase 1–2 tests.
  - Emit `out_<port>` functions **only** for submodule output ports that participate in cross-module combinational dependencies (or when explicitly requested via `emit_all_port_outs=True`), eliminating 2× LoC duplication on acyclic datapaths.
  - Skip `deriving Repr, DecidableEq` on `Input`/`State`/`Output` structs with `> 32` fields (emit `deriving Inhabited` only), eliminating the O(N²) Lean elaborator stall observed in Experiment 1.
- `compiler/cell_registry.py` + `lean/TheoremV/Runtime.lean`: add `$mem_v2` lowering (using existing `MemArray` helpers in `Runtime.lean`) **if** Fudian or NVDLA elaboration produces any `$mem_v2` cells (NVDLA CMAC had `0`; check Fudian once generated in Step 3.3).
- `tests/test_compiler.py`: add tests for `-D`/`-I` preprocessing, multi-file emission, on-demand `out_<port>`, and large-struct (`> 32` fields) fast Lean elaboration.

**Hard Exit Gate 3.0:**
1. `NV_NVDLA_CMAC_CORE_mac` compiles via `emit_design_lean_package` and `lake build` succeeds in **< 30s** and **< 2 GiB peak RSS** (down from > 60s timeout).
2. `uv run python scripts/check.py --require-lean` passes (all existing 114+ tests + new compiler tests green, 0 `sorry`/custom axioms).
3. `uv run --group docs pytest -v tests/test_docs_index.py` and `uv run --group docs sphinx-build -b html -W --keep-going docs docs/_build/html` pass.

---

### Step 3.1 — Isolated `lean-phase3/` Mathlib Workspace, Native Filter & Orchestrator Extensions

**Goal:** Establish the Phase 3 Lean + Mathlib `v4.29.0` build environment, native-compiled differential filter, and generalized orchestrator/audit/replay contracts without slowing down Phase 0–2 CI.

**Files to add / modify:**
- `lean-phase3/lean-toolchain` (`leanprover/lean4:v4.29.0`), `lean-phase3/lakefile.toml` (local path dep `../lean`, `mathlib @ v4.29.0`, library `TheoremVPhase3`, and a dedicated `lean_exe diff_filter` target per **Decision D5**), `lean-phase3/TheoremVPhase3/MathlibSmoke.lean` (a small `ring`/`omega`/`BitVec` smoke theorem with `#print axioms`).
- `agent/diff_filter.py`:
  - Add `mode: Literal["auto", "interpret", "native"] = "auto"` that keeps `lake env lean --run` for `< 10_000` samples and builds/runs via the Lake-managed `lean_exe` target when `sample_count >= 10_000` (per **Decision D5**).
  - Add pluggable corpus generators (IEEE-754 corner cross-product + PRNG) and optional `input_filter: Optional[Callable[[Dict[str, int]], bool]]` so preconditioned tasks (`rm < 5#3`, CMAC INT8 config) never sample invalid inputs.
- `agent/models.py`, `agent/orchestrator.py`, `verification/proof_audit.py`, `agent/llm_backend.py`, & `verification/bug_replay.py`:
  - Introduce `RefSpec` Protocol (`translate_to_lean(out_lean) -> str`, `eval_native(inputs) -> Dict[str, int]`) implemented by both `PythonRefSpec` and `CRefSpec` (per **Decision D6**); update `orchestrator.py` and `bug_replay.py` to dispatch through `RefSpec` with zero `isinstance` branching.
  - Extend `TransactionProtocol` with `mode: Literal["combinational", "fixed_latency", "handshake"]`, `valid_in_port`, `ready_in_port`, `valid_out_port`, `ready_out_port`, `max_cycles`, and optional `precondition_lean: Optional[str]`.
  - Implement `handshake` `DuvWrapper` generation using the **`Option Ref.Output` wrapper** (`some out` when `out_valid == 1#1` within `max_cycles`, else `none`, lifting REF to `some (REF.eval inp)` per **Decision D7**).
  - Update `verification/proof_audit.py` (per **Decision D9**): generalize `LRAT_AXIOM_RE` to allow `TheoremVPhase3.*` alongside `TheoremV.*`, parameterize `audit_all_proofs(..., lib_name="TheoremV")` and `build_time_gate_s`, and add a single shared `format_theorem_binders` helper for optional preconditions (`(hpre : Pre inp)`).
  - Update `_emit_composition_lean` (`agent/orchestrator.py`) and `build_prove_edge_prompt` / write-guard prompts (`agent/llm_backend.py`) to use `format_theorem_binders` and configurable `lean_dir` (`lean/` vs. `lean-phase3/`).
- `tests/test_phase3_infra.py`: unit tests for native `lean_exe` filter compilation (100k samples in < 2s), `< 10k` `lean --run` path, `TheoremVPhase3` LRAT axiom auditing, preconditioned composition audit, `RefSpec` dispatch, and `Option Ref.Output` handshake `DuvWrapper` generation.

**Hard Exit Gate 3.1:**
1. `cd lean-phase3 && lake exe cache get Mathlib.Data.Int.Bitwise Mathlib.Tactic.Ring Mathlib.Tactic.Linarith && lake build TheoremVPhase3.MathlibSmoke` passes in **< 60s**, **< 3 GiB RSS**, and `verification/proof_audit.py` (`lib_name="TheoremVPhase3"`) reports 0 `sorry`/custom axioms.
2. Native `diff_filter` executes `100,000` samples in **< 2s** and catches an injected 1-in-50,000 mismatch; `< 10,000` samples continue using `lake env lean --run`.
3. `uv run python scripts/check.py --require-lean` remains **< 30s** and unaffected by Mathlib.
4. Update `AGENTS.md` (Mathlib row: enabled in `lean-phase3/` for Phase 3 while `lean/` stays core-only for Phases 0–2) and `CHANGELOG.md`.

---

### Step 3.2 — Upstream Submodules, C/C++-to-Lean Translator (`clang` JSON AST) & Native Oracle Harness

**Goal:** Pin upstream benchmark/reference repositories as git submodules, then build and differentially verify the C/C++-to-Lean translator for Berkeley SoftFloat 3e (`f32_*`) and NVDLA C++ (`NvdlaMacCell::calculation_int8`).

**Files to add / modify:**
- Git submodules under `third_party/` (per **Decision D1**, moved here from Step 3.3 so Exit Gate 3.2 builds and translates real pinned SoftFloat 3e):
  - `third_party/fudian` (`https://github.com/OpenXiangShan/fudian.git` @ `e1bd4695ca7beb36a5ce7357e9527ad9e95b9ec1`)
  - `third_party/berkeley-softfloat-3` (`https://github.com/ucb-bar/berkeley-softfloat-3.git` @ `c7108fe3ed4138751b141840b1cc359af0f1d445`)
  - `third_party/nvdla` (`https://github.com/nvdla/hw.git` @ `8e06b1b9d85aab65b40d43d08eec5ea4681ff715`)
  - `third_party/README.md`: submodule init/update commands (including optional sparse checkout for `nvdla`) and license summary (Mulan PSL v2, BSD-3-Clause, NVDLA Open Hardware License).
- `verification/c_ref_translator.py` (per **Decision D8**):
  - Accepts a multi-file C/C++ bundle (`sources: Tuple[Path, ...]`, `entry_c_fn: str`, `defines`, `include_dirs`), parses each TU via `clang -fsyntax-only -Xclang -ast-dump=json`, indexes all `FunctionDecl`/`VarDecl`/`RecordDecl`, and emits the **transitive call-graph closure** reachable from `entry_c_fn` in topological order into one self-contained Lean REF module.
  - Lowers resolved C/C++ types (`uint8_t`/`uint16_t`/`uint32_t`/`uint64_t`/`int32_t`/`int64_t`/`bool`/`sc_int<W>`) directly to `BitVec W` with explicit signed/unsigned extension/truncation derived from `ImplicitCastExpr` and `CStyleCastExpr`, plus SoftFloat `union ui32_f32` bit-punning, `struct exp16_sig32` records, inline headers, and `static const` lookup tables (`softfloat_countLeadingZeros8[256]`).
  - Threads SoftFloat state purely and explicitly: `rm : BitVec 3` and `detectTininess` as read-only parameters, `flags : BitVec 5` threaded explicitly in `(val, flags)` return tuples (no `StateM` monad).
  - Lowers forward-only `GotoStmt`/`LabelStmt` DAGs into local Lean `let` continuations in reverse topological order.
  - Lowers bounded `for` loops and `sc_int<W>` expressions for NVDLA `calculation_int8`.
  - Defines `CRefSpec` implementing the Step 3.1 `RefSpec` Protocol (`translate_to_lean`, `eval_native`).
- `verification/softfloat_oracle.py`: compiles pinned `third_party/berkeley-softfloat-3` (`SPECIALIZE_TYPE=RISCV`, `softfloat_detectTininess = softfloat_tininess_afterRounding`) into a cached native C batch oracle binary (`stdin`/`stdout` hex vectors) and generates the deterministic **IEEE-754 corner-case matrix**:
  - Cross-product of `{+0, -0, +min_sub, -min_sub, +max_sub, -max_sub, +min_norm, -min_norm, +1.0, -1.0, +max_norm, -max_norm, +inf, -inf, canonical_qNaN, non_canonical_qNaN, sNaN}` × all 5 RISC-V rounding modes (`0..4`) + `100,000` random/exponent-boundary vectors.
- `tests/test_c_ref_translator.py`: unit tests covering implicit promotions, signed shifts, forward `goto` continuations, `union`/`struct`/lookup-table lowering, explicit `(val, flags)` propagation, and `f32_add` native-vs.-Lean differential check.

**Hard Exit Gate 3.2:**
1. Translated `TheoremVPhase3.Ref.SoftFloatF32Add` builds cleanly with `lake build`.
2. **Native C ↔ Lean REF differential gate:** **0 mismatches** between compiled `softfloat.a` (`SPECIALIZE_TYPE=RISCV`, `-tininessafter`) and `TheoremVPhase3.Ref.SoftFloatF32Add.eval` across the **full IEEE-754 corner-case matrix + 100,000 random vectors** (checking both 32-bit `result` AND 5-bit `fflags`!).
3. `uv run python scripts/check.py --require-lean` green.

---

### Step 3.3 — Vertical Slice #1: XiangShan Fudian `fadd` (End-to-End Pipeline Proof)

**Goal:** Drive the smallest Tier-1 benchmark (`fadd`, 74 theorems in `paper.md` Table III) through the entire Phase 3 stack from real upstream RTL (`third_party/fudian`, pinned in Step 3.2) to kernel-checked equivalence proof and baselines.

**Files to add / modify:**
- `benchmarks/phase3/generated_rtl/FADD.v`: generated once from `third_party/fudian` (`mill -i fudian.tests.runMain fudian.Generator --fu FADD --ftype 32`) since `java`/`mill` are not installed locally by default.
- `benchmarks/phase3/fudian_fadd.py`: defines `VerificationTask` for `FADD(8,24)` (`a, b : BitVec 32`, `rm : BitVec 3`, `precondition: rm < 5#3` → `result : BitVec 32`, `fflags : BitVec 5`), with default live token cap **`max_tokens = 10_000_000`** (Decision D2).
- `lean-phase3/TheoremVPhase3/Generated/FudianFadd/` (multi-file compiled RTL), `lean-phase3/TheoremVPhase3/Ref/SoftFloatF32Add.lean`, `lean-phase3/TheoremVPhase3/Proofs/FudianFadd/`.
- `verification/fudian_cocotb_oracle.py`: three-way cocotb + Verilator validator checking `(a) RTL ↔ Lean DUV`, `(b) Native SoftFloat ↔ Lean REF`, `(c) RTL ↔ Native SoftFloat`.

**Hard Exit Gate 3.3:**
1. **Yosys cell census on `FADD.v`:** 0 unsupported cells (add any missing cells to `compiler/cell_registry.py` + tests first).
2. **Three-way differential gate (all 0 mismatches, X/Z/U rejected):**
   - `FADD.v` (cocotb + Verilator) ↔ Lean DUV: ≥ `10,000` post-reset cycles (including IEEE-754 corners).
   - Native SoftFloat 3e ↔ Lean REF: corner matrix + `100,000` random vectors.
   - `FADD.v` ↔ Native SoftFloat 3e: corner matrix + `10,000` random vectors (confirms exact rounding-mode encoding, canonical NaN `0x7fc00000`, and `fflags` bit order `[NV, DZ, OF, UF, NX]`).
3. **Kernel-checked proof:** `lake build TheoremVPhase3.Proofs.FudianFadd.EndToEnd` exits 0 within the **`10M` token cap** (Decision D2); `verification/proof_audit.py` passes with 0 `sorry`/admit/custom axioms and clean `#print axioms`.
4. **Baselines recorded:** `sby`+Z3 and `Ours w/o Speculated IR` metrics saved under `benchmarks/phase3/runs/`.
5. `scripts/check.py --require-lean` + `sphinx-build -W` green.

---

### Step 3.4 — Vertical Slice #2: XiangShan Fudian `fmul` + Hierarchy Preservation Ablation

**Goal:** Prove `FMUL(8,24)` (purely combinational in pinned `OpenXiangShan/fudian@e1bd469` via `Multiplier(precision + 1, pipeAt = Seq())`, with Booth/Wallace compressor submodules, ~1,355 theorems in Table III) and reproduce the paper's **flattened-vs.-hierarchical** ablation (§IV-B(d)).

**Files to add / modify:**
- `benchmarks/phase3/fudian_fmul.py` + `lean-phase3/TheoremVPhase3/Ref/SoftFloatF32Mul.lean` (auto-translated from `f32_mul.c` via `c_ref_translator.py`).
- `compiler/frontend.py`: add optional `flatten: bool = False` flag (running Yosys `flatten` pass) specifically for the `fmul` hierarchy ablation.
- `lean-phase3/TheoremVPhase3/Generated/FudianFmul/` and `lean-phase3/TheoremVPhase3/Proofs/FudianFmul/`.

**Hard Exit Gate 3.4:**
1. **Three-way differential gate** passes with 0 mismatches (`FMUL.v` ↔ Lean DUV ≥ 10k cycles; Native SoftFloat `f32_mul` ↔ Lean REF on corner matrix + 100k vectors; `FMUL.v` ↔ Native SoftFloat).
2. **Kernel-checked proof:** `TheoremVPhase3.Proofs.FudianFmul.EndToEnd` passes `lake build` and `verification/proof_audit.py` (0 `sorry`, clean axioms) within the initial **`10M` token cap** (Decision D2; re-calibrate budgets for `CMAC` and `fdiv` afterward).
3. **Ablations recorded:** (a) `sby`+Z3, (b) `Ours w/o Speculated IR`, and (c) **hierarchical vs. flattened `fmul`** (comparing wall time, proof LoC, theorem count, Lean build time, peak RSS, and tokens).
4. `scripts/check.py --require-lean` green.

---

### Step 3.5 — Vertical Slice #3: NVIDIA NVDLA int8 `CMAC`

**Goal:** Prove NVIDIA NVDLA int8 `CMAC` (`NV_NVDLA_CMAC_CORE_mac` → full `NV_NVDLA_cmac` int8 datapath, exploiting 64× `NV_NVDLA_CMAC_CORE_MAC_mul` submodule lemma reuse) against the translated NVDLA C++ reference (`NvdlaMacCell::calculation_int8`).

**Files to add / modify:**
- `verification/nvdla_oracle.py`: minimal `sc_int<W>` C++ shim + native `g++` oracle harness compiling `NvdlaMacCell::calculation_int8` from `cmod/cmac/NV_NVDLA_cmac.h`.
- `lean-phase3/TheoremVPhase3/Ref/NvdlaCmacInt8.lean` (auto-translated via `verification/c_ref_translator.py`).
- `benchmarks/phase3/nvdla_cmac.py`: `VerificationTask` with `defines=("DESIGNWARE_NOEXIST", "PRAND_OFF")` and `include_dirs=(...,)` and precondition constraining configuration ports to INT8 direct-convolution mode.
- `lean-phase3/TheoremVPhase3/Generated/NvdlaCmac/` (multi-file package) and `lean-phase3/TheoremVPhase3/Proofs/NvdlaCmac/`.

**Hard Exit Gate 3.5:**
1. **Multi-file Lean elaboration:** `lake build TheoremVPhase3.Generated.NvdlaCmac` completes within 14 GiB RAM (record exact wall time and `/usr/bin/time -v` peak RSS).
2. **Three-way differential gate** passes with 0 mismatches (`NV_NVDLA_cmac` ↔ Lean DUV ≥ 10k post-reset cycles; Native C++ `calculation_int8` ↔ Lean REF ≥ 100k vectors including int8 extremes `{-128, -1, 0, 1, 127}` and random bitmasks; RTL ↔ Native C++).
3. **Kernel-checked proof:** `TheoremVPhase3.Proofs.NvdlaCmac.EndToEnd` passes `lake build` and `verification/proof_audit.py` (0 `sorry`, clean axioms).
4. **Ablations recorded:** `sby`+Z3 and `Ours w/o Speculated IR`.
5. `scripts/check.py --require-lean` green.

---

### Step 3.6 — Vertical Slice #4: XiangShan Fudian `fdiv` (Variable-Latency Radix-4 SRT)

**Goal:** Prove `FDIV(8,24)` (6-state variable-latency radix-4 SRT divider with `in_valid`/`in_ready`/`out_valid`/`out_ready` handshake and `isSqrt = 0`) using temporal + SRT integer-contract Speculated IRs (`paper.md` Fig. 3).

**Files to add / modify:**
- `lean-phase3/TheoremVPhase3/Ref/SoftFloatF32Div.lean` (auto-translated from `f32_div.c`).
- `benchmarks/phase3/fudian_fdiv.py`: uses Step 3.1's `handshake` `TransactionProtocol` (`Option Ref.Output` wrapper per **Decision D7**, stepping until `out_valid == 1#1` within `max_cycles = 25`, proving `DUV.eval inp = some (REF.eval inp)` for bounded termination and value equivalence in one theorem).
- `lean-phase3/TheoremVPhase3/Generated/FudianFdiv/` and `lean-phase3/TheoremVPhase3/Proofs/FudianFdiv/`.

**Hard Exit Gate 3.6:**
1. **Three-way differential gate** passes with 0 mismatches (`FDIV.v` ↔ Lean DUV ≥ 10k cycles covering both normal and subnormal operands that trigger `s_pre_0`; Native SoftFloat `f32_div` ↔ Lean REF on corner matrix including `/±0`, `0/0`, `∞/∞`, subnormals + 100k vectors; `FDIV.v` ↔ Native SoftFloat).
2. **Kernel-checked proof:** `TheoremVPhase3.Proofs.FudianFdiv.EndToEnd` proves both bounded-cycle handshake completion and `(result, fflags)` equivalence; passes `lake build` and `verification/proof_audit.py` (0 `sorry`, clean axioms).
3. **Ablations recorded:** `sby`+Z3 and `Ours w/o Speculated IR`.
4. `scripts/check.py --require-lean` green.

---

### Step 3.7 — (Deferred Follow-Up) XiangShan Fudian `fma` (`FCMA`) Scale Proof

> **Deferred per Decision D3:** Not part of the core Phase 3 exit gate. Execute as a standalone capstone step once Steps 3.0–3.6 and 3.8 pass (recommended on a 32 GiB host, per `reproduction-plan.md` §1, since `paper.md` Tables II–III report `170,923` proof LoC / `5,605` theorems / `63.61M` tokens).

**Goal:** Compile, 3-way validate, and prove `FCMA(8,24)` against SoftFloat 3e `f32_mulAdd` using `paper.md` Fig. 1's IEEE-754 FMA Speculated IR decomposition and **1,000,000-sample** native differential filtering.

**Files to add / modify:**
- `lean-phase3/TheoremVPhase3/Ref/SoftFloatF32MulAdd.lean` (auto-translated from `f32_mulAdd.c` + `s_mulAddF32.c`).
- `benchmarks/phase3/fudian_fma.py`: sets `filter_samples = 1_000_000` (using Step 3.1's native compiled filter to catch exact-subnormal underflow and `0 × ∞ + NaN` edge cases as in `paper.md` §IV-C(b)).
- `lean-phase3/TheoremVPhase3/Generated/FudianFma/` and `lean-phase3/TheoremVPhase3/Proofs/FudianFma/`.

**Exit Gate 3.7 (Standalone Follow-Up):**
1. **Three-way differential gate** passes with 0 mismatches (`FCMA.v` ↔ Lean DUV ≥ 10k cycles; Native SoftFloat `f32_mulAdd` ↔ Lean REF on ternary IEEE-754 corner matrix + `1,000,000` random vectors; `FCMA.v` ↔ Native SoftFloat).
2. **RAM & build profile recorded:** `/usr/bin/time -v` peak RSS and wall time for DUV compilation, 1M-sample filtering, and edge proving.
3. **Proof gate:** `TheoremVPhase3.Proofs.FudianFma.EndToEnd` passes `lake build` and `verification/proof_audit.py` (0 `sorry`, clean axioms), plus `sby`+Z3 and `Ours w/o Speculated IR` ablations.

---

### Step 3.8 — Consolidated Phase 3 Runner, Table II/III Report & Full Documentation Sync

**Goal:** Unify all Tier-1 benchmarks and ablations under a single reproducible CLI entrypoint and synchronize all repository documentation and CI checks.

**Files to add / modify:**
- `scripts/verify_phase3.py`: single-command runner supporting `--benchmarks fadd,fmul,cmac,fdiv` (plus optional `fma` once Step 3.7 begins), `--backend scripted|agy|agy-sdk|agy-cli`, `--max-tokens` (default `10_000_000` for `fadd`/`fmul` per Decision D2), `--ablations`, and optional `--include-rtl2lean` (per Decision D4), writing `benchmarks/phase3/verification_report.{json,md}` with all `paper.md` Table II & Table III columns (`DUV LoC`, `REF LoC`, `Proof LoC`, `Theorems`, `Active Time`, `Lean Build Time`, `Peak RSS`, `Tokens`, `sby`+Z3, `w/o Speculated IR`, `fmul` flattened vs. hierarchical).
- `AGENTS.md`: update the Known Divergences table (mark Mathlib and C/C++ REF translator as implemented for Phase 3; note `fma` deferred to follow-up Step 3.7, `Rtl2lean` as optional per Decision D4, git submodules under `third_party/`, and any `sc_int<W>` shim).
- `README.md`, `reproduction-plan.md`, `CHANGELOG.md`, `docs/architecture/{index,compiler,verification,agent}.rst`, `docs/lean/index.rst`: update architecture diagrams, entrypoints, and limitations.
- `.github/workflows/docs.yml`: add `tests/test_docs_index.py` to `paths` filter (fixing minor gap found at `7a884b2`).

**Hard Exit Gate 3.8 (Final Phase 3 Sign-Off):**
1. `uv run python scripts/check.py --require-lean` exits `0`.
2. `verification/proof_audit.py` passes on **all** `lean/` and `lean-phase3/` proof modules (0 `sorry`, 0 `admit`, 0 custom axioms, clean `#print axioms`).
3. `uv run --group docs pytest -v tests/test_docs_index.py` and `uv run --group docs sphinx-build -b html -W --keep-going docs docs/_build/html` exit `0`.
4. `benchmarks/phase3/verification_report.{json,md}` is committed with complete Table II & III metrics and all divergences explicitly highlighted in `AGENTS.md` and the report.

---

## 4. Known Divergences Tracking Matrix (Phase 3 Delta)

| Area | Status at `7a884b2` | Expected Status After Phase 3 |
| :--- | :--- | :--- |
| Mathlib `v4.29.0` | Deferred to Phase 3 | **Resolved in `lean-phase3/`** (isolated from `lean/` so Phase 0–2 CI stays fast) |
| C/C++ golden references (SoftFloat 3e, NVDLA C++) | Planned for Phase 3 | **Resolved** via `clang` JSON AST translator (`verification/c_ref_translator.py`) + native oracle gate |
| `$mem_v2` memory cell lowering | Deferred to Phases 3–4 | Implement in Step 3.0 if required by Fudian RTL; otherwise keep deferred to Phase 4 (`PicoRV32`/`RIDECORE`) |
| Commercial HEC (`X-EPIC GalaxFV`) | Replaced by `sby` + Z3 | Remains open-source `sby` + Z3 (zero proprietary EDA) |
| `Rtl2lean` Table II baseline | Not yet evaluated | **Optional** (not mandatory, per Decision **D4**; document omission in `AGENTS.md` when not run) |
| XiangShan Fudian `fma` | Planned for Phase 3 | **Deferred** to standalone follow-up Step 3.7 (per Decision **D3**, 32 GiB scale proof) |
| Two-phase clocking | Deferred to Phase 4 | Remains deferred to Phase 4 (`RIDECORE` falling-edge branch predictor) |
