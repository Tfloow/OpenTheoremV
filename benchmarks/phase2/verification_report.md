# Phase 2 Verification Report (Speculated IR Prover & Closed-Loop Repair)

- **Overall Status**: `PASS`
- **Backend**: `scripted` (deterministic CI backend reports `0` LLM tokens)
- **Total Wall-Clock Time**: `317.074s`
- **Phase 2 Proofs**: `12` theorems, `226` LoC (0 `sorry`/`admit`/custom axioms)
- **Full-Repo Lean Proof Audit**: `PASS` (`15` theorems including Phase 0 `SmokeTest.lean`, `249` LoC, `0` `sorry`/`admit`/custom axioms)

## Controlled Benchmarks (Speculated IR Prover)

| Task | Top | Status | IR Chain | Soundness Cycles | Reused Proofs | Proof LoC / Thms | Lean Build (s) | Wall (s) | Tokens |
| :--- | :--- | :--- | :--- | ---: | ---: | :--- | ---: | ---: | ---: |
| `shift_add_mul_verilog` | `shift_add_mul` | `PROVED` | `DUV ≡ IR1 ≡ REF` | 10000 (0 mis) | 0 | 50 / 3 | 1.097 | 30.26 | 0 |
| `restoring_div_sv` | `restoring_div` | `PROVED` | `DUV ≡ IR1 ≡ REF` | 10000 (0 mis) | 0 | 76 / 3 | 1.118 | 14.855 | 0 |
| `shift_add_mul_vhdl` | `shift_add_mul_vhdl` | `PROVED` | `DUV ≡ IR1 ≡ REF` | 10000 (0 mis) | 0 | 50 / 3 | 1.242 | 25.147 | 0 |
| `shift_add_mul_buggy_repair` | `shift_add_mul_buggy` | `PROVED` | `DUV ≡ IR1 ≡ REF` | 10000 (0 mis) | 1 | 50 / 3 | 17.204 | 67.271 | 0 |

## Stage 3 Closed-Loop Bug Confirmation & Repair

- **`shift_add_mul_buggy_repair` (iter 1)**: Confirmed via `verilator` at `{'a': 173, 'b': 222}` (`RTL={'product': 38407}` vs `REF={'product': 38406}`). Patched `shift_add_mul_buggy.v`, re-validated `10000` cycles (`0` mismatches), reused edges `['IR1_eq_REF']`, re-proved `['DUV_eq_IR1']`.

## Baselines: SymbiYosys (`sby` + Z3) vs. Without Speculated IR

### SymbiYosys (`sby` + Z3 BMC)

| Benchmark | Engine | Depth | Status | Time (s) |
| :--- | :--- | ---: | :--- | ---: |
| `shift_add_mul` | `smtbmc z3` | 13 | `TIMEOUT` | 30.039 |
| `restoring_div` | `smtbmc z3` | 13 | `PASS` | 1.91 |
| `shift_add_mul_vhdl` | `smtbmc z3` | 13 | `TIMEOUT` | 30.098 |

### Direct Proving Without Speculated IR (Ablation)

| Task | Passed | Proof LoC / Thms | Lean Build (s) | Wall (s) |
| :--- | :--- | :--- | ---: | ---: |
| `shift_add_mul_verilog_no_ir` | `True` | 33 / 2 | 0.835 | 24.667 |
| `restoring_div_sv_no_ir` | `True` | 59 / 2 | 0.819 | 14.473 |
