# Phase 2 Verification Report (Speculated IR Prover & Closed-Loop Repair)

- **Overall Status**: `PASS`
- **Backend**: `agy-cli` (total LLM tokens: `1149618`)
- **Total Wall-Clock Time**: `1803.172s`
- **Phase 2 Proofs**: `37` theorems, `1119` LoC (0 `sorry`/`admit`/custom axioms)
- **Full-Repo Lean Proof Audit**: `PASS` (`40` theorems including Phase 0 `SmokeTest.lean`, `1142` LoC, `0` `sorry`/`admit`/custom axioms)

## Controlled Benchmarks (Speculated IR Prover)

| Task | Top | Status | IR Chain | Soundness Cycles | Reused Proofs | Proof LoC / Thms | Lean Build (s) | Wall (s) | Tokens |
| :--- | :--- | :--- | :--- | ---: | ---: | :--- | ---: | ---: | ---: |
| `shift_add_mul_verilog` | `shift_add_mul` | `PROVED` | `DUV ≡ IR1 ≡ REF` | 10000 (0 mis) | 0 | 190 / 5 | 3.726 | 303.654 | 226139 |
| `restoring_div_sv` | `restoring_div` | `PROVED` | `DUV ≡ IR1 ≡ REF` | 10000 (0 mis) | 0 | 464 / 15 | 6.431 | 496.925 | 389219 |
| `shift_add_mul_vhdl` | `shift_add_mul_vhdl` | `PROVED` | `DUV ≡ IR1 ≡ REF` | 10000 (0 mis) | 0 | 221 / 8 | 3.274 | 238.73 | 198355 |
| `shift_add_mul_buggy_repair` | `shift_add_mul_buggy` | `PROVED` | `DUV ≡ IR1 ≡ REF` | 10000 (0 mis) | 1 | 244 / 9 | 10.633 | 644.879 | 335905 |

## Stage 3 Closed-Loop Bug Confirmation & Repair

- **`shift_add_mul_buggy_repair` (iter 1)**: Confirmed via `verilator` at `{'a': 173, 'b': 222}` (`RTL={'product': 38407}` vs `REF={'product': 38406}`). Patched `shift_add_mul_buggy.v`, re-validated `10000` cycles (`0` mismatches), reused edges `['IR1_eq_REF']`, re-proved `['DUV_eq_IR1']`.

## Baselines: SymbiYosys (`sby` + Z3) vs. Without Speculated IR

### SymbiYosys (`sby` + Z3 BMC)

| Benchmark | Engine | Depth | Status | Time (s) |
| :--- | :--- | ---: | :--- | ---: |
| `shift_add_mul` | `smtbmc z3` | 13 | `TIMEOUT` | 30.044 |
| `restoring_div` | `smtbmc z3` | 13 | `PASS` | 1.845 |
| `shift_add_mul_vhdl` | `smtbmc z3` | 13 | `TIMEOUT` | 30.113 |

### Direct Proving Without Speculated IR (Ablation)

| Task | Passed | Proof LoC / Thms | Lean Build (s) | Wall (s) |
| :--- | :--- | :--- | ---: | ---: |
| `shift_add_mul_verilog_no_ir` | `True` | 33 / 2 | 19.089 | 29.57 |
| `restoring_div_sv_no_ir` | `True` | 59 / 2 | 5.476 | 15.34 |
