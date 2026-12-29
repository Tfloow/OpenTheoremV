# Phase 2 Verification Report (Speculated IR Prover & Closed-Loop Repair)

- **Overall Status**: `PASS`
- **Total Wall-Clock Time**: `240.143s`
- **Full-Repo Lean Proof Audit**: `PASS` (`15` theorems, `249` LoC, `0` `sorry`/`admit`/custom axioms)

## Controlled Benchmarks (Speculated IR Prover)

| Task | Top | Status | IR Chain | Soundness Cycles | Reused Proofs | Proof LoC / Thms | Lean Build (s) | Wall (s) | Tokens |
| :--- | :--- | :--- | :--- | ---: | ---: | :--- | ---: | ---: | ---: |
| `shift_add_mul_verilog` | `shift_add_mul` | `PROVED` | `DUV ≡ IR1 ≡ REF` | 10000 (0 mis) | 0 | 50 / 3 | 1.126 | 25.656 | 0 |
| `restoring_div_sv` | `restoring_div` | `PROVED` | `DUV ≡ IR1 ≡ REF` | 10000 (0 mis) | 0 | 76 / 3 | 5.637 | 19.225 | 0 |
| `shift_add_mul_vhdl` | `shift_add_mul_vhdl` | `PROVED` | `DUV ≡ IR1 ≡ REF` | 10000 (0 mis) | 0 | 50 / 3 | 1.096 | 17.714 | 0 |
| `shift_add_mul_buggy_repair` | `shift_add_mul_buggy` | `PROVED` | `DUV ≡ IR1 ≡ REF` | 10000 (0 mis) | 1 | 50 / 3 | 15.49 | 58.662 | 0 |

## Stage 3 Closed-Loop Bug Confirmation & Repair

- **`shift_add_mul_buggy_repair` (iter 1)**: Confirmed via `verilator` at `{'a': 173, 'b': 222}` (`RTL={'product': 38407}` vs `REF={'product': 38406}`). Patched `shift_add_mul_buggy.v`, re-validated `10000` cycles (`0` mismatches), reused edges `['IR1_eq_REF']`, re-proved `['DUV_eq_IR1']`.

## Baselines: SymbiYosys (`sby` + Z3) vs. Without Speculated IR

### SymbiYosys (`sby` + Z3 BMC)

| Benchmark | Engine | Depth | Status | Time (s) |
| :--- | :--- | ---: | :--- | ---: |
| `shift_add_mul` | `smtbmc z3` | 12 | `PASS` | 0.368 |
| `restoring_div` | `smtbmc z3` | 12 | `PASS` | 0.312 |
| `shift_add_mul_vhdl` | `smtbmc z3` | 12 | `PASS` | 0.338 |

### Direct Proving Without Speculated IR (Ablation)

| Task | Passed | Proof LoC / Thms | Lean Build (s) | Wall (s) |
| :--- | :--- | :--- | ---: | ---: |
| `shift_add_mul_verilog_no_ir` | `True` | 33 / 2 | 0.777 | 23.278 |
| `restoring_div_sv_no_ir` | `True` | 59 / 2 | 5.091 | 17.089 |
