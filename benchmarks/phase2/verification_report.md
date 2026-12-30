# Phase 2 Verification Report (Speculated IR Prover & Closed-Loop Repair)

- **Overall Status**: `FAIL`
- **Backend**: `agy-cli` (total LLM tokens: `1894086`)
- **Total Wall-Clock Time**: `2548.953s`
- **Phase 2 Proofs**: `57` theorems, `1148` LoC (0 `sorry`/`admit`/custom axioms)
- **Full-Repo Lean Proof Audit**: `PASS` (`60` theorems including Phase 0 `SmokeTest.lean`, `1171` LoC, `0` `sorry`/`admit`/custom axioms)

## Controlled Benchmarks (Speculated IR Prover)

| Task | Top | Status | IR Chain | Soundness Cycles | Reused Proofs | Proof LoC / Thms | Lean Build (s) | Wall (s) | Tokens |
| :--- | :--- | :--- | :--- | ---: | ---: | :--- | ---: | ---: | ---: |
| `shift_add_mul_verilog` | `shift_add_mul` | `AUDIT_FAILED` | `DUV ≡ IR_sub_4 ≡ IR_sub_3 ≡ IR1 ≡ REF` | 10000 (0 mis) | 3 | 257 / 20 | 6.049 | 960.973 | 536771 |
| `restoring_div_sv` | `restoring_div` | `PROVED` | `DUV ≡ IR1 ≡ REF` | 10000 (0 mis) | 0 | 441 / 16 | 5.652 | 362.399 | 291661 |
| `shift_add_mul_vhdl` | `shift_add_mul_vhdl` | `AUDIT_FAILED` | `DUV ≡ IR_sub_3 ≡ IR1 ≡ REF` | 10000 (0 mis) | 1 | 252 / 11 | 4.926 | 587.624 | 335641 |
| `shift_add_mul_buggy_repair` | `shift_add_mul_buggy` | `PROVED` | `DUV ≡ IR1 ≡ REF` | 10000 (0 mis) | 1 | 198 / 10 | 6.455 | 520.002 | 730013 |

## Stage 3 Closed-Loop Bug Confirmation & Repair

- **`shift_add_mul_buggy_repair` (iter 1)**: Confirmed via `verilator` at `{'a': 173, 'b': 222}` (`RTL={'product': 38407}` vs `REF={'product': 38406}`). Patched `shift_add_mul_buggy.v`, re-validated `10000` cycles (`0` mismatches), reused edges `['IR1_eq_REF']`, re-proved `['DUV_eq_IR1']`.

## Baselines: SymbiYosys (`sby` + Z3) vs. Without Speculated IR

### SymbiYosys (`sby` + Z3 BMC)

| Benchmark | Engine | Depth | Status | Time (s) |
| :--- | :--- | ---: | :--- | ---: |
| `shift_add_mul` | `smtbmc z3` | 13 | `TIMEOUT` | 30.015 |
| `restoring_div` | `smtbmc z3` | 13 | `PASS` | 1.908 |
| `shift_add_mul_vhdl` | `smtbmc z3` | 13 | `TIMEOUT` | 30.099 |

### Direct Proving Without Speculated IR (Ablation)

| Task | Passed | Proof LoC / Thms | Lean Build (s) | Wall (s) |
| :--- | :--- | :--- | ---: | ---: |
| `shift_add_mul_verilog_no_ir` | `True` | 33 / 2 | 0.804 | 26.134 |
| `restoring_div_sv_no_ir` | `True` | 59 / 2 | 0.786 | 14.785 |
