# Third-Party Upstream Benchmarks & Golden References

All upstream RTL and golden reference repositories are pinned as git submodules at the exact commits verified in `PHASE-3.md` (Decision D1).

| Submodule | Upstream URL | Pinned Commit | License | Purpose |
| :--- | :--- | :--- | :--- | :--- |
| `third_party/fudian` | `https://github.com/OpenXiangShan/fudian.git` | `e1bd4695ca7beb36a5ce7357e9527ad9e95b9ec1` | Mulan PSL v2 | XiangShan Fudian IEEE-754 single-precision (`f32`) FPU RTL (`fadd`, `fmul`, `fdiv`, `fma`) |
| `third_party/berkeley-softfloat-3` | `https://github.com/ucb-bar/berkeley-softfloat-3.git` | `c7108fe3ed4138751b141840b1cc359af0f1d445` | BSD-3-Clause | Berkeley SoftFloat 3e (`SPECIALIZE_TYPE=RISCV`, tininess after rounding) golden C reference |
| `third_party/nvdla` | `https://github.com/nvdla/hw.git` | `8e06b1b9d85aab65b40d43d08eec5ea4681ff715` | NVDLA Open Hardware License | NVIDIA NVDLA `CMAC` RTL (`vmod/nvdla/cmac`) and C++ golden reference (`cmod/cmac`) |

## Initialization

Standard checkout of all pinned submodules:

```bash
git submodule update --init --recursive
```

Optional sparse checkout for `third_party/nvdla` (only CMAC RTL, includes, vlibs, and CMAC C++ cmod):

```bash
git -C third_party/nvdla sparse-checkout set vmod/nvdla/cmac vmod/include vmod/vlibs cmod/cmac cmod/include
```
