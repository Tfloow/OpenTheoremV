# Google Colab CLI reference

Notes and command reference for `colab` CLI `v0.8.1`. Tested on this machine against a CPU runtime.

## Quick start for agents

Pass `--auth=adc` before every subcommand. The default `--auth=oauth2` strategy fails or blocks without a browser.

```bash
# 1. Verify authentication and list active sessions.
colab --auth=adc whoami
colab --auth=adc sessions

# 2. Create a named CPU session. Omitting -s assigns a random 6-hex name.
colab --auth=adc new -s my-job

# 3. Execute Python from a local file or stdin (pass --timeout 0 for long commands).
colab --auth=adc exec -s my-job --timeout 0 -f script.py
echo 'print("hello")' | colab --auth=adc exec -s my-job

# 4. Download a plain text or JSON file. See the Jupytext workaround below for .py and .md files.
colab --auth=adc download -s my-job /content/output.txt ./output.txt

# 5. Stop the VM to release resources.
colab --auth=adc stop -s my-job
```

## Gotchas from testing

### Authentication with ADC instead of OAuth2

The default strategy is `--auth=oauth2`. It starts a browser consent flow and waits on stdin for an authorization code. On this machine, it also prints a keyring error and cannot store or read tokens.

```text
Warning: Could not read the OAuth token from the OS keyring (No module named 'keyrings').
```

Use `--auth=adc` with Application Default Credentials. Running `gcloud auth login` is not enough because it writes `credentials.db` and `access_tokens.db` without writing `application_default_credentials.json`. When ADC is missing, `colab --auth=adc whoami` reports `No valid default credentials found.`

A human needs to run this command once to create ADC with the four scopes Colab requires.

```bash
gcloud auth application-default login \
    --scopes=openid,https://www.googleapis.com/auth/cloud-platform,https://www.googleapis.com/auth/userinfo.email,https://www.googleapis.com/auth/colaboratory
```

The `colaboratory` and `userinfo.email` scopes satisfy `colab.research.google.com`. Without them, requests return HTTP 401. The `openid` and `cloud-platform` scopes satisfy `gcloud`.

`colab auth` is separate from CLI authentication. It injects Google Cloud credentials into the remote VM kernel for BigQuery or Cloud Storage calls. It does not fix CLI 401 or 403 errors.

Run `colab --auth=adc whoami` to print the active email, audience, expiry, and scopes.

### Default 30s silence timeout on `colab exec`

`colab exec` defaults to `--timeout 30.0` (seconds without kernel output before the client raises `TimeoutError`). Long silent steps such as `apt-get install`, `lake build`, or `sby` runs fail with this default.

- Pass `--timeout 0` (no limit) or a larger value before/after `-s <name>`.
- When spawning subprocesses inside `colab exec`, stream output line by line (`subprocess.Popen(..., stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, bufsize=1)` with `print(..., flush=True)`) so progress stays visible.
- After a client-side `TimeoutError`, the remote command may still have finished (or kept running). Check `colab --auth=adc status -s <name>` and verify which artifacts/binaries are already present before re-running.

### Downloading `.py` and `.md` files returns Jupytext JSON

Running `colab --auth=adc download` on `.py` or `.md` files wrote a Jupyter notebook JSON document (`"nbformat": 4` with `"jupytext"` metadata) instead of raw file contents. Both `/content/hello_colab.py` and Markdown reports such as `/content/OpenTheoremV/benchmarks/phase2/verification_report.md` were affected.

`colab download` has no raw flag. Its only options are `--session` and `--help`. Plain text and JSON files (such as `.txt` and `.json` reports) download unchanged.

To download raw bytes from a `.py`, `.md`, or binary file without SSH keys, print base64 through `colab exec` and decode it locally.

```bash
echo 'import base64; print(base64.b64encode(open("/content/file.md","rb").read()).decode())' \
  | colab --auth=adc exec -s <name> \
  | base64 -d > ./file.md
```

### Session state and local files

A session is a live Jupyter kernel on a billable VM. `colab new` allocates the VM. `colab stop` releases it.

Kernel state persists across `colab exec` and `colab repl` calls in the same session. Imports, variables, and functions stay in memory until `colab stop` or `colab restart-kernel` runs.

The default working directory on the VM is `/content`. Use absolute paths under `/content`.

Local CLI state lives under `~/.config/colab-cli/`.

- `sessions.json` stores cached sessions, tokens, endpoints, and hardware metadata.
- `settings.json` stores CLI settings such as update checks and API flags.
- `colab.log` stores debug logs for requests and auth failures.
- `history/*.jsonl` stores per-session execution logs.

Pass `--config /path/to/scratch-sessions.json` to isolate parallel agent runs from the shared `sessions.json`.

Run `colab --auth=adc sessions` before creating a VM. Reuse an existing session when appropriate. Do not stop a pre-existing session without asking the user first.

### Non-interactive safety rules

Do not run `colab repl` without piped stdin, bare `colab ssh` without `-- CMD`, `colab auth`, or `colab drivemount` from an agent. Those commands expect a TTY and hang or fail. Bare `colab ssh` can also allocate a billable VM.

Use `colab run` for one-shot scripts that need no persistent state. It deletes the VM on exit unless `--keep` is set.

Inspect downloaded files before using them, especially `.py` files.

### Tested runtime snapshot

Test session `TEST` (High-RAM CPU, `DEFAULT` variant) reported these values.

- Python `3.13.18`
- OS `Linux-6.6.159+-x86_64-with-glibc2.39` (Ubuntu `24.04.5 LTS`, `226G` free on `/content`)
- CPUs `8`
- Preinstalled tools: `git`, `uv` (`/usr/local/bin/uv`), `python3`, `apt-get`

## OpenTheoremV Phase 0 to 2 experiment notes (2027-01-02)

> Mandatory first step on a fresh Colab VM. Run [`scripts/setup_colab.sh`](scripts/setup_colab.sh) before any verification script. The script is idempotent. It omits Ubuntu 24.04's `verilator` `5.020` and removed `zlibc` package, builds Verilator `v5.044` and `sby v0.72` from source, installs the Lean toolchain from `lean/lean-toolchain`, runs `uv sync --frozen`, and warms all Lean proof targets.
>
> ```bash
> colab --auth=adc upload -s <name> scripts/setup_colab.sh /content/setup_colab.sh
> colab --auth=adc exec -s <name> --timeout 0 <<'EOF'
> import subprocess
> p = subprocess.Popen(["bash", "/content/setup_colab.sh"], stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, bufsize=1)
> for line in p.stdout:
>     print(line, end="", flush=True)
> raise SystemExit(p.wait())
> EOF
> ```

These notes come from cloning `https://github.com/Tfloow/OpenTheoremV.git` (`main` at `7a884b2`) into `/content/OpenTheoremV` on session `TEST`.

### Installed toolchain

| Tool | Version / source | Notes |
| :--- | :--- | :--- |
| `yosys` | `0.33` (`apt`) | Works. |
| `ghdl` | `4.1.0` (`apt`) | Works with `cocotb 2.1.0`. |
| `verilator` | `5.020` (`apt`) replaced with `5.044` (source) | The `apt` version is too old for `cocotb 2.1.0`. Building `v5.044` to `/usr/local/bin/verilator` fixes the Verilog and SystemVerilog tasks. |
| `z3` | `4.8.12` (`apt`) | Works with `sby`. |
| `sby` | `v0.72` (built from GitHub) | Cloned to `/tmp/sby` and installed with `make install`. |
| `lean` / `lake` | `4.29.0` / `5.0.0` (`elan`) | Installed under `/root/.elan/bin`. Prepend `/root/.elan/bin` to `PATH` in `exec` subprocesses. |
| Python deps | `uv sync --frozen` | 50 packages checked. |

### Building Verilator `v5.044` from source

Ubuntu 24.04 removed the `zlibc` package. Omit it and install `zlib1g` and `zlib1g-dev` instead. Build with `autoconf && ./configure --prefix=/usr/local && make -j$(nproc) && make install` into `/usr/local/bin/verilator`. Keep `/usr/local/bin` before `/usr/bin` on `PATH`.

| Stage | High-RAM (`8` CPUs, `TEST`) | Standard (`2` CPUs, `fresh-e2e`) |
| :--- | ---: | ---: |
| `apt_build_deps` | `32.88s` | included in `apt_deps` |
| `git_clone`, `autoconf`, `configure`, `make`, and `make install` | `247.00s` (`make -j8` took `235.30s`) | `1427s` (`23 min 47 s`) |
| Verilator total | `279.88s` (`4.66 min`) | `1427s` (`23 min 47 s`) |

Use a High-RAM (`8`-CPU) session when available. Building Verilator `v5.044` takes `4.66 min` on 8 CPUs and `23 min 47 s` on 2 CPUs.

Results from running `scripts/setup_colab.sh` on a fresh Standard VM (`fresh-e2e`, `2` CPUs).

- `setup_colab.sh` exited `0` in `1508s` (`25 min 8 s`). `verilator_v5.044` took `1427s`, `lean_toolchain` took `23s`, `uv_sync` took `3s`, `lake_warmup` took `3s`, and `sby_v0.72` took `1s`.
- `verify_phase2.py --backend scripted` exited `0` in `346.18s`. The global Lean audit passed with `15` theorems in `2.286s`.
- `verify_phase0_1.py` failed on the first run because Phase 0 took `138.847s` against the `15.0s` gate. The original `lake_warmup` ran `lake build`, which builds only the `TheoremV` root and skips `TheoremV.Proofs.*`. `scripts/setup_colab.sh` now warms all proof targets with `audit_all_proofs`. Re-running `verify_phase0_1.py` with the warm cache exited `0` in `134.71s`, with a `2.339s` Phase 0 build and `0` mismatches across all 4 circuits over `10,000` cycles.

### Passing results after Verilator `v5.044` and warm `lake build`

These results ran on session `TEST` (`8` CPUs).

- `scripts/verify_phase0_1.py` exited `0` in `101.937s`. Phase 0 warm `lake build` took `12.847s` (gate `< 15.0s`) with `15/15` theorems, `249` LoC, and `0` disallowed axioms or forbidden tokens. In Phase 1, `alu32` (Verilog / Verilator), `acc_fsm` (SystemVerilog / Verilator), `false_loop_hier` (Verilog / Verilator), and `mac_vhdl` (VHDL / GHDL) each passed `10,000` post-reset cycles with `0` mismatches.
- `scripts/verify_phase2.py --backend scripted` exited `0` in `205.145s`.
  - Controlled benchmarks `shift_add_mul_verilog`, `restoring_div_sv`, `shift_add_mul_vhdl`, and `shift_add_mul_buggy_repair` all proved with `10,000` cycles and `0` mismatches.
  - Stage 3 bug replay confirmed the defect on unmodified `shift_add_mul_buggy.v` with Verilator at `{'a': 173, 'b': 222}` (`RTL={'product': 38407}` vs `REF={'product': 38406}`). It patched the RTL, re-validated `10,000` cycles with `0` mismatches, reused `['IR1_eq_REF']`, and re-proved `['DUV_eq_IR1']`.
  - Direct proving ablations passed for `shift_add_mul_verilog_no_ir` (`19.559s`) and `restoring_div_sv_no_ir` (`8.418s`).
  - SymbiYosys baselines (`sby v0.72` and `Z3 4.8.12`) reported `TIMEOUT` for `shift_add_mul` (`30.033s`), `PASS` for `restoring_div` (`1.496s`), and `PASS` for `shift_add_mul_vhdl` (`29.678s`).
  - The global Lean 4 proof audit passed with `15` theorems, `249` LoC, `0` `sorry`/`admit`/custom axioms, and a `1.835s` build.

### Blockers and tips from failures

1. **Verilator `5.020` fails with `cocotb 2.1.0`.** Ubuntu 24.04's `apt-get install verilator` installs `5.020`. It fails compiling `verilator.cpp` with missing `VerilatedVpi::clearEvalNeeded`, `doInertialPuts`, and `evalNeeded`. This broke `shift_add_mul_verilog`, `restoring_div_sv`, `shift_add_mul_buggy_repair`, and both no-IR ablations until `v5.044` was built from source.
2. **Omit `zlibc` on Ubuntu 24.04.** `apt-get install` fails with `E: Unable to locate package zlibc`. Install `zlib1g` and `zlib1g-dev` instead.
3. **Cold `lake build` misses the `15.0s` Phase 0 gate.** The first `scripts/verify_phase0_1.py` run audited `15/15` theorems with `0` disallowed axioms and `0` forbidden tokens, but failed because the cold build took `88.685s`. Warm all proof targets before running `verify_phase0_1.py`. Subsequent warm builds took `0.44s` to `12.847s`.
4. **Early exit leaves stale Phase 1 reports.** When `verify_phase0_1.py` fails in Phase 0, `benchmarks/phase1/validation_report.{json,md}` on the VM remain the committed files from `main`.
5. **Cascading `sorryAx` in Phase 2 global audit.** When `shift_add_mul_buggy_repair` failed during the Verilator build before Stage 3 repair, the global audit reported `disallowed_axioms: {'TheoremV.Proofs.ShiftAddMulBuggy.Edge_DUV_to_IR1.duv_eq_ir1': ['sorryAx']}`.
6. **Omitting `--auth=adc` hangs on OAuth.** Even a read-only `colab sessions` call triggers the browser OAuth prompt and waits on stdin without `--auth=adc`.
7. **Non-fatal `apt` timeout recovery.** The first `apt-get`, `sby`, and `elan` script hit the default `30s` `colab exec` timeout, yet the packages finished installing in the background. Checking `shutil.which(...)` and setting `DPkg::Lock::Timeout=120` avoided duplicate installs on retry.
8. **Transient DNS errors on `colab exec`.** Chained download calls sometimes hit `Temporary failure in name resolution` on `*.prod.r.colab.dev`. Retrying the command resolved the error.

## Global options

Place global options before the subcommand, for example `colab --auth=adc new -s cpu-test`.

| Option | Description |
| :--- | :--- |
| `--auth <oauth2\|adc>` | Sets the authentication strategy to `oauth2` (the default browser flow) or `adc` (Application Default Credentials). Agents should use `--auth=adc`. |
| `--config <str>` | Sets the session state file path. Defaults to `~/.config/colab-cli/sessions.json`. |
| `--client-oauth-config, -c <str>` | Sets the OAuth client config JSON path. Defaults to `~/.colab-cli-oauth-config.json`. Applies only to `oauth2`. |
| `--public-api / --no-public-api` | Switches between the Colab Public API and the legacy tunnel API. Reads `COLAB_CLI_PUBLIC_API` from the environment. |
| `--logtostderr` | Writes all log output to `stderr`. |
| `--install-completion` | Installs shell tab completion for the current shell. |
| `--show-completion` | Prints the shell tab completion script for the current shell. |
| `--help, -h` | Prints help and exits. |

Run `colab <command> --help` for command-specific options and defaults.

## Command reference

### Session management

| Command | Description |
| :--- | :--- |
| `colab new [-s NAME] [--gpu GPU] [--tpu TPU] [--high-mem]` | Allocates a new CPU, GPU, or TPU VM. Pass `-s NAME` to avoid a random 6-hex name. Supported GPUs are `T4`, `L4`, `G4`, `H100`, and `A100`. Supported TPUs are `v5e1` and `v6e1`. Unrecognized `--gpu` values fall back to `A100`. |
| `colab sessions` | Lists active backend sessions and prunes stale local entries. Unrecorded backend sessions appear as `[?]`. |
| `colab status [-s NAME]` | Prints hardware, machine shape, `IDLE` or `BUSY` status, and local metadata for active sessions. |
| `colab restart-kernel [-s NAME]` | Restarts the Jupyter kernel. The VM stays alive and in-memory kernel state resets. |
| `colab stop [-s NAME]` | Terminates a VM and releases its resources. Accepts `--all` to stop every session. |
| `colab url [-s NAME] [--open]` | Prints or opens a browser URL that attaches the Colab web UI to an existing session. |

### Execution

| Command | Description |
| :--- | :--- |
| `colab run [--gpu GPU] [--tpu TPU] [--high-mem] [--keep] SCRIPT [ARGS...]` | Creates a VM, runs a local script with `sys.argv` and `__name__ == "__main__"`, and stops the VM unless `--keep` is set. CLI messages go to `stderr` and script output goes to `stdout`. |
| `colab exec [-s NAME] [-f FILE] [--timeout SEC] [--output-image PATH]` | Runs Python from stdin, a local `.py` file, or a `.ipynb` notebook. Default `--timeout` is `30.0`s of silence (`0` for no limit). Notebooks run cell by cell and save outputs to `<basename>_output.ipynb`. CPython exit codes propagate. |
| `colab repl [-s NAME] [--output-image PATH]` | Starts an interactive Python REPL on the VM and exits on piped EOF. |
| `colab ssh [-s NAME] [--proxy-mode] [-i KEY] [--gpu GPU] [--tpu TPU] [--high-mem] [-- CMD ...]` | Opens an SSH shell over WebSocket, runs a one-shot command after `--`, or acts as an OpenSSH `ProxyCommand` bridge. |

### File operations

| Command | Description |
| :--- | :--- |
| `colab ls [-s NAME] [PATH]` | Lists remote files. The default path is `content`. |
| `colab upload [-s NAME] LOCAL REMOTE` | Uploads a local file to the VM. |
| `colab download [-s NAME] REMOTE LOCAL` | Downloads a remote file from the VM. Downloading `.py` or `.md` files may return Jupytext notebook JSON; use the base64 workaround above for raw bytes. |
| `colab rm [-s NAME] PATH` | Deletes a remote file on the VM. |
| `colab edit [-s NAME] PATH` | Edits a remote file with `$EDITOR`. Requires an interactive terminal. |

### Automation and utilities

| Command | Description |
| :--- | :--- |
| `colab auth [-s NAME]` | Authenticates the VM kernel for Google Cloud services such as BigQuery and Cloud Storage. Requires an interactive terminal and is separate from `--auth=adc`. |
| `colab logout` | Clears local OAuth2 and cached runtime tokens. |
| `colab drivemount [-s NAME] [PATH]` | Mounts Google Drive on the VM. The default path is `/content/drive`. Requires an interactive terminal. |
| `colab install [-s NAME] [-r FILE \| PKG...]` | Installs Python packages on the VM with `uv pip install --system` and falls back to `pip`. |
| `colab log [-s NAME] [-n N] [-o FILE]` | Prints or exports session history. Output formats are `.ipynb`, `.md`, `.txt`, and `.jsonl` by file suffix. |
| `colab usage` | Prints account compute-unit usage rate and balance. |
| `colab pay` | Opens the Colab subscription page to manage compute units. |
| `colab version` | Prints the installed CLI version. |
| `colab update [--install]` | Checks for a newer release and optionally upgrades the CLI in place. |
| `colab whoami` | Hidden debug command that prints the active auth provider, email, audience, expiry, and scopes. |
| `colab skill` | Prints the bundled `SKILL.md` file. |
| `colab readme` | Prints the bundled `README.md` file. |
| `colab help [COMMAND]` | Prints general or per-command help. |
