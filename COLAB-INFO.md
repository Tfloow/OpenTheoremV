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

## OpenTheoremV Phase 0–2 experiment notes (2027-01-02)

Ran on session `TEST` by cloning `https://github.com/Tfloow/OpenTheoremV.git` (`main` @ `7a884b2`) into `/content/OpenTheoremV`.

### Installed toolchain

| Tool | Version / source | Notes |
| :--- | :--- | :--- |
| `yosys` | `0.33` (`apt`) | Works cleanly. |
| `ghdl` | `4.1.0` (`apt`) | Works with `cocotb 2.1.0`. |
| `verilator` | `5.020` (`apt`) | **Too old for `cocotb 2.1.0`** (see blocker below). |
| `z3` | `4.8.12` (`apt`) | Works with `sby`. |
| `sby` | `v0.72` (built from GitHub) | Cloned to `/tmp/sby` and installed via `make install`. |
| `lean` / `lake` | `4.29.0` / `5.0.0` (`elan`) | Installed under `/root/.elan/bin`; prepend to `PATH` in `exec` subprocesses. |
| Python deps | `uv sync --frozen` | 50 packages checked cleanly. |

### What succeeded

- **VHDL Phase 2 pipeline** (`shift_add_mul_vhdl`, via `GHDL 4.1.0`): `PROVED`, `DUV ≡ IR1 ≡ REF`, `10,000` cycles, `0` mismatches, `50` LoC / `3` theorems.
- **SymbiYosys baselines** (`sby v0.72` + `Z3 4.8.12`): `shift_add_mul` `TIMEOUT` (`30.033s`), `restoring_div` `PASS` (`1.472s`), `shift_add_mul_vhdl` `PASS` (`29.844s`).
- **Lean 4 warm audit**: `lake_build_s: 4.957s` once cached (well under the `15.0s` Phase 0 gate).

### Blockers and tips from failures

1. **Verilator `5.020` is incompatible with `cocotb 2.1.0`.** Ubuntu 24.04's `apt-get install verilator` installs `5.020`, which fails compiling cocotb's `verilator.cpp` with missing `VerilatedVpi::clearEvalNeeded`, `doInertialPuts`, and `evalNeeded`. This broke every Verilog/SystemVerilog task (`shift_add_mul_verilog`, `restoring_div_sv`, `shift_add_mul_buggy_repair`, and both no-IR ablations). Build or install a newer Verilator compatible with `cocotb 2.1.0` instead of the Ubuntu `apt` package.
2. **Cold `lake build` misses the `15.0s` Phase 0 gate.** `scripts/verify_phase0_1.py` audited `15/15` theorems with `0` disallowed axioms and `0` forbidden source hits, but failed because the initial cold build took `88.685s`. Run a warm-up `lake build` before running `verify_phase0_1.py`.
3. **Early exit leaves stale Phase 1 reports.** When `verify_phase0_1.py` fails in Phase 0, `benchmarks/phase1/validation_report.{json,md}` on the VM remain the committed files from `main` rather than freshly generated results.
4. **Cascading `sorryAx` in Phase 2 global audit.** Because `shift_add_mul_buggy_repair` errored at the Verilator build step before Stage 3 repair, the global audit reported `disallowed_axioms: {'TheoremV.Proofs.ShiftAddMulBuggy.Edge_DUV_to_IR1.duv_eq_ir1': ['sorryAx']}`.
5. **Running `colab` without `--auth=adc` hangs on OAuth.** Even a read-only `colab sessions` call triggers the browser OAuth prompt and waits on stdin if `--auth=adc` is omitted.
6. **Non-fatal `apt` timeout recovery.** Our first `apt-get` + `sby` + `elan` script hit the default `30s` `colab exec` timeout, yet the packages had finished installing in the background. Checking `shutil.which(...)` and using `DPkg::Lock::Timeout=120` avoided duplicate work on retry.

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
