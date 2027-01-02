#!/usr/bin/env bash
# Idempotent environment setup for Google Colab (Ubuntu 24.04 x86_64).
# Run this script before any OpenTheoremV verification scripts on a fresh Colab VM.
#
# Usage (from local machine via colab CLI):
#   colab --auth=adc upload -s <name> scripts/setup_colab.sh /content/setup_colab.sh
#   colab --auth=adc exec -s <name> --timeout 0 <<'PY'
#   import subprocess
#   p = subprocess.Popen(["bash", "/content/setup_colab.sh"], stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, bufsize=1)
#   for line in p.stdout:
#       print(line, end="", flush=True)
#   raise SystemExit(p.wait())
#   PY
# Or over SSH:
#   colab --auth=adc ssh -s <name> -- bash -s < scripts/setup_colab.sh
#
# Optional environment overrides:
#   REPO_URL       (default: https://github.com/Tfloow/OpenTheoremV.git)
#   REPO_BRANCH    (default: main)
#   REPO_DIR       (default: /content/OpenTheoremV)
#   VERILATOR_TAG  (default: v5.044)
#   SBY_TAG        (default: v0.72)
#   SKIP_LAKE_WARM (default: 0; set to 1 to skip warming Lean proof targets)

set -euo pipefail

REPO_URL="${REPO_URL:-https://github.com/Tfloow/OpenTheoremV.git}"
REPO_BRANCH="${REPO_BRANCH:-main}"
REPO_DIR="${REPO_DIR:-/content/OpenTheoremV}"
VERILATOR_TAG="${VERILATOR_TAG:-v5.044}"
SBY_TAG="${SBY_TAG:-v0.72}"
SKIP_LAKE_WARM="${SKIP_LAKE_WARM:-0}"

export DEBIAN_FRONTEND=noninteractive
export PATH="/root/.elan/bin:/usr/local/bin:${PATH}"

TOTAL_START=$(date +%s)
NPROC=$(nproc || echo 4)

step() {
  printf '\n=== [%s] ===\n' "$1"
  STEP_START=$(date +%s)
}

step_done() {
  local elapsed=$(( $(date +%s) - STEP_START ))
  printf -- '--- [%s] done in %ss ---\n' "$1" "$elapsed"
}

step "apt_deps"
apt-get update -qq
# Omit Ubuntu 24.04's `verilator` (5.020 is incompatible with cocotb 2.1.0)
# and `zlibc` (removed in Ubuntu 24.04; zlib1g and zlib1g-dev suffice).
apt-get install -y -o DPkg::Lock::Timeout=120 \
  git curl make autoconf g++ flex bison ccache help2man perl perl-doc python3 \
  python3-click libgoogle-perftools-dev numactl libfl2 libfl-dev zlib1g zlib1g-dev \
  yosys ghdl z3
step_done "apt_deps"

step "verilator_${VERILATOR_TAG}"
WANT_VER="${VERILATOR_TAG#v}"
CUR_VER=""
if [[ -x /usr/local/bin/verilator ]]; then
  CUR_VER=$(/usr/local/bin/verilator --version 2>/dev/null | awk '{print $2}' || true)
fi
if [[ "${CUR_VER}" == "${WANT_VER}" ]]; then
  echo "Verilator ${WANT_VER} already installed at /usr/local/bin/verilator; skipping."
else
  rm -rf /tmp/verilator-build
  git clone --depth 1 --branch "${VERILATOR_TAG}" https://github.com/verilator/verilator.git /tmp/verilator-build
  (
    cd /tmp/verilator-build
    autoconf
    ./configure --prefix=/usr/local
    make -j"${NPROC}"
    make install
  )
  rm -rf /tmp/verilator-build
fi
step_done "verilator_${VERILATOR_TAG}"

step "sby_${SBY_TAG}"
CUR_SBY=""
if command -v sby >/dev/null 2>&1; then
  CUR_SBY=$(sby --version 2>/dev/null | awk '{print $2}' || true)
fi
if [[ "${CUR_SBY}" == "${SBY_TAG}" ]]; then
  echo "SymbiYosys ${SBY_TAG} already installed; skipping."
else
  rm -rf /tmp/sby
  git clone --depth 1 --branch "${SBY_TAG}" https://github.com/YosysHQ/sby.git /tmp/sby
  make -C /tmp/sby install
  rm -rf /tmp/sby
fi
step_done "sby_${SBY_TAG}"

step "repo_clone_or_check"
if [[ -d "${REPO_DIR}/.git" ]]; then
  echo "Repository already exists at ${REPO_DIR} ($(git -C "${REPO_DIR}" rev-parse --short HEAD))."
else
  git clone --branch "${REPO_BRANCH}" "${REPO_URL}" "${REPO_DIR}"
fi
step_done "repo_clone_or_check"

step "lean_toolchain"
TOOLCHAIN=$(tr -d '[:space:]' < "${REPO_DIR}/lean/lean-toolchain")
if [[ ! -x /root/.elan/bin/elan ]]; then
  curl -sSf https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh \
    | sh -s -- -y --default-toolchain "${TOOLCHAIN}"
fi
/root/.elan/bin/elan toolchain install "${TOOLCHAIN}"
step_done "lean_toolchain"

step "uv_sync"
if ! command -v uv >/dev/null 2>&1; then
  curl -LsSf https://astral.sh/uv/install.sh | sh
  export PATH="/root/.local/bin:${PATH}"
fi
(cd "${REPO_DIR}" && uv sync --frozen)
step_done "uv_sync"

if [[ "${SKIP_LAKE_WARM}" != "1" ]]; then
  step "lake_warmup"
  # Warm all Lean proof targets, not only the default TheoremV root, so Phase 0's
  # <15.0s build_time_gate_s passes on the first run of scripts/verify_phase0_1.py.
  (
    cd "${REPO_DIR}"
    uv run python -c "from pathlib import Path; from verification.proof_audit import audit_all_proofs; audit_all_proofs(Path('lean'), repo_root=Path('.'))"
  )
  step_done "lake_warmup"
fi

# Persist PATH for subsequent login shells on this VM.
cat >/etc/profile.d/theoremv-colab.sh <<'EOF'
export PATH="/root/.elan/bin:/usr/local/bin:${PATH}"
EOF

TOTAL_ELAPSED=$(( $(date +%s) - TOTAL_START ))
printf '\n=== SETUP COMPLETE (%ss / %d min %d s) ===\n' \
  "${TOTAL_ELAPSED}" "$(( TOTAL_ELAPSED / 60 ))" "$(( TOTAL_ELAPSED % 60 ))"
printf '  yosys     : %s\n' "$(yosys -V | head -n1)"
printf '  ghdl      : %s\n' "$(ghdl --version | head -n1)"
printf '  verilator : %s (%s)\n' "$(/usr/local/bin/verilator --version | head -n1)" "$(command -v verilator)"
printf '  z3        : %s\n' "$(z3 --version | head -n1)"
printf '  sby       : %s\n' "$(sby --version | head -n1)"
printf '  lean      : %s\n' "$(/root/.elan/bin/lean --version | head -n1)"
printf '  lake      : %s\n' "$(/root/.elan/bin/lake --version | head -n1)"
printf '  repo      : %s (%s @ %s)\n' "${REPO_DIR}" "$(git -C "${REPO_DIR}" branch --show-current)" "$(git -C "${REPO_DIR}" rev-parse --short HEAD)"
printf '  PATH note : export PATH="/root/.elan/bin:/usr/local/bin:$PATH" before running verification scripts.\n'
