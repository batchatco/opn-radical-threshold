#!/usr/bin/env bash
# Standalone verification script for opn-radical-threshold:
#   1. Verifies SHA-256 checksums of all 20 Lean source files.
#   2. Builds all 19 proof modules cleanly (either via `lake build` or, if
#      MATHLIB_PACKAGES_DIR is set, via an isolated clean `lean` compile
#      against an existing prebuilt Mathlib packages directory).
#   3. Runs lean/AxiomAudit.lean (checks defining modules, rejects unsafe/partial,
#      checks exact declaration counts, allows only standard axioms).
#   4. Replays all 19 local modules with `leanchecker --verbose`.
set -euo pipefail

# Resolve a caller-relative cache path before changing directories.
if [[ -n "${MATHLIB_PACKAGES_DIR:-}" ]]; then
  MATHLIB_PACKAGES_DIR="$(cd -- "$MATHLIB_PACKAGES_DIR" && pwd -P)"
fi

REPO_ROOT="$(cd -- "$(dirname -- "$0")/.." && pwd)"
cd "$REPO_ROOT"

MODULES=(
  ComponentCore SquareResidues
  RFWeight RFQuadratic RFLifts RFTwin RFChain RFQuartic RFCore RFCut RFBalance
  RFPairs RFRoot RFMixed RFTrace RFDouble RFTwo RFRemaining RadicalThreshold
)

echo "==> Step 1: Checking Lean source checksums"
(cd lean && sha256sum -c SHA256SUMS)

export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"
export MALLOC_ARENA_MAX="${MALLOC_ARENA_MAX:-1}"

if [[ -n "${MATHLIB_PACKAGES_DIR:-}" ]]; then
  echo "==> Step 2: Isolated clean rebuild using prebuilt Mathlib packages ($MATHLIB_PACKAGES_DIR)"
  scratch="$(mktemp -d)"
  trap 'rm -rf -- "$scratch"' EXIT
  export ELAN_TOOLCHAIN="${ELAN_TOOLCHAIN:-$(tr -d '[:space:]' < lean-toolchain)}"
  export LEAN_PATH="$scratch"
  for p in "$MATHLIB_PACKAGES_DIR"/*/.lake/build/lib/lean; do
    if [[ -d "$p" ]]; then
      LEAN_PATH="$LEAN_PATH:$p"
    fi
  done
  lean --version
  flags=(-j1 -M4096 -DwarningAsError=true)
  (
    cd lean
    for m in "${MODULES[@]}"; do
      echo "Compiling $m"
      lean "${flags[@]}" -o "$scratch/$m.olean" "$m.lean"
    done
    echo "==> Step 3: Running AxiomAudit.lean"
    lean "${flags[@]}" AxiomAudit.lean
  )
  echo "==> Step 4: Replaying all ${#MODULES[@]} modules with leanchecker"
  for m in "${MODULES[@]}"; do
    leanchecker --verbose "$m"
  done
else
  echo "==> Step 2: Building all ${#MODULES[@]} modules via Lake"
  lake --version
  lean --version
  lake build
  echo "==> Step 3: Running AxiomAudit.lean"
  lake env lean -DwarningAsError=true lean/AxiomAudit.lean
  echo "==> Step 4: Replaying all ${#MODULES[@]} modules with leanchecker"
  for m in "${MODULES[@]}"; do
    lake env leanchecker --verbose "$m"
  done
fi

echo "PASS: Checksums, ${#MODULES[@]}-module build, AxiomAudit, and leanchecker replay succeeded."
