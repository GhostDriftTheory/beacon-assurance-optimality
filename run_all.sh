#!/usr/bin/env bash
# Verify the original release and, when requested, the fixed-contract extension.
set -euo pipefail
cd "$(dirname "$0")"
upstream_base_url='https://raw.githubusercontent.com/GhostDriftTheory/beacon-finite-closure-economics'
old_commit='9dd8e74818fb425d1136855ad167a919b9a6075f'
extension_commit='37cb186679ae952c88bab2ca5b279861fc9f8664'
base_sha='144dcddbc21087645e6b7b0e43d51f960dee4fc63e9a43d35a230b46d6c3a70e'
semantics_sha='76a3f8347da662acd2e6cdfb8609f0d6e2eea43076f72c4a8c272e4d14f42979'
temp="$(mktemp -d)"
trap 'rm -rf "$temp"' EXIT
full=true

case "$#" in
  0)
    # The extension is resolved only from a fixed, reviewed upstream commit.
    # The digest also binds the exact source content independently of Git.
    ref="$extension_commit"
    [[ "$ref" =~ ^[0-9a-f]{40}$ ]]
    curl --fail --location --silent --show-error "$upstream_base_url/$ref/AssuranceEconomics.lean" --output "$temp/AssuranceEconomics.lean"
    curl --fail --location --silent --show-error "$upstream_base_url/$ref/AssuranceSemantics.lean" --output "$temp/AssuranceSemantics.lean"
    ;;
  1)
    full=false
    if [[ "$1" == --legacy ]]; then
      curl --fail --location --silent --show-error "$upstream_base_url/$old_commit/AssuranceEconomics.lean" --output "$temp/AssuranceEconomics.lean"
    else
      cp "$1" "$temp/AssuranceEconomics.lean"
    fi
    echo 'Legacy-only verification; the extension is not tested in this mode.'
    ;;
  2)
    cp "$1" "$temp/AssuranceEconomics.lean"
    cp "$2" "$temp/AssuranceSemantics.lean"
    ;;
  *)
    echo 'Usage: bash run_all.sh [--legacy | AssuranceEconomics.lean [AssuranceSemantics.lean]]' >&2
    exit 2
    ;;
esac
printf '%s  %s\n' "$base_sha" "$temp/AssuranceEconomics.lean" | sha256sum --check
if "$full"; then
  printf '%s  %s\n' "$semantics_sha" "$temp/AssuranceSemantics.lean" | sha256sum --check
fi
if [[ -n "${LEAN:-}" ]]; then
  lean="$LEAN"
elif command -v elan >/dev/null; then
  lean="$(elan which lean)"
else
  lean="$(command -v lean)"
fi
lean="$(realpath "$lean")"
python3 --version
version="$("$lean" --version)"
echo "$version"
[[ "$version" == *"version 4.19.0,"* ]]
cp Optimality.lean "$temp/Optimality.lean"
if "$full"; then
  cp LifecycleOptimality.lean "$temp/LifecycleOptimality.lean"
fi
(
  cd "$temp"
  export LEAN_PATH="$temp"
  "$lean" -DwarningAsError=true -o AssuranceEconomics.olean AssuranceEconomics.lean
  "$lean" -DwarningAsError=true -o Optimality.olean Optimality.lean
  if "$full"; then
    "$lean" -DwarningAsError=true -o AssuranceSemantics.olean AssuranceSemantics.lean
    "$lean" -DwarningAsError=true LifecycleOptimality.lean
  fi
) 2>&1 | tee "$temp/proof-audit.log"
grep -F 'AXIOM AUDIT PASSED: 445 theorems; 797 safe project declarations.' "$temp/proof-audit.log"
grep -F 'OPTIMALITY AUDIT PASSED: 84 theorems; 163 safe declarations.' "$temp/proof-audit.log"
python3 -B research.py --json "$temp/results.json"
if "$full"; then
  grep -F 'SEMANTICS AUDIT PASSED: 209 theorems; 389 safe declarations.' "$temp/proof-audit.log"
  grep -F 'LIFECYCLE EXTENSION AUDIT PASSED: 278 local theorems; 528 local safe declarations; 487 combined theorems; 917 combined safe declarations.' "$temp/proof-audit.log"
  export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
  python3 -B experiments/goal_resolution.py --verify
  echo 'FULL FIXED-CONTRACT VERIFICATION PASSED'
fi
