#!/usr/bin/env bash
# Reproduce this research release without altering the pinned upstream source.
set -euo pipefail
cd "$(dirname "$0")"
if (( $# > 1 )); then
  echo 'Usage: LEAN=/absolute/path/to/lean bash run_all.sh [AssuranceEconomics.lean]' >&2
  exit 2
fi
temp="$(mktemp -d)"
trap 'rm -rf "$temp"' EXIT
if (( $# == 1 )); then
  cp "$1" "$temp/AssuranceEconomics.lean"
else
  curl --fail --location --silent --show-error \
    'https://raw.githubusercontent.com/GhostDriftTheory/beacon-finite-closure-economics/9dd8e74818fb425d1136855ad167a919b9a6075f/AssuranceEconomics.lean' \
    --output "$temp/AssuranceEconomics.lean"
fi
printf '%s  %s\n' \
  '144dcddbc21087645e6b7b0e43d51f960dee4fc63e9a43d35a230b46d6c3a70e' \
  "$temp/AssuranceEconomics.lean" | sha256sum --check
# Resolve Elan's actual toolchain executable before entering the temporary directory.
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
(
  cd "$temp"
  LEAN_PATH="$temp" "$lean" -DwarningAsError=true -o AssuranceEconomics.olean AssuranceEconomics.lean
  LEAN_PATH="$temp" "$lean" -DwarningAsError=true Optimality.lean
) 2>&1 | tee "$temp/proof-audit.log"
grep -F 'AXIOM AUDIT PASSED: 445 theorems; 797 safe project declarations.' "$temp/proof-audit.log"
grep -F 'OPTIMALITY AUDIT PASSED: 84 theorems; 163 safe declarations.' "$temp/proof-audit.log"
python3 research.py --json "$temp/results.json"
