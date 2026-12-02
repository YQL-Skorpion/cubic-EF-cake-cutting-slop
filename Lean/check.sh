#!/bin/sh
set -eu
cd "$(dirname "$0")"

for project in LowerBound UpperBounds; do
  (
    cd "$project"
    printf '\nChecking %s with %s\n' "$project" "$(cat lean-toolchain)"
    lake exe cache get
    lake build
    lake env lean Audit.lean
  )
done
printf '\nAll three query bounds passed their axiom audits.\n'
