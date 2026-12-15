#!/bin/sh
# From the repository root, run sh check.sh or pass either paper's directory name.
# Install Elan first. A fresh checkout downloads the pinned toolchain and Mathlib.
set -eu
cd "$(dirname "$0")"

if [ "$#" -eq 0 ]; then
    set -- cubic_cake_cutting almost_cubic_cake_cutting
fi
for paper do
    case "$paper" in
        cubic_cake_cutting|almost_cubic_cake_cutting) ;;
        *) printf 'Unknown paper "%s". Choose cubic_cake_cutting or almost_cubic_cake_cutting.\n' "$paper" >&2
           exit 2 ;;
    esac
done
for paper do
    (
        cd "$paper/lean"
        printf '\nChecking %s with %s\n' "$paper" "$(cat lean-toolchain)"
        if [ ! -d .lake/packages/mathlib/.lake/build/lib/lean/Mathlib ]; then
            lake exe cache get
        fi
        lake build
        lake env lean --run Replay.lean
    )
done
printf '\nAll requested proof checks passed.\n'
