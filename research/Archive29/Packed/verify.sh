#!/usr/bin/env bash
# Generate all packed witnesses from the external census, then check
# the packed words through an independent integer implementation.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=${TMPDIR:-/tmp}
if [[ ! -d "$root" || ! -w "$root" ]]; then root=$here; fi
scratch=$(mktemp -d "$root/.solomon.XXXXXXXXXX")
trap 'rm -rf "$scratch"' EXIT
date -u
python3 -B "$here/pack.py" --write --out "$scratch"
python3 -B "$here/congruence.py" --write --out "$scratch"
python3 -B "$here/packed_verify.py" "$scratch"
python3 -B "$here/direct.py" "$scratch" "$here/../Census"
python3 -B "$here/spectrum.py" "$scratch/representatives.txt"
for name in order.txt symmetric.txt representatives.txt; do
    cmp "$scratch/$name" "$here/$name"
    printf 'byte comparison passed %s\n' "$name"
done
for name in Data.lean Frozen.lean SymmetryData.lean; do
    if [[ -f "$here/$name" ]]; then
        cmp "$scratch/$name" "$here/$name"
        printf 'byte comparison passed %s\n' "$name"
    fi
done
date -u
