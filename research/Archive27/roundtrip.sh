#!/usr/bin/env bash
# Recompute source files in a temporary directory, then byte-compare.
# This independent input and generator audit is outside the kernel.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=${TMPDIR:-/tmp}
if [[ ! -d "$root" || ! -w "$root" ]]; then root=$here; fi
tmp=$(mktemp -d "$root/.archive27.XXXXXXXX")
export TMPDIR=$tmp
trap 'rm -rf -- "$tmp"' EXIT
unset PYTHONOPTIMIZE
export OMP_NUM_THREADS=1
date -u
python3 --version
g++ --version
g++ -std=c++20 -O3 -fopenmp -Wno-return-type "$here/generate.cpp" -lgmp -o "$tmp/generate"
python3 -B "$here/verify_inputs.py"
gzip -cd "$here/../../order27.txt.gz" | "$tmp/generate" > "$tmp/certificates.txt"
python3 -B "$here/prepare.py" "$tmp/certificates.txt" --out "$tmp/fresh"
diff -qr "$here/Data" "$tmp/fresh/Data"
cmp "$here/Database.lean" "$tmp/fresh/Database.lean"
cmp "$here/generation.csv" "$tmp/fresh/generation.csv"
"$tmp/generate" --extensions < "$here/extensions.txt" > "$tmp/extra.txt"
python3 -B "$here/extensions.py" "$tmp/extra.txt"
python3 -B "$here/examples.py"
python3 -B "$here/line_table.py"
echo "Archive27 generator round trip passed."
date -u
