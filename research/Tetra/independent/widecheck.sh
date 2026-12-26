#!/usr/bin/env bash
# Compare every hit of the independent search with the C++ enumeration.
set -euo pipefail
cd "$(dirname "$0")"
root=${TMPDIR:-/tmp}
if [[ ! -d "$root" || ! -w "$root" ]]; then root=$PWD; fi
tmp=$(mktemp -d "$root/.wide4.XXXXXXXXXX")
trap 'rm -rf -- "$tmp"' EXIT
export TMPDIR=$tmp
date -u
python3 -B -VV
"${CXX:-g++}" --version
sha256sum ../equality.cpp ../Finite.lean wide4.py
"${CXX:-g++}" -std=c++17 -O2 -Wall -Wextra -Werror ../equality.cpp -o "$tmp/cpp"
"$tmp/cpp" >"$tmp/hits"
python3 -B wide4.py --audit-all --cpp "$tmp/hits" "$@"
echo "Wide rank-four comparison passed"
date -u
