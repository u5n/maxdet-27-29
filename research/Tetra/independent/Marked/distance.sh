#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d ./.distance.XXXXXXXX)
trap 'rm -rf -- "$tmp"' EXIT
export TMPDIR="$PWD/${tmp#./}"
date -u +%FT%TZ
python3 -B -VV
"${CXX:-g++}" --version
sha256sum distance.sh mark.cpp near.py graph.txt pairs.py pairs.txt rigidity.py
python3 -B rigidity.py
python3 -B pairs.py --from-source
"${CXX:-g++}" -std=c++20 -O3 -Wall -Wextra -Werror mark.cpp -o "$tmp/mark"
"$tmp/mark" "$tmp/actions" "$tmp/leaders" <columns.txt >"$tmp/counts"
cmp orbits.txt "$tmp/counts"
cmp leaders.txt "$tmp/leaders"
python3 -B -u near.py "$tmp/actions" "$tmp/graph"
cmp graph.txt "$tmp/graph"
date -u +%FT%TZ
echo "All distance checks passed"
