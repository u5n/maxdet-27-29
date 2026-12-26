#!/usr/bin/env bash
# Run both exhaustive programs without changing the checked-in tables.
set -euo pipefail
cd "$(dirname "$0")"
root=${TMPDIR:-/tmp}
if [[ ! -d "$root" || ! -w "$root" ]]; then root=.; fi
tmp=$(mktemp -d "$root/solomon-check.XXXXXXXX")
export TMPDIR=$tmp
trap 'rm -rf -- "$tmp"' EXIT
export LC_ALL=C
date -u +"%FT%TZ"
python3 --version
"${CXX:-c++}" --version
"${CXX:-c++}" -std=c++20 -O3 -Wall -Wextra -pedantic -Werror check_graph.cpp -o "$tmp/check_graph"
"$tmp/check_graph" "$tmp/raw.cpp.txt" "$tmp/classes.cpp.txt" "$tmp/reflection.cpp.txt"
cmp reflection.txt "$tmp/reflection.cpp.txt"
cmp classes.txt "$tmp/classes.cpp.txt"
python3 -B enumerate_core.py --dump-core "$tmp/raw.py.txt"
cmp "$tmp/raw.cpp.txt" "$tmp/raw.py.txt"
sha256sum "$tmp/raw.cpp.txt" "$tmp/raw.py.txt" "$tmp/classes.cpp.txt"
date -u +"%FT%TZ"
echo "Both raw transcripts match, and both programs reproduce classes.txt and reflection.txt."
