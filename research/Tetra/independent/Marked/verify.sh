#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d ./.marked.XXXXXXXX)
trap 'rm -rf -- "$tmp"' EXIT
export TMPDIR="$PWD/${tmp#./}"
date -u +%FT%TZ
echo "Running $0 $*"
python3 -B -VV
"${CXX:-g++}" --version
sha256sum catalogue.py columns.txt mark.cpp orbits.txt leaders.txt separate.py replay.py representative.py verify.sh
flags=(-std=c++20 -O3 -Wall -Wextra -Werror)
if [[ ${1:-} = --sanitize ]]; then
    flags+=(-fsanitize=undefined -fno-sanitize-recover=all)
    shift
fi
python3 -B catalogue.py "$@"
"${CXX:-g++}" "${flags[@]}" mark.cpp -o "$tmp/mark"
"$tmp/mark" "$tmp/actions" "$tmp/leaders" <columns.txt >"$tmp/counts"
cmp orbits.txt "$tmp/counts"
cmp leaders.txt "$tmp/leaders"
date -u +%FT%TZ
python3 -B separate.py
date -u +%FT%TZ
python3 -B replay.py "$tmp/counts" "$tmp/actions" "$tmp/leaders"
python3 -B representative.py --check
date -u +%FT%TZ
echo "All marked-triple checks passed."
