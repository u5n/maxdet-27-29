#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d ./.all.XXXXXXXX)
trap 'rm -rf -- "$tmp"' EXIT
export TMPDIR="$PWD/${tmp#./}"
date -u +%FT%TZ
"${CXX:-g++}" --version
sha256sum all.cpp all.sh columns.txt leaders.txt
"${CXX:-g++}" -std=c++20 -O3 -Wall -Wextra -Werror \
  -fsanitize=undefined -fno-sanitize-recover=all all.cpp -o "$tmp/check"
"$tmp/check"
date -u +%FT%TZ
