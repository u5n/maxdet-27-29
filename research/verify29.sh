#!/usr/bin/env bash
# Rebuild just the import closure of the original order-29 result, then
# check its full type, a raw matrix statement and its inherited axioms.
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
ROOT="$(cd "$HERE/.." && pwd)"
cd "$ROOT"
python3 -B source-record/verify.py
python3 -B research/adapted/verify.py
cd supplements/MaxDetLean
case "${1-}" in
  '')
    lake exe cache get
    lake env python3 -B "$HERE/check.py" --group Cover.Conclusion ;;
  --existing)
    test -f "$HERE/.build/Cover/Conclusion.olean" ;;
  *)
    echo 'Usage: bash research/verify29.sh [--existing]' >&2
    exit 2 ;;
esac
lake env bash -c 'export LEAN_PATH="$1/.build:${LEAN_PATH:-}"
  lean -j1 -DElab.async=false -DwarningAsError=true "$1/audit/Order29.lean" &&
  exec lean -j1 -DElab.async=false -DwarningAsError=true "$1/audit/Uncached29.lean"' _ "$HERE"
