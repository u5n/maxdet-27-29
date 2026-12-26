#!/usr/bin/env bash
# Fresh source check in the exact upstream supplement. Run from any directory.
# Pass --headline or --headline --replay to limit the build to audited roots.
# No Git remotes, tags or publication state are changed.
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
ROOT="$(cd "$HERE/.." && pwd)"
cd "$ROOT"
python3 -B source-record/verify.py
python3 -B research/adapted/verify.py
cd supplements/MaxDetLean
# Lake resolves the committed manifest. Do not run 'lake update'.
lake exe cache get
lake env python3 -B "$HERE/check.py" --audit "$@"
