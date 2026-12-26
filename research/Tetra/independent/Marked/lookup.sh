#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
date -u +%FT%TZ
python3 -B -VV
sha256sum locate.py index.txt lookup.sh
python3 -B locate.py --make-index | cmp - index.txt
date -u +%FT%TZ
python3 -B locate.py --examples
python3 -B representative.py 0 | python3 -B locate.py
python3 -B representative.py 819509 --transpose | python3 -B locate.py
python3 -B locate.py --check
date -u +%FT%TZ
