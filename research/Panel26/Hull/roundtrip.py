#!/usr/bin/env python3
"""Compare every Hull input using the bundled standard-library generators."""
from datetime import datetime, timezone
from pathlib import Path
import subprocess
import sys


def stamp():
    return datetime.now(timezone.utc).isoformat(timespec="seconds")


def run():
    location = Path(__file__).resolve().parent
    print(stamp(), "Python", sys.version.split()[0], flush=True)
    for script in ("profiles.py", "generate.py", "attain.py"):
        print(stamp(), "checking", script, flush=True)
        subprocess.run([sys.executable, "-B", script], cwd=location, check=True)
    print(stamp(), "all Hull sources regenerated identically", flush=True)


if __name__ == "__main__":
    run()
