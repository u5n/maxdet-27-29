#!/usr/bin/env python3
"""Serial strict compilation and same-kernel replay of the terminal file.

Run in a pinned Lean environment with Upper29.Nodes, Catalogue29.Smaller
and Order29.Panel.Bound already available on LEAN_PATH.
"""
import argparse
import datetime
import hashlib
import os
from pathlib import Path
import resource
import shlex
import subprocess
import sys
import time


HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent


def stamp():
    return datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def run(command, env):
    start = time.monotonic()
    print(stamp(), "$", shlex.join(list(map(str, command))), flush=True)
    p = subprocess.run(command, cwd=ROOT, env=env, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT, encoding="utf8", errors="replace")
    if p.stdout:
        print(p.stdout.rstrip(), flush=True)
    usage = resource.getrusage(resource.RUSAGE_CHILDREN)
    print(stamp(), f"exit={p.returncode} elapsed={time.monotonic()-start:.3f}s",
          f"peak_child_RSS_so_far={usage.ru_maxrss}KiB", flush=True)
    p.check_returncode()
    if "sorryAx" in p.stdout or "ofReduceBool" in p.stdout:
        raise ValueError("unexpected proof dependency")
    return p.stdout


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--dest", type=Path, default=ROOT/".terminal29-build")
    a = parser.parse_args()
    out = a.dest.resolve()
    (out/"Upper29").mkdir(exist_ok=True, parents=True)
    env = os.environ.copy()
    paths = [out] + [Path(x).resolve() for x in env.get("LEAN_PATH", "").split(os.pathsep) if x]
    env["LEAN_PATH"] = os.pathsep.join(str(x) for x in paths)
    env["LEAN_NUM_THREADS"] = "1"
    env.pop("PYTHONOPTIMIZE", None)
    if "version 4.36.0," not in run(["lean","--version"],env):
        raise ValueError("use the pinned Lean version")
    run([sys.executable, "-B", HERE/"generate.py"],env)
    for stem in ("Upper29/Terminal",):
        source = Path(stem).with_suffix(".lean")
        digest = hashlib.sha256((ROOT/source).read_bytes()).hexdigest()
        print(source, "source_SHA256=" + digest, flush=True)
        run(["lean", "-j1", "-DElab.async=false", "-DwarningAsError=true",
             "-o", out/source.with_suffix(".olean"), source],env)
    for mod in ("Upper29.Terminal",):
        log = run(["leanchecker", "--verbose", mod],env)
        if log.strip() != f"replaying {mod}":
            raise ValueError(f"no replay for {mod}")
    print("Strict build and per-module replay passed.", flush=True)


if __name__ == "__main__":
    main()
