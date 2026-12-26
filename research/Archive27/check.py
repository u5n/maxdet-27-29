#!/usr/bin/env python3
"""Serial Lean build and/or separate per-module kernel replay on Linux.

Run from a Lean 4.36.0 environment where Exact.Pair and its dependencies
are already built on LEAN_PATH.  Invoke with --build --replay to do both.
The replay uses the same trusted Lean kernel as the elaboration pass.
"""
import argparse
import datetime
import hashlib
import importlib.util
import os
from pathlib import Path
import resource
import shlex
import subprocess
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
DATA = ["Kernel"] + [f"Data.P{i:03}" for i in range(81)] + ["Database"]
THEORY = ("Grid Mask Pack Polynomial Profiles Matrix Witness Catalogue Main Extra "
          "Contrast Signatures Opposite Compression Corner Incidence "
          "Matching Graph Shapes Blocks Star Leaders Probe Residue NoStar "
          "Distinct Switch ReflectionTest Seed Marked Deviation Five Twin Refinement "
          "Paths Classification Entries Frequency LineClasses Transpose").split()


def stamp():
    return datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def run(command, env):
    start = time.monotonic()
    print(stamp(), "$", shlex.join(list(map(str, command))), flush=True)
    job = subprocess.run(command, cwd=ROOT, env=env, stdout=subprocess.PIPE,
                         stderr=subprocess.STDOUT, encoding="utf8", errors="replace")
    log = job.stdout.strip()
    if log:
        print(log, flush=True)
    usage = resource.getrusage(resource.RUSAGE_CHILDREN)
    print(stamp(), f"exit={job.returncode} elapsed={time.monotonic()-start:.3f}s",
          f"peak_child_RSS_so_far={usage.ru_maxrss}KiB", flush=True)
    job.check_returncode()
    return log


def targeted_replay(mod, env):
    """The pinned upstream wrapper loads LeanChecker.replayFromImports.

    The command-line driver's module argument also matches descendants.
    Calling the single-module wrapper ensures predictable memory usage.
    """
    source = ROOT.parent / "supplements/Closure/check.py"
    spec = importlib.util.spec_from_file_location("archive_replay", source)
    driver = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(driver)
    start = time.monotonic()
    print(stamp(), f"Closure/check.py replay([{mod!r}], jobs=1)", flush=True)
    driver.env = env
    driver.replay([mod], jobs=1)
    usage = resource.getrusage(resource.RUSAGE_CHILDREN)
    print(stamp(), f"replay exit=0 elapsed={time.monotonic()-start:.3f}s",
          f"peak_child_RSS_so_far={usage.ru_maxrss}KiB", flush=True)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--build", action="store_true")
    p.add_argument("--replay", action="store_true")
    p.add_argument("--bridge", action="store_true",
                   help="also check ClusterBridge, which imports Order27.ClusteredOptimum")
    p.add_argument("--part", choices=("all", "data", "theory"), default="all")
    p.add_argument("--dest", type=Path, default=ROOT / ".archive27-build")
    p.add_argument("--from-module", help="optional resume point such as Data.P029")
    p.add_argument("--pause-file", type=Path,
                   help="pause before launching a process while this path exists")
    a = p.parse_args()
    if not (a.build or a.replay):
        p.error("choose --build, --replay or both")
    mods = DATA + THEORY if a.part == "all" else DATA if a.part == "data" else THEORY
    if a.bridge and a.part != "data":
        mods = mods + ["ClusterBridge"]
    if a.from_module:
        mods = mods[mods.index(a.from_module):]
    out = a.dest.resolve()
    out.mkdir(parents=True, exist_ok=True)
    env = os.environ.copy()
    paths = [out] + [Path(x).resolve() for x in env.get("LEAN_PATH", "").split(os.pathsep) if x]
    env["LEAN_PATH"] = os.pathsep.join(str(x) for x in paths)
    env["LEAN_NUM_THREADS"] = "1"
    print("Working directory", ROOT, flush=True)
    version = run(["lean", "--version"], env)
    if "version 4.36.0," not in version:
        raise ValueError(version)
    for stage, active in [("build", a.build), ("replay", a.replay)]:
        if not active:
            continue
        start = time.monotonic()
        for name in mods:
            while a.pause_file and a.pause_file.exists():
                time.sleep(5)
            mod = "Archive27." + name
            src = Path(*mod.split(".")).with_suffix(".lean")
            digest = hashlib.sha256((ROOT / src).read_bytes()).hexdigest()
            print(stage, mod, "source_SHA256=" + digest, flush=True)
            obj = out / src.with_suffix(".olean")
            if stage == "build":
                obj.parent.mkdir(parents=True, exist_ok=True)
                log = run(["lean", "-j1", "-DElab.async=false", "-DwarningAsError=true",
                           "-o", obj, src], env)
                if "sorryAx" in log or "ofReduceBool" in log:
                    raise ValueError("unexpected proof dependency")
            else:
                if not obj.exists():
                    raise FileNotFoundError(obj)
                targeted_replay(mod, env)
        print(stamp(), f"{stage} passed {len(mods)} modules in {time.monotonic()-start:.3f}s",
              flush=True)


if __name__ == "__main__":
    main()
