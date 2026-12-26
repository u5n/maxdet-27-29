#!/usr/bin/env python3
"""Inspect Lean 4.36.0's exported axiom tables on local 64-bit Linux builds.

This is a read-only cross-check of the recorded dependencies. It does not
import, evaluate or replay any proof. Use the pinned kernel and Lean's own
#print axioms commands as authoritative checks. No theorem uses this script.

The on-disk layout here is specific to the pinned build. The relevant
Lean sources are Lean/Environment.lean (ModuleData, computeExtEntries,
mkModuleData), Lean/Util/CollectAxioms.lean (exportedAxiomsExt and its
exportEntriesFnEx), and the object layout in include/lean/lean.h.
"""
import argparse
from collections import Counter
from hashlib import sha256
from pathlib import Path
import re
from struct import unpack_from

MAGIC = b"olean\x02\x014.36.0"
REVISION = b"611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"
EXT = ("_private", "Lean", "Util", "CollectAxioms", 0, "Lean", "exportedAxiomsExt")
ALLOWED = {("propext",), ("Classical", "choice"), ("Quot", "sound")}


def require(condition, detail):
    if not condition:
        raise ValueError(detail)


def show(name):
    return ".".join(map(str, name))


class Module:
    """Decode just the root ModuleData fields and arrays of names."""

    def __init__(self, data):
        self.data = data
        require(data[:40].rstrip(b"\0") == MAGIC and data[40:80] == REVISION,
                "unexpected olean header, platform, or Lean revision")
        self.base, self.root = unpack_from("<QQ", data, 80)
        self.cache = {1: ()}
        self.check(self.root, 0, 5)

    def offset(self, ptr, count=8):
        start = ptr - self.base
        require(96 <= start and start % 8 == 0 and start+count <= len(self.data),
                "compacted-region pointer outside file")
        return start

    def check(self, ptr, tag, fields=None):
        start = self.offset(ptr)
        require(self.data[start+7] == tag, "unexpected object tag")
        if fields is not None:
            require(self.data[start+6] == fields, "unexpected pointer field count")
            self.offset(ptr, 8*(fields+1))

    def field(self, ptr, idx):
        return unpack_from("<Q", self.data, self.offset(ptr+8*(1+idx)))[0]

    def array(self, ptr):
        self.check(ptr, 246)
        n, cap = self.field(ptr, 0), self.field(ptr, 1)
        require(n <= cap, "bad array size")
        start = self.offset(ptr, 24+8*n)
        return unpack_from("<" + str(n) + "Q", self.data, start+24)

    def component(self, ptr):
        self.check(ptr, 249)
        size = self.field(ptr, 0)
        start = self.offset(ptr, 32+size)
        require(size > 0 and self.data[start+31+size] == 0, "bad string length")
        return self.data[start+32:start+31+size].decode("utf-8")

    def name(self, ptr):
        if ptr in self.cache:
            return self.cache[ptr]
        tag = self.data[self.offset(ptr)+7]
        require(tag in (1, 2), "unexpected name tag")
        self.check(ptr, tag, 2)
        parent = self.name(self.field(ptr, 0))
        arg = self.field(ptr, 1)
        if tag == 1:
            last = self.component(arg)
        else:
            require(arg % 2 == 1, "non-small numeral in a name")
            last = arg >> 1
        self.cache[ptr] = parent + (last,)
        return self.cache[ptr]

    def dependencies(self):
        # The five pointer fields of ModuleData are imports, constNames,
        # constants, extraConstNames and entries. The scalar isModule flag
        # is stored separately by Lean.
        names = [self.name(p) for p in self.array(self.field(self.root, 1))]
        constants = self.array(self.field(self.root, 2))
        require(len(names) == len(constants) == len(set(names)), "bad constant table")
        entries = self.array(self.field(self.root, 4))
        found = False
        result = {}
        for entry in entries:
            self.check(entry, 0, 2)
            if self.name(self.field(entry, 0)) != EXT:
                continue
            require(not found, "duplicated axiom extension")
            found = True
            for pair in self.array(self.field(entry, 1)):
                self.check(pair, 0, 2)
                key = self.name(self.field(pair, 0))
                require(key not in result, "duplicate axiom lookup key")
                axes = tuple(self.name(p) for p in self.array(self.field(pair, 1)))
                require(len(set(axes)) == len(axes), "duplicate axiom in one dependency list")
                require(set(axes) <= ALLOWED, (show(key), "unexpected axiom", axes))
                result[key] = axes
        require(set(result) <= set(names), "exported key absent from local constants")
        # Lean emits entries for the exporting view of a module. Some private
        # auxiliaries are deliberately omitted, e.g. sparseCasesOn helpers.
        absent = set(names) - set(result)
        require(all(name and name[0] == "_private" for name in absent),
                ("unrecorded non-private declarations", sorted(map(show, absent))))
        return result, sorted(map(show, absent))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("objects", nargs="+", type=Path, help="files or directories of research .olean files")
    parser.add_argument("--modules", type=Path, help="relative to a single object root, one module per line")
    parser.add_argument("--print-all", action="store_true", help="print dependencies for every declaration")
    parser.add_argument("--select", nargs="+", default=[], help="fully qualified names to print and require")
    parser.add_argument("--compare", type=Path, help="compare to #print axioms output for this group")
    opt = parser.parse_args()
    files = set()
    patterns = opt.objects
    if opt.modules:
        require(len(patterns) == 1 and patterns[0].is_dir(), "use one object root with --modules")
        patterns = [patterns[0]/Path(*m.split(".")).with_suffix(".olean")
                    for m in opt.modules.read_text().split()]
        require(patterns and len(patterns) == len(set(patterns)), "empty or duplicate module list")
    for path in patterns:
        group = set(path.rglob("*.olean")) if path.is_dir() else {path}
        require(group, "no .olean objects found under " + str(path))
        files.update(group)
    requested = set(opt.select)
    expected = {}
    if opt.compare:
        text = opt.compare.read_text()
        for name, axes in re.findall(r"'([^'\n]+)' depends on axioms: \[([^\]]*)\]", text):
            expected[name] = set(axes.split(", ")) if axes else set()
        for name in re.findall(r"'([^'\n]+)' does not depend on any axioms", text):
            expected[name] = set()
        require(expected, "no #print axioms records found")
        requested.update(expected)
    seen = set()
    summary = Counter()
    private = 0
    print("Lean 4.36.0 exportedAxiomsExt, read-only object metadata check")
    print("No new kernel replay or elaboration is performed here.")
    for path in sorted(files):
        data = path.read_bytes()
        try:
            table, absent = Module(data).dependencies()
        except Exception:
            print("failed", path)
            raise
        print(path.parent.name+"/"+path.name, "sha256="+sha256(data).hexdigest(), "entries="+str(len(table)))
        private += len(absent)
        for name in absent:
            print("  private, no separate export", name)
        for key, axes in table.items():
            label = show(key)
            summary[tuple(sorted(map(show, axes)))] += 1
            if opt.print_all or label in requested:
                print("  ", label, list(map(show, axes)))
            if label in requested:
                require(label not in seen, ("ambiguous name", label))
                seen.add(label)
            if label in expected:
                require(set(map(show, axes)) == expected[label], ("disagreement", label))
    require(seen == requested, ("missing names", requested-seen))
    print("objects", len(files), "table entries", sum(summary.values()))
    print("private constants with no separate entry", private)
    print("selected", len(opt.select), "compared to #print axioms", len(expected))
    for axes, count in sorted(summary.items()):
        print(list(axes), count)
    print("Every recorded dependency belongs to the three standard axioms.")


if __name__ == "__main__":
    main()
