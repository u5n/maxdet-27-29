#!/usr/bin/env python3
"""Independently align all 1,062,989 order-29 Lean matrices with the public file.

The comparator reads the actual numeral literals in the Lean sources.  It
derives no certificate from a C++ or Python selection rule.  The only side
information used for reordered rows is a permutation and a global index.
A mismatch or missing row aborts this external check.  The corresponding
mathematical implications are proved separately in Lean.
"""
import ast
from collections import Counter
from datetime import datetime, timezone
import gzip
import hashlib
import math
from pathlib import Path
import re
import tempfile

import numpy as np
from Archive29.verify_inputs import lean_rows, matrix, unpack
from Catalogue29 import panels

HERE = Path(__file__).resolve().parent
N = 1_062_989
TRI = np.tril_indices(29, -1)
SOURCE = HERE.parent / "order29.txt.gz"
REFERENCE = "75729e7c87c2594e5459cdeec1a988f7703280b6bdf441ca69849b227fe2949f"
if not __debug__:
    raise RuntimeError("Run without -O so all comparison assertions are active")


def now():
    return datetime.now(timezone.utc).isoformat(timespec="seconds")


class Comparison:
    def __init__(self, file):
        self.rows = np.memmap(file, mode="w+", shape=(N, 406), dtype=np.int8)
        self.seen = np.zeros(N, dtype=np.bool_)
        self.counts = Counter()
        self.labels = {}

    def push(self, name, index, perm, mat):
        index = np.asarray(index)
        perm = np.asarray(perm)
        k = len(index)
        assert mat.shape == (k, 29, 29) and perm.shape == (k, 29)
        assert np.all((0 <= index) & (index < N)) and len(np.unique(index)) == k
        assert not self.seen[index].any()
        assert (np.sort(perm, axis=1) == np.arange(29)[None, :]).all()
        assert np.all(mat == np.transpose(mat, (0, 2, 1)))
        assert np.all(np.diagonal(mat, axis1=1, axis2=2) == 29)
        assert np.all((-29 <= mat) & (mat <= 29))
        out = np.empty_like(mat)
        out[np.arange(k)[:, None, None], perm[:, :, None], perm[:, None, :]] = mat
        self.rows[index] = out[:, TRI[0], TRI[1]]
        self.seen[index] = True
        self.counts[name] += k

    def check(self):
        assert self.counts == {"Slices": 1_059_191, "Direct": 1_801,
                               "Archive29": 1_994, "Panels": 3}
        assert self.seen.all()
        print(now(), dict(self.counts), "distinct and exhaustive zero-based IDs", flush=True)
        count = 0
        size = 4096
        buf = []
        def compare():
            start = count - len(buf)
            values = np.fromstring(b" ".join(buf).decode("ascii"), dtype=np.int64, sep=" ")
            assert values.size == 406*len(buf)
            values = values.reshape((len(buf), 406))
            expected = self.rows[start:count]
            if not np.array_equal(expected, values):
                row, col = np.argwhere(expected != values)[0]
                raise ValueError(f"Gram mismatch at archive row {start+row}, field {col}")
            buf.clear()
        with gzip.open(SOURCE, "rb") as stream:
            for line in stream:
                raw, tail = line.split(b" ", 1)
                if count in self.labels:
                    assert int(raw) == self.labels[count]**2
                # Each archive record has exactly 406 lower-triangular entries.
                assert len(tail.split()) == 406
                buf.append(tail)
                count += 1
                if len(buf) == size:
                    compare()
        if buf:
            compare()
        assert count == N
        print(now(), "exact agreement", count, "rows,", count*406, "integer entries")
        print(now(), "separate k labels checked where present", len(self.labels))


def imported(path):
    directory = HERE/path/"Data"
    code = (HERE/path/"Data.lean").read_text("utf8")
    files = sorted(directory.glob("*.lean"))
    assert [f.stem for f in files] == re.findall(rf"^import {path}\.Data\.(\w+)$", code, re.M)
    definitions = code.split(":=\n", 1)[1].split("\n\n", 1)[0]
    assert [f.stem for f in files] == [x.strip() for x in definitions.split("++")]
    return files


def add_slices(c):
    align = np.frombuffer(gzip.decompress((HERE/"Slices/alignment.bin.gz").read_bytes()),
                          dtype=[("id", "<u4"), ("perm", "u1", (29,))])
    offset = lane = 0
    for path in imported("Slices"):
        source = path.read_text("utf8")
        fields = re.findall(r"^def (lane\d+) : Slice := ⟨([^⟩]+)⟩$", source, re.M)
        assert re.findall(r"⟨(lane\d+),(lane\d+)_ok⟩", source) == [(x, x) for x, _ in fields]
        for name, literal in fields:
            assert name == f"lane{lane:04}"
            lane += 1
            m, f, w, k, p, q, r, z = ast.literal_eval("("+literal+")")
            assert 0 < f <= m < 29 and w in (0, 1, 3, 5)
            assert len(z) == f and all(len(t) == m for t in z)
            assert 0 < k <= 8192
            def bits(tab):
                assert [len(t) for t in tab] == list(range(m))
                nbytes = (k+7)//8
                b = b"".join(x.to_bytes(nbytes, "little") for row in tab for x in row)
                u = np.frombuffer(b, dtype=np.uint8).reshape((-1, nbytes))
                mask = np.unpackbits(u, bitorder="little", axis=1)
                assert not mask[:, k:].any()
                return mask[:, :k].T.astype(np.int8)
            values = bits(p) + 2*bits(q) - 4*bits(r)
            rows = np.ones((k,29,29),dtype=np.int8)
            i,j = np.tril_indices(m,-1)
            rows[:,i,j] = rows[:,j,i] = 1+4*values
            diag = np.arange(29)
            rows[:,diag,diag] = 29
            at = align[offset:offset+k]
            c.push("Slices", at["id"], at["perm"], rows)
            offset += k
    assert offset == len(align)
    print(now(), lane, "checked slices", offset, "matrices", flush=True)


def add_direct(c):
    rows = iter((HERE/"Direct/alignment.tsv").read_text().splitlines()[1:])
    for path in imported("Direct"):
        text = path.read_text()
        fields = re.findall(r"^def row(\d+) : Row := ⟨([^⟩]+)⟩$", text, re.M)
        assert re.findall(r"⟨row(\d+),valid(\d+)⟩", text) == [(x,x) for x,_ in fields]
        for name, literal in fields:
            data = ast.literal_eval("("+literal.replace("true","True").replace("false","False")+")")
            index, *perm = map(int, next(rows).split())
            assert int(name) == index == data[0] and len(data) == 8
            a = np.array([unpack(3,x,29) for x in data[6]])
            c.push("Direct", [index], [perm], (1+4*a+28*np.eye(29,dtype=int))[None,:,:])
    assert next(rows, None) is None


def add_other(c):
    more = (HERE/"Archive29/ExtraData.lean").read_text("utf8")
    extra = [ast.literal_eval("("+t.replace("false","False").replace("true","True")+")")
             for t in re.findall(r"⟨([^⟩]+)⟩",more)]
    assert len(extra)==6
    for row in [*lean_rows(), *extra]:
        index, root, _, rest, labels, blocks, shift = row[:7]
        q = unpack(5, labels, 29, False)
        mat = np.array(matrix(5,blocks,len(rest)+2))[np.ix_(q,q)]
        mat += shift*np.eye(29,dtype=int)
        c.push("Archive29",[index],[np.arange(29)],mat[None,:,:])
        c.labels[index] = root
    assert (HERE/"Catalogue29/PanelData.lean").read_text("utf8") == panels.write()
    for index, k, g in panels.inputs():
        c.push("Panels",[index],[np.arange(29)],np.array(g)[None,:,:])
        c.labels[index] = k


def main():
    print(now(), "reading Lean literals and the frozen archive", flush=True)
    assert hashlib.sha256(SOURCE.read_bytes()).hexdigest() == REFERENCE
    with tempfile.TemporaryDirectory() as d:
        c = Comparison(Path(d)/"triangles.i8")
        add_slices(c)
        add_direct(c)
        add_other(c)
        c.check()
        del c


if __name__ == "__main__":
    main()
