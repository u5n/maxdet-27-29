#!/usr/bin/env python3
"""Recreate the full square-candidate triangles from the deletion searches.

The much quicker review.py uses the supplied triangles directly.
"""
from pathlib import Path
import subprocess
import tempfile

from verify import Destinations, HERE, exceptional, integral, setup, table


class WithMatrices(Destinations):
    def __init__(self, archive, buckets):
        super().__init__(archive, buckets)
        self.triangles = ["scan\tserial\ttriangle"]

    def test(self, label, k, G):
        outcome = super().test(label, k, G)
        alphabet = {-5: 'x', -1: '0', 3: '1', 7: '2'}
        raw = ''.join(alphabet[G[i][j]] for i in range(27) for j in range(i))
        self.triangles.append(f"{label}\t{self.sizes[label]}\t{raw}")
        return outcome


def main():
    targets = WithMatrices(*setup())
    with tempfile.TemporaryDirectory() as tmp:
        folder = Path(tmp)
        exe = folder / "filter"
        subprocess.run(["g++", "-O3", "-std=c++20", "-Wall", "-Wextra", "-Werror",
                        str(HERE / "frontier.cpp"), "-o", str(exe)], check=True)
        for k in (2, 3, 4, 5):
            integral(exe, folder, k, targets)
    exceptional(targets)
    table("coverage.tsv", targets.out, None)
    table("triangles.tsv", targets.triangles, None)
    assert len(targets.triangles) == 1943
    print("The 1,942 supplied deletion triangles reproduce exactly.")


if __name__ == "__main__":
    main()

