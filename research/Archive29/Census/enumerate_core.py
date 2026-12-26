"""Exact finite census of sign matrices with the Solomon Gram.

No network, floating point, external solutions or third-party packages
are required. This program is a separate check outside the Lean kernel.
"""
from argparse import ArgumentParser
from collections import Counter
from hashlib import sha256
from itertools import combinations
from pathlib import Path
from time import monotonic

from labels import encode, representatives

HERE = Path(__file__).resolve().parent
N = 18
CORE = range(N)
K = range(29)
SINGLETON = 1 << 28


def bits(x):
    while x:
        t = x & -x
        yield t.bit_length() - 1
        x ^= t


def induced_labels(R):
    """Find which seven-subsets can occur, and recover their labels.

    A 4-bit lane for each of the 10 special points suffices for sums
    over seven columns. Decode the lanes and compare with 3 or 2.
    """
    packed = [sum(1 << (4*b) for b in bits(x)) for x in R]
    shift = sum((3 if b < 4 else 2) << (4*b) for b in range(10))
    keep = sum(1 << (4*b) for b in range(10))
    for subset in combinations(CORE, 7):
        raw = sum(packed[i] for i in subset)
        y = raw - shift
        if y < 0 or y & ~keep:
            continue
        tag = sum(1 << (i//4) for i in bits(y))
        assert (tag & 15).bit_count() == 2
        assert (tag & 112).bit_count() == (tag & 896).bit_count() == 1
        assert all(((raw >> (4*b)) & 15) == (3 if b < 4 else 2) + ((tag >> b) & 1)
                   for b in range(10))
        yield sum(1 << j for j in subset), tag


def cliques(R):
    """Find every admissible clique by choosing two rows in each cell.

    The group chosen next is determined by the smallest surviving pool.
    Different cells are disjoint. Deciding in this order loses no solution.
    The C++ check does not use cell quotas or row-label distinctness.
    """
    options = list(induced_labels(R))
    tags = dict(options)
    masks = [m for m, _ in options]
    n = len(options)
    adjacent = [0] * n
    pool = [0] * 9
    for i, (m, p) in enumerate(options):
        c, d = (p & 112).bit_length()-5, (p & 896).bit_length()-8
        pool[3*c+d] |= 1 << i
        for j in range(i):
            k, q = options[j]
            if p != q and (m & k).bit_count() + (p & q).bit_count() == 4:
                adjacent[i] |= 1 << j
                adjacent[j] |= 1 << i

    def descend(groups, chosen):
        if not groups:
            key = tuple(sorted(chosen))
            assert key not in solutions
            solutions.add(key)
            return
        pool = min(groups, key=int.bit_count)
        others = [s for s in groups if s != pool]
        assert len(others)+1 == len(groups)
        while pool:
            bit = pool & -pool
            pool ^= bit
            i = bit.bit_length()-1
            for j in bits(pool & adjacent[i]):
                both = adjacent[i] & adjacent[j]
                next_groups = [s & both for s in others]
                if all(s.bit_count() >= 2 for s in next_groups):
                    descend(next_groups, chosen + (masks[i], masks[j]))

    solutions = set()
    descend(pool, ())
    return solutions, tags


def mapped(mask, permutation):
    return sum(1 << permutation[i] for i in bits(mask))


def quotient(solutions, permutations):
    """Partition all fixed-label solutions under the label stabilizer."""
    remaining = solutions.copy()
    summary = {}
    for key in sorted(solutions):
        if key not in remaining:
            continue
        orbit = {tuple(sorted(mapped(x, p) for x in key)) for p in permutations}
        assert orbit <= remaining and min(orbit) == key
        remaining -= orbit
        s, rem = divmod(len(permutations), len(orbit))
        assert rem == 0
        # The same stabilizer size holds at every point of this orbit.
        summary[key] = s
    assert not remaining
    assert sum(len(permutations)//s for s in summary.values()) == len(solutions)
    return summary


def transpose(rows):
    return tuple(sum(1 << i for i, m in enumerate(rows) if m >> j & 1)
                 for j in range(len(rows)))


def align(P, opposite, transport):
    """Align a label set with a representative and minimize."""
    mapped_solutions = []
    for idx, t in transport[tuple(sorted(P))]:
        sigma = [t.index(v) for v in P]
        mapped_solutions.append((idx, tuple(sorted(mapped(m, sigma) for m in opposite))))
    return min(mapped_solutions)


def matrix(R, P, core_rows):
    """Positive-entry masks in row order A, B, C, D, E."""
    rows = [m | (p << 18) for m, p in zip(core_rows, P)]
    for b in range(10):
        block = 15 if b < 4 else 112 if b < 7 else 896
        core = sum(1 << j for j, tag in enumerate(R) if tag >> b & 1)
        rows.append(core | ((block ^ (1 << b)) << 18) | SINGLETON)
    rows.append(2047 << 18)
    return tuple(rows)


def solomon(i, j):
    if i == j:
        return 29
    a, b = sorted((i, j))
    if 18 <= a < 22 and b == 28:
        return -3
    if 22 <= a < 25 <= b < 28:
        return 5
    return 1


TARGET = tuple(tuple(solomon(i, j) for j in K) for i in K)


def verify(Y):
    """Require both Grams to be exactly the prescribed 29 by 29 matrix."""
    for M in (Y, transpose(Y)):
        assert len(M) == 29
        assert all(0 <= v < 1 << 29 for v in M)
        for row, want in zip(M, TARGET):
            assert tuple(29-2*(row ^ r).bit_count() for r in M) == want


def write_or_compare(path, data, write):
    raw = data.encode("ascii")
    if write:
        path.write_bytes(raw)
    elif path.read_bytes() != raw:
        raise RuntimeError(f"{path.name} changed")
    print(path.name, "SHA256", sha256(raw).hexdigest(), flush=True)


def main():
    if not __debug__:
        raise RuntimeError("Do not disable assertions")
    p = ArgumentParser(description=__doc__)
    p.add_argument("--write", action="store_true", help="replace the three generated text files")
    p.add_argument("--dump-core", type=Path, help="optional complete 31,930-row transcript")
    a = p.parse_args()
    start = monotonic()
    Rlist, groups, transports = representatives()
    print("Label sets", len(transports), "label orbits", len(Rlist), flush=True)
    records, duals, reflections = {}, {}, {}
    total = 0
    lines, transcript = [], []
    for i, (R, group) in enumerate(zip(Rlist, groups)):
        all_rows, tags = cliques(R)
        total += len(all_rows)
        if a.dump_core:
            for v in sorted(all_rows):
                transcript.append(" ".join(map(str, (i, *v))) + "\n")
        reps = quotient(all_rows, group)
        for v, order in reps.items():
            P = [tags[x] for x in v]
            assert len(set(P)) == N
            key = i, v
            records[key] = order
            duals[key] = align(P, transpose(v), transports)
            reflected_labels = tuple(x ^ 15 for x in R)
            reflections[key] = align(reflected_labels, v, transports)
            verify(matrix(R, P, v))
            verify(matrix(reflected_labels, tuple(x ^ 15 for x in P), v))
        stats = (i, encode(R), len(group), len(tags), len(all_rows), len(reps))
        lines.append(" ".join(map(str, stats)) + "\n")
        print(*stats, flush=True)
    ids = {v: i for i, v in enumerate(sorted(records))}
    classes, reflected = [], []
    orbits = set()
    fixed = 0
    for k, n in sorted(ids.items(), key=lambda t: t[1]):
        d = duals[k]
        assert duals[d] == k and records[d] == records[k]
        fixed += k == d
        r = reflections[k]
        assert reflections[r] == k and records[r] == records[k]
        assert reflections[d] == duals[r]
        reflected.append(f"{n} {ids[r]}\n")
        orbits.add(frozenset({k, d, r, reflections[d]}))
        classes.append(" ".join(map(str, (n, k[0], records[k], ids[d], *k[1]))) + "\n")
    print("Fixed-label cliques", total)
    print("Stabilizer orders and H-class counts", sorted(Counter(records.values()).items()))
    print("H", len(records), "self-dual H", fixed, "HT", (len(records)+fixed)//2)
    assert (total, len(records), fixed) == (31930, 4918, 336)
    fixed_r = sum(reflections[x] == x for x in records)
    fixed_dr = sum(reflections[x] == duals[x] for x in records)
    print("Fixed by reflection", fixed_r, "by transpose-reflection", fixed_dr)
    print("Reflection orbits", (len(records)+fixed_r)//2, "both operations", len(orbits))
    print("Orbit size counts", sorted(Counter(map(len, orbits)).items()))
    assert len(records)+fixed+fixed_r+fixed_dr == 4*len(orbits)
    assert (fixed_r, fixed_dr, len(orbits)) == (54, 232, 1385)
    write_or_compare(HERE/"reflection.txt", "".join(reflected), a.write)
    write_or_compare(HERE/"labels.txt", "".join(lines), a.write)
    write_or_compare(HERE/"classes.txt", "".join(classes), a.write)
    if a.dump_core:
        a.dump_core.write_bytes("".join(transcript).encode("ascii"))
    print("External census completed in", round(monotonic()-start, 3), "seconds")


if __name__ == "__main__":
    main()
