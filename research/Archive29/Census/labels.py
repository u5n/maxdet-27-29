"""Enumerate the allowed labels of the eighteen columns of the core.

A label is a 10-bit integer. Bits 0 to 3 name two points in B, bits
4 to 6 one point in C, and bits 7 to 9 one point in D. A cell is the
pair (c,d). It contains two labels. Encode the B parts of these labels
as two digits in {0,...,5} using EDGES, in increasing order.
"""
from collections import Counter
from itertools import combinations_with_replacement, permutations, product

EDGES = tuple(a for a in range(16) if a.bit_count() == 2)
PAIRS = tuple(combinations_with_replacement(range(6), 2))
S3 = tuple(permutations(range(3)))
S4 = tuple(permutations(range(4)))
ACT = tuple(tuple(EDGES.index(sum(1 << p[i] for i in range(4) if a >> i & 1))
                  for a in EDGES) for p in S4)
GROUP = tuple(product(ACT, S3, S3, (False, True)))


def cell_degree(pair):
    """Incidences at each point of B, counting both labels of a cell."""
    return tuple(sum((EDGES[k] >> b) & 1 for k in pair) for b in range(4))


def rows():
    """Each fixed point in C has degree three with each point of B."""
    degrees = {pair: cell_degree(pair) for pair in PAIRS}
    for row in product(PAIRS, repeat=3):
        table = tuple(degrees[pair] for pair in row)
        if all(sum(col) == 3 for col in zip(*table)):
            values = tuple(e for cell in row for e in cell)
            edge_count = tuple(values.count(e) for e in range(6))
            key = tuple(z for counts in table for z in counts) + edge_count
            yield key, "".join(map(str, values))


def tables():
    """Impose B versus D incidences and multiplicity three for each edge.

    The last row is indexed by its required margins. Equal rows are
    allowed. Put the three rows in sorted order by a permutation of C.
    """
    layers = sorted(rows(), key=lambda item: item[1])
    lookup = {}
    for key, text in layers:
        lookup.setdefault(key, []).append(text)
    for i, (a, u) in enumerate(layers):
        for b, v in layers[i:]:
            target = tuple(3 - x - y for x, y in zip(a, b))
            for w in lookup.get(target, ()):
                if v <= w:
                    yield u + v + w


def transform(word, elem):
    """Pull back the C and D coordinates and push forward the B part."""
    edge, c, d, flip = elem
    def block(i, j):
        k = 2 * (3 * j + i if flip else 3 * i + j)
        a, b = edge[int(word[k])], edge[int(word[k+1])]
        return str(min(a, b)) + str(max(a, b))
    return "".join(block(i, j) for i in c for j in d)


def labels(word):
    return tuple(EDGES[int(e)] | 16 << (k // 6) | 128 << (k // 2 % 3)
                 for k, e in enumerate(word))


def image(label, elem):
    edge, c, d, flip = elem
    i = (label & 112).bit_length() - 5
    j = (label & 896).bit_length() - 8
    if flip:
        i, j = j, i
    return EDGES[edge[EDGES.index(label & 15)]] | 16 << c.index(i) | 128 << d.index(j)


def representatives():
    """Return the 20 orbit minima, their stabilizers and a transport map.

    Given any legal ordered list of labels, look up its sorted version in
    transports. Each stored permutation of the target labels aligns the
    given set to the indicated representative. No graph library is used.
    """
    pool = set(tables())
    assert len(GROUP) == 1728 and len(pool) == 1336
    # Repeated labels were allowed during generation.
    assert all(len(set(labels(word))) == 18 for word in pool)
    reps, stabilizers, transports = [], [], {}
    while pool:
        word = min(pool)
        values = labels(word)
        index = len(reps)
        reps.append(values)
        orbit, aut = set(), []
        for g in GROUP:
            dest = transform(word, g)
            orbit.add(dest)
            t = tuple(image(a, g) for a in values)
            key = tuple(sorted(t))
            assert key == tuple(sorted(labels(dest)))
            assert key not in transports or transports[key][0][0] == index
            transports.setdefault(key, []).append((index, t))
            if dest == word:
                aut.append(tuple(values.index(y) for y in t))
        assert min(orbit) == word
        assert len(orbit) * len(aut) == len(GROUP)
        stabilizers.append(tuple(aut))
        pool.difference_update(orbit)
    assert len(reps) == 20
    return reps, stabilizers, transports


def encode(values):
    """Recover the nine cells of a label multiset."""
    cells = [[] for _ in range(9)]
    for tag in values:
        c = (tag & 112).bit_length() - 5
        d = (tag & 896).bit_length() - 8
        cells[3*c+d].append(EDGES.index(tag & 15))
    assert all(len(cell) == 2 for cell in cells)
    return "".join(str(e) for cell in cells for e in sorted(cell))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Do not disable assertions")
    groups, auts, trans = representatives()
    print("Ordered C-row triples modulo permutations of C", len(set(tables())))
    print("Unsorted legal label sets", len(trans))
    for i, (R, group) in enumerate(zip(groups, auts)):
        print(i, encode(R), len(group))
    print("Stabilizer distribution", sorted(Counter(map(len, auts)).items()))
