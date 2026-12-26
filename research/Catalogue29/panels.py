"""Generate the three direct applications of the 27-row theorem."""
from pathlib import Path
from fractions import Fraction
import gzip
import math

BASE = Path(__file__).resolve().parent
IDS = (866671, 866757, 866859)


def lower(g):
    n = len(g)
    left, upper = [], []
    for i, row in enumerate(g):
        b = list(map(Fraction, row))
        a = [Fraction(0) for _ in range(i)] + [Fraction(1)]
        for j in range(i):
            u = b[j] / upper[j][j]
            for l, x in enumerate(upper[j]):
                b[l] -= u*x
            for l, x in enumerate(left[j]):
                a[l] -= u*x
        d = math.lcm(*(x.denominator for x in a))
        left.append([int(x*d) for x in a])
        upper.append([int(x*d) for x in b])
    return left


def inputs():
    with gzip.open(BASE.parents[1]/"order29.txt.gz", "rt") as f:
        for index, row in enumerate(f):
            if index not in IDS:
                continue
            data = iter(map(int, row.split()))
            d = next(data)
            k = math.isqrt(d)
            if k*k != d or k <= 4429211904320:
                raise ValueError("determinant label")
            g = [[29]*29 for _ in range(29)]
            for i in range(29):
                for j in range(i):
                    g[i][j] = g[j][i] = next(data)
                    if i < 27 and g[i][j] != 1:
                        raise ValueError("panel")
            yield index, k, g
            if index == max(IDS):
                break


def write():
    text = "import Closure.Certificate\nnamespace Catalogue29.Panels\nopen Exact.Quadratic\n\n"
    names = []
    for i,k,g in inputs():
        text += f"def i{i} : Input := ⟨{g!r},\n    {lower(g)!r},0,[],[],[],[],0⟩\n\n"
        names.append(f"({i},{k},i{i})")
    text += "def cases : List (ℕ × ℕ × Input) :=\n  ["+",\n   ".join(names)+"]\n"
    text += "\nend Catalogue29.Panels\n"
    return text


if __name__ == "__main__":
    (BASE/"PanelData.lean").write_text(write(), encoding="utf8")
