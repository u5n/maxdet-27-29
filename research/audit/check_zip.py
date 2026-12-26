"""Check the frozen source graph and actual attaining matrices.

Use Python 3.11+ at the project root. Without a path, check the local
sources. With a path, read the source ZIP directly, checking every
manifest entry as well as CRCs. This does not elaborate Lean declarations
or prove any upper bound. It provides a separate integer determinant
calculation for the examples and checks source identity.
"""
import ast
import hashlib
import re
import sys
from pathlib import Path
from zipfile import ZipFile

ROOT = Path(__file__).resolve().parents[2]
PREFIX = 'maxdet-27-29/'
MANIFEST = 'research/DELIVERY.sha256'


def digest(data):
    return hashlib.sha256(data).hexdigest()


def determinant(a):
    """Fraction-free Gaussian elimination with row pivoting."""
    a = [row.copy() for row in a]
    n = len(a)
    prev, sign = 1, 1
    for k in range(n - 1):
        if a[k][k] == 0:
            r = next((i for i in range(k + 1, n) if a[i][k]), None)
            if r is None:
                return 0
            a[k], a[r] = a[r], a[k]
            sign *= -1
        pivot = a[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                q, rem = divmod(pivot * a[i][j] - a[i][k] * a[k][j], prev)
                assert rem == 0
                a[i][j] = q
            a[i][k] = 0
        prev = pivot
    return sign * a[-1][-1]


def sources(read):
    def plan(f):
        entries = {}
        for line in read(f).decode('utf8').splitlines():
            m = re.fullmatch(r'([a-f0-9]{64}) ([\w.]+) <-(.*)', line)
            if m:
                assert m[2] not in entries
                assert all(imp in entries for imp in m[3].split())
                entries[m[2]] = m[1], m[3].split()
        return entries

    current = plan('research/logs/round2/audit/all-modules.log')
    old = plan('research/logs/all-modules.log')
    assert len(current) == 9647 and len(old) == 945
    assert all(current[k] == record for k, record in old.items())
    for name, (h, deps) in current.items():
        base = 'research/'
        if name == 'Closure.Wide27':
            base = 'research/adapted/'
        elif name == 'Exact' or name.startswith('Exact.'):
            base = 'supplements/MaxDetLean/'
        elif name == 'Closure' or name.startswith('Closure.'):
            base = 'supplements/'
        f = base + name.replace('.', '/') + '.lean'
        assert digest(read(f)) == h, f
    print('matching local sources', len(current), 'including unchanged historical sources', len(old))

    basic = read('supplements/MaxDetLean/Exact/Basics.lean').decode('utf8')
    for n, scale in [(27, 198087192576), (29, 320 * 7**12)]:
        bits = re.findall(rf'^def rows{n} : Bits := (\[.*?\])$', basic, re.M)
        assert len(bits) == 1
        rows = ast.literal_eval(bits[0])
        assert len(rows) == n and all(0 <= x < 2**n for x in rows)
        matrix = [[1 - 2 * ((x >> j) & 1) for j in range(n)] for x in rows]
        value = determinant(matrix)
        assert abs(value) == 2**(n - 1) * scale
        assert f'theorem attained{n} : Attained {n} {abs(value)}' in basic
        gram = [[sum(x * y for x, y in zip(a, b)) for a in matrix] for b in matrix]
        assert determinant(gram) == value**2
        print('order', n, 'example determinant', value, 'absolute determinant', abs(value),
              'Gram determinant', value**2)


def archive(path):
    with ZipFile(path) as z:
        def read(k):
            return z.read(PREFIX + k)

        expected = {}
        for line in read(MANIFEST).decode('utf8').splitlines():
            h, name = line.split('  ', 1)
            assert name not in expected and re.fullmatch(r'[a-f0-9]{64}', h)
            expected[name] = h
        assert MANIFEST not in expected
        assert z.namelist() == sorted([PREFIX + k for k in [*expected, MANIFEST]])
        for name, h in expected.items():
            assert digest(read(name)) == h, name
        print('checked ZIP manifest entries and CRCs', len(expected))
        sources(read)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('assertions required')
    if len(sys.argv) == 1:
        sources(lambda f: (ROOT / f).read_bytes())
    elif len(sys.argv) == 2:
        archive(sys.argv[1])
    else:
        sys.exit('usage: python3 -B research/audit/check_zip.py [source.zip]')
