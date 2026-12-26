"""Reorient and reorder the McKay order-28 Hadamard data.

The source is a file containing 487 lines of 28 hexadecimal row words,
where a set bit means +1. The present table stores negative-column
masks rather than the source rows. See README.md for provenance.
"""
from pathlib import Path
from hashlib import sha256
from itertools import combinations
from argparse import ArgumentParser

HERE=Path(__file__).resolve().parent
N=28
MASK=(1<<N)-1
SOURCE='7a3b65e797cf9248b11407f38f82fdbbf20b4689e20f73e0b4865855d6ce7562'


def source_rows(data):
    fields=[line.split() for line in data.splitlines() if line.split()]
    assert len(fields)==487 and all(len(r)==N for r in fields)
    norm=''.join(' '.join(r)+'\n' for r in fields)
    assert sha256(norm.encode('ascii')).hexdigest()==SOURCE
    return [[int(s,16) for s in row] for row in fields]


def reduce(rows):
    # Read one column of the input at a time from bit 0 to bit 27.
    # Reverse a column when its first entry is negative. Reverse
    # resulting rows with negative entries in column 0, then sort.
    flips=[(rows[i]^rows[0])&1 for i in range(N)]
    y=sorted((r^rows[0])^(MASK if f else 0) for r,f in zip(rows,flips))
    return sorted(sum(((a>>j)&1)<<i for i,a in enumerate(y)) for j in range(N))


def validate(columns):
    assert len(columns)==487
    for row in columns:
        assert len(row)==N and row==sorted(row)
        assert row[0]==0 and all(0<=x<=MASK and not x&1 for x in row)
        assert all((a^b).bit_count()==14 for a,b in combinations(row,2))
    print("Orthogonality checked on",len(columns),"order-28 matrices")


def main():
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    p=ArgumentParser(description=__doc__)
    p.add_argument('--source',type=Path,help='local copy of had28.txt from McKay')
    p.add_argument('--write',action='store_true',help='replace the oriented table')
    args=p.parse_args()
    dest=HERE/'columns.txt'
    if args.source:
        rows=source_rows(args.source.read_text(encoding='ascii'))
        cols=list(map(reduce,rows))
        generated=''.join(' '.join(map(str,row))+'\n' for row in cols).encode('ascii')
        if args.write:
            dest.write_bytes(generated)
        assert dest.read_bytes()==generated
        print("Source comparison passed",SOURCE)
    elif args.write:
        p.error("--write requires --source")
    validate([list(map(int,line.split())) for line in dest.read_text().splitlines()])
    print("Normalized column data SHA-256",sha256(dest.read_bytes()).hexdigest())


if __name__=='__main__':
    main()
