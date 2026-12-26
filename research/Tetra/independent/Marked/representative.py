"""Recover a normalized 29-by-29 representative from a marked triple.

Use --check for first and last representatives of every nonempty
catalogue row, --transpose to choose the other H class of this HT class.
"""
from argparse import ArgumentParser
from collections import Counter
from itertools import combinations
from pathlib import Path

HERE=Path(__file__).resolve().parent
I=range(28)
MASK=(1<<28)-1
TRIPLES=tuple(combinations(I,3))
TOTAL=819510
DET=2**28*315*7**12


def bareiss(X):
    A=[row[:] for row in X]
    n=len(X)
    pivot=sign=1
    for i in range(n-1):
        if not A[i][i]:
            j=next(j for j in range(i+1,n) if A[j][i])
            A[i],A[j]=A[j],A[i]
            sign=-sign
        for j in range(i+1,n):
            for k in range(i+1,n):
                q,r=divmod(A[i][i]*A[j][k]-A[j][i]*A[i][k],pivot)
                assert not r
                A[j][k]=q
        pivot=A[i][i]
    return sign*A[-1][-1]


def construct(X,mark):
    assert len(X)==28 and len(mark)==3
    i,j,k=mark
    t=X[i]^X[j]^X[k]
    light=[]
    heavy=[]
    for u in I:
        if u in mark:
            continue
        y=X[u]^t
        if y.bit_count()<14:
            y^=MASK
        assert y.bit_count() in (16,20)
        (heavy if y.bit_count()==20 else light).append(y)
    assert len(light)==22 and len(heavy)==3
    cells=[0]*4
    for r in I:
        # Two bits determine the third since the signed product is +1.
        a,b,c=[(X[u]^t)>>r&1 for u in mark]
        assert a^b==c
        cells[2*a+b]|=1<<r
    assert all(m.bit_count()==7 for m in cells)
    # The high bit encodes the appended row. Only W is negative on it.
    cols=light+[(MASK^m)|(1<<28) for m in cells]+heavy
    assert len(cols)==29 and all(c.bit_count()%2==0 for c in cols)
    for i,j in combinations(range(29),2):
        assert 29-2*(cols[i]^cols[j]).bit_count()==(5 if 22<=i<26<=j else 1)
    Y=[[1-2*(w>>r&1) for w in cols] for r in range(29)]
    assert all(sum(r)%4==1 for r in Y)
    profiles=Counter((sum(r[:22]),sum(r[22:26]),sum(r[26:])) for r in Y)
    if profiles[(-16,-2,3)]:
        assert profiles=={(-4,-2,-1):21,(2,-2,-3):6,(-16,-2,3):1,(22,-4,3):1}
        kind=21
    else:
        assert profiles=={(-4,-2,-1):18,(2,-2,-3):7,(-10,-2,1):3,(22,-4,3):1}
        kind=10
    assert abs(bareiss(Y))==DET
    return Y,kind


def select(X,selector,index):
    if index<0 or index>=TOTAL:
        raise ValueError(f"index must be in 0..{TOTAL-1}")
    for idx,n in enumerate(selector):
        if index<n.bit_count():
            for _ in range(index):
                n&=n-1
            mark=TRIPLES[(n&-n).bit_length()-1]
            Y,kind=construct(X[idx],mark)
            return Y,kind,idx,mark
        index-=n.bit_count()
    raise AssertionError("short selector table")


def main():
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    p=ArgumentParser(description=__doc__)
    p.add_argument("index",type=int,nargs="?",default=0)
    p.add_argument("--transpose",action="store_true")
    p.add_argument("--check",action="store_true")
    args=p.parse_args()
    X=[tuple(map(int,row.split())) for row in (HERE/'columns.txt').read_text().splitlines()]
    selector=[int(line,16) for line in (HERE/'leaders.txt').read_text().splitlines()]
    assert len(X)==len(selector)==487
    assert sum(n.bit_count() for n in selector)==TOTAL
    if args.check:
        counts=Counter()
        base=0
        for idx,n in enumerate(selector):
            if n:
                for a in sorted({base,base+n.bit_count()-1}):
                    _,kind,h,_=select(X,selector,a)
                    assert h==idx
                    counts[kind]+=1
            base+=n.bit_count()
        print("Boundary representatives with full Bareiss check",sorted(counts.items()))
        print("Absolute determinant",DET)
    else:
        Y,kind,h,mark=select(X,selector,args.index)
        print("# HT index",args.index,"base",h,"ordered column masks indexed by",mark)
        if args.transpose:
            Y=zip(*Y)
        print("# (row,column) types",(24,kind) if args.transpose else (kind,24))
        print("# Absolute determinant",DET)
        for row in Y:
            print(''.join('+' if x>0 else '-' for x in row))


if __name__=='__main__':
    main()
