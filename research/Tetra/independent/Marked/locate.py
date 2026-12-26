"""Find a low-rank equality representative and an explicit equivalence.

Input is 29 lines of 29 sign characters. Comment lines beginning with #
are ignored. Use --examples for examples from the Tetra calculations.
"""
from argparse import ArgumentParser
from hashlib import sha256
from itertools import combinations
from math import prod
from pathlib import Path
import ast
import re
import sys

from separate import pair_code, PAIR_IDS
from representative import construct, TRIPLES

HERE=Path(__file__).resolve().parent
I=range(28)
J=range(29)


def digest(vals):
    return sha256(b''.join(sorted(vals))).digest()


def graph(X):
    PAIR_IDS.clear()
    P=[[0]*28 for _ in I]
    for a,b in combinations(I,2):
        P[a][b]=P[b][a]=pair_code(X,a,b)
    data={n:sha256(repr(t).encode('ascii')).digest() for t,n in PAIR_IDS.items()}
    # Exact labels are ordered relative to the base and compared
    # across the two matrices. The digest is only a lookup hint.
    numbers={i:n for n,(_,i) in enumerate(sorted(PAIR_IDS.items()),start=1)}
    h=digest(digest(data[k] for k in row if k) for row in P).hex()
    P=[[numbers.get(k,0) for k in row] for row in P]
    V=[tuple(sorted(row)) for row in P]
    return h,P,V


def index(X):
    codes=[graph(Y)[0] for Y in X]
    assert len(codes)==len(set(codes))==487
    print('\n'.join(codes))


def normalize(A):
    assert len(A)==29 and all(len(row)==29 and all(abs(a)==1 for a in row) for row in A)
    row=[prod(r) for r in A]
    col=[prod(c)*prod(row) for c in zip(*A)]
    return [[A[i][j]*row[i]*col[j] for j in J] for i in J],row,col


def split(A):
    C=list(zip(*A))
    def degree(u):
        return sum(sum(a*b for a,b in zip(u,v))==5 for v in C)
    d=list(map(degree,C))
    groups=[[j for j in J if d[j]==k] for k in (0,3,4)]
    if list(map(len,groups))==[22,4,3]:
        return groups
    return None


def recover(A,groups):
    L,W,T=groups
    D,=[i for i in J if all(A[i][j]<0 for j in W)]
    rows=[i for i in J if i!=D]
    tags=[[A[i][j] for j in W].index(1) for i in rows]
    X=[sum((A[i][j]<0)<<u for u,i in enumerate(rows)) for j in L+T]
    X+=[sum(((t>>b)&1)<<u for u,t in enumerate(tags)) for b in (0,1)]
    X.append(X[-1]^X[-2])
    assert all((x^y).bit_count()==14 for x,y in combinations(X,2))
    return X,rows,D


def label(X,P,V,mark):
    i,j,k=mark
    val=X[i]^X[j]^X[k]
    return [(V[a],tuple(sorted((u[i],u[j],u[k]))),
             abs(28-2*(val^X[a]).bit_count())) for a,u in enumerate(P)]


def lift(X,Y,p):
    def rows(M):
        r=[sum((x>>i&1)<<j for j,x in enumerate(M)) for i in I]
        return [x^((1<<28)-1) if x&1 else x for x in r]
    L=rows(X)
    R={v:i for i,v in enumerate(rows([Y[k] for k in p]))}
    for a in R:
        mask=L[0]^a
        if all((v^mask) in R for v in L):
            return [R[v^mask] for v in L]
    return None


def match(X,P,left,Y,Q,right):
    """Enumerate compatible column bijections until one lifts."""
    domains={i:[j for j in I if left[i]==right[j]] for i in I}
    p=[None]*28
    def weight(Z,a,b,c,d):
        return abs(28-2*(Z[a]^Z[b]^Z[c]^Z[d]).bit_count())
    def go(todo,fixed):
        if not todo:
            return lift(X,Y,p)
        i=min(todo,key=lambda a:len(todo[a]))
        for j in todo[i]:
            p[i]=j
            nexts={}
            for a in todo:
                if a==i:
                    continue
                domain=[b for b in todo[a] if b!=j and P[i][a]==Q[j][b]]
                for c,d in combinations(fixed,2):
                    val=weight(X,i,a,c,d)
                    domain=[b for b in domain if weight(Y,j,b,p[c],p[d])==val]
                    if not domain:
                        break
                if not domain:
                    break
                nexts[a]=domain
            else:
                q=go(nexts,fixed+[i])
                if q is not None:
                    return q
        return None
    return go(domains,[])


def locate(A,catalogue,leaders,hints):
    B,row_sign,col_sign=normalize(A)
    groups=split(B)
    trans=groups is None
    if trans:
        B=list(zip(*B))
        groups=split(B)
    if groups is None:
        raise ValueError("no oriented column partition of sizes 22,4,3")
    X,R,D=recover(B,groups)
    h,P,V=graph(X)
    if h not in hints:
        raise ValueError("no matching Hadamard base")
    a=hints.index(h)
    Y=catalogue[a]
    _,Q,W=graph(Y)
    left=label(X,P,V,(25,26,27))
    key=sorted(left)
    n=leaders[a]
    z=sum(k.bit_count() for k in leaders[:a])
    while n:
        bit=n&-n
        n ^= bit
        mark=TRIPLES[bit.bit_length()-1]
        right=label(Y,Q,W,mark)
        if key==sorted(right):
            q=match(X,P,left,Y,Q,right)
            if q is not None:
                U,kind=construct(Y,mark)
                rows=[None]*29
                rows[D]=28
                for r,u in zip(R,q):
                    rows[r]=u
                columns={v:j for j,v in enumerate(zip(*(U[i] for i in rows)))}
                cols=[columns[v] for v in zip(*B)]
                assert sorted(rows)==sorted(cols)==list(J)
                # Final witness uses the original, unnormalized input.
                for i in J:
                    for j in J:
                        r,s=(j,i) if trans else (i,j)
                        assert A[i][j]*row_sign[i]*col_sign[j]==U[rows[r]][cols[s]]
                print("HT index",z,"base",a,"mark",mark,"transpose",trans,"type",kind)
                print("Row signs",*row_sign)
                print("Column signs",*col_sign)
                print("Row images",*rows)
                print("Column images",*cols)
                return z,trans
        z+=1
    raise ValueError("no signed equivalence found")



def examples():
    top=HERE.parents[1]
    sys.path.insert(0,str(top))
    import witnesses
    for tag,H in [('Williamson',witnesses.williamson()),('Paley',witnesses.paley())]:
        yield tag,witnesses.marked(H,(0,1,2))
    src=(top.parent/'Panel26/Hull/Attain.lean').read_text()
    bits=ast.literal_eval(re.search(r'bits : Bits := (\[.*?\])',src)[1])
    yield 'Panel26.Hull.Attain',[[1-2*((n>>j)&1) for j in J] for n in bits]


def main():
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    p=ArgumentParser(description=__doc__)
    op=p.add_mutually_exclusive_group()
    op.add_argument("--examples",action="store_true")
    op.add_argument("--make-index",action="store_true")
    op.add_argument("--check",action="store_true",help="sample one representative per base")
    op.add_argument("matrix",type=Path,nargs="?")
    args=p.parse_args()
    catalogue=[tuple(map(int,r.split())) for r in (HERE/'columns.txt').read_text().splitlines()]
    if args.make_index:
        index(catalogue)
        return
    hints=(HERE/'index.txt').read_text().splitlines()
    leaders=[int(r,16) for r in (HERE/'leaders.txt').read_text().splitlines()]
    assert len(catalogue)==len(hints)==len(leaders)==487
    if args.check:
        from contextlib import redirect_stdout
        from io import StringIO
        offset=0
        for h,n in enumerate(leaders):
            assert n
            mark=TRIPLES[n.bit_length()-1]
            A,_=construct(catalogue[h],mark)
            mixed=[[(-1)**(i+j+h)*A[(3*j+h)%29][(5*i+h)%29] for j in J] for i in J]
            with redirect_stdout(StringIO()):
                z,trans=locate(mixed,catalogue,leaders,hints)
            offset+=n.bit_count()
            assert z==offset-1 and trans
        print("All",len(leaders),"base lookups passed after signed permutations and transpose")
    elif args.examples:
        for tag,A in examples():
            print(tag)
            z,trans=locate(A,catalogue,leaders,hints)
            mixed=[[(-1)**(i+j)*A[(3*j+1)%29][(5*i+4)%29] for j in J] for i in J]
            print(tag,"after transpose, flips and permutations")
            zz,rev=locate(mixed,catalogue,leaders,hints)
            assert zz==z and rev!=trans
    else:
        lines=args.matrix.read_text().splitlines() if args.matrix else sys.stdin
        A=[[{'+':1,'-':-1}[x] for x in row.strip()]
           for row in lines if row.strip() and not row.lstrip().startswith('#')]
        locate(A,catalogue,leaders,hints)


if __name__=='__main__':
    main()
