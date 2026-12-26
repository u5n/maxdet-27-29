"""Prepare proposed sign matrices for the H-class lower bound.

The external census supplies witnesses. Export the final integer
array and sorted keys as numeric literals for an independent check
of both Grams, normalization, the matched boundary and a strict ordering.
"""
from argparse import ArgumentParser
from pathlib import Path
from hashlib import sha256
import sys
HERE=Path(__file__).resolve().parent
SOURCE=HERE.parent / "Census"
sys.path.insert(0,str(SOURCE))
from labels import labels, S3, S4
from enumerate_core import matrix, mapped
from itertools import product
from functools import lru_cache

A=range(18)
S=range(10)
GROUP=tuple(tuple(p)+tuple(4+i+3*d for i in q)+tuple(7+i-3*d for i in r)
            for p,q,r,d in product(S4,S3,S3,range(2)))
POLARITIES=tuple(p for p in GROUP if all(p[p[i]]==i for i in S))


def inverse(p):
    return tuple(p.index(i) for i in range(len(p)))


@lru_cache(None)
def conjugate(t):
    return min((tuple(w.index(t[w[k]]) for k in S),w) for w in GROUP)


@lru_cache(None)
def induced(t):
    return {x:mapped(x,t) for x in range(1024) if (x&15).bit_count()==2
            and (x&112).bit_count()==1 and (x&896).bit_count()==1}


def extend(p,w):
    return tuple(p)+tuple(18+k for k in w)+(28,)


def orient(X,p,r,m):
    """Choose a symmetric ordering, then restore the matched boundary.

    Ordinary row and column indices need no further change after this
    step. Conjugate the special permutation to a standard cycle pattern.
    """
    for t in POLARITIES:
        u=induced(t)
        if any(u[b] not in r for b in p):
            continue
        b=tuple(r.index(u[tag]) for tag in p)
        if any((m[i]>>b[j] ^ m[j]>>b[i])&1 for i in A for j in range(i)):
            continue
        s,w=conjugate(t)
        sigma=extend(A,s)
        Y=tuple(mapped(X[i],inverse(extend(b,w))) for i in extend(A,w))
        assert all(((Y[i]>>sigma[j])^(Y[j]>>sigma[i]))&1==0
                   for i in range(29) for j in range(i))
        return Y,sigma
    raise RuntimeError("missing symmetric realization")


def prepare():
    data=[labels(line.split()[1]) for line in (SOURCE/"labels.txt").read_text().splitlines()]
    for line in (SOURCE/"classes.txt").read_text().splitlines():
        n,i,aut,dual,*m=map(int,line.split())
        r=data[i]
        v=[sum(1<<j for j in A if r[j]>>b & 1) for b in S]
        p=[sum(((u&v[b]).bit_count()-(3 if b<4 else 2))<<b for b in S) for u in m]
        assert all(0<=t<1024 and t.bit_count()==4 for t in p)
        u=[sum(1<<i for i in A if p[i]>>b & 1) for b in S]
        colors=[[((x&y)&15).bit_count()*3+((x&y)>>4).bit_count()+9*((m[i]>>j)&1)
                 for j,y in enumerate(r)] for i,x in enumerate(p)]
        def board(t,flip):
            return [sum(((t>>(colors[j][i] if flip else colors[i][j]))&1)<<j for j in A)
                    for i in A]
        def apply(a,x):
            return sum(((z&x).bit_count()%2)<<i for i,z in enumerate(a))
        a,b,c,d=(board(t,i%2) for i,t in enumerate([140361,122209,110220,14444]))
        def key(k):
            y=apply(a,v[k])
            z=apply(b,u[k])
            return (y.bit_count() + 32*z.bit_count() + 1024*apply(c,z^v[k]).bit_count() +
                    32768*apply(d,y^u[k]).bit_count())
        order=tuple(sorted((key(k) for k in S),reverse=True))
        a,b,c,d=(board(t,(i+1)%2) for i,t in enumerate([140361,122209,110220,14444]))
        u,v=v,u
        dual_order=tuple(sorted((key(k) for k in S),reverse=True))
        X=matrix(r,p,m)
        assert (n==dual)==(order==dual_order)
        if n==dual:
            X,perm=orient(X,p,r,m)
        else:
            perm=None
        yield order,n,X,dual_order,perm


def main():
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    parser=ArgumentParser(description=__doc__)
    parser.add_argument("--write",action="store_true")
    parser.add_argument("--out",type=Path,default=HERE)
    args=parser.parse_args()
    values=sorted(prepare())
    assert len({t[0] for t in values})==len(values)==4918
    assert sorted(t[1] for t in values)==list(range(4918))
    def export(name,data):
        path=args.out/name
        raw=data.encode("ascii")
        if args.write:
            path.write_bytes(raw)
        elif path.read_bytes()!=raw:
            raise ValueError(path)
        print(name,len(raw),sha256(raw).hexdigest(),flush=True)
    export("order.txt","".join(f"{i} {n}\n" for i,(_,n,_,_,_) in enumerate(values)))
    lines=["import Archive29.Packed.Kernel","", "namespace Solomon4918", "",
           "def table : Table :=", "  ["]
    cols=[]
    for i in range(29):
        def pack(j):
            return sum(((a[i]>>j)&1)<<k for k,(_,_,a,_,_) in enumerate(values))
        cols.append("   ["+",\n    ".join(hex(pack(j)) for j in range(29))+"]")
    lines.extend([",\n".join(cols),"  ]", "", "def deck := M table", ""])
    perms=sorted({p for _,_,_,_,p in values if p is not None})
    lines.extend(["def polarities : List (List Nat) := [",
                  ",\n".join("  "+str(list(p)) for p in perms),"]","","end Solomon4918",""])
    export("Data.lean","\n".join(lines))

    assert sum(int(u<=v) for u,_,_,v,_ in values)==2627
    assert sorted(u for u,_,_,_,_ in values)==sorted(v for _,_,_,v,_ in values)
    assert sum(int(u==v) for u,_,_,v,_ in values)==336
    lines=["import Archive29.Packed.Kernel", "", "namespace Solomon4918", "",
           "def chunks (xs : List Nat) := xs.foldr (fun d a => d + (a <<< 4096)) 0", ""]
    for name,n in [("front",0),("back",3)]:
        lines.append(f"def {name} : List Nat := [")
        def pack_key(k):
            x=sum(t[n][9-k] << (21*i) for i,t in enumerate(values))
            groups=[hex((x>>r)&((1<<4096)-1)) for r in range(0,21*len(values),4096)]
            return "  chunks [\n    " + ",\n    ".join(groups) + "]"
        lines.extend([",\n".join(pack_key(k) for k in S),"]",""])
    lines.extend(["end Solomon4918",""])
    export("Frozen.lean","\n".join(lines))


if __name__=="__main__":
    main()
