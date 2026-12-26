"""Independent Python check of the packed integer data.

Run beside the generated files, or pass the directory explicitly.
This is an external test, separate from Lean proofs.
"""
from pathlib import Path
from ast import literal_eval
from sys import argv
from functools import lru_cache
from time import monotonic

HERE=Path(argv[1]) if len(argv)>1 else Path(__file__).resolve().parent
N=4918
K=range(29)
A=range(18)
T=range(10)
W=21
G=1 << (W-1)


@lru_cache(None)
def ones(w,n):
    return ((1<<(w*n))-1)//((1<<w)-1)


E=ones(W,N)
L=E*(G-1)


def dilate(x):
    for i in reversed(range(13)):
        s=1<<i
        m=ones(2*s*W,4096//s)*((1<<s)-1)
        x=(x&m)|((x<<(s*(W-1)))&(m<<(s*W)))
    return x&E


def rows(X):
    for i,row in enumerate(X):
        assert sum(row)==E*(11 if i<18 or i==28 else 13 if i<22 else 9)
        for j in range(i):
            dist=16 if i==28 and 18<=j<22 else 12 if 25<=i<28 and 22<=j<25 else 14
            assert sum(a^b for a,b in zip(row,X[j]))==E*dist


def smaller(x,y):
    return (((x^L)+y)>>(W-1))&E


def equal(x,y):
    return E^((((x^y)+L)>>(W-1))&E)


def merge(x,y):
    z=(x^y)&(smaller(x,y)*(G-1))
    return z^y,z^x


def keys(X):
    def overlap(i,j):
        return (3*sum(X[i][t]&X[t][j] for t in range(18,22))
                +sum(X[i][t]&X[t][j] for t in range(22,28))+9*X[i][j])
    cells=[[overlap(i,j) for j in A] for i in A]

    def apply(R,y):
        return [sum(x&t for x,t in zip(row,y))&E for row in R]

    def relation(v):
        return [[sum(equal(x,E*k) for k in range(18) if v>>k&1)
                 for x in row] for row in cells]
    R,S,U,V=map(relation,[140361,122209,110220,14444])
    S=list(zip(*S))
    V=list(zip(*V))
    out=[]
    for k in reversed(T):
        u=[X[i][18+k] for i in A]
        v=X[18+k][:18]
        a=apply(R,v)
        b=apply(S,u)
        c=apply(U,[x^y for x,y in zip(b,v)])
        d=apply(V,[x^y for x,y in zip(a,u)])
        key=sum(a)+32*(sum(b)+32*(sum(c)+32*sum(d)))
        for j,val in enumerate(out):
            out[j],key=merge(key,val)
        out.append(key)
    return out


def unpack(name,text):
    xs=literal_eval(text.split("def "+name+" : List Nat := ")[1].split("\n]")[0]
                    .replace("chunks ","")+"]")
    return [sum(c<<(4096*i) for i,c in enumerate(row)) for row in xs]


def main():
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    start=monotonic()
    data=(HERE/"Data.lean").read_text()
    frozen=(HERE/"Frozen.lean").read_text()
    plain=literal_eval(data.split("def table : Table :=")[1].split("def deck")[0].strip())
    permutations=literal_eval(data.split("List (List Nat) := ")[1].split("end Solomon4918")[0].strip())
    X=[list(map(dilate,row)) for row in plain]
    Y=list(zip(*X))
    assert len(X)==len(Y)==29
    assert all(len(row)==29 and all(0<=v<1<<N for v in row) for row in plain)
    assert len(permutations)==10
    rows(X)
    rows(Y)
    for i in T:
        for j in T:
            match=i!=j and (i<4 and j<4 or 4<=i<7 and 4<=j<7 or i>=7 and j>=7)
            assert X[18+i][18+j]==E*match
    print("Both Grams, all weights and the matched boundary passed",flush=True)
    forward=keys(X)
    backward=keys(Y)
    assert forward==unpack("front",frozen)
    assert backward==unpack("back",frozen)
    gt=0
    le=E
    eq=E
    for x,y in zip(forward,backward):
        gt=smaller(x,x>>W)^(equal(x,x>>W)&gt)
        le=smaller(x,y)^(equal(x,y)&le)
        eq&=equal(x,y)
    assert gt&ones(W,N-1)==ones(W,N-1)
    assert le.bit_count()==le%((1<<W)-1)==2627
    print("H and HT lower bound checks passed",flush=True)
    mask=0
    by_trace={1:0,-7:0}
    for p in permutations:
        assert sorted(p)==list(K) and all(p[p[i]]==i for i in K)
        errors=0
        for i in K:
            for j in range(i):
                errors|=X[i][p[j]]^X[j][p[i]]
        mask|=E^errors
        diagonal=sum(X[i][p[i]] for i in K)
        for tr in by_trace:
            by_trace[tr]|=(E^errors)&equal(diagonal,E*((29+tr)//2))
    assert mask.bit_count()==mask%((1<<W)-1)==336
    assert mask==eq
    assert by_trace[1].bit_count()==326 and by_trace[-7].bit_count()==10
    assert (by_trace[1]|by_trace[-7])==mask and by_trace[1]&by_trace[-7]==0
    print("Symmetric representatives and chosen trace split 326 + 10 passed",flush=True)
    print("Elapsed seconds",round(monotonic()-start,3))


if __name__=="__main__":
    main()
