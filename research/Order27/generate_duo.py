#!/usr/bin/env python3
"""Produce the two-column labels, small color certificates and proof tree.

Only natural-number arithmetic is used. The Lean kernel verifies that no
other label occurs, checks every coloring and establishes the determinant
identities independently of this program.
"""
from pathlib import Path
from math import prod
from functools import lru_cache

ROOT = Path(__file__).resolve().parent
SECOND = 41498502183737125502976
KEYS = set()


def array(values):
    return "[" + ",".join(map(str,values)) + "]"


@lru_cache(None)
def options(r):
    return [(a,b,c) for a in range(r+1) for b in range(r+1-a)
            for c in range(r+1-a-b)]


def simple(L, X):
    return not any(X) or len([x for x in X if x]) == 1 and all(
        x == 0 or x == r for x,r in zip(X,L))


def work(L):
    p = prod((6+r)*6**(r-1) for r in L)
    w = sum((p//(6+r))*r for r in L)
    d = 4*p-w
    z = 24*p*d
    limit = 64*SECOND*z*z
    def gate(a,b,c):
        h = d*(1344*p-48*w-a) - 6*(max(0,4*b+4*p-2*w)**2+max(0,4*c+4*p-2*w)**2)
        return h >= 0 and d*h*h >= limit

    def test(D):
        X = tuple(a+b for a,b,c in D)
        Y = tuple(a+c for a,b,c in D)
        if simple(L,X) or simple(L,Y):
            return 30
        def diag(X):
            occ = sum((p//(6+r))*x for r,x in zip(L,X))
            energy = sum((p//(6+r))*(16*x*(r+3-x)) for r,x in zip(L,X))
            return d*(6*w+energy) + 6*(4*occ-w)**2
        l, r = diag(X), diag(Y)
        mixed = sum(p*h - (p//(6+m))*x*y for m,x,y,(h,_,_) in zip(L,X,Y,D))
        a = sum((p//(6+q))*x for q,x in zip(L,X))
        b = sum((p//(6+q))*x for q,x in zip(L,Y))
        cross = (6*w-24*(a+b)+16*mixed)*d + 6*(4*a-w)*(4*b-w)
        for sign in (-1,3):
            score = d*((27*z-l)*(27*z-r)-(sign*z-cross)**2)
            if score >= 16*SECOND*z*z:
                KEYS.add((L,D,sign))
        return 60

    def visit(i, a, b, c, D):
        if i == len(L):
            return test(D)
        r = L[i]
        f = p//(6+r)
        size = len(options(r))
        for t,m,s in options(r):
            x,y = t+m,t+s
            u = a + 16*f*(x*(r-x)+y*(r-y))
            v, w = b+f*x, c+f*y
            if gate(u,v,w):
                size += visit(i+1,u,v,w,D+((t,m,s),))
        return size

    return visit(0,0,0,0,()) if gate(0,0,0) else 4


@lru_cache(None)
def estimate(m,r,rev):
    if not m:
        return work(rev[::-1])
    if not r:
        return 1
    return estimate(m,r-1,rev)+(estimate(m-r,r,(r,)+rev) if r<=m else 0)


def color(L,D,sign):
    n = sum(L)
    X,Y,Z=[],[],[]
    for i,(r,(a,b,c)) in enumerate(zip(L,D)):
        X += [3]*(a+b)+[-1]*(r-a-b)
        Y += [3]*a+[-1]*b+[3]*c+[-1]*(r-a-b-c)
        Z += [i]*r
    G = [[27 if i==j else 3 if Z[i]==Z[j] else -1 for j in range(n)]+[X[i],Y[i]]
         for i in range(n)] + [X+[27,sign],Y+[sign,27]]
    for i in range(n):
        def group(a):
            return min(b for b in range(n+2) if b!=i and G[a][b]!=-1)
        groups=[group(a) if a!=i else 0 for a in range(n+2)]
        if all((G[a][b]!=-1)==(groups[a]==groups[b]) for a in range(n+2)
               for b in range(a) if a!=i and b!=i):
            return (i,groups,X,Y)
    return None


def key_table():
    records = sorted(KEYS)
    names = []
    declarations = []
    colors = []
    for i,(L,D,sign) in enumerate(records):
        name = f"duo{i:02d}"
        names.append(name)
        data = array(f"⟨{t},{m},{s}⟩" for t,m,s in D)
        val = f"({array(L)},{data},{str(sign==3).lower()})"
        declarations.append(f"def {name} : Key := {val}")
        info = color(L,D,sign)
        if info is None:
            assert L == (5,5,5,4,3,3) and sign == -1
            special = "direct" if D[-2][1] == 2 else "swapped"
            colors.append(f"theorem {name}_ok : Good {name} := {special}")
            continue
        drop,groups,X,Y=info
        colors += [f"theorem {name}_ok : Good {name} := by",
            f"  refine verify {name} {array(X)} {array(Y)} {drop} {array(groups)} ?_ ?_ ?_ ?_",
            "  · unfold Extensions.Ordinary; decide +kernel",
            "  · unfold Extensions.Ordinary; decide +kernel",
            "  · decide +kernel", "  · decide +kernel", ""]
    out = ["import Order27.DuoSurvey", "", "namespace Order27.Duo", ""] + declarations + [
        "", "def table : List Key := "+array(names), "", "end Order27.Duo", ""]
    (ROOT/"DuoTable.lean").write_text("\n".join(out))
    out = ["import Order27.DuoTable","import Order27.DuoBinding","",
        "namespace Order27.Duo","",
        "set_option maxHeartbeats 1000000000","set_option maxRecDepth 40000",
        "set_option Elab.async false",""] + colors + ["",
        "theorem all_good : ∀ k ∈ table, Good k := by",
        "  simp only [table,List.forall_mem_cons]",
        "  exact ⟨"+", ".join(n+"_ok" for n in names)+", by simp⟩","","end Order27.Duo",""]
    (ROOT/"DuoColors.lean").write_text("\n".join(out))


def main():
    branches = []
    joins = []
    def split(f,m,r,rev):
        w=estimate(m,r,rev)
        claim=f"survey table {f} {m} {r} {array(rev)} = true"
        if w <= 40000 or m == 0:
            name=f"leaf{len(branches):03d}"
            branches.append((name,w,f"theorem {name} : {claim} := by decide +kernel"))
            return name
        assert f*m*r>0,(m,r,rev,w)
        lhs=split(f-1,m,r-1,rev)
        if r<=m:
            rhs=split(f-1,m-r,r,(r,)+rev)
            term=f"fork (by decide) (by decide) (by decide) {lhs} {rhs}"
        else:
            term=f"pass (by decide) (by decide) {lhs}"
        name=f"join{len(joins):03d}"
        joins.append(f"theorem {name} : {claim} :=\n  {term}")
        return name
    last=split(51,25,25,())
    key_table()
    groups=[]
    for _,n,decl in sorted(branches,key=lambda x:-x[1]):
        if not groups or n+groups[-1][0]>95000 or len(groups[-1][1])>=12:
            groups.append([0,[]])
        groups[-1][0]+=n
        groups[-1][1].append(decl)
    names=[]
    for i,(n,batch) in enumerate(groups):
        name=f"DuoPart{i:02d}"
        names.append(name)
        out=["import Order27.DuoTable", "", "namespace Order27.Duo", "",
             "set_option maxHeartbeats 1000000000", "set_option maxRecDepth 40000",
             "set_option Elab.async false", "",*batch,"","end Order27.Duo",""]
        (ROOT/f"{name}.lean").write_text("\n".join(out))
    out=[f"import Order27.{name}" for name in names]+[
         "","namespace Order27.Duo","",*joins,"",
         f"theorem survey25 : survey table 51 25 25 [] = true := {last}",
         "","end Order27.Duo",""]
    (ROOT/"DuoChecked.lean").write_text("\n".join(out))
    print(len(KEYS),"labels",len(branches),"branches",len(groups),"modules")


if __name__=="__main__":
    main()
