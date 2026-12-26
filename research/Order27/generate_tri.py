#!/usr/bin/env python3
"""Generate a certified three-point bound and its one-deletion color labels.

Python is used to pick convenient proof terms and split the evaluation
into manageable modules. The final search is evaluated in Lean.
"""
from math import prod
from pathlib import Path
from itertools import product
from functools import lru_cache
from generate_duo import color, array

ROOT=Path(__file__).resolve().parent
THIRD=41263084233164281872384
KEYS=set()
WEIGHTS={}
STATS=[0]*10


def cover(L,edges):
    for D,t in edges:
        if (L,D,t) in KEYS:
            return
    for D,t in edges:
        if color(L,D,t) is not None:
            KEYS.add((L,D,t))
            return
    raise ValueError((L,edges))


def work(L):
    p=prod((6+r)*6**(r-1) for r in L)
    w=sum((p//(6+r))*r for r in L)
    d=4*p-w
    z=24*p*d
    T=64*THIRD*z**3
    counts=[0]*10

    def cap(a,b):
        return d*(672*p-24*w-a)-6*max(0,4*b+4*p-2*w)**2

    if d*cap(0,0)**3<T:
        return 3
    counts[0]=1

    def columns(keep):
        def visit(i,a,b,X):
            if i==len(L):
                if not any(X) or (sum(x>0 for x in X) == 1 and
                                  all(x==0 or x==r for r,x in zip(L,X))):
                    return
                F=d*(672*p-24*w-a)-6*(4*b+4*p-2*w)**2
                if keep(F):
                    yield F,b,X
                return
            r=L[i]
            f=p//(6+r)
            for x in range(r+1):
                counts[1]+=1
                aa=a+16*f*x*(r-x)
                bb=b+f*x
                if keep(cap(aa,bb)):
                    yield from visit(i+1,aa,bb,X+(x,))
        return list(visit(0,0,0,()))

    best=max((a for a,_,_ in columns(lambda t:d*t**3>=T)),default=0)
    H=columns(lambda t:d*t*best**2>=T) if best else []
    counts[2]=len(H)

    def links(i,j):
        counts[3]+=1
        a,b,X=H[i]
        u,v,Y=H[j]
        if d*a*u*best<T:
            return []
        counts[4]+=1
        s=sum((p//(6+r))*x*y for r,x,y in zip(L,X,Y))
        g=(6*w-24*(b+v)-16*s)*d+6*(4*b-w)*(4*v-w)
        out=[]
        for overlap in product(*(range(max(0,x+y-r),min(x,y)+1)
                                 for r,x,y in zip(L,X,Y))):
            counts[5]+=1
            D=tuple((h,x-h,y-h) for x,y,h in zip(X,Y,overlap))
            for t in (-1,3):
                q=t*z-g-16*p*d*sum(overlap)
                if d*(a*u-q*q)*best>=T:
                    out.append((q,D,t))
        return out

    for i,(a,_,X) in enumerate(H):
        for j in range(i,len(H)):
            c,_,Y=H[j]
            E=links(i,j)
            if not E:
                continue
            for k in range(j,len(H)):
                f,_,Z=H[k]
                counts[6]+=1
                if d*a*c*f<T:
                    continue
                A=links(i,k)
                if not A:
                    continue
                B=links(j,k)
                for (q,D,t),(v,F,u),(m,P,r) in product(E,A,B):
                    counts[7]+=1
                    value=d*(a*c*f+2*q*v*m-a*m*m-c*v*v-f*q*q)
                    if value<T:
                        continue
                    if value==T:
                        counts[8]+=1
                        continue
                    counts[9]+=1
                    cover(L,[(D,t),(F,u),(P,r)])
    for i,total in enumerate(counts):
        STATS[i]+=total
    weight=sum(x*y for x,y in zip(counts,[8,1,3,1,20,20,1,3,1,60]))
    WEIGHTS[L]=(weight,counts)
    return weight


@lru_cache(None)
def estimate(m,r,rev):
    if not m:
        return work(rev[::-1])
    if not r:
        return 1
    return estimate(m,r-1,rev)+(estimate(m-r,r,(r,)+rev) if r<=m else 0)


def key_table():
    names=[]
    rows=[]
    for i,(L,D,t) in enumerate(sorted(KEYS)):
        key=f"item{i:03d}"
        names.append(key)
        data=array(f"⟨{a},{b},{c}⟩" for a,b,c in D)
        rows.append(f"def {key} : Label := ({array(L)},{data},{str(t==3).lower()})")
    lines=["import Order27.TriTest","","namespace Order27.Tri","",*rows,"",
        "def table : List Label := "+array(names),"","end Order27.Tri",""]
    (ROOT/"TriTable.lean").write_text("\n".join(lines))



def certificates():
    groups=[]
    names=[]
    for i,(L,D,t) in enumerate(sorted(KEYS)):
        name=f"item{i:03d}"
        names.append(name)
        drop,g,X,Y=color(L,D,t)
        # A smaller first file keeps a quick standalone smoke test.
        if i in (0,12):
            groups.append([])
        groups[-1].extend([f"theorem {name}_ok : Duo.Good {name} := by",
            f"  refine Duo.verify {name} {array(X)} {array(Y)} {drop} {array(g)} ?_ ?_ ?_ ?_",
            "  · unfold Extensions.Ordinary; decide +kernel",
            "  · unfold Extensions.Ordinary; decide +kernel",
            "  · decide +kernel", "  · decide +kernel", ""])
    imports=[]
    for i,rows in enumerate(groups[:1]):
        name=f"TriColor{i:02d}"
        imports.append("import Order27."+name)
        out=["import Order27.TriTable","import Order27.DuoBinding","",
             "namespace Order27.Tri","",*SETTINGS,*rows,"end Order27.Tri",""]
        (ROOT/f"{name}.lean").write_text("\n".join(out))
    out=[*imports,"","namespace Order27.Tri","",*SETTINGS,*groups[1],
        "set_option maxHeartbeats 5000000 in",
        "theorem all_good : ∀ k ∈ table, Duo.Good k := by",
        "  simp only [table,List.forall_mem_cons]",
        "  exact ⟨"+",\n    ".join(n+"_ok" for n in names)+", by simp⟩","","end Order27.Tri",""]
    (ROOT/"TriColors.lean").write_text("\n".join(out))

SETTINGS=["set_option maxHeartbeats 1000000000", "set_option maxRecDepth 60000",
          "set_option Elab.async false",""]


def branches():
    leaves=[]
    joins=[]
    def split(f,m,r,rev):
        w=estimate(m,r,rev)
        claim=f"survey table {f} {m} {r} {array(rev)} = true"
        if w<=68000 or m==0:
            name=f"leaf{len(leaves):03d}"
            leaves.append((name,w,f"theorem {name} : {claim} := by decide +kernel"))
            return name
        assert f*m*r>0
        lhs=split(f-1,m,r-1,rev)
        if r<=m:
            rhs=split(f-1,m-r,r,(r,)+rev)
            term=f"fork (by decide) (by decide) (by decide) {lhs} {rhs}"
        else:
            term=f"pass (by decide) (by decide) {lhs}"
        name=f"branch{len(joins):03d}"
        joins.append(f"theorem {name} : {claim} :=\n  {term}")
        return name
    last=split(49,24,24,())
    groups=[]
    for _,n,decl in sorted(leaves,key=lambda x:-x[1]):
        if not groups or n+groups[-1][0]>205000 or len(groups[-1][1])>=12:
            groups.append([0,[]])
        groups[-1][0]+=n
        groups[-1][1].append(decl)
    # Run the nine heaviest chunks separately. The remaining individual
    # proofs share the loader in the file that recombines all the leaves.
    tail=[d for _,ds in groups[9:] for d in ds]
    groups=groups[:9]
    imports=[]
    for i,(n,batch) in enumerate(groups):
        name=f"TriPart{i:02d}"
        imports.append("import Order27."+name)
        out=["import Order27.TriTable","","namespace Order27.Tri","",
             *SETTINGS,*batch,"","end Order27.Tri",""]
        (ROOT/f"{name}.lean").write_text("\n".join(out))
    out=["import Order27.TriSearch",*imports,"","namespace Order27.Tri","",*SETTINGS,*tail,"",*joins,
        "",f"theorem survey24 : survey table 49 24 24 [] = true := {last}",
        "","end Order27.Tri",""]
    (ROOT/"TriChecked.lean").write_text("\n".join(out))
    print(len(leaves),"leaves",len(joins),"joins",len(groups),"modules")


if __name__=="__main__":
    print(estimate(24,24,()),len(KEYS),STATS)
    key_table()
    certificates()
    branches()
