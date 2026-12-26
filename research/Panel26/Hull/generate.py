#!/usr/bin/env python3
"""Deterministically propose integer certificates for all 102 profiles.

Only Python's standard library is used. Lean checks all endpoint
identities and all pairwise supporting inequalities independently.
"""

from collections import Counter
from itertools import combinations, product
from math import gcd
from pathlib import Path
import argparse
import re

HERE = Path(__file__).resolve().parent


def profiles():
    src=(HERE/"Profiles.lean").read_text()
    for name,code in re.findall(r"def (L\d+) : List Cell :=\s*\[([^]]+)\]",src):
        cells=[tuple(map(int,d.split(","))) for d in re.findall(r"⟨([^⟩]+)⟩",code)]
        yield name, (3 if name in src.split("def family3")[1] else 2), cells


def dot(x,y):
    return x[0]*y[0]+x[1]*y[1]+x[2]*y[2]


def cross(u,v):
    x,y,z=u;a,b,c=v
    return y*c-z*b,z*a-x*c,x*b-y*a


def flip(x):
    return -x[0],-x[1],-x[2]


def canonical(x):
    return max(x,flip(x))


def normalized(x):
    g=gcd(*x)
    return canonical(tuple(t//g for t in x))


def endpoints(cells):
    pts=[(n*a,n*b,n*c) for a,b,c,n in cells]
    return [tuple(sum(z*v for z,v in zip(signs,row)) for row in zip(*pts))
            for signs in product(*([(1,)]+[(1,-1)]*(len(pts)-1)))]


def polygon(face,normal):
    # Drop any coordinate with nonzero normal coefficient.
    d=next(i for i,a in enumerate(normal) if a)
    i=(d+1)%3
    j=(d+2)%3
    def ccw(a,b,c):
        return (b[i]-a[i])*(c[j]-a[j])-(b[j]-a[j])*(c[i]-a[i])
    def lower(points):
        stack=[]
        for v in points:
            while len(stack)>=2 and ccw(stack[-2],stack[-1],v)<=0:
                stack.pop()
            stack.append(v)
        return stack[:-1]
    ordered=sorted(face,key=lambda x:(x[i],x[j]))
    return lower(ordered)+lower(reversed(ordered))


def hull(cells,ends):
    # Every zonotope facet has a normal annihilating two
    # linearly independent generators. Find and triangulate its face.
    vectors=[(a,b,c) for a,b,c,_ in cells]
    normals=sorted({normalized(n) for u,v in combinations(vectors,2)
                    if any(n:=cross(u,v))})
    points=sorted(set(ends).union(map(flip,ends)))
    vertices=set()
    triangles=[]
    for n in normals:
        target=sum(k*abs(dot(n,(a,b,c))) for a,b,c,k in cells)
        face=[x for x in points if dot(n,x)==target]
        poly=polygon(face,n)
        assert len(poly)>=3
        vertices.update(map(canonical,poly))
        for i in range(1,len(poly)-1):
            triangles.append((poly[0],poly[i],poly[i+1]))
    return sorted(vertices), triangles


def mixes(vertices,triangles,ends):
    index={v:i for i,v in enumerate(vertices)}
    def orient(v):
        return 1 if v==canonical(v) else -1

    # Invert each 3x3 system by cofactors. The denominator is positive.
    cones=[]
    for u,v,w in triangles:
        n1,n2,n3=cross(v,w),cross(w,u),cross(u,v)
        d=dot(u,n1)
        assert d
        signs=tuple(orient(x)*(1 if d>0 else -1) for x in (u,v,w))
        indices=tuple(index[canonical(x)] for x in (u,v,w))
        cones.append((n1,n2,n3,abs(d),signs,indices))
    for x in ends:
        if canonical(x) in index:
            yield index[canonical(x)],0,0,orient(x),0,0,1
            continue
        for n1,n2,n3,d,signs,indices in cones:
            a,b,c=dot(x,n1),dot(x,n2),dot(x,n3)
            if abs(a)+abs(b)+abs(c)>d:
                continue
            g=gcd(d,a,b,c)
            coeffs=tuple(n*t//g for n,t in zip((a,b,c),signs))
            assert all(d//g*x[k]==sum(n*vertices[i][k] for n,i in zip(coeffs,indices))
                       for k in range(3))
            yield (*indices,*coeffs,d//g)
            break
        else:
            raise ValueError(f"No signed combination for {x}")


def certificate(cells):
    ends=endpoints(cells)
    vertices,facets=hull(cells,ends)
    witnesses=list(mixes(vertices,facets,ends))
    score=max(sum(n*abs(dot(cross(u,v),(a,b,c))) for a,b,c,n in cells)
              for u,v in combinations(vertices,2))
    return vertices,witnesses,score


def lean_list(rows,width):
    entries=["⟨"+",".join(map(str,v))+"⟩" for v in rows]
    return "  ["+",\n   ".join(",".join(entries[i:i+width])
                  for i in range(0,len(entries),width))+"]"


def proof(name,r,cells):
    v,m,score=certificate(cells)
    assert score<=315*224*r**3
    text=[f"private def vertices{name} : List Vec :=",lean_list(v,6),"",
          f"private def mixes{name} : List Mix :=",lean_list(m,4),"",
          f"theorem test{name} : Certified {name} {r} :=",
          f"  ⟨vertices{name}, mixes{name}, by decide +kernel⟩",""]
    return text,(len(cells),len(v),len(m),score//(224*r**3))


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--chunk", type=int, default=6)
    parser.add_argument("--single", type=int)
    opt=parser.parse_args()
    rows=list(profiles())
    assert len(rows)==102
    stats=[]
    for group,start in enumerate(range(0,len(rows),opt.chunk)):
        if opt.single is not None and group!=opt.single:
            continue
        code=["import Panel26.Hull.Core","import Panel26.Hull.Profiles","",
              "/-! Integral combinations and support certificates generated by generate.py. -/",
              "namespace Panel26.Hull","",
              "set_option maxRecDepth 16000","set_option maxHeartbeats 16000000",""]
        for name,r,cells in rows[start:start+opt.chunk]:
            proof_code,stat=proof(name,r,cells)
            code.extend(proof_code)
            stats.append(stat)
        code+=["end Panel26.Hull",""]
        path=HERE / f"Batch{group:02}.lean"
        data="\n".join(code)
        if opt.write:
            path.write_text(data)
        elif path.read_text()!=data:
            raise SystemExit(f"{path.name} changed")
        print(path.name,len(data),flush=True)
    print("profiles",len(stats),"maxima (cells, vertices, endpoints, floor(score/(224*r^3)))",tuple(map(max,zip(*stats))))
    print("covered endpoints",sum(m for _,_,m,_ in stats))
    print("checked pairs",sum(v*(v-1)//2 for _,v,_,_ in stats))
    print("floor(score/(224*r^3)) histogram",sorted(Counter(s for _,_,_,s in stats).items()))


if __name__=="__main__":
    main()
