#!/usr/bin/env python3
"""Rebuild the constructive corner witnesses from a normalized generator.

Origin of the seed: R. P. Brent, order-27 ST-class generator 9,
https://maths-people.anu.edu.au/~brent/maxdet/order27/generators.txt
The paths and the classification certificates were computed locally.
No network access, archive enumeration or linear algebra packages are used.
"""
from pathlib import Path
from itertools import permutations, product
from math import prod
import argparse

HERE = Path(__file__).resolve().parent
I = range(27)
BLOCKS = [range(7), range(7,14), range(14,21), range(21,27)]
# T false. Each column of F*Y is a column of T*F.
TARGET = ((7,1,-1),(-1,7,1),(1,-1,7))


def transpose(x):
    return tuple(zip(*x))


def unpack(rows):
    return tuple(tuple(1-2*((n>>j)&1) for j in I) for n in rows)


def pack(y):
    return sum((a<0) << (27*i+j) for i,row in enumerate(y)
               for j,a in enumerate(row))


def ternary(row):
    assert len(row)==27 and all(-1<=x<=1 for x in row)
    return sum((x+2) << (2*i) for i,x in enumerate(row))


def norm_axes(y):
    columns=transpose(y)
    z=[[None]*27 for _ in I]
    for j in I:
        c=prod(columns[j])
        for i in I:
            z[i][j]=c*y[i][j]
    return tuple(tuple(prod(row)*x for x in row) for row in z)


def groups(y):
    pool={}
    for i,row in enumerate(y):
        gram=tuple(sum(a*b for a,b in zip(row,t))-24*(i==j) for j,t in enumerate(y))
        pool.setdefault(gram,[]).append(i)
    classes=sorted(pool.values(),key=len,reverse=True)
    assert list(map(len,classes))==[7,7,7,6]
    for order in permutations(classes[:3]):
        yield sum(order,[])+classes[3]


def frame(y):
    result=[]
    for block in BLOCKS[:3]:
        result.append(tuple(sum(y[i][j] for i in block) -
                            sum(y[i][j] for i in BLOCKS[3]) for j in I))
    return tuple(result)


def normalize_source(source):
    lines=source.read_text().splitlines()
    start=next(i+1 for i,line in enumerate(lines) if line.strip()=="Generator 9")
    raw=tuple(tuple({"+":1,"-":-1}[c] for c in line.strip())
              for line in lines[start:start+27])
    assert all(len(r)==27 for r in raw)
    y=norm_axes(raw)
    for r,s in product(groups(y),groups(transpose(y))):
        normalized=tuple(tuple(y[i][j] for j in s) for i in r)
        if tuple(tuple(row[j] for j in (0,7,14)) for row in frame(normalized))==TARGET:
            return normalized
    raise ValueError("could not find prescribed orientation")


def check(y):
    for u in (y,transpose(y)):
        for i in I:
            for j in I:
                assert sum(a*b for a,b in zip(u[i],u[j]))==(
                    27 if i==j else 3 if i//7==j//7 else -1)
    for g,row in enumerate(frame(y)):
        assert all(t==(-7 if i>=21 else TARGET[g][i//7]) for i,t in enumerate(row))


def corner(y):
    d=[[int(k<0) for k in row[21:]] for row in y[21:]]
    u,v=[sum(i for i in map(sum,t) if i>1) for t in (transpose(d),d)]
    return u,v,sum(map(sum,d))-u-v


def switch(x,step):
    rev,i,j,k,l,m=step
    assert rev in (0,1) and 0<=i<j<k<l<27 and 0<=m<=3
    y=transpose(x) if rev else x
    v=[0]*27
    v[i],v[j],v[k]=1,(-1)**(m//2),(-1)**(m%2)
    v[l]=v[j]*v[k]
    assert len(set(sum(v[t] for t in block) for block in BLOCKS))==1
    dots=[sum(v[i]*y[i][j] for i in I) for j in I]
    assert all(x%4==0 for x in dots)
    b=[t//4 for t in dots]
    z=tuple(tuple(y[i][j]-2*v[i]*b[j] for j in I) for i in I)
    assert all(abs(a)==1 for row in z for a in row)
    return (transpose(z) if rev else z), ternary(v), ternary(b)


def base(seed):
    return f"""import Archive27.ReflectionTest

/-!
# A generator for the seventeen examples

The seed is obtained by orienting and reordering the ninth generator
in R. P. Brent's collection of order-27 ST-class representatives.
See examples.py for its exact normalization. Lean checks both Grams
and the orientation anew.
-/

namespace Archive27.Contrast.Switch

def seedBits : ℕ := {pack(seed)}
def seed := mat seedBits

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 16000 in
theorem seed_model : Model seed false :=
  model (by decide +kernel) (by decide +kernel) (by decide +kernel)

#print axioms seed_model

end Archive27.Contrast.Switch
"""


def produce(seed,paths):
    text=["import Archive27.Seed","import Archive27.Refinement","",
          "/-! Explicit switch paths generated and checked externally by examples.py. -/",
          "namespace Archive27.Contrast.Switch","",
          "set_option maxRecDepth 12000","set_option maxHeartbeats 10000000","",
          "private def w0 := seedBits",
          "private theorem p0 : Reach seed (mat w0) := .start",""]
    names={():0}
    results={}
    for code,path in paths.items():
        x=seed
        for d,op in enumerate(path):
            z,v,b=switch(x,op)
            prefix=path[:d+1]
            if prefix not in names:
                i=len(names)
                names[prefix]=i
                prev=names[path[:d]]
                text.extend([
                    f"private def w{i} : ℕ := {pack(z)}",
                    f"private theorem p{i} : Reach seed (mat w{i}) :=",
                    f"  step p{prev} {str(bool(op[0])).lower()} w{i} {v} {b} (by decide +kernel)",""])
            x=z
        check(x)
        marks=tuple(int(any(sum(row)==-17 for row in v)) for v in (x,transpose(x)))
        assert corner(x)+marks==code
        results[code]=names[path]
    order=([(0,0,i) for i in range(7)]+[(2,0,i) for i in range(4)]+
           [(0,2,i) for i in range(4)]+[(2,2,i) for i in range(2)])
    order=[(u,v,w,a,b) for u,v,w in order for a,b in product(range(2),repeat=2)
           if ((not a or v==0 and 3<=u+v+w<=5)
               and (not b or u==0 and 3<=u+v+w<=5)
               and not (a and b and u+v+w==5))]
    assert len(results)==31 and set(order)==set(results)
    def spec(c):
        return f"({c[:3]},{str(bool(c[3])).lower()},{str(bool(c[4])).lower()})"

    text.extend(["def Reached (c : Corner.Spec) : Prop :=",
                 "  ∃ Z, Reach seed Z ∧ Corner.describe Z = c",""])
    for i,c in enumerate(order):
        k=results[c]
        text.extend([f"private theorem result{i} : Reached {spec(c)} :=",
                     f"  ⟨mat w{k},p{k},by decide +kernel⟩",""])
    text.extend(["private def entries : List {c // Reached c} :=",
                 "  ["+",\n   ".join(f"⟨{spec(c)},result{i}⟩" for i,c in enumerate(order))+"]","",
                 "theorem reachable {c : Corner.Spec} (hc : c ∈ Corner.profiles) : Reached c := by",
                 "  have eq : entries.map Subtype.val = Corner.profiles := by rfl",
                 "  rw [← eq] at hc",
                 "  obtain ⟨v,_,rfl⟩ := List.mem_map.mp hc",
                 "  exact v.property","",
                 "def Produced (c : Corner.Code) : Prop :=",
                 "  ∃ Z, Reach seed Z ∧ Corner.code Z = c","",
                 "theorem produced {c : Corner.Code} (hc : c ∈ Corner.types) : Produced c := by",
                 "  obtain ⟨Z,path,e⟩ := reachable (Corner.plain_mem hc)",
                 "  exact ⟨Z,path,congrArg Prod.fst e⟩","",
                 "#print axioms reachable",
                 "#print axioms produced","",
                 "end Archive27.Contrast.Switch",""])
    print(len(names)-1,"distinct path steps",len(order),"codes. Longest path",max(map(len,paths.values())))
    return "\n".join(text)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source",type=Path,help="Optional original ANU generators.txt")
    parser.add_argument("--write",action="store_true")
    opts=parser.parse_args()
    lines=[s for s in (HERE/"switches.txt").read_text().splitlines() if s and not s.startswith("#")]
    seed=unpack(map(int,lines[0].split()))
    check(seed)
    if opts.source:
        assert normalize_source(opts.source)==seed
        print("Verified the derivation from generator 9")
    paths={}
    for s in lines[1:]:
        c,*tail=s.split()
        key=tuple(map(int,c))
        assert key not in paths
        paths[key]=tuple(tuple(map(int,t.split(","))) for t in tail)
    for dest,content in (("Seed.lean",base(seed)),("Paths.lean",produce(seed,paths))):
        path=HERE/dest
        if opts.write:
            path.write_text(content)
        elif path.read_text()!=content:
            raise SystemExit(f"{dest} changed")
        print(dest,"checked")


if __name__=="__main__":
    main()
