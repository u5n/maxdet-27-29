"""Generate the shell certificates for the 41 six-class leaves.

Only this script performs rational linear algebra. Lean uses integral
identities and finite tests, including a fresh check of every grid point.
"""
from fractions import Fraction
from itertools import combinations_with_replacement, product
from math import gcd, lcm, prod
from pathlib import Path
from argparse import ArgumentParser
from hashlib import sha256
import re

N=6
K=range(N)
PAIRS=tuple(combinations_with_replacement(K,2))


def reduce_rows(rows, n):
    """Row-reduce over the rationals. Never pivot to the right of n."""
    a=[list(map(Fraction,row)) for row in rows]
    k=0
    pivots=[]
    for j in range(n):
        at=next((i for i in range(k,len(a)) if a[i][j]),None)
        if at is None:
            continue
        a[k],a[at]=a[at],a[k]
        p=a[k][j]
        a[k]=[x/p for x in a[k]]
        for i,row in enumerate(a):
            if i!=k and row[j]:
                a[i]=[x-row[j]*c for x,c in zip(row,a[k])]
        pivots.append(j)
        k+=1
    return a,pivots


def normalize(v):
    denom=lcm(*(z.denominator for z in v))
    ints=[int(z*denom) for z in v]
    common=gcd(*ints)
    return [x//common for x in ints]


def energy_form(s,G):
    a=[[28*(i==j)+G[i][j]*s[j] for j in K]+G[i] for i in K]
    r,piv=reduce_rows(a,N)
    assert len(piv)==N
    t,*nums=normalize([Fraction(1)]+[r[i][N+j] for i in K for j in K])
    Q=[nums[N*i:N*(i+1)] for i in K]
    assert all(Q[i][j]==Q[j][i] for i in K for j in K)
    return t,Q


def separation(s,G):
    t,Q=energy_form(s,G)
    coeff=[Q[i][j]*(1+(i!=j)) for i,j in PAIRS]
    target=[s[i]*G[i][j]*s[j]+(28*s[i] if i==j else 0) for i,j in PAIRS]
    assert s[-1]==1
    shell=[]
    for prefix in product(*(range(-r,r+1,2) for r in s[:-1])):
        x=(*prefix,1)
        moments=[x[i]*x[j] for i,j in PAIRS]
        if sum(c*m for c,m in zip(coeff,moments))==t:
            shell.append(moments)
    a,pivots=reduce_rows(shell,len(PAIRS))
    for j in range(len(PAIRS)):
        if j in pivots:
            continue
        w=[Fraction(k==j) for k in range(len(PAIRS))]
        for i,m in enumerate(pivots):
            w[m]=-a[i][j]
        d=normalize(w)
        miss=sum(c*m for c,m in zip(d,target))
        if miss:
            assert all(sum(c*m for c,m in zip(d,row))==0 for row in shell)
            D=[[0]*N for _ in K]
            for (i,k),e in zip(PAIRS,d):
                D[i][k]=e
            return t,Q,D,len(shell),len(pivots),miss
    raise ValueError("No separating equation")

def matrix(a):
    return "!!["+";\n     ".join(",".join(map(str,row)) for row in a)+"]"


def cases(text):
    for i in range(41):
        label=f"{i:02}"
        sm=re.search(r"def s"+label+r"\s*:[^=]+?=\s*!\[([^\]]+)\]",text)
        gm=re.search(r"def C"+label+r"\s*:[^=]+?=\s*!!\[([^\]]+)\]",text)
        s=list(map(int,sm.group(1).split(",")))
        G=[list(map(int,line.split(","))) for line in gm.group(1).split(";")]
        assert len(s)==N and sum(s)==29
        assert len(G)==N and all(len(row)==N for row in G)
        t,Q,D,n,r,miss=separation(s,G)
        print(label,"grid",prod(x+1 for x in s[:-1]),"shell",n,
              "rank",r,"moment",miss,flush=True)
        yield f"""def Q{label} : Sq 6 :=
  {matrix(Q)}

def D{label} : Sq 6 :=
  {matrix(D)}

theorem cert{label} : Certificate s{label} C{label} Q{label} {t} := by
  unfold Certificate
  ext i j
  have tt : ∀ z : J × J,
    ((28:ℤ) • Q{label} + C{label} * diagonal s{label} * Q{label}) z.1 z.2 =
      (({t}:ℤ) • C{label}) z.1 z.2 := by decide +kernel
  exact tt (i,j)

theorem reject{label} (h : Model X f s{label} C{label}) : False :=
  Shell.reject (D:=D{label}) h (by rfl) cert{label} (by decide) (by decide +kernel) (by decide +kernel)

#print axioms reject{label}
"""


def main():
    p=ArgumentParser(description=__doc__)
    p.add_argument("--dir",type=Path,default=Path(__file__).resolve().parents[1]/"Six29")
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    def file(name,text):
        path=args.dir/(name+".lean")
        if args.write:
            path.write_bytes(text.encode())
        else:
            assert path.read_bytes()==text.encode(),path
        print(path.name,sha256(text.encode()).hexdigest(),flush=True)
    rows=list(cases((args.dir/"Basic.lean").read_text()))
    bounds=[0,8,16,24,31,36,41]
    names=[]
    for i,(a,b) in enumerate(zip(bounds,bounds[1:])):
        name=f"ShellBatch{i}"
        names.append(name)
        file(name,"""import Six29.Shell

namespace Six29
open Exact Matrix Shell

set_option maxHeartbeats 50000000
set_option maxRecDepth 10000

variable {X : Sq 29} {f : I → J}

"""+"\n".join(rows[a:b])+"\nend Six29\n")
    file("Reject","".join(f"import Six29.{name}\n" for name in names)+
         "\n/-! # Every one of the 41 six-class leaves fails a second-moment condition. -/\n")


if __name__=="__main__":
    main()
