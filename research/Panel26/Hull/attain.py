#!/usr/bin/env python3
"""Construct a 29 by 29 sign matrix with a 28-row and a 26-column panel.

A Paley matrix of order 28 is used only to propose a witness. The
determinant certificate and both sets of inner products are independently
verified in Lean. No floating point arithmetic is required.
"""
from math import gcd, prod
from itertools import combinations
from pathlib import Path
import argparse

HERE = Path(__file__).resolve().parent
ORDER=29
TARGET=2**28*315*7**12


def unpack(i):
    return i%3,(i//3)%3,i//9


def pack(a,b,c):
    return a%3+3*(b%3)+9*(c%3)


def sub(i,j):
    return pack(*(x-y for x,y in zip(unpack(i),unpack(j))))


def square(i):
    # Arithmetic modulo T^3 - T - 1 over F_3.
    a,b,c=unpack(i)
    return pack(a*a+2*b*c,2*a*b+2*b*c+c*c,b*b+2*a*c+c*c)


def dot(x,y):
    return sum(a*b for a,b in zip(x,y))


def example():
    squares={square(i) for i in range(1,27)}
    assert len(squares)==13
    H=[[1]*28]+[[1]+[1 if sub(i,j) in squares else -1 for j in range(27)] for i in range(27)]
    assert all(dot(x,y)==0 for x,y in combinations(H,2))
    orientation=[prod(row[:3]) for row in H]
    correlation=[dot(orientation,col) for col in zip(*H)]
    assert set(correlation[3:])=={-4,4,12}
    X=[]
    for i in range(1,28):
        r=[orientation[i]*t for t in H[i]]
        u=r[:3]+[1]
        assert sum(u)%4==0
        X.append(r[3:]+[t-sum(u)//2 for t in u])
    q=[2]*25+[-1]*3+[-3]
    r=[(4-t)//8 for t in correlation[3:]]+[-2]*3+[1]
    assert all(dot(t,q)==dot(t,r)==0 for t in X)
    x=[1 if t>0 else -1 for t in q]
    y=[1 if 56*b>14*a else -1 for a,b in zip(q,r)]
    assert dot(x,q)*dot(y,r)-dot(x,r)*dot(y,q)==1260
    X.extend((x,y))
    assert all(abs(a)==1 for row in X for a in row)
    return X


def triangular(A):
    # Swap columns only, thereby retaining the prescribed row panel.
    n=len(A)
    L=[[int(i==j) for j in range(n)] for i in range(n)]
    Y=[row[:] for row in A]
    X=[row[:] for row in A]
    for k in range(n):
        t=next(t for t in range(k,n) if Y[k][t])
        for row in X+Y:
            row[k],row[t]=row[t],row[k]
        for i in range(k+1,n):
            a,b=Y[k][k],Y[i][k]
            if b==0:
                continue
            row=[a*x-b*y for x,y in zip(L[i],L[k])]
            g=gcd(*row)
            L[i]=[x//g for x in row]
            Y[i]=[(a*x-b*y)//g for x,y in zip(Y[i],Y[k])]
    assert [[dot(row,col) for col in zip(*X)] for row in L]==Y
    assert all(Y[i][j]==0 for i,j in combinations(reversed(range(n)),2))
    assert abs(prod(Y[i][i] for i in range(n)))==TARGET*abs(prod(L[i][i] for i in range(n)))
    return X,[row[:i+1] for i,row in enumerate(L)]


def data():
    X,L=triangular(example())
    rows=[sum((y<0)<<j for j,y in enumerate(row)) for row in X]
    T=list(range(28))
    all_cols=list(zip(*X))
    S=[j for j in range(29) if sum(abs(dot(all_cols[j],t))>1 for t in all_cols)<=4]
    assert len(S)==26
    assert all(abs(dot(X[i],X[j]))==1 for i,j in combinations(T,2))
    assert all(abs(dot(all_cols[i],all_cols[j]))==1 for i,j in combinations(S,2))
    print("Rows",T)
    print("Columns",S)
    print("Absolute determinant",TARGET)
    omitted=sorted(set(range(29))-set(S))
    return rows,L,omitted


def generate():
    rows,L,omitted=data()
    left=",\n  ".join(str(row) for row in L)
    excluded=",".join(map(str,omitted))
    return f"""import Order29.Panel.Bound

/-!
# A sharp witness for the restricted determinant bound

The construction in attain.py builds this matrix from an order-28
Paley matrix. Here the verification depends only on its explicit signs
and on a triangular multiplier checked by Exact.check.
-/
namespace Panel26.Hull.Attain

open Exact Matrix

private def bits : Bits := {rows}
private def mult : Coeff := [
  {left}]

def X : Sq 29 := matrix 29 bits

def T : SetN 29 := ({{28}} : SetN 29)ᶜ

def S : SetN 29 := ({{{excluded}}} : SetN 29)ᶜ

theorem signs : Signs X := isSign _ _

set_option maxHeartbeats 16000000 in
theorem value : X.det.natAbs = 2^28 * (315*7^12) :=
  check 29 mult bits _ (by decide +kernel)

theorem size : T.card = 28 ∧ S.card = 26 := by
  simp only [T,S,Finset.card_compl,Fintype.card_fin]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16000 in
theorem rows : DoublePanel.Panel X T := by
  unfold DoublePanel.Panel
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16000 in
theorem columns : DoublePanel.Panel Xᵀ S := by
  unfold DoublePanel.Panel
  decide +kernel

#print axioms value
#print axioms rows
#print axioms columns

end Panel26.Hull.Attain
"""


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write",action="store_true")
    opts=parser.parse_args()
    path=HERE/"Attain.lean"
    output=generate()
    if opts.write:
        path.write_text(output)
    elif path.read_text()!=output:
        raise SystemExit("Witness changed")
    print("Attain.lean checked")
