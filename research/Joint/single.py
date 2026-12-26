#!/usr/bin/env python3
"""Exact, one-sided obstruction by the inverse form and second moments.

Given a compressed table, recover a polynomial certificate for each
entry with at least seven classes. No numerical linear algebra is used.
The program never takes a coverage assumption about the upstream archive.
"""
from collections import Counter
from itertools import product
from math import gcd,isqrt
from pathlib import Path
import argparse
from verify import check,load
ROOT=Path(__file__).resolve().parent
P=31


def reduced(W,C):
    """Solve (28I+CW)B=dC over the integers and check the identity."""
    n=len(W)
    A=[[28*(i==j)+W[j]*C[i][j]for j in range(n)]for i in range(n)]
    M=[row+list(c) for row,c in zip(A,C)]
    d=1
    for k in range(n):
        a=M[k]
        p=a[k]
        check(p,'zero pivot')
        for j,row in enumerate(M):
            if j==k:continue
            vals=[p*x-row[k]*y for x,y in zip(row,a)]
            check(all(v%d==0 for v in vals),'nonintegral elimination')
            M[j]=[v//d for v in vals]
        d=p
    B=[r[n:] for r in M]
    div=gcd(d,*[x for r in B for x in r])
    B=[[x//div for x in r]for r in B]
    d//=div
    check(d!=0 and all(B[i][j]==B[j][i] and
          sum(a*b[j]for a,b in zip(A[i],B))==d*C[i][j]
          for i in range(n)for j in range(n)),'inverse identity failed')
    return B,d


def roots(a,b,c,cap):
    """All v with a*v^2+2*b*v+c=0, before size/parity restrictions."""
    if a:
        disc=b*b-a*c
        if disc>=0 and isqrt(disc)**2==disc:
            for t in sorted({-b+isqrt(disc),-b-isqrt(disc)}):
                if t%a==0:yield t//a
    elif b:
        if c%(2*b)==0:yield -c//(2*b)
    elif c==0:
        yield from range(-cap,cap+1,2)


def vectors(W,B,d):
    # Prefix coordinates are ordered by decreasing class size, so the
    # largest sum can be recovered by one quadratic equation.
    for x in product(*(range(-v,v+1,2)for v in W[1:])):
        b=sum(t*s for t,s in zip(B[0][1:],x))
        c=sum(t*sum(a*b for a,b in zip(row[1:],x))for t,row in zip(x,B[1:]))-d
        for v in roots(B[0][0],b,c,W[0]):
            if abs(v)<=W[0] and (v-W[0])%2==0 and (v+sum(x))%4==1:
                yield (v,*x)


def dot(a,b):
    return sum(x*y for x,y in zip(a,b))


def separator(cols,t):
    """A linear functional over F_31, checked directly after discovery."""
    equations=[list(x)+[0] for x in cols]+[list(t)+[1]]
    basis={}
    for row in equations:
        for j,r in basis.items():
            if row[j]:
                row=[(a-row[j]*b)%P for a,b in zip(row,r)]
        k=next((j for j,v in enumerate(row)if v%P),None)
        if k is not None:
            check(k<len(t),'no separator')
            inv=pow(row[k],-1,P)
            basis[k]=[v*inv%P for v in row]
    f=[0]*len(t)
    for k in reversed(basis):
        row=basis[k]
        f[k]=(row[-1]-dot(row,f))%P
    check(all(dot(f,x)%P==0 for x in cols)and dot(f,t)%P==1,'invalid separator')
    return f


def test(W,C):
    B,d=reduced(W,C)
    n=len(W)
    pairs=[(i,j)for i in range(n)for j in range(i+1)]
    t=(29,*(28*W[i]*(i==j)+W[i]*C[i][j]*W[j]for i,j in pairs))
    cols=[]
    for u in vectors(W,B,d):
        check(dot(u,[dot(u,r)for r in B])==d,'invalid root')
        cols.append((1,*(u[i]*u[j]for i,j in pairs)))
    f=separator(cols,t)
    return len(cols),f


def run(keys):
    stats=Counter()
    data=[]
    for i,key in enumerate(keys):
        _,W,C,_=load(key)
        if len(W)<=6:
            stats['six or fewer classes']+=1
            continue
        try:
            n,f=test(W,C)
        except ValueError as e:
            raise ValueError((i,key,e)) from e
        stats['empty box' if n==0 else 'nonempty separated']+=1
        stats['vectors']+=n
        data.append(' '.join(map(str,[i,n,*f])))
    print('Integer energy and mod-31 test',dict(stats))
    print('Excluded',len(data),'of',len(keys),'by direct one-sided tests')
    return '\n'.join(data)+'\n'


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--input',type=Path,default=ROOT/'keys.txt')
    ap.add_argument('--save',type=Path)
    args=ap.parse_args()
    keys=[tuple(map(int,s.split()))for s in args.input.read_text().splitlines()]
    data=run(keys)
    if args.save:args.save.write_text(data)
    else:
        check(data==(args.input.parent/'separators.txt').read_text(),'unexpected polynomial list')
        print('All recorded separators coincide.')


if __name__=='__main__':main()
