#!/usr/bin/env python3
"""Exact profile count with descending energy, conditional envelope,
and necessary residue tests. These counts are external diagnostics.
The two profiles are sorted separately. No actual realizability is
claimed for a retained profile pair.
"""
from math import gcd
from collections import Counter
from frame import flat,CUT
from pages import read
from caps import details,groups,rate,GRID,ceilq,F
from tails import allprofiles
from functools import lru_cache
import sys

def trial(g,e):
 data,idx,k,primary=details(g,e)
 r,h,b,label,D,lo=data
 K=[[((b>>((h+12)*((r+i)*r+r-1-j)))%2**(h+12))-2**h for j in range(r)] for i in range(r)]
 m=27-r
 cap=ceilq((F(primary,D)-23)*GRID)
 upper,_=rate(m-1,cap)
 count=Counter()
 strong=F(CUT)/upper;pool=[]
 for x in allprofiles(g):
    u=[sum(a*c for a,c in zip(x,row)) for row in K]
    E=27*D-sum(a*c for a,c in zip(x,u))
    if E<=strong:continue
    if any(K[i][i]*E+u[i]*u[i]>D*D for i in range(r)):continue
    b=max(0,ceilq((F(E,D)-23)*GRID))
    pool.append((E,x,u,b,int(-5 in x or 7 in x)))
 assert max(q[0]for q in pool)==primary
 pool.sort(reverse=True)
 twins=[(i,j)for i in range(r)for j in range(i)if
    all(g[i][k]==g[j][k]for k in range(r)if k!=i and k!=j)]
 count['main']=len(e)
 for E,x,u,b,busy in pool:
    if E<=lo:continue
    if D*rate(m,b)[0]<=CUT:continue
    count['best']+=1
    z=gcd(4*D,*(4*(u[i]-u[j])for i,j in twins))
    for H,y,v,c,other in pool:
        if E<H or busy+other>1:continue
        count['ordered']+=1
        if E*rate(m-1,c)[0]<=CUT:continue
        count['two_steps']+=1
        residue=(-D-sum(a*t for a,t in zip(u,y)))%z
        best=min(residue,z-residue)
        if (E*H-best**2)*rate(m-2,c)[0]<=CUT*D:continue
        count['residue']+=1
 return count

if __name__=='__main__':
 ranks=list(map(int,sys.argv[2:]))
 with open(sys.argv[1])as f:data,_=read(f,max(ranks)+1)
 for r in ranks:
    _,kept=groups(r,data[r])
    targets={flat(g):(g,e)for g,e in data[r]}
    total=Counter()
    for j,label in enumerate(sorted(kept)):
        result=trial(*targets[label]);total+=result
        print('row',r,j,*[result[key]for key in ('main','best','ordered','two_steps','residue')],flush=True)
    print('sum',r,len(kept),dict(total),flush=True)
