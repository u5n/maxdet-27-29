#!/usr/bin/env python3
"""Expand the relative twin-class order of two exterior profiles.
The highest eight-set is fixed. Compare every possible replacement of
two of its points and apply the remaining-volume bound afterwards.
All counts are diagnostics and may contain repeated matrices.
"""
from collections import Counter
from frame import flat,CUT
from pages import read
from caps import details,groups,rate,GRID,ceilq,F
from tails import allprofiles
from duo import floor
import sys

def restore(g,x,y):
 r=len(g)
 twins=[[j for j in range(r) if all(g[i][k]==g[j][k]for k in range(r)if k!=i and k!=j)]for i in range(r)]
 def go(z):
    i=len(z)
    if i==r:
        yield tuple(z);return
    allowed=Counter(y[k]for k in twins[i])
    allowed.subtract(z[k]for k in twins[i] if k<i)
    for t,v in sorted(allowed.items()):
        if v<=0 or any(z[k]<t for k in twins[i] if k<i and x[k]==x[i]):continue
        yield from go(z+[t])
 yield from go([])

def det(M):
 M=[list(u)for u in M]
 d=1
 for i in range(len(M)-1):
    v=M[i][i]
    assert v>0
    for j in range(i+1,len(M)):
        for k in range(i+1,len(M)):
            M[j][k]=(v*M[j][k]-M[i][k]*M[j][i])//d
    d=v
 return M[-1][-1]

def assemble(g,e):
 data,idx,k,primary=details(g,e)
 r,h,b,label,D,lo=data
 K=[[((b>>((h+12)*((r+i)*r+r-1-j)))%2**(h+12))-2**h for j in range(r)] for i in range(r)]
 vals=[];m=27-r
 for x in allprofiles(g):
    u=[sum(a*c for a,c in zip(x,row)) for row in K]
    E=27*D-sum(a*c for a,c in zip(x,u))
    if any(K[i][i]*E+u[i]*u[i]>D*D for i in range(r)):continue
    vals.append((E,x))
 assert max(t[0]for t in vals)==primary
 vals.sort(reverse=True)
 _,head=floor(m,D,D)
 counts=Counter()
 for E,x in vals:
    if E<=head:break
    _,second=floor(m-1,D,E)
    for H,y in vals:
        if H>E or H<=second:continue
        counts['pairs']+=1
        hot=int(-5 in x or 7 in x)+int(-5 in y or 7 in y)+int(any(t in (-5,7)for v in g for t in v))
        if hot>1:continue
        limit,_=rate(m-2,max(0,ceilq((F(H,D)-23)*GRID)))
        for z in restore(g,x,y):
            counts['arrangements']+=1
            for t in ((-1,3) if hot else (-1,3,-5,7)):
                counts['blocks']+=1
                M=[list(g[i])+[x[i],z[i]]for i in range(r)]+[list(x)+[27,t],list(z)+[t,27]]
                if any(det([[a for k,a in enumerate(w)if k not in (i,j)]for l,w in enumerate(M)
                    if l not in (i,j)])>D for i in range(r)for j in range(i)):continue
                counts['swaps']+=1
                if det(M)*limit<=CUT:continue
                counts['high']+=1
 return counts

if __name__=='__main__':
 r=8
 with open(sys.argv[1])as f:data,_=read(f,r+1)
 _,kept=groups(r,data[r])
 targets={flat(g):(g,e)for g,e in data[r]}
 total=Counter()
 for i,v in enumerate(sorted(kept)):
    n=assemble(*targets[v])
    print('row',r,i,dict(n),flush=True)
    total+=n
 print('sum',r,dict(total),flush=True)
