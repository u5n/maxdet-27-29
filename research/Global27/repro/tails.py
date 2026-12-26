#!/usr/bin/env python3
"""Compare two exact single-profile tests at retained maximum labels.

Counts include no claim about realizability of individual profiles. The
enumeration is external and is intended to measure the effect of changing
the necessary threshold in the remaining search.
"""
from pathlib import Path
from collections import Counter
from frame import flat,CUT
from pages import read
from caps import details,groups,rate,GRID,ceilq,F
import sys

def allprofiles(g):
 r=len(g)
 pred=[]
 for i in range(r):
    pred.append([j for j in range(i) if all(g[i][k]==g[j][k]for k in range(r)if k!=i and k!=j)])
 def go(x,b):
    if len(x)==r:yield x;return
    i=len(x)
    for t in ((-1,3)if b else (-1,3,-5,7)):
      if all(x[j]>=t for j in pred[i]):yield from go((*x,t),b or t not in (-1,3))
 yield from go((),any(x in (-5,7)for row in g for x in row))

def test(g,e):
 data,idx,k,primary=details(g,e)
 r,h,b,label,D,lo=data
 K=[[((b>>((h+12)*((r+i)*r+r-1-j)))%2**(h+12))-2**h for j in range(r)] for i in range(r)]
 M=primary
 m=27-r
 cap=ceilq((F(M,D)-23)*GRID)
 bound,p=rate(m-1,cap)
 count=Counter()
 strong=F(CUT)/bound;plain=F(CUT*D**(m-1),M**(m-1))
 largest=0
 for x in allprofiles(g):
    u=[sum(a*c for a,c in zip(x,row)) for row in K]
    E=27*D-sum(a*c for a,c in zip(x,u))
    if any(K[i][i]*E+u[i]*u[i]>D*D for i in range(r)):continue
    largest=max(largest,E)
    count['all']+=1
    if E>lo:count['main']+=1
    if E>plain:count['plain']+=1
    if E>strong:count['strong']+=1
 assert largest==M and len(e)==count['main']
 return count

if __name__=='__main__':
 ranks=list(map(int,sys.argv[2:]))
 with open(sys.argv[1])as f:data,_=read(f,max(ranks)+1)
 for r in ranks:
    _,kept=groups(r,data[r])
    targets={flat(g):(g,e)for g,e in data[r]}
    total=Counter()
    for j,label in enumerate(sorted(kept)):
        count=test(*targets[label]);total+=count
        print('row',r,j,*[count[key]for key in ('main','all','plain','strong')],flush=True)
    print('sum',r,len(kept),dict(total),flush=True)
