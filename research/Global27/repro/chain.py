#!/usr/bin/env python3
"""External workload estimate for sorted profiles with an envelope at
each step. A state records a product of one-column bounds, the previous
value bin and whether an exceptional entry has already occurred.
No claims about realization of the retained ordered tuples are made.
"""
from collections import Counter
from frame import flat,CUT
from pages import read
from caps import details,groups,rate,GRID,ceilq,F
from tails import allprofiles
from functools import lru_cache
import sys

def chain(g,e,depth):
 data,idx,k,primary=details(g,e)
 r,h,b,label,D,lo=data
 K=[[((b>>((h+12)*((r+i)*r+r-1-j)))%2**(h+12))-2**h for j in range(r)] for i in range(r)]
 m=27-r
 freqs=Counter()
 for x in allprofiles(g):
    u=[sum(a*c for a,c in zip(x,row)) for row in K]
    E=27*D-sum(a*c for a,c in zip(x,u))
    if any(K[i][i]*E+u[i]*u[i]>D*D for i in range(r)):continue
    if E>0:freqs[E,int(-5 in x or 7 in x)]+=1
 bins=sorted(freqs,reverse=True)
 assert bins[0][0]==primary
 states={(D,0,0):1}
 out=[]
 for j in range(depth):
    @lru_cache(None)
    def ratio(E):
        return rate(m-j,max(0,ceilq((F(E,D)-23)*GRID)))[0]
    target=CUT*D**j
    nextStates=Counter()
    for (z,prev,used),n in states.items():
        for idx in range(prev,len(bins)):
            E,flag=bins[idx]
            if used+flag>1:continue
            u=ratio(E)
            if z*u.numerator<=target*u.denominator:break
            start=idx if idx==0 or bins[idx-1][0]!=E else idx-1
            nextStates[(z*E,start,used+flag)]+=n*freqs[E,flag]
    states=nextStates
    out.append((len(states),sum(states.values())))
    if len(states)>20000:break
 return out

if __name__=='__main__':
 r=8
 with open(sys.argv[1])as f:data,_=read(f,r+1)
 _,kept=groups(r,data[r])
 targets={flat(g):(g,e)for g,e in data[r]}
 total=Counter();limit=12
 for i,v in enumerate(sorted(kept)):
    result=chain(*targets[v],limit)
    print('row',r,i,*('%s/%s'%p for p in result),flush=True)
    for depth,(ns,count)in enumerate(result):total[depth]+=count
    limit=min(limit,len(result))
 print('sum',r,*(total[i]for i in range(limit)),flush=True)
