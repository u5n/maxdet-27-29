#!/usr/bin/env python3
"""Diagnostic for greedy growth by descending determinant and then
column. Selection compares the whole sequence, so columns must respect
every earlier comparison, including after any twin permutation.
This script uses only a subset of the implied comparisons.
"""
from collections import Counter
from caps import rate,GRID,F,ceilq
from frame import CUT,root
import sys

def push(det,K,v):
 r=len(v)
 u=[sum(a*b for a,b in zip(v,row))for row in K]
 n=27*det-sum(a*b for a,b in zip(u,v))
 adj=[tuple((n*K[i][j]+u[i]*u[j])//det for j in range(r))+(-u[i],)for i in range(r)]
 return n,tuple(adj+[tuple(-t for t in u)+(det,)])

def trial(G,anchor=0):
 r=len(G)
 D=1;K=();m=27-r
 pred=[];steps=[]
 for i,w in enumerate(G):
    v=w[:i];h=tuple(sum(a*b for a,b in zip(row,v))for row in K)
    P,L=push(D,K,v)
    ts=tuple(j for j in range(i)if all(G[i][k]==G[j][k]for k in range(r)if k!=i and k!=j))
    steps.append((D,P,h,v,ts))
    D,K=P,L
    if i+1==anchor: fixed_D,fixed_K=D,K
 l=0;u=4*GRID+1
 if D*rate(m,l)[0]>CUT:l=-23*GRID
 else:
    while l+1<u:
        j=(l+u)//2
        if D*rate(m,j)[0]<=CUT:l=j
        else:u=j
 floor=max(root(CUT*D**(m-1),m),D*(23*GRID+l)//GRID)
 if floor>=D*27:return
 def go(x,e,b):
    i=len(x)
    if i==anchor and anchor:
        u=[sum(a*b for a,b in zip(x,row))for row in fixed_K]
        if any(fixed_K[j][j]*e+u[j]**2>fixed_D**2 for j in range(i)):return
    if i==r:
      yield tuple(w+(t,)for w,t in zip(G,x))+(x+(27,),)
      return
    d,c,h,v,twin=steps[i]
    if i>=anchor and (e>c or (e==c and x>v)):return
    tmax=min((x[j]for j in twin),default=7)
    value=sum(a*b for a,b in zip(h,x))
    for t in ((-1,3)if b else(-1,3,-5,7)):
      if t>tmax:continue
      E=(e*c-(d*t-value)**2)//d
      if E*D<=c*floor:continue
      yield from go(x+(t,),E,b or t not in (-1,3))
 yield from go((),27,any(t in (-5,7)for w in G for t in w))
def consistent(H):
    # Only for the four strict labels, which induce matchings.
    pairs=sum(H[i][j]!=-1 for i in range(8) for j in range(i))
    if not pairs:return True
    # The induced 8-point matching has independence number 8-pairs.
    # Look for a forbidden independent set containing the new vertex.
    r=len(H)
    nbr=[sum(1<<j for j in range(r) if H[i][j]==-1)for i in range(r)]
    def test(mask,goal):
        if goal==0:return True
        while mask.bit_count()>=goal:
            t=mask&-mask
            mask-=t
            if test(mask&nbr[t.bit_length()-1],goal-1):return True
        return False
    return not test(nbr[-1],8-pairs)

if __name__=='__main__':
 anchor=int(sys.argv[2])
 strict=len(sys.argv)>3 and sys.argv[3]=="strict"
 if strict:assert anchor==8
 if anchor==0:L=[((27,),)]
 else:
    from caps import groups
    from pages import read
    from frame import flat
    with open(sys.argv[1])as f:data,_=read(f,anchor+1)
    _,kept=groups(anchor,data[anchor])
    L=[tuple(tuple(row)for row in g)for g,e in data[anchor]if flat(g)in kept]
 if strict:
    from frame import frame
    L=[g for g in L if frame(g)[4]>=261257803334]
    assert len(L)==4
 for r in range(max(anchor,1),15):
    M=[]
    for G in L:
        for H in trial(G,anchor):
            if strict and not consistent(H):continue
            M.append(H)
            if len(M)>5000:break
        if len(M)>5000:break
    print('sum',r+1,len(L),len(M),'partial'if len(M)>5000 else 'entire',flush=True)
    L=M
    if len(L)>1500:break
