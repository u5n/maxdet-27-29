"""Proposal-only shape enumerator from the Panel26 exploration."""
import itertools, math
def gen(N,T,D):
 if N==0:
  if T==0:yield ()
  return
 for i in range(min(D,math.isqrt(N)),0,-1):
  for j in range(-1,2,2):
   for rest in decompose(N-i*i,T-i*j,i): 
    if not rest or rest[0]<=i*j or abs(rest[0])<i:yield (i*j,)+rest
import functools
@functools.lru_cache(None)
def decompose(N,T,D):return list(gen(N,T,D))
def split(N,T,S,D):
 for i in range(N+1):
  for x in decompose(i,T,D):
   for y in decompose(N-i,S,D):yield x,y
def shapes(a,b,r,s):
 m=r*s
 assert 4*m==27+a*a+b*b
 twice=[(p,q,h,k) for p in range(-4,5) for q in range(-4,5) for k in range(1,r) for h in range(1,s)
    if p*p+q*q==1+4*h*k and h*k<=m-7 and abs(a*p+b*q+2*r*h+2*s*k)<=12]
 for z in range(m-6):
  for C in itertools.combinations_with_replacement(twice,z):
   p,q,h,k=([x[i] for x in C]for i in range(4))
   dot=lambda x,y:sum(i*j for i,j in zip(x,y))
   if dot(p,q)!=a*b or dot(h,k)!=m-7:continue
   for A,B in split(r*r-dot(k,k),-r*a-dot(k,p),-r*b-dot(k,q),r-1):
    for D,E in split(s*s-dot(h,h),-s*a-dot(h,p),-s*b-dot(h,q),s-1):
     P=14+a*a-dot(p,p)-len(A)-len(D)
     Q=14+b*b-dot(q,q)-len(B)-len(E)
     if min(P,Q)<1:continue
     V=list(C)+[(1,0,0,k)for k in A]+[(0,1,0,k)for k in B]+[(1,0,h,0)for h in D]+[(0,1,h,0)for h in E]+[(1,0,0,0)]*P+[(0,1,0,0)]*Q
     if any(abs(a*p+b*q+2*r*h+2*s*k)>12 for p,q,h,k in V):continue
     assert len(V)==29
     yield V
def proj(a,b,r,s,V):
 W=[]
 for p,q,h,k in V:
  t=a*p+b*q+2*r*h+2*s*k
  u=(r*p+a*k,r*q+b*k,2*r*t-54*k)
  W.append(max(u,tuple(-v for v in u)))
 return tuple(sorted(W))
