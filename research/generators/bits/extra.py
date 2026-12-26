import numpy as np
import itertools,sys,struct,collections
def rows():
 s=set(map(int,open('separate.txt')))
 for l in open('out/left.txt'):
  h,d,*lo=map(int,l.split())
  if h in s:continue
  a=np.zeros((29,29),dtype=np.int64)
  a[np.tril_indices(29,-1)]=[(x-1)//4 for x in lo]
  yield h,a+a.T
def rref(B,q):
 a=np.hstack([B.copy()%q,np.eye(29,dtype=np.int64)])
 pivot=[]
 for j in range(29):
  c=len(pivot)
  p=np.flatnonzero(a[c:,j])
  if len(p)==0:continue
  k=c+p[0]
  a[[c,k]]=a[[k,c]]
  b=a[c]*pow(int(a[c,j]),-1,q)%q
  a=(a-a[:,j,None]*b[None,:])%q
  a[c]=b;pivot.append(j)
 z=np.zeros((29,29),dtype=np.int64)
 z[pivot]=a[:len(pivot),29:]
 C=(np.eye(29,dtype=np.int64)-z@B)%q
 return C,z
def solve(A):
 occ=collections.defaultdict(list)
 for i,r in enumerate(A):occ[tuple(r)].append(i)
 T=max(occ.values(),key=len);t=len(T)
 iso=occ[(0,)*29]
 B=A if iso else 1+4*A
 G=1+4*A+28*np.eye(29,dtype=np.int64)
 for q in [2,3,5,7,101]:
  C,Z=rref(B,q)
  sets=collections.defaultdict(list);D={}
  for i,c in enumerate(C):
   u=np.flatnonzero(c)
   v=1 if len(u)==0 else pow(int(c[u[0]]),-1,q)
   D[i]=v
   sets[tuple(v*c%q)].append(i)
  for shape,S in sorted(sets.items(),key=lambda item: -len(item[1])):
   if len(S)<2:continue
   forced=max(shape)==0
   h=len(S)
   over=t*(h-1)>28 and forced
   cost=abs(G[np.ix_(S,S)]).sum()
   if not over and t*h*h<=cost:continue
   # prefer small subcliques when possible
   def score(F):
    return t*len(F)**2>abs(G[np.ix_(F,F)]).sum() or (forced and t*(len(F)-1)>28)
   while 1:
    F=next((S[:i]+S[i+1:] for i in range(len(S)) if score(S[:i]+S[i+1:])),None)
    if F is None:break
    S=F
   U=[]
   if forced:
    for i in S:U.append((0,Z[i].tolist()))
   else:
    for i in S:
     d=D[S[0]]*pow(D[i],-1,q)%q
     U.append((q-d,((Z[i]-d*Z[S[0]])%q).tolist()))
   for i,(u,z) in zip(S,U):
    v=np.array(z)@B;v[i]-=1;v[S[0]]-=u
    assert np.all(v%q==0)
   return q,iso,T,S,forced,U
