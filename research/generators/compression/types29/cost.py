import itertools, math, collections,time
P=320**2*4**4
U=343**2*4**4
C=collections.Counter();S=[];O=[];CAP={} 
def extends(M,D,s,i,rows,Q,T):
 C['calls'+str(i)] += 1
 for mask in range(1<<i):
  if sum(s[j]for j in range(i)if mask>>j&1)>=26 and all(rows[j][k]==1 for j in range(i)for k in range(j)if mask>>j&1 and mask>>k&1):C['early'+str(i)]+=1;return
 
 if i==5:
  C['leaves'] += 1
  q=math.isqrt(D)
  if q%16 or q*q!=D:return
  C['square']+=1
  G=[tuple(rows[k][j] if j<k else 1 if j==k else rows[j][k]for j in range(i))for k in range(i)]
  k=len(set(G));C['classes'+str(k)]+=1;S.append((q//16,s,rows,G))
  for mask in range(1<<i):
   if sum(s[j] for j in range(i) if mask>>j&1)>=26 and all(G[j][k]==1 for j in range(i) for k in range(j) if mask>>j&1 and mask>>k&1):C['panel'+str(k)]+=1;break
  else:
   C['alive'+str(k)]+=1;O.append((q//16,s,rows,G))
  return
 for R in itertools.product(*(Q[i][j]for j in range(i))):
  C['trials'+str(i)]+=1
  X=[x*s[j]for j,x in enumerate(R)]
  b=[sum(M[k][j]*R[j] for j in range(i))for k in range(i)]
  d=(28+s[i])*D-s[i]*sum(X[j]*b[j] for j in range(i))
  if d<T[i]:continue
  if i==4:
   extends(None,d,s,i+1,rows+[R],Q,T);continue
  z=[sum(X[k]*M[k][j]for k in range(i))for j in range(i)]
  B=[[((M[k][j]*d+b[k]*z[j]*s[i])//D)for j in range(i)]+[-b[k]*s[i]]for k in range(i)]+[[-x for x in z]+[D]]
  extends(B,d,s,i+1,rows+[R],Q,T)
if __name__=='__main__':
 start=time.time()
 for num,t in enumerate(a for a in itertools.combinations_with_replacement(range(1,30),5)if sum(a)==29):
  s=t[::-1];H=math.prod(28+x for x in s)
  Q=[[[c for c in range(-27,29,4) if c*c*x*y*H<=(H-P)*(28+x)*(28+y)]for y in s]for x in s]
  T=[(P-1)//math.prod(28+x for x in s[i+1:])+1 for i in range(5)]
  extends([],1,s,0,[],Q,T)
  if True:print(num,t,C['trials4'],C['leaves'],len(O),time.time()-start,flush=True)
 print(C);print('keys',collections.Counter((k,len(set(g)))for k,s,r,g in O))
