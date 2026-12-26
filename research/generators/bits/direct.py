from extra import *
def generate():
 for h,A in rows():
  if h in (808841,858226):continue
  q,iso,T,S,forced,U=solve(A)
  assert not set(S)&set(T)
  perm=S + sorted(set(range(29))-set(S)-set(T)) + T
  assert sorted(perm)==list(range(29))
  anchor=perm.index(iso[0]) if iso else 29
  f=len(S);t=len(T)
  E=A[np.ix_(perm,perm)]
  B=E if iso else 1+4*E
  G=1+4*E+28*np.eye(29,dtype=np.int64)
  energy=abs(G[:f,:f]).sum().item()
  if forced and t*(f-1)<=28:
   U=[(q-1,((np.array(z)-np.array(U[0][1]))%q).tolist())for _,z in U]
   forced=False
  assert t*(f-1)>28 if forced else f*f*t>energy
  t=(28//(f-1) if forced else energy//(f*f))+1
  assert np.all(E[:,29-t:]==E[:,28:29])
  zz=[]
  for i,(u,z) in enumerate(U):
   z=np.array(z)[perm]
   v=z@B;v[i]-=1;v[0]-=u
   assert np.all(v%q==0)
   if forced:assert u==0
   else:assert 0<u<q
   zz.append((u,[(int(j),int(v))for j,v in enumerate(z)if v]))
  payload=[sum((int(t)+4)<<(3*j)for j,t in enumerate(r))for r in E]
  yield h,q,anchor,f,t,int(forced),payload,zz,perm
if __name__=='__main__':
 data=list(generate())
 print('N',len(data),'zsum',sum(len(z)for *_,zz,_ in data for _,z in zz),'twins',sum(r[4] for r in data),'rows',sum(r[3]for r in data))
 print(collections.Counter((r[1],r[2]==29,r[5])for r in data))
