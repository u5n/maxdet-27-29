from itertools import combinations
from pathlib import Path
root=Path('maxdet-27-29/research/Six29')
base=root.parent/'Types29'
edges=[(i,j) for j in range(1,6) for i in range(j)]
ds='abcdef'
es='xyzuvwpqrlghijk'
def q(i,j,d=ds,e=es):
 return d[i] if i==j else e[edges.index(tuple(sorted((i,j))))]
def params(n):
 return ' '.join(ds[:n]+es[:n*(n-1)//2])
def co(i,j):
 return '(minor3 '+' '.join(q(k,l)for k in range(4)if k!=i for l in range(4)if l!=j)+')'
def D(L):
 n=len(L);xs=' '.join(q(i,j)for i,j in edges if i in L and j in L)
 name='D'+str(n)+(''if L[-1]==n-1 else '_'+str(L[-1]))
 return f'def {name} (s : Shape) ({xs} : Int) :=\n  delta{n} '+' '.join('(diag s.'+ds[d]+')'for d in L)+'\n    '+'\n    '.join(' '.join('(s.'+ds[i]+'*s.'+ds[j]+'*'+q(i,j)+')'for i in range(j)if i in L)for j in L[1:])+'\n\n'
def independent(n):
 m=n*(n-1)//2
 conditions=[]
 for b in range(1,n+1):
  for subset in combinations(range(n),b):
   if n-1 not in subset:continue
   cond=['25 < '+'+'.join('s.'+ds[j]for j in subset)]
   cond+= [q(i,j)+' = 1' for i,j in combinations(subset,2)]
   conditions.append('('+' ∧ '.join(cond)+')')
 return f'def panel{n} (s : Shape) ({" ".join(es[:m])} : Int) : Bool :=\n  decide ('+' ∨\n    '.join(conditions)+')\n\n'
s=(base/'Kernel.lean').read_text().split('def D3')[0]
s=s.replace('five-class','six-class').replace('Types29.Scalar','Six29.Scalar').replace('8192','24576')
s=s.replace('  e : Int\n','  e : Int\n  f : Int\n').replace('  l : Int\n','  l : Int\n'+''.join('  '+x+' : Int\n'for x in es[-5:]))
s=s.replace('s.c*s.d*s.e','s.c*s.d*s.e*s.f').replace('26214400','734003200').replace('(a b c d e : Int)', '(a b c d e f : Int)').replace('diag d * diag e)','diag d * diag e * diag f)')
s+='def delta2 (a b x : Int) := a*b-x*x\n\n'
s+='def cross ('+params(4)+' p q r l g h i j k : Int) :=\n  delta4 '+params(4)+' * k'
for i in range(4):
 for j in range(i,4):
  b=q(i,4)+'*'+q(j,5) if i==j else '('+q(i,4)+'*'+q(j,5)+'+'+q(j,4)+'*'+q(i,5)+')'
  s+=('\n    + 'if (i+j)%2 else '\n    - ')+b+'*'+co(i,j)
s+='\n\n'
def smallset(n,j):return list(range(n-1))+[j]
def dname(n,j):return 'D'+str(n)+('_'+str(j)if j!=n-1 else '')
def dargs(n,j,lean=False):
 L=smallset(n,j)
 return ' '.join((f'(C {u} {v})' if lean else q(u,v))for u,v in edges if u in L and v in L)
def dcall(n,j,lean=False):
 if n==1:return 'diag s.a' if not lean else 'Scalar.diag (sizes f 0)'
 return dname(n,j)+(' (shape (sizes f)) 'if lean else ' s ')+dargs(n,j,lean)
for n in range(2,6):
 for j in range(n-1,6):s+=D(smallset(n,j))
s+='def mixed5 (s : Shape) ('+' '.join(es)+' : Int) :=\n  cross '+' '.join('(diag s.'+d+')'for d in ds[:4])+'\n    '+'\n    '.join(' '.join('(s.'+ds[i]+'*s.'+ds[j]+'*'+q(i,j)+')'for i in range(j))for j in range(1,6))+'\n\n'
s+='def D6 (s : Shape) ('+' '.join(es)+' : Int) :=\n  ('+dcall(5,4)+' * '+dcall(5,5)+' -\n    (mixed5 s '+' '.join(es)+') ^ 2) / '+dcall(4,3)+'\n\n'
for n in range(2,7):s+=independent(n)
s+='def duplicates ('+' '.join(es)+' : Int) : Bool :=\n  decide ('+' ∨\n    '.join('('+q(i,j)+' = 1 ∧ '+' ∧ '.join(q(i,k)+' = '+q(j,k)for k in range(6)if k not in (i,j))+')'for i,j in edges)+')\n\n'
s+='''
def step (d t : Int) := (t + d/t)/2

def gap (d : Int) : Bool :=
  let v := step d (step d (step d (step d (step d 180000))))
  let u := if d < v*v then v-1 else v
  decide (u*u < d ∧ d < (u+1)*(u+1))

def known : List (Shape × Code) := [
'''
rows=[]
for line in open('work/types29/list.txt'):
 A=line.split()
 rows.append('  (⟨'+','.join(A[1:7])+'⟩, ⟨'+','.join(A[7:])+'⟩)')
s+=',\n'.join(rows)+']\n\n'
s+='def leaf (s : Shape) ('+' '.join(es)+' : Int) : Bool :=\n  let d := '+dcall(6,5)+'\n  decide (d < target s) || gap (28 * (d / weight s)) || panel6 s '+' '.join(es)+' ||\n  duplicates '+' '.join(es)+' || decide ((s,⟨'+','.join(es)+'⟩) ∈ known)\n\n'
def previous(n,i,lean=False):
 return [f'(C {j} {n-1}) = (C {j} {n})' if lean else f'{q(j,n-1)} = {q(j,n)}' for j in range(i)]
def lex(n,i,lean=False):
 if lean:return ' ∧ '.join([f'sizes f {n-1} = sizes f {n}']+previous(n,i,True)+[f'C {i} {n} < C {i} {n-1}'])
 return ' ∧ '.join([f's.{ds[n-1]} = s.{ds[n]}']+previous(n,i)+[q(i,n)+' < '+q(i,n-1)])
def tmul(n,lean=False):
 return ''.join(f' * Scalar.diag (sizes f {j})' if lean else ' * diag s.'+ds[j]for j in range(n+1,6))
def partial(n,i,lean=False):
 return dcall(n,n-1,lean)+' * '+dcall(i+2,n,lean)+tmul(n,lean)+' < '+dcall(i+1,i,lean)+' * '+('Scalar.target (shape (sizes f))'if lean else 'target s')
for n in range(5,0,-1):
 m=n*(n-1)//2
 x=' '.join(es[:m])
 s+=f'def level{n} (s : Shape)'+(f' ({x} : Int)'if m else '')+' : Bool :=\n'
 if n==1:s+='  decide (25 < s.a) ||\n'
 else:
  s+=f'  panel{n} s {x} ||\n'
  if n>2:s+=f'  decide (D{n} s {x}'+tmul(n-1)+' < target s) ||\n'
 for i in range(n):
  s+='  (rangeFor s '+' '.join('s.'+ds[k]for k in [i,n]+[j for j in range(6)if j not in [i,n]])+').all fun '+q(i,n)+' =>\n'
  if i+1<n:s+='  decide ('+lex(n,i)+') ||\n  decide ('+partial(n,i)+') ||\n'
 s+='    '+('leaf'if n==5 else 'level'+str(n+1))+' s '+' '.join(es[:m+n])+'\n\n'
s+='end Six29.Scalar\n'
if __name__=='__main__':(root/'Kernel.lean').write_text(s)
