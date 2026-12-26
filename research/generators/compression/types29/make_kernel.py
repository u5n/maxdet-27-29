from itertools import combinations,combinations_with_replacement
from pathlib import Path
root=Path('maxdet-27-29/research/Types29')
edges=[(i,j)for j in range(1,5) for i in range(j)]
ds='abcde'
es='xyzuvwpqrl'
def q(i,j,d=ds,e=es):
 return d[i] if i==j else e[edges.index(tuple(sorted((i,j))))]
def T(n):
 return ds[:n]+es[:n*(n-1)//2]
def params(n):
 return ' '.join(T(n))
def matrix_minor(n,i,j):
 return 'minor3 '+' '.join(q(k,l)for k in range(n)if k!=i for l in range(n)if l!=j)
def co(n,i,j):
 if n==4:return '('+matrix_minor(4,i,j)+')'
 a,b=[t for t in range(3)if t!=i]
 c,d=[t for t in range(3)if t!=j]
 return '('+q(a,c)+'*'+q(b,d)+'-'+q(a,d)+'*'+q(b,c)+')'
def det(n):
 k=n-1
 m=f'def delta{n} ({params(n)} : Int) : Int :=\n'
 m+=f'  delta{k} {params(k)} * {ds[k]}'
 for i in range(k):
  for j in range(i,k):
   m+=('\n    + 'if (i+j)%2 else '\n    - ')+(''if i==j else '2*')+q(i,k)+'*'+q(j,k)+'*'+co(k,i,j)
 return m+'\n\n'
def D(n):
 m=n*(n-1)//2
 return f'def D{n} (s : Shape) ({" ".join(es[:m])} : Int) :=\n  delta{n} '+' '.join('(diag s.'+d+')'for d in ds[:n])+'\n    '+'\n    '.join(' '.join('(s.'+ds[i]+'*s.'+ds[j]+'*'+q(i,j)+')'for i in range(j))for j in range(1,n))+'\n\n'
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
s='''import Init

/-!
# Integer arithmetic for the five-class generation

The diagonal entries are the norms of sums of rows in each class.
The determinant formulas expand a symmetric border by its last row
and column. All filters are connected to the matrix problem in the
companion proofs.
-/
namespace Types29.Scalar
set_option synthInstance.maxSize 8192

structure Shape where
  a : Int
  b : Int
  c : Int
  d : Int
  e : Int
  deriving DecidableEq

structure Code where
'''
for x in es:s+='  '+x+' : Int\n'
s+='''  deriving DecidableEq

def outside : List Int := [-27,-23,-19,-15,-11,-7,-3,1,5,9,13,17,21,25]

def diag (a : Int) := a*(28+a)
def weight (s : Shape) := s.a*s.b*s.c*s.d*s.e
def target (s : Shape) := 26214400 * weight s
def pair (a b x : Int) := diag a*diag b - (a*b*x)*(a*b*x)
def rangeFor (s : Shape) (a b c d e : Int) : List Int := outside.filter fun x =>
  decide (target s ≤ pair a b x * diag c * diag d * diag e)

def minor3 (a b c d e f g h i : Int) :=
  a*(e*i-f*h) - b*(d*i-f*g) + c*(d*h-e*g)

def delta3 (a b c x y z : Int) := minor3 a x y x b z y z c

'''
s+=det(4)+det(5)
for n in range(3,6):s+=D(n)
for n in range(2,6):s+=independent(n)
s+='''
def step (d t : Int) := (t + d/t)/2

/-- An estimate only supplies a candidate interval. The strict
inequalities are what certify the absence of a square. -/
def gap (d : Int) : Bool :=
  let u := step d (step d (step d (step d (step d 6400))))
  decide (u*u < d ∧ d < (u+1)*(u+1))

def s320 : Shape := ⟨18,4,3,3,1⟩
def s323 : Shape := ⟨19,4,3,2,1⟩
def s328 : Shape := ⟨16,5,4,3,1⟩
def s335 : Shape := ⟨19,4,3,2,1⟩
def c320 : Code := ⟨1,1,1,1,1,5,1,-3,1,1⟩
def c323 : Code := ⟨1,1,-3,1,1,-3,1,1,1,-3⟩
def c328 : Code := ⟨1,1,1,1,1,-3,1,-3,1,1⟩
def c335 : Code := ⟨1,1,-3,1,1,1,1,1,1,-3⟩

def Known (s : Shape) (k : Code) :=
  (s = s320 ∧ k = c320) ∨ (s = s323 ∧ k = c323) ∨
  (s = s328 ∧ k = c328) ∨ (s = s335 ∧ k = c335)

instance (s : Shape) (k : Code) : Decidable (Known s k) := by
  unfold Known
  infer_instance

def leaf (s : Shape) (x y z u v w p q r l : Int) : Bool :=
  let d := D5 s x y z u v w p q r l
  decide (d < target s) || gap (d / weight s) || panel5 s x y z u v w p q r l ||
    decide (Known s ⟨x,y,z,u,v,w,p,q,r,l⟩)

'''
for n in range(4,0,-1):
 m=n*(n-1)//2
 x=' '.join(es[:m])
 s+=f'def level{n} (s : Shape)'+(f' ({x} : Int)'if m else '')+' : Bool :=\n'
 if n==1:s+='  decide (25 < s.a) ||\n'
 else:
  s+=f'  panel{n} s {x} ||\n'
  if n>2:s+=f'  decide (D{n} s {x} '+' '.join('* diag s.'+d for d in ds[n:])+' < target s) ||\n'
 for i in range(n):
  s+='  (rangeFor s '+' '.join('s.'+ds[k]for k in [i,n]+[j for j in range(5)if j not in [i,n]])+').all fun '+q(i,n)+' =>\n'
 s+='    '+('leaf'if n==4 else 'level'+str(n+1))+' s '+' '.join(es[:m+n])+'\n\n'
s+='end Types29.Scalar\n'
(root/'Kernel.lean').write_text(s)
