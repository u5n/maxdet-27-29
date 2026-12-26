from prefix import *
s='''import Six29.Prefix

/-!
The Schur ratio for adding label n to a full prefix is bounded by
the ratio on each shorter prefix. Consequently we can stop before
choosing the rest of the new row if this partial test fails.
-/
namespace Six29.Frame
open Exact Matrix Scalar
variable {X : Sq 29} {f : I → J} {C : Sq 6}
variable (t : Frame X f C)
include t

'''
for n in range(3,7):
 s+=f'''theorem prefix{n} (high : 1188957517256767569920 ≤ X.det.natAbs) :
    Scalar.target (shape (sizes f)) ≤
      {dcall(n,n-1,True)+tmul(n-1,True)} := by
'''
 if n<6:
  s+='  have b := finish_'+['','one','two','three'][6-n]+' t.positive t.mirror (S:='+cset(list(range(n)))+') '+ ' '.join(f'({x}:={j})'for x,j in zip('ijk',range(n,6)))+'\n    '+' '.join('(by decide)'for _ in range(7-n))+'\n'
  s+=f'  rw [t.formula{n},'+','.join(f'moment_diag _ _ {j} (t.self {j})'for j in range(n,6))+'] at b\n  exact (t.goal high).trans b\n\n'
 else:s+='  exact (t.goal high).trans_eq t.formula6\n\n'
for n in range(2,6):
 for i in range(n-1):
  s+=f'''theorem partial{n}{i} (high : 1188957517256767569920 ≤ X.det.natAbs) :
    ¬ ({partial(n,i,True)}) := by
  have r := ratio_mono t.positive t.mirror
    (t:={cset(list(range(i+1)))}) (s:={cset(list(range(n)))}) (j:={n})
    (by decide) (by decide)
  have p := vol_pos t.positive {cset(list(range(i+1)))}
  rw [t.formula{i+1},t.formula{n+1}{'' if n<5 else '_vol'},t.formula{n},t.formula{i+2}_{n}] at r
  rw [t.formula{i+1}] at p
  have b := mul_le_mul_of_nonneg_left (t.prefix{n+1} high) p.le
'''
  if n<5:
   s+='  rw ['+','.join('← mul_assoc'for _ in range(5-n))+'] at b\n'
   for j in range(n+1,6):
    s+=f'  have p{j} : 0 ≤ Scalar.diag (sizes f {j}) := by\n    unfold Scalar.diag\n    have k := count_positive t.sur {j}\n    exact mul_nonneg k.le (by omega)\n'
   w='r'
   for j in range(n+1,6):w=f'(mul_le_mul_of_nonneg_right {w} p{j})'
   s+=f'  exact (b.trans {w}).not_gt\n\n'
  else:s+='  exact (b.trans r).not_gt\n\n'
s=s.replace('theorem partial20','''theorem formula6_vol : vol (moment (sizes f) C) {5,4,3,2,1,0} =
    '''+dcall(6,5,True)+''' := by
  rw [show ({5,4,3,2,1,0}:SetN 6) = Finset.univ by decide,vol_all,t.formula6]

theorem partial20''')
s+='end Six29.Frame\n'
(root/'Partials.lean').write_text(s)
