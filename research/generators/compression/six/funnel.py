from make_kernel import *
s='''import Six29.Tiles
import Six29.Masks
import Six29.Order
import Six29.Partials
import Six29.Distinct

/-!
# Exhaustion of the six-class search

Each test in the scalar search is justified separately. An actual
frame with six distinct classes, in the minimal order, must be a
member of the explicit terminal list.
-/
namespace Six29
open Exact Matrix

'''
u=(base/'Funnel.lean').read_text().replace('Types29','Six29').replace('Sq 5','Sq 6')
s+=u[u.index('theorem no_gap'):u.index('set_option maxHeartbeats')].replace('sum_univ_five','sum_univ_six').replace('exact ⟨t.sorted (show (3:J)','exact ⟨t.sorted (show (4:J) ≤ 5 by decide),t.sorted (show (3:J)').replace('count_positive t.sur 4','count_positive t.sur 5')
s+='''set_option maxHeartbeats 6000000 in
theorem known_mem (t : Frame X f C) (high : 1188957517256767569920 ≤ X.det.natAbs)
    (h : 6 ≤ rowCount (gram X)) (ord : Ordered f C)
    (tested : shapes.all level1 = true) :
    (shape (sizes f),code C) ∈ known := by
  have n := t.narrow high
  have k := List.all_eq_true.mp tested _ t.part
  rw [level1,decide_eq_false (t.clean1 n),Bool.false_or] at k
'''
for n in range(1,6):
 if n==2:s+='  rw [level2,t.clean2 n,Bool.false_or] at k\n'
 if n>2:s+=f'''  rw [level{n},t.clean{n} n,Bool.false_or,Bool.or_eq_true] at k
  have k := k.resolve_left (fun e => (t.prefix{n} high).not_gt (of_decide_eq_true e))
'''
 for i in range(n):
  s+='  have k := List.all_eq_true.mp k _ (t.pair high '+' '.join(str(j)for j in [i,n]+[j for j in range(6)if j not in [i,n]])+'\n    '+' '.join('(by decide)'for _ in range(6))+')\n'
  if i+1<n:
   s+=f'''  rw [Bool.or_eq_true,Bool.or_eq_true] at k
  have k := k.resolve_left (fun e => e.elim
    (fun z => t.lex{n}{i} ord (of_decide_eq_true z))
    (fun z => t.partial{n}{i} high (of_decide_eq_true z)))
'''
s+='''  obtain ⟨x,hx,_⟩ := t.square
  simp only [leaf,decide_eq_false (t.prefix6 high).not_gt,t.quotient,
    no_gap ⟨x,hx⟩,t.clean6 n,t.unique h,Bool.false_or] at k
  exact of_decide_eq_true k

end Frame

'''
s+=u[u.index('theorem Frame.to_case'):u.index('theorem Frame.four')]
s+='end Six29\n'
(root/'Funnel.lean').write_text(s)
s='''import Six29.Reject
import Six29.Fields

namespace Six29
open Exact Matrix Scalar
variable {X : Sq 29} {f : I → J}

set_option maxHeartbeats 12000000
set_option maxRecDepth 20000

theorem reject_all : ∀ a ∈ known, Model X f a.1.expand a.2.expand → False := by
  simp only [known,List.forall_mem_cons,List.not_mem_nil,false_implies]
  exact ⟨''' + ',\n    '.join(f'reject{i:02d}'for i in range(41)) + ''',fun _ => trivial⟩

#print axioms reject_all
end Six29
'''
(root/'Dispatch.lean').write_text(s)
