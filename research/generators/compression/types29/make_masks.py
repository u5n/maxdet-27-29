from itertools import combinations
from pathlib import Path
root=Path('maxdet-27-29/research/Types29')
edges=[(i,j)for j in range(1,5)for i in range(j)]
with open(root/'Masks.lean','w')as f:
 print('''import Types29.Fields
import Types29.Panels

/-!
# Testing the weights of independent subsets

The five tests group subsets by their largest element. Only the
upper triangle of the class matrix is used in the scalar tests.
-/
namespace Types29.Frame
open Exact Matrix Scalar
variable {X : Sq 29} {f : I → J} {C : Sq 5}
variable (t : Frame X f C)
include t

private theorem permitted (n : Narrow (sizes f) C) (U : SetN 5)
    (h : ∀ i ∈ U, ∀ j ∈ U, i < j → C i j = 1) : ∑ i ∈ U, sizes f i ≤ 25 := by
  apply n
  intro i hi j hj
  rcases lt_trichotomy i j with a|a|a
  · exact h i hi j hj a
  · subst i
    exact t.self _
  · rw [t.reversed j i]
    exact h j hj i hi a

theorem clean1 (n : Narrow (sizes f) C) : ¬ 25 < (shape (sizes f)).a := by
  have k := t.permitted n {0} (by simp)
  simpa [shape] using k

set_option maxHeartbeats 3000000
''',file=f)
 for m in range(2,6):
  subs=[u for k in range(1,m+1)for u in combinations(range(m),k)if u[-1]==m-1]
  print(f'theorem clean{m} (n : Narrow (sizes f) C) :\n    panel{m} (shape (sizes f)) '+' '.join(f'(C {i} {j})'for i,j in edges if j<m)+' = false := by',file=f)
  print(f'  rw [panel{m},decide_eq_false_iff_not]',file=f)
  print('  simp only [shape]',file=f)
  def fields(u):return [f'h{i}{j}'for i,j in combinations(u,2)]
  print('  rintro ('+' |\n    '.join('⟨e,'+','.join(fields(u))+'⟩' if len(u)>1 else 'e' for u in subs)+')',file=f)
  for u in subs:
   print('  · apply e.not_ge',file=f)
   print('    have k := t.permitted n {'+','.join(map(str,u))+'} (by',file=f)
   print('      simp only ['+('Finset.forall_mem_insert,'if len(u)>1 else '')+'Finset.mem_singleton,forall_eq]',file=f)
   print('      norm_num'+(' ['+','.join(fields(u))+']' if len(u)>1 else '')+')',file=f)
   print('    simpa [Finset.sum_insert,add_assoc] using k',file=f)
  print(file=f)
 print('end Types29.Frame',file=f)
