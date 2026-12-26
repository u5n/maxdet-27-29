from make_kernel import *
s='''import Six29.Panels
import Six29.Fields

/-!
# Six distinct rows survive label compression
-/
namespace Six29.Frame
open Exact Matrix Scalar
variable {X : Sq 29} {f : I → J} {C : Sq 6}
variable (t : Frame X f C)
include t

theorem distinct (h : 6 ≤ rowCount (gram X)) : Function.Injective C := by
  let U := (Finset.univ : SetN 6).image C
  let expand (r : J → ℤ) : I → ℤ := fun j => r (f j)
  have sub : Finset.univ.image (fun i => shifted (gram X) i) ⊆ U.image expand := by
    intro r hr
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hr
    refine Finset.mem_image.mpr
      ⟨C (f i),Finset.mem_image.mpr ⟨f i,Finset.mem_univ _,rfl⟩,?_⟩
    funext j
    rw [shifted,t.gram_eq,add_sub_cancel_left,entry]
  have eq : U.card = (Finset.univ : SetN 6).card := by
    apply le_antisymm Finset.card_image_le
    rw [Finset.card_univ,Fintype.card_fin]
    exact (h.trans (Finset.card_le_card sub)).trans Finset.card_image_le
  exact fun a b k => Finset.card_image_iff.mp eq (Finset.mem_univ a) (Finset.mem_univ b) k

set_option maxHeartbeats 4000000 in
theorem unique (h : 6 ≤ rowCount (gram X)) :
    duplicates '''+dargs(6,5,True)+''' = false := by
  rw [duplicates,decide_eq_false_iff_not]
  rintro ('''+' |\n    '.join('⟨u,'+','.join(f'e{k}'for k in range(6)if k not in (i,j))+'⟩'for i,j in edges)+')\n'
for i,j in edges:
 s+=f'''  · apply (show ({i}:J) ≠ {j} by decide)
    apply t.distinct h
    funext k
    fin_cases k
'''
 for k in range(6):
  if k==i:v=f'(t.self {i}).trans (u.symm.trans (t.reversed {i} {j}).symm)'
  elif k==j:v=f'u.trans (t.self {j}).symm'
  elif k<i:v=f'(t.reversed {k} {i}).trans (e{k}.trans (t.reversed {k} {j}).symm)'
  elif k<j:v=f'e{k}.trans (t.reversed {k} {j}).symm'
  else:v=f'e{k}'
  s+='    · exact '+v+'\n'
s+='\nend Six29.Frame\n'
(root/'Distinct.lean').write_text(s)
