from make_kernel import *
s='''import Six29.Panels

/-!
# Lexicographic normalization of equal-sized classes

Among all representatives with the same ordered list of sizes we
minimize the radix-64 encoding of the upper triangle in row order.
At the first difference between adjacent equal-size columns, the
older column must be smaller. This is an exact symmetry reduction.
-/
namespace Six29
open Exact Matrix

def score (C : Sq 6) : ℤ :=
'''
score_edges=sorted(edges)
def score(U):
 return ' +\n    '.join('C '+str(U[i])+' '+str(U[j])+' * '+str(64**(14-t))for t,(i,j) in enumerate(score_edges))
s+='  '+score(range(6))+'\n\n'
s+='''
def Ordered (f : I → J) (C : Sq 6) : Prop :=
  ∀ i j : J, sizes f i = sizes f j →
    score C ≤ score (C.submatrix (Equiv.swap i j) (Equiv.swap i j))

variable {X : Sq 29} {f : I → J} {C : Sq 6}

theorem Frame.minimize (t : Frame X f C) :
    ∃ g D, Frame X g D ∧ Ordered g D := by
  classical
  let perms := Finset.univ.filter fun p : Equiv.Perm J => ∀ i, sizes f (p i) = sizes f i
  have some : perms.Nonempty :=
    ⟨Equiv.refl J,Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun _ => rfl⟩⟩
  obtain ⟨p,hp,best⟩ := Finset.exists_min_image perms (fun e => score (C.submatrix e e)) some
  have same := (Finset.mem_filter.mp hp).2
  let g (i : I) := p.symm (f i)
  let D := C.submatrix p p
  have cnt : sizes g = sizes f := by
    funext a
    have v : members g a = members f (p a) := by
      ext i
      simp [members,g,p.symm_apply_eq]
    rw [← same a,sizes,sizes,v]
  have model : Model X g (sizes g) D := by
    refine ⟨t.signs,t.nz,rfl,?_⟩
    rw [t.gram_eq]
    congr 1
    ext i j
    simp [entry,D,g]
  refine ⟨g,D,⟨model,?_,?_,?_,?_,?_⟩,?_⟩
  · exact p.symm.surjective.comp t.sur
  · rw [cnt]; exact t.sorted
  · rw [show D = _ from rfl : D = C.submatrix p p,transpose_submatrix,t.symm]
  · exact fun a => t.self (p a)
  · exact fun a b ne => t.off _ _ (p.injective.ne ne)
  intro i j eq
  rw [cnt] at eq
  let q := (Equiv.swap i j).trans p
  have fresh : q ∈ perms := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,fun a => ?_⟩
    change sizes f (p (Equiv.swap i j a)) = sizes f a
    rw [same]
    by_cases hi : a = i
    · rw [hi,Equiv.swap_apply_left,eq]
    by_cases hj : a = j
    · rw [hj,Equiv.swap_apply_right,eq]
    rw [Equiv.swap_apply_of_ne_of_ne hi hj]
  exact best q fresh

namespace Frame
variable (t : Frame X f C)
include t
set_option maxHeartbeats 4000000
'''
s=s.replace('rw [show D = _ from rfl : D = C.submatrix p p,transpose_submatrix,t.symm]','unfold D; rw [transpose_submatrix,t.symm]')
for n in range(2,6):
 U=list(range(6));U[n],U[n-1]=n-1,n
 for i in range(n-1):
  inputs=['eq']+[f'same{k}'for k in range(i)]+['lt']
  s+=f'''theorem lex{n}{i} (ord : Ordered f C) : ¬ ({lex(n,i,True)}) := by
  rintro ⟨{','.join(inputs)}⟩
  have cmp := ord {n-1} {n} eq
  change score C ≤ {score(U)} at cmp
  unfold score at cmp
  rw [t.reversed {n-1} {n}] at cmp
'''
  for j in range(6):
   if j==n or (j==n-1) or j<=i:continue
   for k in [n-1,n]:
    a,b=sorted((j,k))
    s+=f'  have h{a}{b} := t.off {a} {b} (by decide)\n'
  s+='  omega\n\n'
s+='end Frame\nend Six29\n'
(root/'Order.lean').write_text(s)
