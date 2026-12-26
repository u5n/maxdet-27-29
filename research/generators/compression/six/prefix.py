from make_kernel import *
s='''import Six29.Fischer
import Six29.Formulas

/-!
# Scalar principal minors with one optional gap

For the last two labels we condense the determinant onto a positive
four-by-four minor. The mixed border is expanded once, and the exact
identity in Exact.jacobi justifies integer division.
-/
namespace Six29.Frame
open Exact Matrix Scalar
variable {X : Sq 29} {f : I → J} {C : Sq 6}
variable (t : Frame X f C)
include t

theorem other (i j : J) (ne : i ≠ j) :
    moment (sizes f) C j i = sizes f i * sizes f j * C i j :=
  (congrArg (fun A : Sq 6 => A i j) t.mirror).trans (moment_off _ _ ne)

set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

theorem formula1 : vol (moment (sizes f) C) {0} = Scalar.diag (sizes f 0) := by
  rw [vol_one]
  exact moment_diag _ _ _ (t.self 0)

'''
def cset(L):return '{'+','.join(map(str,L[::-1]))+'}'
def labs(L):return ','.join(map(str,L))
def fname(n,j):return 'formula'+dname(n,j)[1:]
def ext(rows,cols):
 m='  congr 1\n  ext a b\n  fin_cases a <;> fin_cases b\n'
 for i in rows:
  for j in cols:
   if i==j:m+=f'  · exact moment_diag (sizes f) C {i} (t.self {i})\n'
   elif i<j:m+=f'  · exact moment_off (sizes f) C (show ({i} : J) ≠ {j} by decide)\n'
   else:m+=f'  · exact t.other {j} {i} (by decide)\n'
 return m+'\n'
for n in range(2,6):
 for j in range(n-1,6):
  L=smallset(n,j)
  s+=f'''theorem {fname(n,j)} : vol (moment (sizes f) C) {cset(L)} =
    {dcall(n,j,True)} := by
  let u : Fin {n} → J := ![{labs(L)}]
  have fr := fringe_eq (moment (sizes f) C) ∅ {cset(L)} u (by simp)
    (by unfold u Function.Injective;decide) (by unfold u;decide)
  let e := (Equiv.emptySum (↥(∅ : SetN 6)) (Fin {n})).symm
  rw [← fr,fringe,← Matrix.det_submatrix_equiv_self e]
  change ((moment (sizes f) C).submatrix u u).det = _
  rw [{dname(n,j)},← det{n}]
'''+ext(L,L)
s+='''private abbrev core : SetN 6 := {3,2,1,0}

omit t in
private def perm : Fin 5 ≃ core ⊕ Unit where
  toFun := ![.inl ⟨0,by decide⟩,.inl ⟨1,by decide⟩,.inl ⟨2,by decide⟩,
    .inl ⟨3,by decide⟩,.inr ()]
  invFun := Sum.elim (fun i => Fin.ofNat 5 i.val.val) (fun _ => 4)
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by
    rintro (⟨i,hi⟩|u)
    · fin_cases i <;> first | rfl | exact (by decide : ¬ _ ∈ core) hi |>.elim
    cases u; rfl

theorem formulaMix : mixed (moment (sizes f) C) core 4 5 =
    mixed5 (shape (sizes f)) '''+dargs(6,5,True)+''' := by
  rw [mixed,fringe,← Matrix.det_submatrix_equiv_self perm]
  rw [mixed5,← mixed_det]
'''+ext([0,1,2,3,4],[0,1,2,3,5])
s+='''theorem formula6 : (moment (sizes f) C).det =
    '''+dcall(6,5,True)+''' := by
  have d := jacobi t.positive t.mirror {3,2,1,0} (i:=4) (j:=5)
    (by decide) (by decide) (by decide)
  have all : insert 4 (insert 5 ({3,2,1,0}:SetN 6)) = Finset.univ := by decide
  rw [all,vol_all] at d
  have p := vol_pos t.positive {3,2,1,0}
  rw [D6,← t.formula5,← t.formula5_5,← t.formulaMix,← t.formula4]
  rw [← d,Int.mul_ediv_cancel_left _ p.ne']

theorem quotient :
    '''+dcall(6,5,True)+''' /
      weight (shape (sizes f)) = (compressed (sizes f) C).det := by
  have pos := Finset.prod_pos (s:=Finset.univ) (fun i _ => count_positive t.sur i)
  rw [← t.formula6,moment_det]
  have w : weight (shape (sizes f)) = ∏ i, sizes f i := by rw [Fin.prod_univ_six];rfl
  rw [w,Int.mul_ediv_cancel_left _ pos.ne']

end Six29.Frame
'''
s=s.replace('omit t in\nprivate def perm','private def perm')
s=s.replace('fin_cases i <;> first | rfl | exact (by decide : ¬ _ ∈ core) hi |>.elim', 'fin_cases i <;> first | rfl | simp [core] at hi')
(root/'Prefix.lean').write_text(s)
