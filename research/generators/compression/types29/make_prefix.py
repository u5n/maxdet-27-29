from pathlib import Path
root=Path("maxdet-27-29/research/Types29")
edges=[(i,j)for j in range(1,5)for i in range(j)]
def args(n):return ' '.join(f'(C {i} {j})'for i,j in edges if j<n)
with open(root/'Prefix.lean','w')as f:
 print('''import Types29.Formulas
import Types29.Fischer

namespace Types29.Frame
open Exact Matrix Scalar
variable {X : Sq 29} {f : I → J} {C : Sq 5}
variable (t : Frame X f C)
include t

theorem other (i j : J) (ne : i ≠ j) :
    moment (sizes f) C j i = sizes f i * sizes f j * C i j :=
  (congrArg (fun A : Sq 5 => A i j) t.mirror).trans (moment_off _ _ ne)

set_option maxHeartbeats 1800000
set_option maxRecDepth 5000
''',file=f)
 for n in [3,4,5]:
  labels=','.join(map(str,range(n)))
  target='(moment (sizes f) C).det'if n==5 else 'vol (moment (sizes f) C) {'+labels+'}'
  print(f'theorem formula{n} : {target} =\n    D{n} (shape (sizes f)) {args(n)} := by',file=f)
  if n<5:
   print(f'''  let u : Fin {n} → J := ![{labels}]
  have fr := fringe_eq (moment (sizes f) C) ∅ {{{labels}}} u (by simp)
    (by unfold u Function.Injective;decide) (by unfold u;decide)
  let e := (Equiv.emptySum (↥(∅ : SetN 5)) (Fin {n})).symm
  rw [← fr,fringe,← Matrix.det_submatrix_equiv_self e]
  change ((moment (sizes f) C).submatrix u u).det = _''',file=f)
  print(f'  rw [D{n},← det{n}]\n  congr 1\n  ext a b\n  fin_cases a <;> fin_cases b',file=f)
  for i in range(n):
   for j in range(n):
    if i==j:print(f'  · exact moment_diag (sizes f) C {i} (t.self {i})',file=f)
    elif i<j:print(f'  · exact moment_off (sizes f) C (show ({i} : J) ≠ {j} by decide)',file=f)
    else: print(f'  · exact t.other {j} {i} (by decide)',file=f)
  print(file=f)
 print(f'''theorem prefix3 (high : 1188957517256767569920 ≤ X.det.natAbs) :
    Scalar.target (shape (sizes f)) ≤
      D3 (shape (sizes f)) {args(3)} * Scalar.diag (sizes f 3) * Scalar.diag (sizes f 4) := by
  have b := finish_two t.positive t.mirror (S:={{0,1,2}}) (i:=3) (j:=4)
    (by decide) (by decide) (by decide)
  rw [t.formula3,moment_diag _ _ 3 (t.self 3),moment_diag _ _ 4 (t.self 4)] at b
  exact (t.goal high).trans b

theorem prefix4 (high : 1188957517256767569920 ≤ X.det.natAbs) :
    Scalar.target (shape (sizes f)) ≤
      D4 (shape (sizes f)) {args(4)} * Scalar.diag (sizes f 4) := by
  have b := finish_one t.positive t.mirror (S:={{0,1,2,3}}) (i:=4)
    (by decide) (by decide)
  rw [t.formula4,moment_diag _ _ 4 (t.self 4)] at b
  exact (t.goal high).trans b

theorem prefix5 (high : 1188957517256767569920 ≤ X.det.natAbs) :
    Scalar.target (shape (sizes f)) ≤ D5 (shape (sizes f)) {args(5)} :=
  (t.goal high).trans_eq t.formula5

theorem quotient :
    D5 (shape (sizes f)) {args(5)} /
      weight (shape (sizes f)) = (compressed (sizes f) C).det := by
  have pos := Finset.prod_pos (s:=Finset.univ) (fun i _ => count_positive t.sur i)
  rw [← t.formula5,moment_det]
  have w : weight (shape (sizes f)) = ∏ i, sizes f i := by rw [Fin.prod_univ_five];rfl
  rw [w,Int.mul_ediv_cancel_left _ pos.ne']

end Types29.Frame''',file=f)
