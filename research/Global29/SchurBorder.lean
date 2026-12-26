import Cover.Maximum
import Upper29.Place

/-!
# Integer Schur complements, including a mixed border

The matrix U is a proposed scaled inverse of A. The proof never
divides a matrix by W. It first multiplies a bordered determinant by
a block triangular determinant, then applies Desnanot–Jacobi.
-/
namespace Global29.Schur
open Matrix Exact Upper29 Upper29.Cover

variable {A U : Sq 27} {G : Sq 29} {R : Set29} {W : ℤ} {i j : I}
  {w : Fin 27 → I} {d : ℕ}

def edge (U : Sq 27) (W : ℤ) (G : Sq 29) (w : Fin 27 → I) (i j : I) :=
  W * G i j - row G w i ⬝ᵥ (U *ᵥ row G w j)

def schurE (U : Sq 27) (W : ℤ) (x : Vec 27) :=
  29*W - x ⬝ᵥ (U *ᵥ x)

theorem schur_mixed (place : Place G R A w) (c : Candidate G d)
    (inv : A * U = W • (1 : Sq 27)) (i j : I) :
    W * mixed G R i j = A.det * edge U W G w i j := by
  let e := Equiv.sumCongr place.index (Equiv.refl Unit)
  let B := G.submatrix (Sum.elim (ix (s:=R)) (fun _ : Unit => i))
    (Sum.elim (ix (s:=R)) (fun _ : Unit => j))
  let a : Matrix (Fin 27) Unit ℤ := Matrix.of fun k _ => G (w k) j
  let b : Matrix Unit (Fin 27) ℤ := Matrix.of fun _ k => G (w k) i
  let f : Matrix Unit Unit ℤ := Matrix.of fun _ _ => G i j
  have laid : B.submatrix e e = fromBlocks A a b f := by
    ext (k|⟨⟩) (l|⟨⟩)
    · exact place.cell k l
    · rfl
    · exact congrArg (fun M : Sq 29 => M (w l) i) c.sym
    rfl
  have produce :
      (fromBlocks A a b f) * (fromBlocks 1 (-(U * a)) 0 (W • (1 : Matrix Unit Unit ℤ))) =
        fromBlocks A 0 b (-(b * (U * a)) + W • f) := by
    rw [fromBlocks_multiply,Matrix.mul_one,Matrix.mul_one,Matrix.mul_zero,Matrix.mul_zero,
      add_zero,add_zero,Matrix.mul_neg,← Matrix.mul_assoc,inv,Matrix.smul_mul,Matrix.one_mul,
      Matrix.mul_smul,Matrix.mul_one,neg_add_cancel,Matrix.mul_neg,Matrix.mul_smul,Matrix.mul_one]
  have cross : (-(b * (U * a)) + W • f) () () = edge U W G w i j := by
    simp only [edge,sub_eq_add_neg,add_comm,Matrix.add_apply,Matrix.neg_apply,Matrix.smul_apply,
      smul_eq_mul,Matrix.mul_apply,Matrix.mulVec,dotProduct,Upper29.row,b,a,f,Matrix.of_apply]
  have h := congrArg Matrix.det produce
  rw [det_mul,det_fromBlocks_zero₂₁,det_one,one_mul,det_smul,det_one,mul_one,
    Fintype.card_unit,pow_one,det_fromBlocks_zero₁₂,det_eq_elem_of_subsingleton _ (),cross,
    ← laid,det_submatrix_equiv_self,mul_comm] at h
  exact h

theorem schur_one (place : Place G R A w) (c : Candidate G d)
    (inv : A * U = W • (1 : Sq 27)) (new : j ∉ R) :
    W * vol G (insert j R) = A.det * schurE U W (row G w j) := by
  have a := schur_mixed place c inv j j
  rw [single_eq G R new,edge,c.diag,mul_comm W (↑(29:ℕ):ℤ)] at a
  exact a

theorem schur_two (place : Place G R A w) (c : Candidate G d)
    (inv : A * U = W • (1 : Sq 27)) (ni : i ∉ R) (nj : j ∉ R) (ne : i ≠ j) :
    W^2 * G.det = A.det *
      (schurE U W (row G w i)*schurE U W (row G w j) - edge U W G w i j ^ 2) := by
  have fresh : i ∉ insert j R := by simp [ne,ni]
  have all : insert i (insert j R) = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [Finset.card_insert_of_notMem fresh,
      Finset.card_insert_of_notMem nj,place.card,Fintype.card_fin,Fintype.card_fin])
  have h := jacobi c.pd c.sym R ni nj ne
  rw [all,vol_all,place.det] at h
  apply mul_left_cancel₀ (show A.det ≠ 0 by rw [← place.det]; exact (vol_pos c.pd R).ne')
  calc
    _ = W^2 * (A.det * G.det) := by ring
    _ = (W * vol G (insert i R)) * (W * vol G (insert j R)) - (W * mixed G R i j)^2 := by
      rw [h];ring
    _ = _ := by
      rw [schur_one place c inv ni,schur_one place c inv nj,schur_mixed place c inv]
      ring

theorem schur_delete (place : Place G R A w) (c : Candidate G d)
    (mx : Maximum G R) (inv : A * U = W • (1 : Sq 27)) (sym : Uᵀ=U)
    (pw : 0 < W) (new : j ∉ R) (k : Fin 27) :
    U k k * schurE U W (row G w j) + ((U *ᵥ row G w j) k)^2 ≤ W^2 := by
  have check : U k ᵥ* A = Pi.single k W := by
    have eq := congrArg transpose inv
    rw [transpose_mul,place.sym c,sym,transpose_smul,transpose_one] at eq
    ext a
    change (U*A) k a = _
    rw [eq,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,Pi.single_apply]
    simp [eq_comm,mul_ite]
  have v := schur_one place c inv new
  rw [(place.grow c new).det] at v
  have dp : 0 < A.det := by rw [← place.det]; exact vol_pos c.pd R
  have h := test_deletion (place.sym c) (row G w j) (U k) k W check dp
    (place.top c (mx.greedy new) k) pw v
  apply le_of_mul_le_mul_left _ pw
  rw [mul_add,← mul_assoc W]
  exact h

#print axioms schur_two
#print axioms schur_delete
end Global29.Schur
