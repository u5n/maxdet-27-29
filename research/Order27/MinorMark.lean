import Order27.BlockInvariant
import Order27.Energy

/-! # Three-adic obstruction on an entire principal deletion

For a positive rational Gram matrix the pivot left after the deletion
has the same square class as the determinant of the deletion. This gives
a necessary test depending only on a 26-block, before a last column is
considered. A dummy pivot of value one avoids any cancellation theorem
for quadratic forms.
-/
namespace Order27.Three
open Matrix Exact.Blocks
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A D : Mat ι} {s : Fin 4}

theorem block_cert_stable {h cap : ℕ} {L : List ℕ} (hh : 0 < h)
    (valid : fits cap L = true) (small : L.sum ≤ 4*h+3) :
    Certificate (join (model h L) (scalar 1)) (blockMark h L) := by
  have st := packed_stats hh valid
  have lt := partSum_lt hh valid small
  have pos : 0 < value h L := Nat.sub_pos_of_lt lt
  have den : 0 < 4*prodPart h L := Nat.mul_pos (by decide) (prod_pos hh L)
  have eq : (1 - q (packed h L) 1 1) * ((4*prodPart h L : ℕ) : ℚ) = (value h L : ℚ) := by
    rw [value,Nat.cast_sub lt.le,Nat.cast_mul]
    norm_num
    linarith only [st.inverse_sum]
  have pivot : 0 < 1 - q (packed h L) 1 1 :=
    pos_of_mul_pos_left (eq.trans_gt (by exact_mod_cast pos)) (by positivity)
  have diag := (packed_cert hh L).bordered st.pd 1 pivot
  rw [mark_repr pos den eq] at diag
  let v := replicateCol Unit (1 : Fin L.sum → ℚ)
  let P := fromBlocks (1 : Mat (Fin L.sum)) v 0 (1 : Mat Unit)
  have vv : v * vᵀ = ones (Fin L.sum) := by ext i j; simp [v,Matrix.mul_apply]
  have sc : scalar 1 = 1 := by ext ⟨⟩ ⟨⟩; simp [scalar]
  apply diag.congr P
  simp only [P,join,face,sc,model,fromBlocks_transpose,transpose_zero,transpose_one,
    fromBlocks_multiply,Matrix.mul_zero,Matrix.zero_mul,Matrix.mul_one,Matrix.one_mul,
    zero_add,add_zero,vv,sub_add_cancel]
  rfl

theorem last_pivot (pa : A.PosDef) (x : ι → ℚ) {n : ℚ}
    (pd : (face A x n).PosDef) (g : RationalGram (face A x n)) :
    mark (n - q A x x) = mark A.det := by
  obtain ⟨X,hX⟩ := g
  have dx : (face A x n).det = X.det^2 := by rw [hX,det_mul,det_transpose,sq]
  have nz : X.det ≠ 0 := by
    intro e
    rw [e,zero_pow (by decide : 2 ≠ 0)] at dx
    exact pd.det_pos.ne' dx
  have pos := (face_pd pa x n).mp pd
  rw [face_det pa] at dx
  have eq : (n - q A x x) * A.det^2 = A.det * X.det^2 := by rw [← dx];ring
  rw [← mul_sq pos pa.det_pos.ne', eq, mul_sq pa.det_pos nz]

def switch (ι : Type) : Equiv.Perm ((ι ⊕ Unit) ⊕ Unit) :=
  let f : (ι ⊕ Unit) ⊕ Unit → (ι ⊕ Unit) ⊕ Unit :=
    Sum.elim (Sum.elim (fun i => .inl (.inl i)) Sum.inr) (fun u => .inl (.inr u))
  ⟨f,f,by rintro ((i|⟨⟩)|⟨⟩) <;> rfl, by rintro ((i|⟨⟩)|⟨⟩) <;> rfl⟩

theorem minor_obstruction (cert : Certificate (join A (scalar 1)) s)
    (pa : A.PosDef) (x : ι → ℚ) {n : ℚ}
    (pd : (face A x n).PosDef) (g : RationalGram (face A x n)) : s + mark A.det = 0 := by
  let y : ι ⊕ Unit → ℚ := Sum.elim x 0
  have one : (scalar 1).PosDef := (scalar_pd _).mpr (by norm_num)
  have pj : (join A (scalar 1)).PosDef := by
    have t := schur_pd pa (0 : Matrix ι Unit ℚ) (scalar 1)
    simp only [transpose_zero, Matrix.zero_mul, sub_zero] at t
    exact t.mpr one
  have form : q (join A (scalar 1)) y y = q A x x := by
    rw [Order27.q_join pa one pj]
    change q A x x + q (scalar 1) 0 0 = _
    simp [q]
  have pos : 0 < n - q (join A (scalar 1)) y y := by
    rw [form]
    exact (face_pd pa x n).mp pd
  have full := cert.bordered pj y pos
  rw [form,last_pivot pa x pd g] at full
  have rel :
      (face (join A (scalar 1)) y n).submatrix (switch ι) (switch ι) =
      join (face A x n) (scalar 1) := by
    ext ((i|⟨⟩)|⟨⟩) ((j|⟨⟩)|⟨⟩) <;> rfl
  have test := full.reindex (switch ι)
  rw [rel] at test
  apply test.zero
  obtain ⟨X,eq⟩ := g
  refine ⟨join X 1,?_⟩
  have sc : scalar 1 = 1 := by ext ⟨⟩ ⟨⟩; simp [scalar]
  simp only [join,sc,fromBlocks_transpose,transpose_zero,transpose_one,fromBlocks_multiply,
    Matrix.mul_zero,Matrix.zero_mul,Matrix.mul_one,zero_add,add_zero,eq]

def deletionMark (h : ℕ) (L : List ℕ) : Fin 4 :=
  blockMark h L + sig (tag (value h L))

theorem deletion_obstruction {h cap : ℕ} {L : List ℕ} (hh : 0 < h)
    (valid : fits cap L = true) (small : L.sum ≤ 4*h+3)
    (x : Fin L.sum → ℚ) {n : ℚ} (pd : (face (model h L) x n).PosDef)
    (g : RationalGram (face (model h L) x n)) : deletionMark h L = 0 := by
  obtain ⟨r,d⟩ := realization hh valid small
  have test := minor_obstruction (block_cert_stable hh valid small) r.pd x pd g
  have pos : 0 < value h L := Nat.sub_pos_of_lt (partSum_lt hh valid small)
  have eq : (model h L).det * (2:ℚ)^2 = (value h L:ℚ) * ((2:ℚ)^L.sum)^2 := by
    rw [← pow_mul, mul_comm L.sum, pow_mul]
    norm_num
    linarith only [d]
  have mark_nat : mark (value h L:ℚ) = sig (tag (value h L)) := by
    simpa using mark_repr (x:=(value h L:ℚ)) pos (by decide : 0 < 1) (by simp)
  rw [← mul_sq r.pd.det_pos (by norm_num : (2:ℚ) ≠ 0)] at test
  rw [eq,mul_sq (show (0:ℚ) < value h L by exact_mod_cast pos) (by positivity),mark_nat] at test
  exact test

end Order27.Three
