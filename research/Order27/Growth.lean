import Order27.Relaxation

/-! # Strict growth by adjoining a copy

For each admissible matrix of order j there is an admissible matrix of
order j + 1 with determinant strictly larger than (n - 3) times the
original one. This avoids introducing a separate sequence of maxima.
-/
namespace Order27
open Matrix
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {n : ℕ} {G B : Mat ι} {x y : ι → ℚ}

theorem copy_gain {d a : ℚ} (hd : 3 < d) (ha : a < 3) :
    (d - 3) * (d - a) < score d a a a 3 := by
  unfold score
  linarith only [mul_pos (sub_pos.mpr hd) (sub_pos.mpr ha)]

theorem copy_ok (hn : 3 < n) (h : Relax n B) (hx : ∀ k, Residue (x k))
    (small : q B x x < 3) : Relax n (pair B x x n 3) := by
  have d : (3:ℚ) < n := by exact_mod_cast hn
  have a := small.trans d
  exact relax_pair h hx hx three (pair_pd h.pd a
    ((mul_pos (sub_pos.mpr d) (sub_pos.mpr a)).trans (copy_gain d small)))

theorem grow (hn : 3 < n) (h : Relax n G) :
    ∃ H : Mat (ι ⊕ Unit), Relax n H ∧ ((n:ℚ)-3) * G.det < H.det := by
  have d : (3:ℚ) < n := by exact_mod_cast hn
  generalize card : Fintype.card ι = k
  induction k generalizing ι with
  | zero =>
    have := Fintype.card_eq_zero_iff.mp card
    have z : q G 0 0 = 0 := by simp [q]
    refine ⟨face G 0 n, relax_face h (fun i => isEmptyElim i)
      ((face_pd h.pd _ _).mpr (by rw [z]; linarith)), ?_⟩
    rw [face_det h.pd, z, mul_comm _ G.det]
    exact mul_lt_mul_of_pos_left (by linarith) h.pd.det_pos
  | succ k ih =>
    obtain ⟨A,p⟩ := peak_exists h
    obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card ι by omega)
    let D := front A i
    let x := tailCol A i
    have size := drop_card i
    have hd : Relax n D := p.toRelax.front i
    have hx (k) : Residue (x k) := p.off _ _ k.property
    obtain ⟨H,hH,big⟩ := ih hd (by omega)
    have step : ((n:ℚ)-3) * D.det < A.det :=
      big.trans_le (p.compare hH (by rw [Fintype.card_sum, Fintype.card_unit]; omega))
    have a : A.det = D.det * (n - q D x x) := by rw [det_one p.pd i, p.diag]
    have sm : q D x x < 3 := by
      rw [a, mul_comm _ D.det] at step
      linarith only [lt_of_mul_lt_mul_left step hd.pd.det_pos.le]
    let e : ι ⊕ Unit ≃ Drop i ⊕ Fin 2 := Fintype.equivOfCardEq (by
      rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]
      omega)
    refine ⟨(pair D x x n 3).submatrix e e, (copy_ok hn hd hx sm).restrict e.injective, ?_⟩
    rw [det_submatrix_equiv_self, pair_det hd.pd]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (p.largest G h) (sub_nonneg.mpr d.le))
    rw [a, mul_left_comm]
    exact mul_lt_mul_of_pos_left (copy_gain d sm) hd.pd.det_pos

theorem Peak.prev (p : Peak n G) (hn : 3 < n) {A : Mat κ} (h : Relax n A)
    (size : Fintype.card κ + 1 = Fintype.card ι) :
    ((n:ℚ)-3) * A.det < G.det := by
  obtain ⟨H,hH,step⟩ := grow hn h
  exact step.trans_le (p.compare hH (by rw [Fintype.card_sum,Fintype.card_unit,size]))

theorem Peak.reindex (p : Peak n G) (e : κ ≃ ι) :
    Peak n (G.submatrix e e) := by
  refine ⟨p.toRelax.restrict e.injective, fun A h => ?_⟩
  rw [det_submatrix_equiv_self]
  exact p.compare h (Fintype.card_congr e.symm)

theorem peak_profiles (hn : 3 < n) {z : ℚ} (p : Peak n (pair B x y n z))
    (h : Relax n B) (hx : ∀ k, Residue (x k)) (hy : ∀ k, Residue (y k)) :
    q B x x < 3 ∧ q B y y < 3 := by
  obtain ⟨a,c,_⟩ := pair_data h.pd p.pd
  have size : Fintype.card (ι ⊕ Unit) + 1 = Fintype.card (ι ⊕ Fin 2) := by
    simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]
  have left := p.prev hn (relax_face h hx ((face_pd h.pd _ _).mpr (sub_pos.mpr a))) size
  have right := p.prev hn (relax_face h hy ((face_pd h.pd _ _).mpr (sub_pos.mpr c))) size
  rw [face_det h.pd, pair_det h.pd, mul_left_comm] at left right
  have l := lt_of_mul_lt_mul_left left h.pd.det_pos.le
  have r := lt_of_mul_lt_mul_left right h.pd.det_pos.le
  unfold score at l r
  have sq := sq_nonneg (z - q B x y)
  constructor
  · have t : ((n:ℚ)-3) * (n - q B y y) < (n - q B x x) * (n - q B y y) :=
      r.trans_le (sub_le_self _ sq)
    linarith only [lt_of_mul_lt_mul_right t (sub_nonneg.mpr c.le)]
  · have t : ((n:ℚ)-3) * (n - q B x x) < (n - q B y y) * (n - q B x x) := by
      rw [mul_comm ((n:ℚ) - q B y y)]
      exact l.trans_le (sub_le_self _ sq)
    linarith only [lt_of_mul_lt_mul_right t (sub_nonneg.mpr a.le)]

end Order27
