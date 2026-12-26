import Order27.Exceptions

/-! # Stability near the order-27 relaxation maximum

An inconsistent three-edge has a definite copying gain. In particular
every sufficiently large relaxed determinant already has a clustered
matrix, whether or not the determinant is a square. This provides a
separate route to a strict global improvement over the block bound.
-/
namespace Order27
open Matrix Exact.Blocks
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {B G : Mat ι} {x y : ι → ℚ}

def H26 : ℚ := 6595709825873608704000
def barrier : ℚ := (4:ℚ)^26 * 204700000000^2

set_option maxRecDepth 15000 in
set_option maxHeartbeats 30000000 in
theorem best26 : Best 26 6595709825873608704000 := by
  refine ⟨sound (f:=53) (by decide +kernel), [5,5,4,4,4,4], ?_⟩
  decide +kernel

theorem Relax.upper26 (r : Relax 27 G) (size : Fintype.card ι = 26) :
    G.det ≤ (4:ℚ)^25 * H26 := by
  let e : Fin 26 ≃ ι := Fintype.equivOfCardEq (by rw [Fintype.card_fin,size])
  have cap := (best_relaxation (by decide) best26).1 _ (r.restrict e.injective)
  rw [det_submatrix_equiv_self] at cap
  norm_num [H26] at cap ⊢
  linarith only [cap]

theorem coord_cs (h : B.PosDef) (v : ι → ℚ) (k : ι) :
    (v k)^2 ≤ B k k * q B v v := by
  have cs := h.star_dotProduct_mulVec_mul_le (Pi.single k 1) (B⁻¹ *ᵥ v)
  have mul : B *ᵥ B⁻¹ *ᵥ v = v := by
    rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h.det_pos.ne'), one_mulVec]
  simp only [star_trivial,mul,single_one_dotProduct,mulVec_single_one,Matrix.col_apply] at cs
  rw [q, dotProduct_comm, sq]
  exact cs

omit [Fintype ι] [DecidableEq ι] in
theorem separation {a b : ℚ} (ha : Residue a) (hb : Residue b) (ne : a ≠ b) :
    16 ≤ (a-b)^2 := by
  obtain ⟨t,rfl,ht⟩ := ha
  obtain ⟨s,rfl,hs⟩ := hb
  have n : t ≠ s := by exact_mod_cast ne
  rcases show 4 ≤ t-s ∨ 4 ≤ s-t by omega with e|e
  · have p : (4:ℚ) ≤ t-s := by exact_mod_cast e
    nlinarith only [p]
  · have p : (4:ℚ) ≤ s-t := by exact_mod_cast e
    nlinarith only [p]

theorem mismatch (r : Relax 27 B) (hx : ∀ i, Residue (x i)) (hy : ∀ i, Residue (y i))
    (ne : x ≠ y) : 16/27 ≤ q B x x + q B y y - 2*q B x y := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
  have cs := coord_cs r.pd (x-y) i
  rw [Pi.sub_apply, r.diag, q_sub r.pd] at cs
  norm_num at cs
  linarith only [cs,separation (hx i) (hy i) hi]

theorem near_profiles {z : ℚ} (r : Relax 27 B) (hx : ∀ i, Residue (x i))
    (hy : ∀ i, Residue (y i)) (p : High (pair B x y 27 z))
    (big : barrier ≤ (pair B x y 27 z).det) :
    q B x x < 8/5 ∧ q B y y < 8/5 := by
  obtain ⟨a,c,_⟩ := pair_data r.pd p.pd
  have size : Fintype.card (ι ⊕ Unit) = 26 := by
    rw [Fintype.card_sum, Fintype.card_unit,high_size p]
  have bd {D : Mat (ι ⊕ Unit)} (hD : Relax 27 D) :
      127/5 * D.det < (pair B x y 27 z).det := by
    apply lt_of_lt_of_le _ big
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hD.upper26 size)
      (by norm_num : (0:ℚ) ≤ 127/5))
    norm_num [H26,barrier]
  have left := bd (relax_face r hx ((face_pd r.pd _ _).mpr (sub_pos.mpr a)))
  have right := bd (relax_face r hy ((face_pd r.pd _ _).mpr (sub_pos.mpr c)))
  rw [face_det r.pd, pair_det r.pd, mul_left_comm] at left right
  have l := lt_of_mul_lt_mul_left left r.pd.det_pos.le
  have t := lt_of_mul_lt_mul_left right r.pd.det_pos.le
  unfold score at l t
  have sq := sq_nonneg (z - q B x y)
  constructor
  · have s := t.trans_le (sub_le_self _ sq)
    linarith only [lt_of_mul_lt_mul_right s (sub_nonneg.mpr c.le)]
  · have s := l.trans_le (sub_le_self _ sq)
    rw [mul_comm (27-q B x x)] at s
    linarith only [lt_of_mul_lt_mul_right s (sub_nonneg.mpr a.le)]

theorem copy_gap {A C b : ℚ} (a : A < 8/5) (m : 16/27 ≤ A+C-2*b)
    (ub : score 27 A C b 3 ≤ 729) :
    2*(1001/1000)*score 27 A C b 3 <
      score 27 A A A 3 + score 27 C C C 3 := by
  have gain : (7/5:ℚ) * (16/27) ≤ (3-A) * (A+C-2*b) :=
    mul_le_mul (by linarith only [a]) m (by norm_num) (by linarith only [a])
  unfold score at *
  linarith only [gain,sq_nonneg (A-b),ub]

theorem near_twins (r : Relax 27 B) (hx : ∀ i, Residue (x i))
    (hy : ∀ i, Residue (y i)) (p : High (pair B x y 27 3))
    (big : barrier ≤ (pair B x y 27 3).det) : x = y := by
  by_contra ne
  obtain ⟨a,c⟩ := near_profiles r hx hy p big
  have bound := copy_gap a (mismatch r hx hy ne) (high_frame r p).upper
  have gain := mul_lt_mul_of_pos_left bound r.pd.det_pos
  have left := (copy_ok (by decide) r hx (by linarith only [a])).upper27 p.size
  have right := (copy_ok (by decide) r hy (by linarith only [c])).upper27 p.size
  rw [pair_det r.pd] at left right big
  rw [Nat.cast_ofNat] at left right
  have cmp : 2*(1001/1000)*barrier > 2* ((4:ℚ)^26 * U) := by norm_num [barrier,U]
  linarith only [gain,left,right,big,cmp]

theorem near_values (p : High G) (big : barrier ≤ G.det) {i j : ι} (ij : i ≠ j) :
    G i j = -1 ∨ G i j = 3 := by
  have exc : top < step5 (level G) := by
    have up : barrier / ((4:ℚ)^24 * V) ≤ level G :=
      div_le_div_of_nonneg_right big scale_pos.le
    exact lt_of_lt_of_le (by norm_num [barrier,V,top,step5,advance]) (step5_mono up)
  rcases p.entries ij with neg|a|b|pos
  · obtain ⟨h,up⟩ := p.fix5 ij neg
    exact (exc.not_ge (up.trans h.upper)).elim
  · exact .inl a
  · exact .inr b
  · obtain ⟨h,up⟩ := p.fix7 ij pos
    exact (exc.not_ge ((step5_le_step7 p.large).trans (up.trans h.upper))).elim

/-- Stability holds on the entire relaxation. -/
theorem stable (r : Relax 27 G) (size : Fintype.card ι = 27)
    (big : barrier ≤ G.det) : Clustered G := by
  have p : High G := ⟨r,size,level_low_iff.mpr
    ((by norm_num [R,barrier] : (4:ℚ)^26 * R^2 ≤ barrier).trans big)⟩
  refine ⟨fun _ _ => near_values p big, ?_⟩
  intro i j ij z k ki kj
  have v := p.pair_view ij
  rw [← det_submatrix_equiv_self (twoEquiv ij) G, two_block r.pd ij (r.diag i) (r.diag j)] at big
  rw [z] at v big
  exact congrFun (near_twins (r.core i j) (r.column₁ i j) (r.column₂ i j) v big) ⟨k,ki,kj⟩

end Order27
