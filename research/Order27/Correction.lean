import Order27.High

/-! # Editing one unordered pair

The corrected matrix is constructed explicitly on the original indices.
In particular, another edge is preserved even when it shares an endpoint.
-/
namespace Order27
open Matrix

variable {ι : Type} [DecidableEq ι] {G : Mat ι} {i j k l : ι}

def edit (G : Mat ι) (i j : ι) (w : ℚ) : Mat ι :=
  Matrix.of (fun a b => if (a=i ∧ b=j) ∨ (a=j ∧ b=i) then w else G a b)

theorem edit_other (G : Mat ι) (w : ℚ)
    (ne : ¬ (k=i ∧ l=j)) (rev : ¬ (k=j ∧ l=i)) : edit G i j w k l = G k l := by
  simp only [edit,of_apply,ite_eq_right (not_or.mpr ⟨ne,rev⟩)]

theorem edit_block (r : Relax 27 G) (ij : i ≠ j) (w : ℚ) :
    (edit G i j w).submatrix (twoEquiv ij) (twoEquiv ij) =
      pair (core G i j) (profile G i j i) (profile G i j j) 27 w := by
  ext (k|k) (l|l)
  · change edit G i j w k l = G k l
    simp [edit,k.property.1,k.property.2]
  · fin_cases l
    · change edit G i j w k i = G k i
      simp [edit,k.property.1,k.property.2]
    · change edit G i j w k j = G k j
      simp [edit,k.property.1,k.property.2]
  · fin_cases k
    · change edit G i j w i l = G l i
      simp [edit,l.property.1,l.property.2,mirror r.pd i l]
    · change edit G i j w j l = G l j
      simp [edit,l.property.1,l.property.2,mirror r.pd j l]
  · fin_cases k <;> fin_cases l
    · change edit G i j w i i = 27
      simp [edit,ij,r.diag]
    · change edit G i j w i j = w
      simp [edit]
    · change edit G i j w j i = w
      simp [edit]
    · change edit G i j w j j = 27
      simp [edit,ij.symm,r.diag]

variable [Fintype ι]

noncomputable def scoreAt (G : Mat ι) (i j : ι) (z : ℚ) :=
  let B := core G i j
  let x := profile G i j i
  let y := profile G i j j
  score 27 (q B x x) (q B y y) (q B x y) z

theorem High.gain (h : High G) (ij : i ≠ j) {a b w : ℚ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (start : low ≤ advance a b low) (hw : Residue w)
    (gain : advance a b (scoreAt G i j (G i j)) ≤ scoreAt G i j w) :
    High (edit G i j w) ∧ advance a b (level G) ≤ level (edit G i j w) := by
  let B := core G i j
  let x := profile G i j i
  let y := profile G i j j
  have r : Relax 27 B := h.toRelax.core i j
  have p : High (pair B x y 27 (G i j)) := h.pair_view ij
  have f := high_frame r p
  have l : low ≤ scoreAt G i j (G i j) := f.large
  have positive : 0 < scoreAt G i j w :=
    (show 0 < low by norm_num [low]).trans_le (start.trans ((advance_mono ha l).trans gain))
  have ok : Relax 27 (pair B x y 27 w) := relax_pair r
    (h.toRelax.column₁ i j) (h.toRelax.column₂ i j) hw (pair_pd r.pd f.a positive)
  have rp : Relax 27 (edit G i j w) := by
    rw [← edit_block h.toRelax ij w] at ok
    have back := ok.restrict (twoEquiv ij).symm.injective
    rw [submatrix_submatrix,Equiv.self_comp_symm,submatrix_id_id] at back
    exact back
  have eq : level G = level B * scoreAt G i j (G i j) := by
    rw [← level_reindex G (twoEquiv ij), two_block h.pd ij (h.diag i) (h.diag j)]
    exact level_pair r.pd x y (G i j)
  have new : level (edit G i j w) = level B * scoreAt G i j w := by
    rw [← level_reindex _ (twoEquiv ij), edit_block h.toRelax ij w]
    exact level_pair r.pd x y w
  have improved : advance a b (level G) ≤ level (edit G i j w) := by
    rw [eq,new]
    exact advance_scaled (level_pos r.pd).le (core_level r p) ha hb gain
  exact ⟨⟨rp,h.size,start.trans ((advance_mono ha h.large).trans improved)⟩,improved⟩

theorem High.no_large (h : High G) (ij : i ≠ j) :
    ¬ (G i j ≤ -9 ∨ 9 ≤ G i j) := by
  intro far
  have f := high_frame (h.toRelax.core i j) (h.pair_view ij)
  have start : low ≤ step9 low := (h.large.trans h.upper).trans step9_excess.le
  obtain ⟨t,e,ht⟩ := h.off i j ij
  rcases far with neg|pos
  · have res : Residue (G i j + 8) := ⟨t+8,by simp [e],by omega⟩
    obtain ⟨p,up⟩ := h.gain ij (by norm_num) (by norm_num) start res (f.gain_negative neg)
    exact step9_excess.not_ge (((step9_mono h.large).trans up).trans p.upper)
  · have res : Residue (G i j - 8) := ⟨t-8,by simp [e],by omega⟩
    obtain ⟨p,up⟩ := h.gain ij (by norm_num) (by norm_num) start res (f.gain_positive pos)
    exact step9_excess.not_ge (((step9_mono h.large).trans up).trans p.upper)

theorem High.entries (h : High G) (ij : i ≠ j) :
    G i j = -5 ∨ G i j = -1 ∨ G i j = 3 ∨ G i j = 7 := by
  have b := h.no_large ij
  obtain ⟨t,e,ht⟩ := h.off i j ij
  rw [e] at b ⊢
  have u : ¬ (t ≤ -9 ∨ 9 ≤ t) := by exact_mod_cast b
  exact_mod_cast (show t = -5 ∨ t = -1 ∨ t = 3 ∨ t = 7 by omega)

theorem High.fix5 (h : High G) (ij : i ≠ j) (hz : G i j = -5) :
    High (edit G i j (-1)) ∧ step5 (level G) ≤ level (edit G i j (-1)) := by
  have r := h.toRelax.core i j
  have p := h.pair_view ij
  have plus := mixed_lower r p (h.toRelax.column₁ i j) (h.toRelax.column₂ i j)
  exact h.gain ij (by norm_num) (by norm_num) (step5_gt le_rfl).le minus_one
    ((high_frame r p).gain_five hz plus.le)

theorem High.fix7 (h : High G) (ij : i ≠ j) (hz : G i j = 7) :
    High (edit G i j 3) ∧ step7 (level G) ≤ level (edit G i j 3) := by
  have start : low ≤ step7 low := (step5_gt le_rfl).le.trans (step5_le_step7 le_rfl)
  exact h.gain ij (by norm_num) (by norm_num) start three
    ((high_frame (h.toRelax.core i j) (h.pair_view ij)).gain_seven hz)

end Order27
