import Order27.Growth

/-! # The structure of a maximizing relaxation

A peak has just two off-diagonal symbols. Edges of value three connect
vertices with identical profiles into the remaining vertices. The proof
works for every natural diagonal n > 3 and any finite order.
-/
namespace Order27
open Matrix
variable {ι κ : Type} {n : ℕ} {G B : Mat ι} {x y : ι → ℚ}

/-- The three-edges form disjoint cliques, with minus one between them. -/
structure Clustered (G : Mat ι) : Prop where
  values : ∀ i j, i ≠ j → G i j = -1 ∨ G i j = 3
  twins : ∀ i j, i ≠ j → G i j = 3 → ∀ k, k ≠ i → k ≠ j → G k i = G k j

theorem Clustered.restrict (h : Clustered G) {f : κ → ι} (hf : Function.Injective f) :
    Clustered (G.submatrix f f) :=
  ⟨fun i j ij => h.values (f i) (f j) (hf.ne ij),
   fun i j ij e k ki kj => h.twins (f i) (f j) (hf.ne ij) e (f k) (hf.ne ki) (hf.ne kj)⟩

theorem nearest {d A C b z : ℚ} (hz : Residue z) (hb : |b| < 3)
    (best : ∀ t, Residue t → score d A C b t ≤ score d A C b z) :
    z = -1 ∨ z = 3 := by
  obtain ⟨k,rfl,hk⟩ := hz
  rcases show k ≤ -5 ∨ k = -1 ∨ k = 3 ∨ 7 ≤ k by omega with e|e|e|e
  · have l : (k:ℚ) ≤ -5 := by exact_mod_cast e
    have gain := mul_pos (show 0 < -1 - (k:ℚ) by linarith)
      (show 0 < 2*b + 1 - k by linarith [(abs_lt.mp hb).1])
    have fail := best (-1) minus_one
    unfold score at fail
    linarith only [fail,gain]
  · left; exact_mod_cast e
  · right; exact_mod_cast e
  · have l : (7:ℚ) ≤ k := by exact_mod_cast e
    have gain := mul_pos (show 0 < (k:ℚ) - 3 by linarith)
      (show 0 < (k:ℚ) + 3 - 2*b by linarith [(abs_lt.mp hb).2])
    have fail := best 3 three
    unfold score at fail
    linarith only [fail,gain]

theorem copy_improves {d A C b : ℚ} (ha : A < 3) (neq : 0 < A+C-2*b) :
    2 * score d A C b 3 < score d A A A 3 + score d C C C 3 := by
  unfold score
  linarith only [mul_pos (sub_pos.mpr ha) neq, sq_nonneg (A-b)]

variable [Fintype ι] [DecidableEq ι]

theorem peak_pair (hn : 3 < n) {z : ℚ} (p : Peak n (pair B x y n z))
    (h : Relax n B) (hx : ∀ k, Residue (x k)) (hy : ∀ k, Residue (y k)) (hz : Residue z) :
    (z = -1 ∨ z = 3) ∧ (z = 3 → x = y) := by
  obtain ⟨a,c⟩ := peak_profiles hn p h hx hy
  obtain ⟨aa,_,f⟩ := pair_data h.pd p.pd
  constructor
  · apply nearest (d:=n) (A:=q B x x) (C:=q B y y) hz
      ((q_abs h.pd x y).trans_lt (by linarith only [a,c]))
    intro t ht
    by_contra! bigger
    have good := relax_pair h hx hy ht (pair_pd h.pd aa (f.trans bigger))
    have cmp := p.largest _ good
    rw [pair_det h.pd, pair_det h.pd] at cmp
    exact (mul_lt_mul_of_pos_left bigger h.pd.det_pos).not_ge cmp
  · rintro rfl
    by_contra notwins
    have diff := q_pos h.pd (sub_ne_zero.mpr notwins)
    rw [q_sub h.pd] at diff
    have fst := p.largest _ (copy_ok hn h hx a)
    have snd := p.largest _ (copy_ok hn h hy c)
    rw [pair_det h.pd, pair_det h.pd] at fst snd
    have l := le_of_mul_le_mul_left fst h.pd.det_pos
    have r := le_of_mul_le_mul_left snd h.pd.det_pos
    linarith only [copy_improves (d:=n) a diff, l, r]

theorem Peak.clustered (p : Peak n G) (hn : 3 < n) : Clustered G := by
  have edge (i j : ι) (ij : i ≠ j) :
      (G i j = -1 ∨ G i j = 3) ∧ (G i j = 3 → profile G i j i = profile G i j j) := by
    have h := p.reindex (twoEquiv ij)
    rw [two_block p.pd ij (p.diag i) (p.diag j)] at h
    exact peak_pair hn h (p.toRelax.core i j) (p.toRelax.column₁ i j)
      (p.toRelax.column₂ i j) (p.off i j ij)
  refine ⟨fun i j ij => (edge i j ij).1, ?_⟩
  intro i j ij eq k ki kj
  exact congrFun ((edge i j ij).2 eq) ⟨k,ki,kj⟩

end Order27
