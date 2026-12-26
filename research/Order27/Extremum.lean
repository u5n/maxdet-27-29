import Order27.Partition

/-! # The block extremum for every diagonal 4h+3

The factor 4 on the left of the determinant identities also handles
order zero. For order j this is the normalization d = 4 det / 4^j.
Equalities and inequalities are over the rationals.
-/
namespace Order27
open Matrix Exact.Blocks
variable {ι : Type} [Fintype ι] [DecidableEq ι] {h j : ℕ} {G : Mat ι}

theorem block_upper (hh : 0 < h) (small : Fintype.card ι ≤ 4*h+3)
    (r : Relax (4*h+3) G) :
    ∃ L, fits (Fintype.card ι) L = true ∧ L.sum = Fintype.card ι ∧
      4 * G.det ≤ (4:ℚ)^Fintype.card ι * value h L := by
  obtain ⟨M,p⟩ := peak_exists r
  obtain ⟨L,valid,size,_,eq⟩ := clustered_model hh p.toRelax (p.clustered (by omega)) small
  exact ⟨L,valid,size,(mul_le_mul_of_nonneg_left (p.largest G r)
    (by norm_num : (0:ℚ) ≤ 4)).trans_eq eq⟩

theorem block_lower (hh : 0 < h) (small : j ≤ 4*h+3) {L : List ℕ}
    (valid : fits j L = true) (size : L.sum = j) :
    ∃ A : Mat (Fin j), Relax (4*h+3) A ∧ 4 * A.det = (4:ℚ)^j * value h L := by
  subst j
  exact ⟨model h L,realization hh valid small⟩

/-- Exact equality of the two sets of upper bounds. In particular no
hypothesis about extremizers being clustered is needed. -/
theorem block_extremum (hh : 0 < h) (small : j ≤ 4*h+3) (u : ℚ) :
    (∀ A : Mat (Fin j), Relax (4*h+3) A → 4 * A.det ≤ (4:ℚ)^j * u) ↔
    (∀ L, fits j L = true → L.sum = j → blockExpr h L ≤ u) := by
  constructor
  · intro upper L valid total
    obtain ⟨A,r,eq⟩ := block_lower hh small valid total
    have cmp := upper A r
    rw [eq,value_formula hh valid (total.trans_le small)] at cmp
    exact le_of_mul_le_mul_left cmp (by positivity)
  · intro all A r
    obtain ⟨L,valid,total,le⟩ := block_upper hh (by rwa [Fintype.card_fin]) r
    rw [Fintype.card_fin] at valid total le
    rw [value_formula hh valid (total.trans_le small)] at le
    exact le.trans (mul_le_mul_of_nonneg_left (all L valid total) (by positivity))

/-- A certified list bound is achieved by a matrix in the relaxation. -/
theorem best_relaxation {u : ℕ} (small : j ≤ 27) (best : Best j u) :
    (∀ A : Mat (Fin j), Relax 27 A → 4 * A.det ≤ (4:ℚ)^j * u) ∧
    (∃ A : Mat (Fin j), Relax 27 A ∧ 4 * A.det = (4:ℚ)^j * u) := by
  constructor
  · apply (block_extremum (h:=6) (by decide) small u).mpr
    intro L valid total
    rw [← value_formula (by decide : 0 < 6) valid (total.trans_le small), value_six]
    exact_mod_cast best.1 _ valid total
  · obtain ⟨L,valid,total,eq⟩ := best.2
    have lo := block_lower (by decide : 0 < 6) small valid total
    rw [value_six,eq] at lo
    exact lo

def V : ℚ := 1036520917757853696000
def U : ℚ := 41939062234274385100800
def R : ℚ := 198087192576

theorem extremum25 :
    (∀ A : Mat (Fin 25), Relax 27 A → A.det ≤ (4:ℚ)^24 * V) ∧
    (∃ A : Mat (Fin 25), Relax 27 A ∧ A.det = (4:ℚ)^24 * V) := by
  obtain ⟨hi,A,r,lo⟩ := best_relaxation (by decide) best25
  refine ⟨fun B rb => ?_,A,r,?_⟩
  · have e := hi B rb
    norm_num [V] at e ⊢
    linarith only [e]
  · norm_num [V] at lo ⊢
    linarith only [lo]

theorem extremum27 :
    (∀ A : Mat (Fin 27), Relax 27 A → A.det ≤ (4:ℚ)^26 * U) ∧
    (∃ A : Mat (Fin 27), Relax 27 A ∧ A.det = (4:ℚ)^26 * U) := by
  obtain ⟨hi,A,r,lo⟩ := best_relaxation (by decide) best27
  refine ⟨fun B rb => ?_,A,r,?_⟩
  · have e := hi B rb
    norm_num [U] at e ⊢
    linarith only [e]
  · norm_num [U] at lo ⊢
    linarith only [lo]

theorem Relax.upper25 (r : Relax 27 G) (size : Fintype.card ι = 25) :
    G.det ≤ (4:ℚ)^24 * V := by
  let e : Fin 25 ≃ ι := Fintype.equivOfCardEq (by rw [Fintype.card_fin,size])
  rw [← det_submatrix_equiv_self e G]
  exact extremum25.1 _ (r.restrict e.injective)

theorem Relax.upper27 (r : Relax 27 G) (size : Fintype.card ι = 27) :
    G.det ≤ (4:ℚ)^26 * U := by
  let e : Fin 27 ≃ ι := Fintype.equivOfCardEq (by rw [Fintype.card_fin,size])
  rw [← det_submatrix_equiv_self e G]
  exact extremum27.1 _ (r.restrict e.injective)

end Order27
