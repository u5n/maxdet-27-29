import Order27.Schur

/-! # Deleting coordinates, exact reindexing and a diagonal determinant bound -/
namespace Order27
open Matrix
variable {ι : Type}

abbrev Drop (i : ι) := {k : ι // k ≠ i}
abbrev Rest (i j : ι) := {k : ι // k ≠ i ∧ k ≠ j}

def oneMap (i : ι) : Drop i ⊕ Unit → ι := Sum.elim Subtype.val (fun _ => i)

theorem one_bij (i : ι) : Function.Bijective (oneMap i) := by
  constructor
  · rintro (x|⟨⟩) (y|⟨⟩) e
    · exact congrArg Sum.inl (Subtype.ext e)
    · exact (x.property e).elim
    · exact (y.property e.symm).elim
    · rfl
  · intro k
    by_cases e : k = i
    · exact ⟨.inr (), e.symm⟩
    · exact ⟨.inl ⟨k,e⟩, rfl⟩

noncomputable def oneEquiv (i : ι) : Drop i ⊕ Unit ≃ ι :=
  Equiv.ofBijective (oneMap i) (one_bij i)

def twoMap (i j : ι) : Rest i j ⊕ Fin 2 → ι := Sum.elim Subtype.val ![i,j]

theorem two_bij {i j : ι} (ij : i ≠ j) : Function.Bijective (twoMap i j) := by
  constructor
  · rintro (x|x) (y|y) e
    · exact congrArg Sum.inl (Subtype.ext e)
    · fin_cases y
      · exact (x.property.1 e).elim
      · exact (x.property.2 e).elim
    · fin_cases x
      · exact (y.property.1 e.symm).elim
      · exact (y.property.2 e.symm).elim
    · fin_cases x <;> fin_cases y
      · rfl
      · exact (ij e).elim
      · exact (ij e.symm).elim
      · rfl
  · intro k
    by_cases a : k = i
    · exact ⟨.inr 0, a.symm⟩
    by_cases b : k = j
    · exact ⟨.inr 1, b.symm⟩
    exact ⟨.inl ⟨k,a,b⟩, rfl⟩

noncomputable def twoEquiv {i j : ι} (ij : i ≠ j) : Rest i j ⊕ Fin 2 ≃ ι :=
  Equiv.ofBijective (twoMap i j) (two_bij ij)

def front (G : Mat ι) (i : ι) : Mat (Drop i) := G.submatrix Subtype.val Subtype.val
def tailCol (G : Mat ι) (i : ι) : Drop i → ℚ := fun k => G k i

def core (G : Mat ι) (i j : ι) : Mat (Rest i j) := G.submatrix Subtype.val Subtype.val
def profile (G : Mat ι) (i j a : ι) : Rest i j → ℚ := fun k => G k a

theorem one_block {G : Mat ι} (p : G.PosDef) (i : ι) :
    G.submatrix (oneEquiv i) (oneEquiv i) = face (front G i) (tailCol G i) (G i i) := by
  ext (k|⟨⟩) (l|⟨⟩)
  · rfl
  · rfl
  · exact mirror p i l
  · rfl

theorem two_block {G : Mat ι} (p : G.PosDef) {i j : ι} (ij : i ≠ j)
    {n : ℚ} (hi : G i i = n) (hj : G j j = n) :
    G.submatrix (twoEquiv ij) (twoEquiv ij) =
      pair (core G i j) (profile G i j i) (profile G i j j) n (G i j) := by
  ext (k|k) (l|l)
  · rfl
  · fin_cases l <;> rfl
  · fin_cases k
    · exact mirror p i l
    · exact mirror p j l
  · fin_cases k <;> fin_cases l
    · exact hi
    · rfl
    · exact mirror p j i
    · exact hj

variable [Fintype ι] [DecidableEq ι]

theorem drop_card (i : ι) : Fintype.card (Drop i) + 1 = Fintype.card ι := by
  simpa only [Fintype.card_sum, Fintype.card_unit] using Fintype.card_congr (oneEquiv i)

theorem rest_card {i j : ι} (ij : i ≠ j) :
    Fintype.card (Rest i j) + 2 = Fintype.card ι := by
  simpa only [Fintype.card_sum, Fintype.card_fin] using Fintype.card_congr (twoEquiv ij)

theorem det_one {G : Mat ι} (p : G.PosDef) (i : ι) :
    G.det = (front G i).det * (G i i - q (front G i) (tailCol G i) (tailCol G i)) := by
  have hf : (front G i).PosDef := p.submatrix Subtype.val_injective
  rw [← det_submatrix_equiv_self (oneEquiv i) G, one_block p, face_det hf]

theorem det_two {G : Mat ι} (p : G.PosDef) {i j : ι} (ij : i ≠ j)
    {n : ℚ} (hi : G i i = n) (hj : G j j = n) :
    let B := core G i j
    let x := profile G i j i
    let y := profile G i j j
    G.det = B.det * score n (q B x x) (q B y y) (q B x y) (G i j) := by
  have hb : (core G i j).PosDef := p.submatrix Subtype.val_injective
  rw [← det_submatrix_equiv_self (twoEquiv ij) G, two_block p ij hi hj, pair_det hb]

/-- A Hadamard bound over the rationals, by principal deletion. -/
theorem diag_bound {G : Mat ι} (p : G.PosDef) {a : ℚ} (ha : 0 ≤ a)
    (h : ∀ i, G i i ≤ a) : G.det ≤ a ^ Fintype.card ι := by
  generalize card : Fintype.card ι = k
  induction k generalizing ι with
  | zero =>
    have := Fintype.card_eq_zero_iff.mp card
    simp
  | succ k ih =>
    obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card ι by omega)
    have pf : (front G i).PosDef := p.submatrix Subtype.val_injective
    have eq := drop_card i
    have prev := ih pf (fun j => h j) (by omega)
    rw [det_one p i, pow_succ]
    exact (mul_le_mul_of_nonneg_left
      ((sub_le_self _ (q_nn pf (tailCol G i))).trans (h i)) pf.det_pos.le).trans
        (mul_le_mul_of_nonneg_right prev ha)

end Order27
