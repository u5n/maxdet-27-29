import Order27.Coordinates
import Mathlib.Data.Int.Interval

/-! # The arithmetic relaxation and finite maximizers

The relaxation has an arbitrary natural diagonal n. The off-diagonal
entries are integers congruent to -1 modulo four. We do not assume
a Gram factorization, nor that the determinant is a square.
-/
namespace Order27
open Matrix
variable {ι κ : Type} {n : ℕ} {G : Mat ι}

def Residue (z : ℚ) := ∃ t : ℤ, z = t ∧ 4 ∣ t + 1

theorem minus_one : Residue (-1) := ⟨-1, by norm_num, by decide⟩
theorem three : Residue 3 := ⟨3, by norm_num, by decide⟩

structure Relax (n : ℕ) (G : Mat ι) : Prop where
  pd : G.PosDef
  diag : ∀ i, G i i = n
  off : ∀ i j, i ≠ j → Residue (G i j)

theorem Relax.restrict (h : Relax n G) {f : κ → ι} (hf : Function.Injective f) :
    Relax n (G.submatrix f f) :=
  ⟨h.pd.submatrix hf, fun i => h.diag (f i), fun i j ij => h.off (f i) (f j) (hf.ne ij)⟩

theorem Relax.entry_lt (h : Relax n G) {i j : ι} (ij : i ≠ j) : |G i j| < n := by
  let f : Fin 2 → ι := ![i,j]
  have hf : Function.Injective f := by
    intro a b e
    fin_cases a <;> fin_cases b
    · rfl
    · exact (ij e).elim
    · exact (ij e.symm).elim
    · rfl
  have d := (h.pd.submatrix hf).det_pos
  rw [det_fin_two] at d
  change 0 < G i i * G j j - G i j * G j i at d
  rw [h.diag, h.diag, mirror h.pd j i] at d
  exact abs_lt_of_sq_lt_sq (by linarith only [d]) (by positivity)

theorem Relax.front (h : Relax n G) (i : ι) : Relax n (Order27.front G i) :=
  h.restrict Subtype.val_injective

theorem Relax.core (h : Relax n G) (i j : ι) : Relax n (Order27.core G i j) :=
  h.restrict Subtype.val_injective

theorem Relax.column₁ (h : Relax n G) (i j : ι) (k : Rest i j) :
    Residue (profile G i j i k) := h.off _ _ k.property.1

theorem Relax.column₂ (h : Relax n G) (i j : ι) (k : Rest i j) :
    Residue (profile G i j j k) := h.off _ _ k.property.2

theorem relax_face (h : Relax n G) {x : ι → ℚ} (hx : ∀ k, Residue (x k))
    (p : (face G x n).PosDef) : Relax n (face G x n) := by
  refine ⟨p, ?_, ?_⟩
  · rintro (k|⟨⟩)
    · exact h.diag k
    · rfl
  · rintro (k|⟨⟩) (l|⟨⟩) ne
    · exact h.off k l (fun e => ne (congrArg Sum.inl e))
    · exact hx k
    · exact hx l
    · exact (ne rfl).elim

theorem relax_pair (h : Relax n G) {x y : ι → ℚ} (hx : ∀ k, Residue (x k))
    (hy : ∀ k, Residue (y k)) {z : ℚ} (hz : Residue z)
    (p : (pair G x y n z).PosDef) : Relax n (pair G x y n z) := by
  refine ⟨p, ?_, ?_⟩
  · rintro (k|k)
    · exact h.diag k
    · fin_cases k <;> rfl
  · rintro (k|k) (l|l) ne
    · exact h.off k l (fun e => ne (congrArg Sum.inl e))
    · fin_cases l
      · exact hx k
      · exact hy k
    · fin_cases k
      · exact hx l
      · exact hy l
    · fin_cases k <;> fin_cases l
      · exact (ne rfl).elim
      · exact hz
      · exact hz
      · exact (ne rfl).elim

variable [Fintype ι]

theorem relax_finite (n : ℕ) (ι : Type) [Fintype ι] :
    {G : Mat ι | Relax n G}.Finite := by
  let vals : Set ℚ := (Int.cast : ℤ → ℚ) '' Set.Icc (-(n:ℤ)) (n:ℤ)
  have hvals : vals.Finite := (Set.finite_Icc _ _).image _
  let rows : Set (ι → ℚ) := {v | ∀ j, v j ∈ vals}
  have hrows : rows.Finite := Set.Finite.pi' (fun _ => hvals)
  have hmat : {f : ι → ι → ℚ | ∀ i, f i ∈ rows}.Finite :=
    Set.Finite.pi' (fun _ => hrows)
  apply (hmat.image Matrix.of).subset
  intro A h
  change Relax n A at h
  refine ⟨fun i j => A i j, ?_, rfl⟩
  intro i j
  by_cases ij : i = j
  · subst j
    exact ⟨n, ⟨by omega, le_rfl⟩, by simp [h.diag]⟩
  obtain ⟨t,e,_⟩ := h.off i j ij
  have b := abs_lt.mp (h.entry_lt ij)
  rw [e] at b
  exact ⟨t, ⟨by exact_mod_cast b.1.le, by exact_mod_cast b.2.le⟩, e.symm⟩

variable [DecidableEq ι] [Fintype κ] [DecidableEq κ]

structure Peak (n : ℕ) (G : Mat ι) : Prop extends Relax n G where
  largest : ∀ A : Mat ι, Relax n A → A.det ≤ G.det

theorem peak_exists (h : Relax n G) : ∃ A : Mat ι, Peak n A := by
  have fin := relax_finite n ι
  obtain ⟨A,ha,hall⟩ := fin.toFinset.exists_max_image Matrix.det
      ⟨G,fin.mem_toFinset.mpr h⟩
  exact ⟨A, fin.mem_toFinset.mp ha, fun B hb => hall B (fin.mem_toFinset.mpr hb)⟩

theorem Peak.compare (p : Peak n G) {A : Mat κ} (h : Relax n A)
    (size : Fintype.card ι = Fintype.card κ) : A.det ≤ G.det := by
  let e : ι ≃ κ := Fintype.equivOfCardEq size
  rw [← det_submatrix_equiv_self e A]
  exact p.largest _ (h.restrict e.injective)

end Order27
