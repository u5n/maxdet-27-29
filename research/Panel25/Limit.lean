import Panel25.Volume
import Panel25.Complete
import Panel25.Contradiction
import Panel26.Result

/-!
# No orthogonal 25 by 28 section at the order-29 record

This condition is invariant under arbitrary row and column sign changes.
Every choice of a deleted column is covered, as is the transposed case.
-/
namespace Panel25
open Exact Matrix Panel26
variable {X : Sq 29} {T : SetN 29} {i j : I}

theorem Full.tail (h : Full X T j) (high : 1188957517256767569920 ≤ X.det.natAbs)
    (hi : i ∉ T) : Tail X T (X i) := by
  refine ⟨h.signs i,?_⟩
  by_contra! no
  have k (a : I) (ha : a ∈ T) : |X a ⬝ᵥ X i| = 1 := by
    rcases no a ha with t|t <;> simp [t]
  have pl : DoublePanel.Panel X (insert i T) := by
    intro a ha b hb ne
    change |X a ⬝ᵥ X b| = 1
    rcases Finset.mem_insert.mp ha with rfl|a'
    · rw [dotProduct_comm]
      exact k _ ((Finset.mem_insert.mp hb).resolve_left ne.symm)
    rcases Finset.mem_insert.mp hb with rfl|b'
    · exact k _ a'
    change |gram X a b| = 1
    rw [h.plain _ a' _ b' ne,abs_one]
  have u := Panel26.at_most h.signs high (Or.inl pl)
  rw [Finset.card_insert_of_notMem hi,h.size] at u
  omega

theorem Full.strict (h : Full X T j) :
    X.det.natAbs < 1188957517256767569920 := by
  by_contra! high
  have nz : X.det ≠ 0 := by omega
  obtain ⟨p,q,r,f⟩ := h.complete
  let e := Finset.equivFinOfCardEq (s:=Tᶜ) (n:=4) (by
    rw [Finset.card_compl,Fintype.card_fin,h.size])
  have tail (a : Fin 4) := h.tail high (fresh e a)
  have k := no_large h f (tail 0) (tail 1) (tail 2) (tail 3)
  have eq := f.gram_id h e nz
  let v := four (fun a => proj X T j p q r (X (tag e a)))
  have b : |v| < limit := lt_of_not_ge k
  have a := pow_lt_pow_left₀ b (abs_nonneg _) (show (2:ℕ) ≠ 0 by decide)
  rw [sq_abs] at a
  change X.det^2 = 28^20*(8*v)^2 at eq
  have g : (1188957517256767569920:ℤ) ≤ |X.det| := by
    rw [← Int.natCast_natAbs]
    omega
  have w := pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 1188957517256767569920) g 2
  rw [sq_abs] at w
  norm_num [limit] at a eq w
  linarith only [a,eq,w]

/-- Pairwise orthogonality after deleting one specified coordinate. -/
def Punctured (X : Sq 29) (T : SetN 29) (j : I) : Prop :=
  ∀ i ∈ T, ∀ k ∈ T, i ≠ k → gram X i k = X i j * X k j

theorem strict (s : Signs X) (size : T.card = 25) (p : Punctured X T j) :
    X.det.natAbs < 1188957517256767569920 := by
  let f (i : I) := X i j
  let Y : Sq 29 := Matrix.of fun i k => f i * X i k
  have sign (i) : PM (f i) := s i j
  have eq : Y.det.natAbs = X.det.natAbs := by
    have e : Y.det = (∏ i, f i) * X.det := Matrix.det_mul_column f X
    rw [e]
    rcases pm_prod _ Finset.univ sign with a|a <;> simp [a]
  rw [← eq]
  apply Full.strict (T:=T) (j:=j)
  refine ⟨fun i k => pm_mul (sign i) (s i k),size,?_,fun i _ => pm_sq (sign i)⟩
  intro i hi k hk ne
  have v : gram Y i k = (f i * f k) * gram X i k := by
    rw [gram_entry,gram_entry,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm _ _ _ _
  rw [v,p i hi k hk ne]
  exact pm_sq (pm_mul (sign i) (sign k))

theorem at_most (s : Signs X) (high : 1188957517256767569920 ≤ X.det.natAbs)
    (p : Punctured X T j ∨ Punctured Xᵀ T j) : T.card ≤ 24 := by
  by_contra! e
  obtain ⟨S,sub,size⟩ := Finset.exists_subset_card_eq (show 25 ≤ T.card by omega)
  rcases p with p|p
  · exact high.not_gt (strict s size (j:=j) (fun i hi k hk => p i (sub hi) k (sub hk)))
  have z := strict (trans_sign s) size (j:=j) (fun i hi k hk => p i (sub hi) k (sub hk))
  rw [det_transpose] at z
  exact high.not_gt z

#check at_most
#print axioms strict
#print axioms at_most
end Panel25
