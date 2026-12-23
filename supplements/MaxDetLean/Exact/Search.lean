import Exact.Pair
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.FieldSimp

namespace Exact
open Matrix
variable {n : ℕ}
abbrev SetN (n : ℕ) := Finset (Fin n)
abbrev ix {s : SetN n} : s → Fin n := Subtype.val
def vol (G : Sq n) (s : SetN n) : ℤ := (G.submatrix (ix (s := s)) ix).det

theorem vol_pos {G : Sq n} (p : G.PosDef) (s : SetN n) : 0 < vol G s :=
  (p.submatrix (show Function.Injective (ix (s := s)) from Subtype.val_injective)).det_pos

theorem vol_all (G : Sq n) : vol G Finset.univ = G.det := by
  let e : (Finset.univ : SetN n) ≃ Fin n :=
    ⟨ix, fun i => ⟨i,Finset.mem_univ _⟩, fun _ => rfl, fun _ => rfl⟩
  exact Matrix.det_submatrix_equiv_self e G

variable {β : Type} [Fintype β] [DecidableEq β]
def fringe (G : Sq n) (s : SetN n) (u v : β → Fin n) : ℤ :=
  (G.submatrix (Sum.elim (ix (s := s)) u) (Sum.elim (ix (s := s)) v)).det

def mixed (G : Sq n) (s : SetN n) (i j : Fin n) :=
  fringe G s (fun _ : Unit => i) (fun _ => j)

theorem fringe_eq (G : Sq n) (s t : SetN n) (u : β → Fin n)
    (fresh : ∀ i, u i ∉ s) (inj : Function.Injective u)
    (cover : ∀ k, k ∈ t ↔ k ∈ s ∨ ∃ i, u i = k) :
    fringe G s u u = vol G t := by
  let f : s ⊕ β → t := Sum.elim (fun k => ⟨k.val, (cover _).mpr (.inl k.property)⟩)
    (fun i => ⟨u i, (cover _).mpr (.inr ⟨i,rfl⟩)⟩)
  have b : Function.Bijective f := by
    constructor
    · rintro (a|a) (b|b) h <;> have e := congrArg Subtype.val h
      · exact congrArg Sum.inl (Subtype.ext e)
      · change a.val = u b at e
        exact (fresh b (e ▸ a.property)).elim
      · change u a = b.val at e
        exact (fresh a (e.symm ▸ b.property)).elim
      · exact congrArg Sum.inr (inj e)
    · rintro ⟨k,hk⟩
      rcases (cover _).mp hk with h|⟨i,rfl⟩
      · exact ⟨.inl ⟨k,h⟩,rfl⟩
      · exact ⟨.inr i,rfl⟩
  let e := Equiv.ofBijective f b
  have eq : G.submatrix (Sum.elim (ix (s := s)) u) (Sum.elim (ix (s := s)) u) =
      (G.submatrix (ix (s := t)) ix).submatrix e e := by
    ext i j
    cases i <;> cases j <;> rfl
  unfold fringe
  rw [eq]
  exact det_submatrix_equiv_self _ _

theorem single_eq (G : Sq n) (s : SetN n) {i : Fin n} (hi : i ∉ s) :
    mixed G s i i = vol G (insert i s) := by
  apply fringe_eq G s _ _ (fun _ => hi) (fun _ _ _ => Subsingleton.elim _ _)
  intro k
  simp [or_comm,eq_comm]

def duo (i j : Fin n) : Fin 2 → Fin n := ![i,j]

theorem double_eq (G : Sq n) (s : SetN n) {i j : Fin n} (hi : i ∉ s)
    (hj : j ∉ s) (hne : i ≠ j) :
    fringe G s (duo i j) (duo i j) = vol G (insert i (insert j s)) := by
  apply fringe_eq
  · intro k
    fin_cases k
    · exact hi
    · exact hj
  · intro a b
    fin_cases a <;> fin_cases b <;> simp [duo,hne,Ne.symm hne]
  · intro k
    simp only [Finset.mem_insert,Fin.exists_fin_two]
    change _ ↔ _ ∨ i = k ∨ j = k
    grind

def rat (G : Sq n) : Matrix (Fin n) (Fin n) ℚ := G.map (Int.castRingHom ℚ)
noncomputable def residual (G : Sq n) (s : SetN n) (i j : Fin n) : ℚ :=
  let V := rat G
  V i j - ∑ t : s, (∑ k : s, V i k * (V.submatrix ix ix)⁻¹ k t) * V t j

theorem cast_minor {α : Type} [Fintype α] [DecidableEq α]
    (G : Sq n) (a b : α → Fin n) :
    (((G.submatrix a b).det : ℤ) : ℚ) = ((rat G).submatrix a b).det := by
  exact (Int.castRingHom ℚ).map_det (G.submatrix a b)

theorem border (G : Sq n) (s : SetN n) (hp : 0 < vol G s) (u v : β → Fin n) :
    (fringe G s u v : ℚ) = (vol G s : ℚ) *
      (Matrix.of (fun i j => residual G s (u i) (v j))).det := by
  let V := rat G
  let A := V.submatrix (ix (s := s)) (ix (s := s))
  let B := V.submatrix (ix (s := s)) v
  let C := V.submatrix u (ix (s := s))
  let D := V.submatrix u v
  have da : A.det = (vol G s : ℚ) := (cast_minor _ _ _).symm
  have nz : A.det ≠ 0 := by rw [da]; exact_mod_cast hp.ne'
  let _ : Invertible A := Matrix.invertibleOfIsUnitDet A (isUnit_iff_ne_zero.mpr nz)
  have eq : V.submatrix (Sum.elim (ix (s := s)) u) (Sum.elim (ix (s := s)) v) =
      fromBlocks A B C D := by
    ext i j
    cases i <;> cases j <;> rfl
  unfold fringe
  rw [cast_minor, eq, Matrix.det_fromBlocks₁₁, da, invOf_eq_nonsing_inv]
  congr 2

theorem one_border (G : Sq n) (s : SetN n) (hp : 0 < vol G s) (i j : Fin n) :
    (mixed G s i j : ℚ) = vol G s * residual G s i j := by
  rw [mixed, border G s hp, det_eq_elem_of_subsingleton _ ()]
  rfl

/-- Desnanot-Jacobi with both mixed minors retained. -/
theorem two_border (G : Sq n) (s : SetN n) (hp : 0 < vol G s) (i j : Fin n) :
    vol G s * fringe G s (duo i j) (duo i j) =
      mixed G s i i * mixed G s j j - mixed G s i j * mixed G s j i := by
  apply (Int.cast_injective (α := ℚ))
  simp only [Int.cast_mul, Int.cast_sub, one_border G s hp, border G s hp, det_fin_two,
    of_apply, duo, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

theorem jacobi {G : Sq n} (p : G.PosDef) (sym : Gᵀ = G) (s : SetN n)
    {i j : Fin n} (hi : i ∉ s) (hj : j ∉ s) (hne : i ≠ j) :
    vol G s * vol G (insert i (insert j s)) =
      vol G (insert i s) * vol G (insert j s) - mixed G s i j ^ 2 := by
  have eq : mixed G s j i = mixed G s i j := by
    unfold mixed fringe
    rw [← det_transpose, Matrix.transpose_submatrix, sym]
  have h := two_border G s (vol_pos p s) i j
  rw [double_eq _ _ hi hj hne, single_eq _ _ hi, single_eq _ _ hj, eq, ← sq] at h
  exact h
end Exact

namespace Exact
open Matrix
variable {n : ℕ} {G : Sq n} {T : ℤ} {s : SetN n}

/-- The old point set is a largest single deletion from the extension. -/
def Greedy (G : Sq n) (s : SetN n) (j : Fin n) : Prop :=
  j ∉ s ∧ ∀ i ∈ s, vol G (insert j (s.erase i)) ≤ vol G s

theorem extend_bound (p : G.PosDef) (sy : Gᵀ = G) {j : Fin n} (h : Greedy G s j)
    {i : Fin n} (hi : i ∈ s) :
    vol G (insert j s) * vol G (s.erase i) ≤ vol G s ^ 2 := by
  have hj : j ∉ s.erase i := fun a => h.1 (Finset.mem_of_mem_erase a)
  have ne : j ≠ i := fun e => h.1 (e ▸ hi)
  have eq := jacobi p sy (s.erase i) hj (Finset.notMem_erase i s) ne
  rw [Finset.insert_erase hi, mul_comm] at eq
  rw [eq, sq (vol G s)]
  exact (sub_le_self _ (sq_nonneg _)).trans
    (mul_le_mul_of_nonneg_right (h.2 i hi) (vol_pos p s).le)

/-- At this stage r rows are still missing. No roots or rounding are used. -/
def Admissible (G : Sq n) (T : ℤ) (s : SetN n) : Prop :=
  ∀ i ∈ s, T * vol G (s.erase i) ^ (n - s.card) < vol G s ^ (n - s.card + 1)

theorem shift_power {b d e : ℤ} (r : ℕ) (hb : 0 < b) (hd : 0 < d)
    (he : 0 < e) (h : e*b ≤ d^2) (good : T*d^r < e^(r+1)) :
    T*b^(r+1) < d^(r+2) := by
  have f := mul_lt_mul_of_pos_right good (pow_pos hb (r+1))
  have l := pow_le_pow_left₀ (mul_pos he hb).le h (r+1)
  rw [mul_pow, ← pow_mul] at l
  have x := f.trans_le l
  rw [show 2*(r+1) = (r+2)+r by omega, pow_add d (r+2),
    mul_assoc T, mul_comm (d^r), ← mul_assoc] at x
  exact lt_of_mul_lt_mul_right x (pow_pos hd r).le

theorem parent (p : G.PosDef) (sy : Gᵀ = G) {j : Fin n} (h : Greedy G s j)
    (adm : Admissible G T (insert j s)) :
    Admissible G T s ∧
    T * vol G s ^ (n - (insert j s).card) < vol G (insert j s) ^ (n - (insert j s).card + 1) := by
  have a := adm j (Finset.mem_insert_self _ _)
  rw [Finset.erase_insert h.1] at a
  refine ⟨?_,a⟩
  intro i hi
  have card : (insert j s).card ≤ n := by simpa using Finset.card_le_univ (insert j s)
  have sz := Finset.card_insert_of_notMem h.1
  have le := extend_bound p sy h hi
  have b := shift_power _ (vol_pos p _) (vol_pos p _) (vol_pos p _) le a
  rw [show n - s.card = n - (insert j s).card + 1 by omega]
  exact b

/-- A path consists of legal, threshold-tested one-point extensions. -/
inductive Reach (G : Sq n) (T : ℤ) : SetN n → Prop
| start : Reach G T ∅
| grow (s : SetN n) (j : Fin n) (path : Reach G T s)
    (allowed : Greedy G s j)
    (test : T * vol G s ^ (n - (insert j s).card) <
      vol G (insert j s) ^ (n - (insert j s).card + 1)) :
    Reach G T (insert j s)

theorem path (p : G.PosDef) (sy : Gᵀ = G) (adm : Admissible G T s) : Reach G T s := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases h : s.Nonempty
    · obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image s (fun i => vol G (s.erase i)) h
      have e := Finset.insert_erase hj
      have step : Greedy G (s.erase j) j := by
        refine ⟨Finset.notMem_erase j s, ?_⟩
        intro i hi
        have h0 := Finset.mem_erase.mp hi
        rw [Finset.erase_right_comm, Finset.insert_erase (Finset.mem_erase.mpr ⟨Ne.symm h0.1,hj⟩)]
        exact hmax i h0.2
      obtain ⟨pa,t⟩ := parent p sy step (T := T) (by rwa [e])
      have q := Reach.grow _ _ (ih _ (Finset.erase_ssubset hj) pa) step t
      rwa [e] at q
    · rw [Finset.not_nonempty_iff_eq_empty.mp h]
      exact Reach.start

theorem top_power {b d e f : ℤ} (hb : 0 < b) (hd : 0 < d) (hf : 0 < f)
    (a : e*b ≤ d^2) (u : f*b ≤ d^2) (goal : T*d < e*f) : T*b^2 < d^3 := by
  have hh := mul_le_mul a u (mul_pos hf hb).le (sq_nonneg _)
  have h := mul_lt_mul_of_pos_right goal (pow_pos hb 2)
  apply lt_of_mul_lt_mul_right _ hd.le
  calc
    T*b^2*d = T*d*b^2 := by ring
    _ < e*f*b^2 := h
    _ = e*b*(f*b) := by ring
    _ ≤ d^2*d^2 := hh
    _ = d^3*d := by ring

/-- The exact (unscaled) inequalities needed at the last two rows. -/
structure Joined (G : Sq n) (T : ℤ) (s : SetN n) (i j : Fin n) : Prop where
  size : s.card + 2 = n
  different : i ≠ j
  complete : insert i (insert j s) = Finset.univ
  route : Reach G T s
  left : Greedy G s i
  right : Greedy G s j
  pair : T * vol G s < vol G (insert i s) * vol G (insert j s)
  large : T * vol G s < (max (vol G (insert i s)) (vol G (insert j s))) ^ 2
  identity : vol G s * G.det =
    vol G (insert i s) * vol G (insert j s) - mixed G s i j ^ 2

theorem choose_core (G : Sq n) (hn : 2 ≤ n) :
    ∃ s : SetN n, s.card + 2 = n ∧ ∀ t : SetN n, t.card = s.card → vol G t ≤ vol G s := by
  let pool := (Finset.univ : SetN n).powersetCard (n-2)
  have non : pool.Nonempty := by
    obtain ⟨t,ts,tc⟩ := Finset.exists_subset_card_eq
      (show n-2 ≤ (Finset.univ : SetN n).card by simp)
    exact ⟨t,Finset.mem_powersetCard.mpr ⟨ts,tc⟩⟩
  obtain ⟨s,hs,mx⟩ := Finset.exists_max_image pool (vol G) non
  have card := (Finset.mem_powersetCard.mp hs).2
  exact ⟨s,by omega,fun t ht => mx t (Finset.mem_powersetCard.mpr
    ⟨Finset.subset_univ _,ht.trans card⟩)⟩

theorem last_two (h : s.card + 2 = n) :
    ∃ i j : Fin n, i ≠ j ∧ i ∉ s ∧ j ∉ s ∧ insert i (insert j s) = Finset.univ := by
  have card : sᶜ.card = 2 := by rw [Finset.card_compl,Fintype.card_fin];omega
  obtain ⟨i,j,ne,eq⟩ := Finset.card_eq_two.mp card
  have hh (x : Fin n) : x ∉ s ↔ x = i ∨ x = j := by
    rw [← Finset.mem_compl, eq];simp
  refine ⟨i,j,ne,(hh i).mpr (Or.inl rfl),(hh j).mpr (Or.inr rfl),?_⟩
  ext x
  simp only [Finset.mem_univ, Finset.mem_insert, iff_true]
  by_cases hx : x ∈ s
  · exact Or.inr (Or.inr hx)
  · exact ((hh x).mp hx).imp_right Or.inl

/-- Coverage before quotienting: for every high positive determinant
there is a largest core, with a legal path to it and two legal profiles. -/
theorem coverage (hn : 2 ≤ n) (p : G.PosDef) (sy : Gᵀ = G) (high : T < G.det) :
    ∃ s i j, Joined G T s i j := by
  obtain ⟨s,sz,mx⟩ := choose_core G hn
  obtain ⟨i,j,ne,hi,hj,full⟩ := last_two sz
  have legal (a : Fin n) (ha : a ∉ s) : Greedy G s a := by
    refine ⟨ha,fun k hk => mx _ ?_⟩
    have ha' : a ∉ s.erase k := fun h => ha (Finset.mem_of_mem_erase h)
    rw [Finset.card_insert_of_notMem ha', Finset.card_erase_of_mem hk]
    have := Finset.card_pos.mpr (show s.Nonempty from ⟨k,hk⟩)
    omega
  have li := legal i hi
  have lj := legal j hj
  have eq := jacobi p sy s hi hj ne
  rw [full, vol_all] at eq
  have goal : T * vol G s < vol G (insert i s) * vol G (insert j s) := by
    rw [mul_comm]
    exact (mul_lt_mul_of_pos_left high (vol_pos p s)).trans_le
      (eq.trans_le (sub_le_self _ (sq_nonneg _)))
  have adm : Admissible G T s := by
    intro k hk
    rw [show n-s.card=2 by omega]
    exact top_power (vol_pos p _) (vol_pos p _) (vol_pos p _)
      (extend_bound p sy li hk) (extend_bound p sy lj hk) goal
  refine ⟨s,i,j,sz,ne,full,path p sy adm,li,lj,goal,goal.trans_le ?_,eq⟩
  rw [sq]
  exact mul_le_mul (le_max_left _ _) (le_max_right _ _) (vol_pos p _).le
    ((vol_pos p _).le.trans (le_max_left _ _))

end Exact

/-! Formal interface between an unordered catalogue and actual sign matrices.
All residual hypotheses are explicit. These implications are not asserted
as unconditional upper bounds. -/
namespace Exact
open Matrix
variable {n : ℕ}

theorem reorder (X : Sq n) (e f : Equiv.Perm (Fin n)) :
    gram (X.submatrix e f) = (gram X).submatrix e e ∧
    gram (X.submatrix e f)ᵀ = (gram Xᵀ).submatrix f f ∧
    (X.submatrix e f).det.natAbs = X.det.natAbs := by
  refine ⟨?_,?_,?_⟩
  · rw [gram, Matrix.transpose_submatrix, submatrix_mul_equiv]; rfl
  · rw [gram, transpose_transpose, Matrix.transpose_submatrix, submatrix_mul_equiv,
      gram, transpose_transpose]
  · have h := abs_det_submatrix_equiv_equiv e f X
    rw [← Int.natCast_natAbs, ← Int.natCast_natAbs] at h
    exact_mod_cast h

def cut (n r : ℕ) : ℤ := ((2^(n-1)*r : ℕ) : ℤ)^2

theorem route_actual {G : Sq n} {k r : ℕ} (hn : 2 ≤ n) (more : r < k)
    (h : Candidate G (2^(n-1)*k)) : ∃ s i j, Joined G (cut n r) s i j := by
  apply coverage hn h.pd h.sym
  rw [h.square]
  unfold cut
  have le := Nat.mul_lt_mul_of_pos_left more (show 0 < 2^(n-1) by positivity)
  exact pow_lt_pow_left₀ (by exact_mod_cast le) (by positivity) (by decide)

abbrev Catalogue (n : ℕ) := List (ℕ × Sq n)
/-- For every admissible route above the cut, include one relabeling of
its terminal matrix. A list can contain duplicates and nonrealizable entries. -/
def Listed (n r : ℕ) (L : Catalogue n) : Prop :=
  ∀ k, r < k → ∀ G : Sq n, Candidate G (2^(n-1)*k) →
    ∀ s i j, Joined G (cut n r) s i j →
      ∃ e : Equiv.Perm (Fin n), (k,G.submatrix e e) ∈ L
def Excluded (n : ℕ) (L : Catalogue n) : Prop :=
  ∀ k G H, (k,G) ∈ L → (k,H) ∈ L →
    Safe G (2^(n-1)*k) → Safe H (2^(n-1)*k) → ¬ Match G H (2^(n-1)*k)

/-- The row and column permutations are independent. Both reindexings
can be imposed simultaneously on the same sign matrix. -/
theorem by_catalogue (hn : Odd (n+1)) (size : 2 ≤ n+1) (r : ℕ)
    (L : Catalogue (n+1)) (hl : Listed (n+1) r L) (hx : Excluded (n+1) L) :
    Upper (n+1) (2^n*r) := by
  intro X s
  by_contra! big
  obtain ⟨Y,hY,de,normal⟩ := normalise hn X s
  rw [← de] at big
  obtain ⟨k,better,eq⟩ := step_above hY r big
  have p : Y.det ≠ 0 := by intro e; rw [e] at big; omega
  have p' : Yᵀ.det ≠ 0 := by rwa [det_transpose]
  have left := candidate hY normal p
  have right := candidate (trans_sign hY) (trans_normal normal) p'
  rw [eq] at left
  rw [det_transpose, eq] at right
  obtain ⟨s₁,i,j,u⟩ := route_actual size better left
  obtain ⟨s₂,a,b,v⟩ := route_actual size better right
  obtain ⟨e,he⟩ := hl k better _ left s₁ i j u
  obtain ⟨f,hf⟩ := hl k better _ right s₂ a b v
  have perm := reorder Y e f
  have z := match_actual (X := Y.submatrix e f) (fun i j => hY _ _)
  rw [perm.1, perm.2.1, perm.2.2, eq] at z
  let W := Y.submatrix e f
  have sw : Signs W := fun i j => hY _ _
  have wne : W.det ≠ 0 := by
    intro zero
    have h0 : W.det.natAbs = Y.det.natAbs := perm.2.2
    rw [zero] at h0
    omega
  have wn' : Wᵀ.det ≠ 0 := by rwa [det_transpose]
  have p₁ := actual_safe sw wne
  have p₂ := actual_safe (trans_sign sw) wn'
  change Safe (gram (Y.submatrix e f)) (Y.submatrix e f).det.natAbs at p₁
  change Safe (gram (Y.submatrix e f)ᵀ) (Y.submatrix e f)ᵀ.det.natAbs at p₂
  rw [perm.1,perm.2.2,eq] at p₁
  rw [perm.2.1,det_transpose,perm.2.2,eq] at p₂
  exact hx k _ _ he hf p₁ p₂ z

/-- Conditional assembly with all finite obligations visible. -/
theorem assemble27 (L : Catalogue 27) (hl : Listed 27 198087192576 L)
    (hx : Excluded 27 L) : Optimal 27 13293406466724593664 :=
  ⟨attained27,by_catalogue (n:=26) ⟨13,rfl⟩ (by decide) 198087192576 L hl hx⟩

theorem assemble29 (L : Catalogue 29) (hl : Listed 29 4429211904320 L)
    (hx : Excluded 29 L) : Optimal 29 1188957517256767569920 :=
  ⟨attained29,by_catalogue (n:=28) ⟨14,rfl⟩ (by decide) 4429211904320 L hl hx⟩

end Exact

namespace Exact
open Matrix
variable {n : ℕ} {G : Sq n} {s t : SetN n} {i j : Fin n} {T : ℤ}

/-- The Schur ratio for one fixed new vertex cannot increase along an
arbitrary chain of subsets. The order of coordinates is unrestricted. -/
theorem ratio_mono (p : G.PosDef) (sym : Gᵀ = G) (sub : t ⊆ s) (hj : j ∉ s) :
    vol G t * vol G (insert j s) ≤ vol G s * vol G (insert j t) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases same : t = s
    · rw [same]
    obtain ⟨a,ha,ht⟩ := Finset.exists_of_ssubset (show t ⊂ s from
      ⟨sub, fun h => same (Finset.Subset.antisymm sub h)⟩)
    have hsub : t ⊆ s.erase a := Finset.subset_erase.mpr ⟨sub,ht⟩
    have miss : j ∉ s.erase a := fun h => hj (Finset.mem_of_mem_erase h)
    have e := jacobi p sym (s.erase a) miss (Finset.notMem_erase a s)
      (show j ≠ a from fun h => hj (h ▸ ha))
    rw [Finset.insert_erase ha] at e
    have step := e.trans_le (sub_le_self _ (sq_nonneg _))
    have prev := ih _ (Finset.erase_ssubset ha) hsub miss
    apply le_of_mul_le_mul_left _ (vol_pos p (s.erase a))
    calc
      _ = vol G t * (vol G (s.erase a) * vol G (insert j s)) := by ring
      _ ≤ vol G t * (vol G (insert j (s.erase a)) * vol G s) :=
        mul_le_mul_of_nonneg_left step (vol_pos p _).le
      _ = vol G t * vol G (insert j (s.erase a)) * vol G s := by ring
      _ ≤ vol G (s.erase a) * vol G (insert j t) * vol G s :=
        mul_le_mul_of_nonneg_right prev (vol_pos p _).le
      _ = _ := by ring

/-- Strict lower cuts are safe even if the current prefix was reordered. -/
theorem prefix_test (p : G.PosDef) (sym : Gᵀ = G) (sub : t ⊆ s) (hj : j ∉ s)
    {L : ℤ} (good : L < vol G (insert j s)) :
    vol G t * L < vol G s * vol G (insert j t) :=
  (mul_lt_mul_of_pos_left good (vol_pos p _)).trans_le (ratio_mono p sym sub hj)

theorem vol_empty (G : Sq n) : vol G ∅ = 1 := by simp [vol]
theorem vol_one (G : Sq n) (i : Fin n) : vol G {i} = G i i := by
  unfold vol
  have : Subsingleton (↥({i} : Finset (Fin n))) := by
    constructor
    rintro ⟨x,hx⟩ ⟨y,hy⟩
    simp only [Finset.mem_singleton] at hx hy
    exact Subtype.ext (hx.trans hy.symm)
  exact det_eq_elem_of_subsingleton _ (⟨i, by simp⟩ : ↥({i} : Finset (Fin n)))

theorem vol_pair (G : Sq n) (ne : i ≠ j) :
    vol G {i,j} = G i i * G j j - G i j * G j i := by
  have eq := double_eq G ∅ (i:=i) (j:=j) (by simp) (by simp) ne
  change _ = vol G {i,j} at eq
  rw [← eq, fringe]
  let e : Fin 2 ≃ (↥(∅ : SetN n) ⊕ Fin 2) :=
    (Equiv.emptySum (↥(∅ : SetN n)) (Fin 2)).symm
  rw [← Matrix.det_submatrix_equiv_self e, Matrix.det_fin_two]
  rfl

/-- Every reached node of size at least two has a reached two-point ancestor. -/
theorem two_start (h : Reach G T s) (hs : 2 ≤ s.card) :
    ∃ a b : Fin n, a ≠ b ∧ a ∈ s ∧ b ∈ s ∧
      T * G b b ^ (n-2) < vol G {a,b} ^ (n-2+1) := by
  induction h with
  | start => simp at hs
  | grow s j _ hg test ih =>
    have hc := Finset.card_insert_of_notMem hg.1
    by_cases h2 : 2 ≤ s.card
    · obtain ⟨a,b,ne,ha,hb,c⟩ := ih h2
      exact ⟨a,b,ne,Finset.mem_insert_of_mem ha,Finset.mem_insert_of_mem hb,c⟩
    · have on : s.card = 1 := by omega
      obtain ⟨b,rfl⟩ := Finset.card_eq_one.mp on
      have jb : j ≠ b := by simpa using hg.1
      rw [hc, on,vol_one] at test
      exact ⟨j,b,jb,by simp,by simp,test⟩

theorem first_cut {d : ℕ} (h : Candidate G d)
    (r : Reach G T s) (hs : 2 ≤ s.card) :
    ∃ a b : Fin n, a ≠ b ∧ a ∈ s ∧ b ∈ s ∧
      T * (n:ℤ) ^ (n-2) < ((n:ℤ)^2 - (G a b)^2) ^ (n-2+1) := by
  obtain ⟨a,b,ne,ha,hb,c⟩ := two_start r hs
  have eq : G b a = G a b := congrArg (fun M : Sq n => M a b) h.sym
  rw [vol_pair _ ne, eq,h.diag,h.diag,← sq,← sq] at c
  exact ⟨a,b,ne,ha,hb,c⟩
end Exact

namespace Exact
open Matrix

/-- Off-diagonal digit range at all positions of a candidate. -/
theorem alphabet29 {G : Sq 29} {d : ℕ} (c : Candidate G d) (i j) (ne : i ≠ j) :
    ∃ a : ℤ, -7 ≤ a ∧ a ≤ 6 ∧ G i j = 1 + 4*a := by
  obtain ⟨a,ha⟩ := c.residue i j
  have h := c.strict i j ne
  exact ⟨a+7,by omega,by omega,by omega⟩

theorem start27 {G : Sq 27} {d : ℕ} (c : Candidate G d)
    {s : SetN 27} (r : Reach G (cut 27 198087192576) s) (size : 2 ≤ s.card) :
    ∃ a b, a ≠ b ∧ a ∈ s ∧ b ∈ s ∧ (G a b = -5 ∨ G a b = -1 ∨ G a b = 3) := by
  obtain ⟨a,b,ne,ha,hb,z⟩ := first_cut c r size
  have h := c.strict _ _ ne
  have m := c.residue a b
  refine ⟨a,b,ne,ha,hb,?_⟩
  by_contra! bad
  have lo : 0 ≤ (27:ℤ)^2 - G a b ^ 2 := by
    have t : -27 < G a b ∧ G a b < 27 := by omega
    nlinarith [mul_pos (show (0:ℤ)<27-G a b by omega) (show (0:ℤ)<27+G a b by omega)]
  have up : (27:ℤ)^2 - G a b ^ 2 ≤ 27^2-49 := by
    rcases show G a b ≤ -7 ∨ 7 ≤ G a b by omega with r|r <;> nlinarith
  have comp := pow_le_pow_left₀ lo up 26
  exact (not_lt_of_ge (comp.trans (show ((27:ℤ)^2 - 49)^26 ≤ cut 27 198087192576 * 27^25 by
    decide +kernel))) z

theorem start29 {G : Sq 29} {d : ℕ} (c : Candidate G d)
    {s : SetN 29} (r : Reach G (cut 29 4429211904320) s) (size : 2 ≤ s.card) :
    ∃ a b, a ≠ b ∧ a ∈ s ∧ b ∈ s ∧ (G a b = -3 ∨ G a b = 1) := by
  obtain ⟨a,b,ne,ha,hb,z⟩ := first_cut c r size
  have h := c.strict _ _ ne
  have m := c.residue a b
  refine ⟨a,b,ne,ha,hb,?_⟩
  by_contra! bad
  have lo : 0 ≤ (29:ℤ)^2 - G a b ^ 2 := by
    nlinarith [mul_pos (show (0:ℤ)<29-G a b by omega) (show (0:ℤ)<29+G a b by omega)]
  have up : (29:ℤ)^2 - G a b ^ 2 ≤ 29^2-25 := by
    rcases show G a b ≤ -5 ∨ 5 ≤ G a b by omega with r|r <;> nlinarith
  have comp := pow_le_pow_left₀ lo up 28
  exact (not_lt_of_ge (comp.trans (show ((29:ℤ)^2 - 25)^28 ≤ cut 29 4429211904320 * 29^27 by
    decide +kernel))) z
end Exact

namespace Exact
/-- Unlike the catalogue assembly, this coarse consequence uses no external data.
It exercises the path result on the full domain of sign matrices. -/
theorem from_first_step {n : ℕ} (hn : Odd n) (big : 4 ≤ n) (r : ℕ)
    (cutoff : ((n:ℤ)^2-1)^(n-2+1) ≤ (cut n (r+1) - 1)*(n:ℤ)^(n-2)) :
    Upper n (2^(n-1)*r) := by
  intro X hx
  by_contra! e
  obtain ⟨Y,s,det,u⟩ := normalise hn X hx
  rw [← det] at e
  have nz : Y.det ≠ 0 := by intro h;rw [h] at e;omega
  have c := candidate s u nz
  obtain ⟨k,kr,ed⟩ := step_above s r e
  have lt : cut n (r+1) - 1 < (gram Y).det := by
    rw [c.square,ed]
    have p := Nat.mul_le_mul_left (2^(n-1)) kr
    have h : cut n (r+1) ≤ ((↑(2^(n-1)*k : ℕ)):ℤ)^2 := by
      unfold cut
      apply pow_le_pow_left₀ (by positivity)
      exact_mod_cast p
    omega
  obtain ⟨a,i,j,m⟩ := coverage (by omega) c.pd c.sym lt
  have h₂ : 2 ≤ a.card := by have := m.size; omega
  obtain ⟨x,y,ne,_,_,test⟩ := first_cut c m.route h₂
  let z := gram Y x y
  have rz : 4 ∣ z - n := c.residue x y
  obtain ⟨v,hv⟩ := hn
  have nz' : z ≠ 0 := by omega
  have sz : (1:ℤ) ≤ z^2 := by have := sq_pos_of_ne_zero nz'; omega
  have rg : -(n:ℤ) < z ∧ z < n := c.strict x y ne
  have lo : 0 ≤ (n:ℤ)^2-z^2 := by
    nlinarith [mul_pos (show 0 < (n:ℤ)-z by omega) (show 0 < (n:ℤ)+z by omega)]
  have top : (n:ℤ)^2-z^2 ≤ (n:ℤ)^2-1 := by omega
  exact (not_lt_of_ge ((pow_le_pow_left₀ lo top _).trans cutoff)) test

theorem interval27 : Attained 27 13293406466724593664 ∧
    Upper 27 (2^26*308234319090) :=
  ⟨attained27, from_first_step ⟨13,rfl⟩ (by decide) 308234319090 (by decide +kernel)⟩
theorem interval29 : Attained 29 1188957517256767569920 ∧
    Upper 29 (2^28*5870798230210) :=
  ⟨attained29, from_first_step ⟨14,rfl⟩ (by decide) 5870798230210 (by decide +kernel)⟩
end Exact
