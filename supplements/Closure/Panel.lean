import Closure.Sharper
import Mathlib.RingTheory.Int.Basic

/-! A block of 28 rows with every mutual inner product 1 has a
one-dimensional orthogonal complement.  Everything below is integral. -/
namespace Exact.Panel
open Matrix
abbrev I := Fin 29
variable {X : Sq 29} {t : SetN 29} {r : I}

structure Data (X : Sq 29) (t : SetN 29) (r : I) : Prop where
  signs : Signs X
  nz : X.det ≠ 0
  sz : t.card = 28
  outside : r ∉ t
  only : ∀ i, i ≠ r → i ∈ t
  plain : Flat.Plain (gram X) t 1

def col (X : Sq 29) (t : SetN 29) (j : I) := ∑ i ∈ t, X i j
def inner (X : Sq 29) (t : SetN 29) (j k : I) := ∑ i ∈ t, X i j * X i k
def D (X : Sq 29) (t : SetN 29) : Sq 29 :=
  Matrix.of fun j k => (if j=k then 1568 else 0) - 56*inner X t j k + col X t j * col X t k

theorem Data.entry (h : Data X t r) {i l} (hi : i ∈ t) (hl : l ∈ t) :
    (gram X) i l = (if i=l then 28 else 0) + 1 := by
  by_cases e : i=l
  · subst l;rw [gram_diag h.signs];norm_num
  · rw [h.plain i hi l hl e,ite_eq_right e,zero_add]

theorem dsym (X : Sq 29) (t : SetN 29) (i j) : D X t i j = D X t j i := by
  simp only [D,Matrix.of_apply,inner]
  simp only [mul_comm,eq_comm]

theorem Data.diag (h : Data X t r) (j) : D X t j j = col X t j ^ 2 := by
  have one (i : I) : X i j * X i j = 1 := by rcases h.signs i j with e|e <;> simp [e]
  simp [D,inner,one,h.sz,sq]

theorem weight (X : Sq 29) (t : SetN 29) (i) :
    ∑ j, X i j * col X t j = Flat.weight (gram X) t i := by
  simp only [col,Finset.mul_sum]
  rw [Finset.sum_comm]
  rfl

theorem Data.line (h : Data X t r) {i} (hi : i ∈ t) : Flat.weight (gram X) t i = 56 := by
  unfold Flat.weight
  rw [Finset.sum_congr rfl (fun j hj => h.entry hi hj)]
  norm_num [Finset.sum_add_distrib,hi,h.sz]

theorem Data.mass (h : Data X t r) : ∑ j, col X t j ^ 2 = 1568 := by
  have e (j) : col X t j ^ 2 = ∑ i ∈ t, X i j * col X t j := by
    rw [← Finset.sum_mul,sq]; rfl
  simp only [e]
  rw [Finset.sum_comm,Finset.sum_congr rfl (fun i hi => (weight X t i).trans (h.line hi))]
  norm_num [h.sz]

theorem transform (X : Sq 29) (t : SetN 29) (i k : I) :
    (X * D X t) i k = 1568 * X i k -
      56*(∑ l ∈ t, gram X i l * X l k) + Flat.weight (gram X) t i * col X t k := by
  have e : ∑ j, X i j * inner X t j k = ∑ l ∈ t, gram X i l * X l k := by
    simp only [inner,Finset.mul_sum,← mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul]
    rfl
  rw [← weight, ← e, Matrix.mul_apply]
  simp only [D,Matrix.of_apply,mul_add,mul_sub,mul_ite,mul_zero,
    Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_ite_eq',
    Finset.mem_univ,↓reduceIte,Finset.mul_sum,Finset.sum_mul]
  rw [mul_comm (X i k)]
  simp only [mul_left_comm,mul_comm]

theorem Data.orthogonal (h : Data X t r) (i) (hi : i ∈ t) (k) :
    (X * D X t) i k = 0 := by
  rw [transform,h.line hi]
  have e : ∑ l ∈ t, gram X i l * X l k = 28 * X i k + col X t k := by
    rw [Finset.sum_congr rfl (fun l hl => congrArg (· * X l k) (h.entry hi hl))]
    simp [col,add_mul,ite_mul,Finset.sum_add_distrib,hi]
  rw [e]
  ring

theorem Data.annihilate (h : Data X t r) (j) :
    ∑ k, D X t j k * col X t k = 0 := by
  have e (k) : D X t j k * col X t k = ∑ l ∈ t, X l k * D X t k j := by
    rw [← Finset.sum_mul,dsym,mul_comm];rfl
  simp only [e]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero (fun _ hl => h.orthogonal _ hl _)

theorem Data.linearity (h : Data X t r) (j k) :
    X.det * D X t j k = X.adjugate j r * (X * D X t) r k := by
  have e := congrArg (fun A : Sq 29 => A j k) (show X.adjugate * (X * D X t) = X.det • D X t by
    rw [← Matrix.mul_assoc,adjugate_mul,Matrix.smul_mul,Matrix.one_mul])
  simp only [Matrix.smul_apply,smul_eq_mul] at e
  rw [← e,Matrix.mul_apply,Finset.sum_eq_single r]
  · intro l _ ne
    rw [h.orthogonal _ (h.only l ne),mul_zero]
  · simp

theorem Data.rank (h : Data X t r) (i j k : I) :
    D X t i j * D X t i k = col X t i ^ 2 * D X t j k := by
  rw [dsym X t i j,← h.diag]
  apply mul_left_cancel₀ (mul_ne_zero h.nz h.nz)
  rw [mul_mul_mul_comm X.det X.det, mul_mul_mul_comm X.det X.det,
    h.linearity,h.linearity,h.linearity,h.linearity]
  ring

theorem Data.choice (h : Data X t r) (i j) :
    D X t i j = col X t i * col X t j ∨ D X t i j = -(col X t i * col X t j) := by
  have e := h.rank i j j
  rw [h.diag,← sq,← mul_pow] at e
  exact sq_eq_sq_iff_eq_or_eq_neg.mp e

theorem Data.even (h : Data X t r) (i) : 2 ∣ col X t i := by
  have e : 2 ∣ ∑ j ∈ t, (X j i - 1) := Finset.dvd_sum (fun j _ => by
    rcases h.signs j i with eq|eq <;> omega)
  rw [Finset.sum_sub_distrib,Finset.sum_const,h.sz,nsmul_eq_mul] at e
  unfold col
  omega

theorem Data.parity (h : Data X t r) (i j) :
    4 ∣ col X t i + col X t j - inner X t i j := by
  have e : 4 ∣ ∑ l ∈ t, (X l i + X l j - X l i*X l j - 1) :=
    Finset.dvd_sum (fun l _ => by
      rcases h.signs l i with a|a <;> rcases h.signs l j with b|b <;> norm_num [a,b])
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_const,
    h.sz,nsmul_eq_mul] at e
  unfold col inner
  omega

theorem Data.other (h : Data X t r) (i j) (ne : D X t i j ≠ col X t i * col X t j) :
    28 * inner X t i j = col X t i * col X t j := by
  have ij : i ≠ j := by rintro rfl;rw [h.diag,sq] at ne;contradiction
  have z := (h.choice i j).resolve_left ne
  rw [D,Matrix.of_apply,ite_eq_right ij] at z
  omega

theorem Data.factor (h : Data X t r) {i j : I} (p : ¬ 7 ∣ col X t i)
    (ne : D X t i j ≠ col X t i * col X t j) : 14 ∣ col X t j := by
  have a : (7:ℤ) ∣ col X t i * col X t j := by rw [← h.other _ _ ne];exact ⟨4*inner X t i j,by ring⟩
  have prime : Prime (7:ℤ) := by rw [Int.prime_iff_natAbs_prime];decide
  have := (prime.dvd_or_dvd a).resolve_left p
  have := h.even j
  omega

theorem Data.opposite (h : Data X t r) {i : I} (p : ¬ 7 ∣ col X t i) :
    ∃ j, D X t i j ≠ col X t i * col X t j := by
  by_contra! every
  have e := h.annihilate i
  simp only [every,mul_assoc,← sq,← Finset.mul_sum,h.mass] at e
  omega

theorem cost (a : ℤ) (g : 14 ∣ a ∨ 8 ∣ a-4) :
    16*|a| ≤ a^2 + 48 := by
  rcases show a ≤ -12 ∨ a = -4 ∨ a = 0 ∨ a = 4 ∨ 12 ≤ a by omega with l|l|l|l|l
  · rw [abs_of_neg (by omega)];nlinarith
  · rw [l];norm_num
  · rw [l];norm_num
  · rw [l];norm_num
  · rw [abs_of_pos (by omega)];nlinarith

theorem Data.small (h : Data X t r) {i j : I} (p : ¬ 7 ∣ col X t i)
    (ne : D X t i j ≠ col X t i * col X t j)
    (eq : col X t j = 14 ∨ col X t j = -14) (l : I) :
    14 ∣ col X t l ∨ 8 ∣ col X t l - 4 := by
  by_cases e : D X t j l = col X t j * col X t l
  · left
    by_cases il : D X t i l = col X t i * col X t l
    · have m := h.rank i j l
      rw [e,il,(h.choice i j).resolve_left ne] at m
      have ni : col X t i ≠ 0 := by omega
      have nj : col X t j ≠ 0 := by omega
      have z : col X t i ^ 2 * col X t j * col X t l = 0 := by linarith only [m]
      rw [(mul_eq_zero.mp z).resolve_left (mul_ne_zero (pow_ne_zero _ ni) nj)]
      exact dvd_zero _
    exact h.factor p il
  · right
    have z := h.other j l e
    have m := h.parity j l
    rcases eq with y|y <;> rw [y] at z <;> omega

theorem Data.total (h : Data X t r) : ∑ j, |col X t j| ≤ 183 := by
  by_cases all : ∀ i, 7 ∣ col X t i
  · have one (i) : 14*|col X t i| ≤ col X t i^2 := by
      have div := all i
      have even := h.even i
      rcases show col X t i ≤ -14 ∨ col X t i = 0 ∨ 14 ≤ col X t i by omega with a|a|a
      · rw [abs_of_neg (by omega)];nlinarith
      · rw [a];simp
      · rw [abs_of_pos (by omega)];nlinarith
    have e := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => one i)
    rw [← Finset.mul_sum,h.mass] at e
    omega
  push Not at all
  obtain ⟨i,p⟩ := all
  obtain ⟨j,ne⟩ := h.opposite p
  have m := h.factor p ne
  have nz : col X t j ≠ 0 := by
    intro a
    have := (h.choice i j).resolve_left ne
    simp [a] at this ne
    contradiction
  by_cases y : col X t j = 14 ∨ col X t j = -14
  · have one (l) : 16*|col X t l| + (if l=j then 20 else 0) ≤ col X t l ^ 2 + 48 := by
      by_cases eql : l=j
      · subst l;rcases y with f|f <;> norm_num [f]
      rw [ite_eq_right eql,add_zero]
      exact cost _ (h.small p ne y l)
    have e := Finset.sum_le_sum (s:=Finset.univ) (fun l _ => one l)
    simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Finset.sum_ite_eq',Finset.mem_univ,
      ↓reduceIte,h.mass] at e
    omega
  have one (l) : 10*|col X t l| + (if l=j then 529 else 0) ≤ col X t l^2 + 25 := by
    by_cases eql : l=j
    · subst l
      rw [ite_eq_left rfl]
      rcases show col X t j ≤ -28 ∨ 28 ≤ col X t j by omega with a|a
      · rw [abs_of_neg (by omega)];nlinarith
      · rw [abs_of_pos (by omega)];nlinarith
    rw [ite_eq_right eql,add_zero]
    nlinarith only [sq_nonneg (|col X t l|-5),sq_abs (col X t l)]
  have e := Finset.sum_le_sum (s:=Finset.univ) (fun l _ => one l)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Finset.sum_ite_eq',Finset.mem_univ,
    ↓reduceIte,h.mass] at e
  omega

def tail (X : Sq 29) (t : SetN 29) (r : I) :=
  ∑ k, (X * D X t) r k * X r k

theorem Data.control (h : Data X t r) : tail X t r ≤ 183^2 := by
  have one (k j) : X r j * D X t j k * X r k ≤ |col X t k| * |col X t j| := by
    apply le_trans (le_abs_self _)
    have g (i) : |X r i| = 1 := by rcases h.signs r i with a|a <;> norm_num [a]
    rcases h.choice j k with e|e <;> simp [e,abs_mul,g,mul_comm]
  have each (k) : (X * D X t) r k * X r k ≤ |col X t k| * ∑ j, |col X t j| := by
    rw [Matrix.mul_apply,Finset.sum_mul,Finset.mul_sum]
    exact Finset.sum_le_sum (fun j _ => one k j)
  have e := Finset.sum_le_sum (s:=Finset.univ) (fun k _ => each k)
  rw [← Finset.sum_mul,← sq] at e
  exact e.trans (pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => abs_nonneg _)) h.total 2)

theorem Data.evaluate (h : Data X t r) :
    tail X t r = 45472 - (56*Flat.energy (gram X) t r - Flat.weight (gram X) t r ^ 2) := by
  have e : (∑ k, (∑ l ∈ t, gram X r l * X l k) * X r k) = Flat.energy (gram X) t r := by
    simp only [Finset.sum_mul,mul_assoc]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro l _
    rw [← Finset.mul_sum,sq]
    simp only [gram,Matrix.mul_apply,Matrix.transpose_apply,mul_comm]
  have diag : ∑ k, X r k * X r k = 29 := gram_diag h.signs r
  have c : ∑ k, col X t k * X r k = Flat.weight (gram X) t r := by
    simpa only [mul_comm] using weight X t r
  unfold tail
  simp only [transform,add_mul,sub_mul,mul_assoc,Finset.sum_add_distrib,
    Finset.sum_sub_distrib,← Finset.mul_sum]
  rw [diag,e,c]
  ring

theorem Data.limit {k : ℕ} (h : Data X t r) (cand : Candidate (gram X) (2^28*k)) :
    k ≤ 4360005468315 := by
  have all : insert r t = Finset.univ := (Finset.card_eq_iff_eq_univ _).mp
    (by rw [Finset.card_insert_of_notMem h.outside,h.sz,Fintype.card_fin])
  have v := Flat.exact_volume cand h.plain (by decide)
  have e := Flat.step cand h.plain r h.outside
  rw [all,vol_all,cand.square,h.sz] at e
  rw [h.sz] at v
  have eqn : 16*(k:ℤ)^2 = (7^13:ℤ)^2 * tail X t r := by
    have v' : vol (gram X) t = (28:ℤ)^27 * 56 := by norm_num [Flat.B,Flat.P] at v ⊢;omega
    rw [v'] at e
    rw [h.evaluate]
    norm_num [Flat.B,Flat.P,mul_pow] at e ⊢
    linarith only [e]
  have u : (k:ℤ) ≤ 4432672226120 := by
    by_contra! bad
    have low := pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 4432672226120+1)
      (Int.add_one_le_of_lt bad) 2
    linarith only [low,eqn,h.control]
  have fact := (Flat.border28 cand h.sz h.plain).1
  obtain ⟨z,hz⟩ := fact
  clear * - hz u
  norm_num at hz
  omega

theorem excludes {k : ℕ} (s : Signs X) (nz : X.det ≠ 0)
    (c : Candidate (gram X) (2^28*k)) (high : 4429211904320 < k)
    (sz : t.card = 28) : ¬ Flat.Plain (gram X) t 1 := by
  intro pl
  have a : tᶜ.card = 1 := by simp [Finset.card_compl,sz]
  obtain ⟨i,hi⟩ := Finset.card_eq_one.mp a
  have b : i ∉ t := Finset.mem_compl.mp (hi.symm ▸ Finset.mem_singleton_self i)
  have only (j) (ne : j ≠ i) : j ∈ t := by
    by_contra miss
    have e := Finset.mem_compl.mpr miss
    rw [hi,Finset.mem_singleton] at e
    contradiction
  have lim := Data.limit ⟨s,nz,sz,b,only,pl⟩ c
  omega
end Exact.Panel
