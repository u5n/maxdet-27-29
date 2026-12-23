import Closure.Split
namespace Exact.Flat
open Matrix
variable {n d : ℕ} {G : Sq n} {s : SetN n} {a : ℤ}

def Plain (G : Sq n) (s : SetN n) (a : ℤ) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → G i j = a

def P (n : ℕ) (a : ℤ) := (n:ℤ) - a
def B (n : ℕ) (a : ℤ) (m : ℕ) := P n a + a * m
def weight (G : Sq n) (s : SetN n) (i : Fin n) := ∑ j ∈ s, G i j
def energy (G : Sq n) (s : SetN n) (i : Fin n) := ∑ j ∈ s, G i j ^ 2

theorem sym (c : Candidate G d) (i j) : G j i = G i j :=
  congrArg (fun A : Sq n => A i j) c.sym

/-- Compute the inverse quadratic form without dividing by the two eigenvalues. -/
theorem evaluate {α : Type} [Fintype α] [DecidableEq α] (A : Matrix α α ℚ)
    (p a : ℚ) (h : ∀ i j, A i j = (if i=j then p else 0) + a)
    (nz : IsUnit A.det) (v : α → ℚ) :
    p*(p + a*Fintype.card α) * (∑ j, (∑ i, v i * A⁻¹ i j)*v j) =
      (p + a*Fintype.card α)*(∑ j, v j^2) - a*(∑ j, v j)^2 := by
  let x := v ᵥ* A⁻¹
  have row : x ᵥ* A = v := by
    unfold x
    rw [vecMul_vecMul, nonsing_inv_mul _ nz,vecMul_one]
  have eq (j : α) : v j = x j*p + (∑ i, x i)*a := by
    have t := (congrFun row j).symm
    simpa [vecMul,dotProduct,h,mul_add,mul_ite,Finset.sum_add_distrib,
      Finset.sum_mul] using t
  have u : ∑ j, v j = (p + a*Fintype.card α)*(∑ j, x j) := by
    rw [Finset.sum_congr rfl (fun j _ => eq j),Finset.sum_add_distrib,← Finset.sum_mul,
      Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    ring
  have w : ∑ j, v j^2 = (∑ j, x j*v j)*p + (∑ j, x j)*a*(∑ j, v j) := by
    rw [Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [sq,show x j * v j * p = x j * p * v j by ring,← add_mul,← eq]
  change p*_*(∑ j, x j*v j) = _
  rw [w,u]
  ring

theorem step (c : Candidate G d) (pl : Plain G s a) (i : Fin n) (hi : i ∉ s) :
    P n a * B n a s.card * vol G (insert i s) =
    vol G s * (P n a * B n a s.card * n -
      (B n a s.card * energy G s i - a * (weight G s i)^2)) := by
  let A := (rat G).submatrix (ix (s:=s)) (ix (s:=s))
  let v := fun j : s => rat G i j
  have hp := vol_pos c.pd s
  have nz : IsUnit A.det := by
    have da : A.det = (vol G s : ℚ) := (cast_minor _ _ _).symm
    rw [da,isUnit_iff_ne_zero]
    exact_mod_cast hp.ne'
  have val (j l : s) : A j l = (if j=l then (P n a:ℚ) else 0) + (a:ℚ) := by
    change (G j l : ℚ) = _
    by_cases e : j = l
    · subst l
      rw [c.diag,ite_eq_left rfl,P]
      push_cast
      ring
    rw [ite_eq_right e,zero_add,pl _ j.property _ l.property (Subtype.val_injective.ne e)]
  have q := evaluate A (P n a) a val nz v
  rw [Fintype.card_coe] at q
  have sw : ∑ j, v j = (weight G s i : ℚ) := by
    unfold weight
    rw [← Finset.sum_coe_sort s,Int.cast_sum]
    rfl
  have se : ∑ j, v j^2 = (energy G s i : ℚ) := by
    unfold energy
    rw [← Finset.sum_coe_sort s,Int.cast_sum]
    simp only [Int.cast_pow]
    rfl
  rw [sw,se] at q
  have r := one_border G s hp i i
  rw [single_eq _ _ hi] at r
  have vs (j : s) : rat G j i = v j := congrArg (Int.cast : ℤ → ℚ) (sym c i j)
  have vi : rat G i i = (n:ℚ) := by
    change (G i i : ℚ) = _
    rw [c.diag,Int.cast_natCast]
  simp only [residual,vs,vi] at r
  apply Int.cast_injective (α:=ℚ)
  unfold B
  simp only [Int.cast_mul,Int.cast_natCast,Int.cast_sub,Int.cast_add,Int.cast_pow]
  rw [r,← q]
  change (P n a:ℚ) * ((P n a:ℚ) + a * (s.card:ℚ)) *
    ((vol G s:ℚ) * ((n:ℚ) - ∑ j, (∑ l, v l * A⁻¹ l j) * v j)) = _
  ring


theorem exact_volume (c : Candidate G d) (pl : Plain G s a) (hp : 0 < P n a) :
    P n a * vol G s = B n a s.card * (P n a)^s.card := by
  induction s using Finset.induction_on with
  | empty => simp [vol_empty,B]
  | @insert i s hi ih =>
    have sub := Finset.subset_insert i s
    have base : Plain G s a := fun x hx y hy => pl x (sub hx) y (sub hy)
    specialize ih base
    have pos : 0 < B n a s.card := by
      by_contra! h
      have := mul_nonpos_of_nonpos_of_nonneg h (pow_nonneg hp.le s.card)
      exact (not_lt_of_ge (ih.trans_le this)) (mul_pos hp (vol_pos c.pd _))
    have row (j) (hj : j ∈ s) : G i j = a :=
      pl i (Finset.mem_insert_self _ _) _ (sub hj) (fun e => hi (e ▸ hj))
    have u : weight G s i = s.card*a := by
      rw [weight,Finset.sum_congr rfl row,Finset.sum_const,nsmul_eq_mul]
    have v : energy G s i = s.card*a^2 := by
      rw [energy,Finset.sum_congr rfl (fun j hj => congrArg (· ^ 2) (row j hj)),
        Finset.sum_const,nsmul_eq_mul]
    have f := step c base i hi
    rw [u,v] at f
    rw [Finset.card_insert_of_notMem hi,pow_succ]
    apply mul_left_cancel₀ pos.ne'
    calc
      _ = P n a * B n a s.card * vol G (insert i s) := by ring
      _ = _ := f
      _ = (P n a * vol G s) * (B n a (s.card+1) * P n a) := by
        unfold B P
        push_cast
        ring
      _ = _ := by rw [ih];ring

theorem cs (G : Sq n) (s : SetN n) (i : Fin n) :
    weight G s i ^ 2 ≤ s.card * energy G s i := by
  simpa [weight,energy] using
    Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℤ)) (fun j => G i j)

theorem penalty (G : Sq n) (s : SetN n) (i : Fin n) (a : ℤ) :
    min (P n a) (B n a s.card) * energy G s i ≤
      B n a s.card * energy G s i - a * (weight G s i)^2 := by
  have h : 0 ≤ energy G s i := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  rcases le_total 0 a with pos|neg
  · apply le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) h)
    have u := mul_le_mul_of_nonneg_left (cs G s i) pos
    unfold B
    linarith only [u]
  · apply le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) h)
    linarith only [mul_nonpos_of_nonpos_of_nonneg neg (sq_nonneg (weight G s i))]

theorem extend_all (c : Candidate G d) {l u : ℤ} (hl : 0 < l) (hu : 0 ≤ u)
    (edge : ∀ i ∉ s, l * vol G (insert i s) ≤ vol G s * u) :
    l^(n-s.card) * G.det ≤ vol G s * u^(n-s.card) := by
  have step' (t : SetN n) (sub : s ⊆ t) (i : Fin n) (miss : i ∉ t) :
      l * vol G (insert i t) ≤ vol G t * u := by
    have b := ratio_mono c.pd c.sym sub miss
    apply le_of_mul_le_mul_left _ (vol_pos c.pd s)
    calc
      _ = l * (vol G s * vol G (insert i t)) := by ring
      _ ≤ l * (vol G t * vol G (insert i s)) := mul_le_mul_of_nonneg_left b hl.le
      _ = vol G t * (l * vol G (insert i s)) := by ring
      _ ≤ vol G t * (vol G s * u) := mul_le_mul_of_nonneg_left
        (edge i (fun h => miss (sub h))) (vol_pos c.pd t).le
      _ = _ := by ring
  have bound (t : SetN n) (sub : s ⊆ t) :
      l^(t.card-s.card)*vol G t ≤ vol G s * u^(t.card-s.card) := by
    induction t using Finset.strongInductionOn with
    | _ t ih =>
      by_cases eq : s = t
      · subst t; simp
      obtain ⟨i,hi,hs⟩ := Finset.exists_of_ssubset (show s ⊂ t from
        ⟨sub,fun e => eq (Finset.Subset.antisymm sub e)⟩)
      have le : s ⊆ t.erase i := Finset.subset_erase.mpr ⟨sub,hs⟩
      have prev := ih _ (Finset.erase_ssubset hi) le
      have next := step' _ le i (Finset.notMem_erase i t)
      rw [Finset.insert_erase hi] at next
      let m := (t.erase i).card - s.card
      have len : t.card - s.card = m + 1 := by
        have := Finset.card_le_card le
        have := Finset.card_erase_add_one hi
        unfold m
        omega
      rw [len,pow_succ,pow_succ,mul_assoc,← mul_assoc (vol G s)]
      exact (mul_le_mul_of_nonneg_left next (pow_pos hl m).le).trans
        (by rw [← mul_assoc];exact mul_le_mul_of_nonneg_right prev hu)
  simpa [vol_all] using bound Finset.univ (Finset.subset_univ s)

def boundOK (n r m : ℕ) (a v : ℤ) : Bool :=
  let p := P n a
  let b := B n a m
  let l := p*b
  let u := l*n - min p b*v
  decide (0 < p ∧ 0 < b ∧ 0 ≤ u ∧
    b*p^m * u^(n-m) < p*(l^(n-m) * cut n (r+1)))

theorem capped {k r : ℕ} (c : Candidate G (2^(n-1)*k)) (pl : Plain G s a)
    {v : ℤ} (lower : ∀ i ∉ s, v ≤ energy G s i)
    (test : boundOK n r s.card a v = true) : k ≤ r := by
  simp only [boundOK,decide_eq_true_eq] at test
  obtain ⟨hp,hb,hu,cmp⟩ := test
  have pos := mul_pos hp hb
  have ext := extend_all (s:=s) c pos hu (fun i miss => by
    rw [step c pl i miss]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left
      ((mul_le_mul_of_nonneg_left (lower _ miss) (lt_min hp hb).le).trans
        (penalty G s i a)) _) (vol_pos c.pd _).le)
  have h := mul_le_mul_of_nonneg_left ext hp.le
  rw [← mul_assoc (P n a) (vol G s),exact_volume c pl hp] at h
  have e := lt_of_mul_lt_mul_left (h.trans_lt cmp) hp.le
  have lt := lt_of_mul_lt_mul_left e (pow_pos pos _).le
  rw [c.square] at lt
  by_contra! big
  exact lt.not_ge (pow_le_pow_left₀ (by positivity : (0:ℤ) ≤ ↑(2^(n-1)*(r+1) : ℕ))
    (by exact_mod_cast Nat.mul_le_mul_left (2^(n-1)) big) 2)
end Exact.Flat
