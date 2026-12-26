import Cover.Maximum

/-!
# Integer bounds for the missing coordinates

The product of independently bounded one-point Schur ratios dominates
the final extension ratio. A separate lower bound on each one-point
ratio follows from any common upper bound on the others.
-/
namespace Global29
open Exact Matrix Upper29.Cover

variable {ι : Type} [DecidableEq ι]

/-- Moving an excess to a deficient factor can only increase the product. -/
theorem mean_bound (s : Finset ι) (f : ι → ℤ) {w : ℤ} (hw : 0 ≤ w)
    (pos : ∀ i ∈ s, 0 ≤ f i) (budget : ∑ i ∈ s, f i ≤ s.card*w) :
    ∏ i ∈ s, f i ≤ w^s.card := by
  induction s using Finset.strongInductionOn generalizing f with
  | _ s ih =>
    by_cases below : ∀ i ∈ s, f i ≤ w
    · calc
        _ ≤ ∏ _i ∈ s, w := Finset.prod_le_prod₀ pos below
        _ = _ := Finset.prod_const _
    push Not at below
    obtain ⟨i,hi,large⟩ := below
    have others := Finset.card_erase_add_one hi
    have rest : (∑ j ∈ s.erase i, f j) < (s.erase i).card*w := by
      rw [← Finset.add_sum_erase _ _ hi,← others,Nat.cast_add,Nat.cast_one] at budget
      linarith only [budget,large]
    obtain ⟨j,hj,small⟩ : ∃ j ∈ s.erase i, f j < w := by
      by_contra! h
      have le := Finset.sum_le_sum h
      rw [Finset.sum_const,nsmul_eq_mul] at le
      exact (not_lt_of_ge le) rest
    let z := f i + f j - w
    let g := fun k => if k=j then z else f k
    have gj : g j = z := ite_eq_left rfl
    have alt (k) (hk : k ∈ (s.erase i).erase j) : g k = f k :=
      ite_eq_right (Finset.mem_erase.mp hk).1
    have positive (k) (hk : k ∈ s.erase i) : 0 ≤ g k := by
      have h := pos k (Finset.mem_of_mem_erase hk)
      by_cases e : k=j
      · subst k
        rw [gj];unfold z;omega
      simpa [g,e] using h
    have total : (∑ k ∈ s.erase i, g k) ≤ (s.erase i).card*w := by
      rw [← Finset.add_sum_erase _ _ hi,← Finset.add_sum_erase _ _ hj,← others,
        Nat.cast_add,Nat.cast_one] at budget
      rw [← Finset.add_sum_erase _ _ hj,gj,Finset.sum_congr rfl alt]
      unfold z
      linarith only [budget]
    have induct := ih _ (Finset.erase_ssubset hi) g positive total
    have pair : f i*f j ≤ w*z := by
      unfold z
      nlinarith only [mul_nonneg (sub_nonneg.mpr large.le) (sub_nonneg.mpr small.le)]
    calc
      _ = f i*f j * ∏ k ∈ (s.erase i).erase j, f k := by
        rw [← Finset.mul_prod_erase _ _ hi,← Finset.mul_prod_erase _ _ hj,mul_assoc]
      _ ≤ w*z * ∏ k ∈ (s.erase i).erase j, f k :=
        mul_le_mul_of_nonneg_right pair (Finset.prod_nonneg (fun k hk =>
          pos k (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hk))))
      _ = w * ∏ k ∈ s.erase i, g k := by
        rw [← Finset.mul_prod_erase _ _ hj,gj,Finset.prod_congr rfl alt,mul_assoc]
      _ ≤ w * w^(s.erase i).card := mul_le_mul_of_nonneg_left induct hw
      _ = w^s.card := by rw [← pow_succ',others]

variable {n d : ℕ} {G : Sq n} {s : SetN n} {F : Fin n → ℤ} {c u l T : ℤ}

theorem schur_tail (cand : Candidate G d) (cp : 0 < c)
    (each : ∀ i ∈ sᶜ, c * vol G (insert i s) ≤ vol G s * F i)
    (t : SetN n) (sep : t ⊆ sᶜ) :
    c^t.card * vol G (s ∪ t) ≤ vol G s * ∏ i ∈ t, F i := by
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t miss ih =>
    have outside := sep (Finset.mem_insert_self i t)
    have sub := Finset.Subset.trans (Finset.subset_insert i t) sep
    have fresh : i ∉ s ∪ t := by simp [miss,Finset.mem_compl.mp outside]
    have fp := pos_of_mul_pos_right
      (lt_of_lt_of_le (mul_pos cp (vol_pos cand.pd _)) (each i outside))
      (vol_pos cand.pd _).le
    have next : c * vol G (insert i (s ∪ t)) ≤ vol G (s ∪ t) * F i := by
      apply le_of_mul_le_mul_left _ (vol_pos cand.pd s)
      calc
        _ = c * (vol G s * vol G (insert i (s ∪ t))) := by ring
        _ ≤ c * (vol G (s ∪ t) * vol G (insert i s)) :=
          mul_le_mul_of_nonneg_left (ratio_mono cand.pd cand.sym Finset.subset_union_left fresh) cp.le
        _ = vol G (s ∪ t) * (c * vol G (insert i s)) := by ring
        _ ≤ vol G (s ∪ t) * (vol G s * F i) :=
          mul_le_mul_of_nonneg_left (each _ outside) (vol_pos cand.pd _).le
        _ = _ := by ring
    rw [Finset.card_insert_of_notMem miss,Finset.union_insert,Finset.prod_insert miss,pow_succ,
      mul_assoc]
    calc
      _ ≤ c^t.card * (vol G (s ∪ t)*F i) :=
        mul_le_mul_of_nonneg_left next (pow_pos cp _).le
      _ = (c^t.card * vol G (s ∪ t))*F i := (mul_assoc ..).symm
      _ ≤ (vol G s * ∏ j ∈ t, F j)*F i := mul_le_mul_of_nonneg_right (ih sub) fp.le
      _ = _ := by ring

theorem schur_all (cand : Candidate G d) (cp : 0 < c)
    (each : ∀ i ∈ sᶜ, c * vol G (insert i s) ≤ vol G s * F i) :
    c^(sᶜ.card) * G.det ≤ vol G s * ∏ i ∈ sᶜ, F i := by
  simpa only [Finset.union_compl,vol_all] using schur_tail cand cp each _ (Finset.Subset.refl _)

theorem schur_floor (cand : Candidate G d) (high : T < G.det) (cp : 0 < c)
    (cap : ∀ i ∈ sᶜ, c * vol G (insert i s) ≤ vol G s * u)
    (limit : vol G s * l * u^(sᶜ.card-1) ≤ c^sᶜ.card * T) :
    ∀ i ∈ sᶜ, vol G s * l < c * vol G (insert i s) := by
  intro i hi
  let F := fun j => if j=i then l else u
  by_contra! no
  have each (j) (hj : j ∈ sᶜ) : c * vol G (insert j s) ≤ vol G s * F j := by
    unfold F
    by_cases e : j=i
    · subst j;simpa using no
    simpa only [ite_eq_right e] using cap j hj
  have p := schur_all cand cp each
  have prod : (∏ j ∈ sᶜ, F j) = l * u^(sᶜ.card-1) := by
    have val (j) (h : j ∈ sᶜ.erase i) : F j = u := ite_eq_right (Finset.mem_erase.mp h).1
    rw [← Finset.mul_prod_erase _ _ hi,Finset.prod_congr rfl val,
      Finset.prod_const,Finset.card_erase_of_mem hi]
    simp [F]
  rw [prod,← mul_assoc] at p
  exact (not_lt_of_ge (p.trans limit)) (mul_lt_mul_of_pos_left high (pow_pos cp _))

#check mean_bound
#check schur_all
#check schur_floor
#print axioms schur_floor
end Global29
