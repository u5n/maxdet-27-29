import Closure.Border
namespace Exact.Flat
open Matrix
variable {n k r d : ℕ} {G : Sq n} {s : SetN n} {a : ℤ}

theorem two (c : Candidate G d) (i j : Fin n) (_ne : i ≠ j) :
    Plain G {i,j} (G i j) := by
  intro u hu v hv h
  simp only [Finset.mem_insert,Finset.mem_singleton] at hu hv
  have b := sym c i j
  grind

theorem add (c : Candidate G d) (pl : Plain G s a) (u : Fin n)
    (row : ∀ x ∈ s, G u x = a) : Plain G (insert u s) a := by
  intro i hi j hj ne
  rcases Finset.mem_insert.mp hi with rfl|leftIn
  · exact row _ ((Finset.mem_insert.mp hj).resolve_left ne.symm)
  rcases Finset.mem_insert.mp hj with rfl|rightIn
  · rw [sym c, row _ leftIn]
  exact pl _ leftIn _ rightIn ne

theorem largest (c : Candidate G d) (i j : Fin n) (ne : i ≠ j) (e : G i j = a) :
    ∃ s : SetN n, 2 ≤ s.card ∧ Plain G s a ∧ ∀ u ∉ s, ∃ x ∈ s, G u x ≠ a := by
  classical
  let family := Finset.univ.filter (fun s : SetN n => Plain G s a)
  have mem : {i,j} ∈ family := Finset.mem_filter.mpr ⟨Finset.mem_univ _,e ▸ two c i j ne⟩
  obtain ⟨s,m,h⟩ := family.exists_max_image Finset.card ⟨_,mem⟩
  have pl := (Finset.mem_filter.mp m).2
  refine ⟨s,by simpa [ne] using h _ mem,pl,fun u hu => ?_⟩
  by_contra! only
  have le := h (insert u s) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,add c pl u only⟩)
  rw [Finset.card_insert_of_notMem hu] at le
  omega

theorem digits (c : Candidate G d) (ha : a = -1 ∨ a = 1) (mod : 4 ∣ (n:ℤ) - a)
    (i j : Fin n) : 1 ≤ G i j ^ 2 ∧ (G i j ≠ a → 9 ≤ G i j ^ 2) := by
  have z := c.residue i j
  have nz : G i j ≠ 0 := by omega
  refine ⟨by have := sq_pos_of_ne_zero nz; omega,fun neq => ?_⟩
  rcases show G i j ≤ -3 ∨ 3 ≤ G i j by omega with h|h <;> nlinarith

theorem charge (c : Candidate G d) (ha : a = -1 ∨ a = 1) (mod : 4 ∣ (n:ℤ) - a)
    (u : Fin n) (h : ∃ x ∈ s, G u x ≠ a) :
    (s.card:ℤ)+8 ≤ energy G s u := by
  obtain ⟨j,hj,ne⟩ := h
  have e : ∑ i ∈ s, ((1:ℤ) + if i=j then 8 else 0) = s.card + 8 := by
    simp [Finset.sum_add_distrib,hj]
  rw [← e]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : i=j
  · subst i; simpa using (digits c ha mod u j).2 ne
  simpa [hi] using (digits c ha mod u i).1

def pairsOK (n r : ℕ) : Bool :=
  (List.range (2*n)).all fun i => decide (i=0) || boundOK n r 2 ((i:ℤ)-n) 18

theorem missing (c : Candidate G (2^(n-1)*k)) (size : 2 ≤ n)
    (ha : a = -1 ∨ a = 1) (mod : 4 ∣ (n:ℤ)-a)
    (no : ¬ ∃ i j : Fin n, i ≠ j ∧ G i j = a)
    (t : pairsOK n r = true) : k ≤ r := by
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  have ne : i ≠ j := by simp [i,j]
  have b := c.strict i j ne
  have e := List.all_eq_true.mp t (G i j + n).toNat (List.mem_range.mpr (by omega))
  rw [Bool.or_eq_true,decide_eq_true_eq,show ((G i j + n).toNat:ℤ)-n = G i j by omega] at e
  apply capped c (two c i j ne) (v:=18)
  · intro x miss
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at miss
    have u := (digits c ha mod x i).2 (fun g => no ⟨_,_,miss.1,g⟩)
    have v := (digits c ha mod x j).2 (fun g => no ⟨_,_,miss.2,g⟩)
    simp [energy,ne]
    omega
  simpa only [Finset.card_pair ne] using e.resolve_left (by omega)

def tests (n r : ℕ) (a : ℤ) : Bool :=
  (List.range n).all fun m => decide (m<2) || boundOK n r m a (m+8)

theorem all_cases (c : Candidate G (2^(n-1)*k)) (size : 2 ≤ n)
    (ha : a = -1 ∨ a = 1) (mod : 4 ∣ (n:ℤ) - a)
    (t : pairsOK n r = true) (checks : tests n r a = true)
    (full : P n a * cut n k = B n a n * P n a ^ n → k ≤ r) : k ≤ r := by
  by_cases hit : ∃ i j : Fin n, i ≠ j ∧ G i j = a
  · obtain ⟨i,j,ne,e⟩ := hit
    obtain ⟨s,h,pl,ext⟩ := largest c i j ne e
    have le : s.card ≤ n := by simpa using Finset.card_le_univ s
    rcases le.eq_or_lt with eq|lt
    · apply full
      have v := exact_volume c pl (by unfold P;omega)
      rw [eq,show s = Finset.univ from (Finset.card_eq_iff_eq_univ s).mp (by simpa using eq),
        vol_all,c.square] at v
      exact v
    have chk := List.all_eq_true.mp checks s.card (List.mem_range.mpr lt)
    rw [Bool.or_eq_true,decide_eq_true_eq] at chk
    exact capped c pl (fun u hu => charge c ha mod _ (ext u hu)) (chk.resolve_left (by omega))
  exact missing c size ha mod hit t

theorem unconditional (hn : Odd n)
    (estimate : ∀ {G : Sq n} {k}, Candidate G (2^(n-1)*k) → k ≤ r) :
    Upper n (2^(n-1)*r) := by
  intro X sg
  by_contra! h
  obtain ⟨Y,s,t,nm⟩ := normalise hn X sg
  rw [← t] at h
  obtain ⟨k,lt,eq⟩ := step_above s r h
  have c := candidate s nm (by intro bad;rw [bad] at h;omega)
  rw [eq] at c
  exact lt.not_ge (estimate c)

theorem too_big {n r k : ℕ} {a : ℤ} (h : r < k) (hp : 0 < P n a) :
    P n a * cut n (r+1) ≤ P n a * cut n k :=
  mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (by exact_mod_cast Nat.mul_le_mul_left (2^(n-1)) h) 2) hp.le

theorem full27 {k : ℕ}
    (eq : P 27 (-1) * cut 27 k = B 27 (-1) 27 * P 27 (-1) ^ 27) :
    k ≤ 96889010407 := by
  by_contra! big
  have h := too_big (a:=-1) (n:=27) big (by decide)
  rw [eq] at h
  exact (by decide +kernel :
    ¬ P 27 (-1)*cut 27 (96889010407+1) ≤ B 27 (-1) 27 * P 27 (-1)^27) h

theorem full29 {k : ℕ}
    (eq : P 29 1 * cut 29 k = B 29 1 29 * P 29 1 ^ 29) : False := by
  have pos : 0 < P 29 1 := by decide
  rcases lt_or_ge 5120471910190 k with big|sm
  · have h := too_big (n:=29) big pos
    rw [eq] at h
    exact (by decide +kernel :
      ¬ P 29 1*cut 29 (5120471910190+1) ≤ B 29 1 29 * P 29 1^29) h
  have h : P 29 1 * cut 29 k ≤ P 29 1 * cut 29 5120471910190 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (by exact_mod_cast Nat.mul_le_mul_left (2^(29-1)) sm) 2) pos.le
  rw [eq] at h
  exact (by decide +kernel :
    ¬ B 29 1 29 * P 29 1^29 ≤ P 29 1*cut 29 5120471910190) h

theorem cap27 {A : Sq 27} {l : ℕ} (c : Candidate A (2^26*l)) : l ≤ 265488524612 :=
  all_cases c (by decide) (a:=-1) (.inl rfl) (by decide)
    (by decide +kernel) (by decide +kernel) (fun e => (full27 e).trans (by decide))

theorem cap29 {A : Sq 29} {l : ℕ} (c : Candidate A (2^28*l)) : l ≤ 5107622525042 :=
  all_cases c (by decide) (a:=1) (.inr rfl) (by decide)
    (by decide +kernel) (by decide +kernel) (fun e => (full29 e).elim)

theorem upper27 : Upper 27 (2^26 * 265488524612) :=
  unconditional ⟨13,rfl⟩ cap27

theorem upper29 : Upper 29 (2^28 * 5107622525042) :=
  unconditional ⟨14,rfl⟩ cap29
end Exact.Flat
