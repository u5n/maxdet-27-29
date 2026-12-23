import Exact.Residual

/-! A normalized terminal check. Only an exact matrix product, never an
algorithm for finding the scaled inverse, is needed for soundness. -/
namespace Exact
open Matrix
variable {n : ℕ} {k : ℕ} {G H K : Sq n}

def Product (G K : Sq n) (k : ℕ) : Prop :=
  G * K = (4*(k:ℤ)^2) • (1 : Sq n)

theorem cofactor_scale {A B : Sq (n+2)} (pos : 0 < k)
    (det : A.det = (↑(2^(n+1)*k : ℕ) : ℤ)^2) (key : Product A B k) :
    A.adjugate = (2^(2*n) : ℤ) • B := by
  have h := congrArg (fun C : Sq (n+2) => A.adjugate * C) key
  change A.adjugate * (A * B) = A.adjugate * ((4*(k:ℤ)^2) • (1 : Sq (n+2))) at h
  rw [← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul,
    Matrix.mul_smul, Matrix.mul_one, det] at h
  have eq : (↑(2^(n+1)*k : ℕ) : ℤ)^2 = 4*(k:ℤ)^2 * (2:ℤ)^(2*n) := by
    push_cast
    rw [pow_succ, two_mul n, pow_add]
    ring
  rw [eq, mul_smul] at h
  ext i j
  have e := congrArg (fun C : Sq (n+2) => C i j) h.symm
  simp only [Matrix.smul_apply, smul_eq_mul] at e ⊢
  exact mul_left_cancel₀ (by positivity : (4*(k:ℤ)^2) ≠ 0) e

def Test (G H K : Sq n) (k : ℕ) (j : Fin n) (v : Fin n → ℤ) : Prop :=
  (∀ i, PM (v i)) ∧ form K v = 4*(k:ℤ)^2 ∧
  (∀ i, 2*(k:ℤ) ∣ ∑ h, K i h * v h) ∧
  form G v = (H^2) j j ∧ form (G^2) v = (H^3) j j ∧ form (G^3) v = (H^4) j j

theorem normalize_column {A B C : Sq (n+2)} {j : Fin (n+2)} {v : Fin (n+2) → ℤ}
    (pos : 0 < k) (det : A.det = (↑(2^(n+1)*k : ℕ) : ℤ)^2) (key : Product A C k)
    (h : Column A B (2^(n+1)*k) j v) : Test A B C k j v := by
  obtain ⟨sg,f,div,m⟩ := h
  have scale := cofactor_scale pos det key
  have nz : (2:ℤ)^(2*n) ≠ 0 := by positivity
  refine ⟨sg,?_,?_,by simpa only [pow_one] using m 1,m 2,m 3⟩
  · rw [scale,det] at f
    have q : form ((2^(2*n):ℤ) • C) v = (2:ℤ)^(2*n) * form C v := by
      simp only [form,Matrix.smul_apply,smul_eq_mul, mul_assoc, ← Finset.mul_sum]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    apply mul_left_cancel₀ nz
    rw [← q,f]
    push_cast
    rw [pow_succ,two_mul n,pow_add]
    ring
  · intro i
    specialize div i
    rw [scale, show n+2-2=n by omega] at div
    have eq : (↑(2^(n+1)*k : ℕ) : ℤ) * 2^n = (2:ℤ)^(2*n) * (2*k) := by
      push_cast
      rw [pow_succ,two_mul n,pow_add]
      ring
    rw [eq] at div
    simp only [Matrix.smul_apply,smul_eq_mul, mul_assoc, ← Finset.mul_sum] at div
    exact (mul_dvd_mul_iff_left nz).mp div

def Passed (G H K : Sq n) (k : ℕ) : Prop :=
  (H^2).trace = (G^2).trace ∧ (H^3).trace = (G^3).trace ∧ (H^4).trace = (G^4).trace ∧
    ∀ j, ∃ v, Test G H K k j v

theorem passes_replay {A B C : Sq (n+2)} (pos : 0 < k)
    (det : A.det = (↑(2^(n+1)*k : ℕ) : ℤ)^2) (key : Product A C k)
    (h : Match A B (2^(n+1)*k)) : Passed A B C k := by
  refine ⟨h.1 1,h.1 2,h.1 3,fun j => ?_⟩
  obtain ⟨v,hv⟩ := h.2 j
  exact ⟨v,normalize_column pos det key hv⟩

/-- The projected congruence can only lose pruning power when distinct
residue vectors collide, since every valid column still satisfies it. -/
def coeff (K : Sq n) (a : Fin n → ℤ) (i : Fin n) := ∑ j, a j * K j i
def plus (v : Fin n → ℤ) (i : Fin n) : ℤ := if v i = 1 then 1 else 0

theorem projection {v : Fin n → ℤ} {j : Fin n} (h : Test G H K k j v)
    (a : Fin n → ℤ) (s : Finset (Fin n)) :
    2*(k:ℤ) ∣ ((∑ i ∈ s, 2*coeff K a i * plus v i) +
        (∑ i ∈ sᶜ, 2*coeff K a i * plus v i) - ∑ i, coeff K a i) := by
  rw [Finset.sum_add_sum_compl,← Finset.sum_sub_distrib]
  have e (i) : 2*coeff K a i * plus v i - coeff K a i = coeff K a i * v i := by
    rcases h.1 i with l|l <;> simp [plus,l]
    ring
  simp_rw [e,coeff,Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.dvd_sum
  intro i _
  rw [← Finset.mul_sum]
  exact dvd_mul_of_dvd_right (h.2.2.1 i) _

def Replay (n : ℕ) (L : Catalogue n) : Prop :=
  ∀ k G, (k,G) ∈ L → 0 < k ∧ G.det = (↑(2^(n-1)*k : ℕ) : ℤ)^2 ∧
    ∃ K, Product G K k ∧ ∀ H, (k,H) ∈ L → ¬ Passed G H K k

theorem replay_sound {L : Catalogue (n+2)} (check : Replay (n+2) L) :
    Excluded (n+2) L := by
  intro k G H hg hh _ _ m
  obtain ⟨positive,det,K,key,bad⟩ := check k G hg
  exact bad H hh (passes_replay positive det key m)

theorem via_replay27 (L : Catalogue 27)
    (hl : Split 27 198087192576 308234319090 removed27 L)
    (hx : Replay 27 L) : Optimal 27 13293406466724593664 :=
  reduced27 L hl (replay_sound (n:=25) hx)

theorem via_replay29 (L : Catalogue 29)
    (hl : Split 29 4429211904320 5870798230210 removed29 L)
    (hx : Replay 29 L) : Optimal 29 1188957517256767569920 :=
  reduced29 L hl (replay_sound (n:=27) hx)
theorem product_perm (key : Product G K k) (nz : G.det ≠ 0) (e : Equiv.Perm (Fin n))
    (hg : G.submatrix e e = G) : K.submatrix e e = K := by
  have h : G * K.submatrix e e = G * K := by
    calc
      _ = G.submatrix e e * K.submatrix e e := by rw [hg]
      _ = _ := by
        rw [Matrix.submatrix_mul_equiv,show G*K = _ from key]
        change (4*(k:ℤ)^2) • ((1 : Sq n).submatrix e e) = _
        rw [Matrix.submatrix_one_equiv]
  have u := congrArg (fun A => G.adjugate * A) h
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, adjugate_mul,smul_mul,smul_mul,
    one_mul,one_mul] at u
  ext i j
  exact mul_left_cancel₀ nz (congrArg (fun A : Sq n => A i j) u)

theorem permPower (e : Equiv.Perm (Fin n)) (hg : G.submatrix e e = G)
    (t : ℕ) : (G^t).submatrix e e = G^t := by
  induction t with
  | zero => rw [pow_zero, submatrix_one_equiv]
  | succ t ih => rw [pow_succ,← submatrix_mul_equiv _ _ e e e,ih,hg]

theorem permForm (e : Equiv.Perm (Fin n)) (v : Fin n → ℤ) (h : G.submatrix e e = G) :
    form G (v ∘ e) = form G v := by
  have he (i j) : G (e i) (e j) = G i j := congrArg (fun A : Sq n => A i j) h
  unfold form
  refine Fintype.sum_equiv e _ _ (fun i => ?_)
  change v (e i) * _ = _
  congr 1
  refine Fintype.sum_equiv e _ _ (fun j => ?_)
  rw [he]
  rfl

theorem testPerm {v : Fin n → ℤ} {j : Fin n} (h : Test G H K k j v)
    (key : Product G K k) (nz : G.det ≠ 0) (e : Equiv.Perm (Fin n))
    (hg : G.submatrix e e = G) : Test G H K k j (v ∘ e) := by
  obtain ⟨s,q,d,u,w,z⟩ := h
  have hk := product_perm key nz e hg
  refine ⟨fun i => s (e i), (permForm e v hk).trans q, fun i => ?_,
    (permForm e v hg).trans u, (permForm e v (permPower e hg 2)).trans w,
    (permForm e v (permPower e hg 3)).trans z⟩
  have he (a b) : K (e a) (e b) = K a b := congrArg (fun A : Sq n => A a b) hk
  have eq : ∑ r, K i r * (v ∘ e) r = ∑ r, K (e i) r * v r := by
    refine Fintype.sum_equiv e _ _ (fun r => ?_)
    rw [he]
    rfl
  rw [eq]
  exact d (e i)

theorem negForm (M : Sq n) (v : Fin n → ℤ) : form M (-v) = form M v := by
  simp [form, Finset.sum_neg_distrib]

theorem testNeg {v : Fin n → ℤ} {j : Fin n} (h : Test G H K k j v) :
    Test G H K k j (-v) := by
  obtain ⟨s,q,d,u,w,z⟩ := h
  refine ⟨fun i => ?_, (negForm K v).trans q, fun i => ?_,
    (negForm G v).trans u, (negForm (G^2) v).trans w, (negForm (G^3) v).trans z⟩
  · rcases s i with e|e <;> simp [PM,e]
  · simpa only [Pi.neg_apply,mul_neg,Finset.sum_neg_distrib,dvd_neg] using d i

def weight (v : Fin n → ℤ) := ∑ i, if v i = 1 then i.val else 0

theorem improves {v : Fin n → ℤ} {i j : Fin n} (lt : i < j)
    (lo : v i ≠ 1) (hi : v j = 1) : weight (v ∘ Equiv.swap i j) < weight v := by
  have h (r : Fin n) :
      (if (v ∘ Equiv.swap i j) r = 1 then r.val else 0) + (if r = j then j.val else 0) =
      (if v r = 1 then r.val else 0) + (if r = i then i.val else 0) := by
    by_cases a : r = i
    · subst r
      simp [lo,hi,lt.ne]
    by_cases b : r = j
    · subst r
      simp [lo,hi,lt.ne']
    simp [Equiv.swap_apply_of_ne_of_ne a b,a,b]
  have eq := Finset.sum_congr (s₁:=Finset.univ) rfl (fun r _ => h r)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib] at eq
  simp only [Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte] at eq
  unfold weight
  omega

/-- Every orbit contains a representative with the first sign positive
and all mutually interchangeable coordinates in descending sign order. -/
def Leader (G : Sq n) (v : Fin n → ℤ) : Prop :=
  (∀ i, i.val = 0 → v i = 1) ∧
  ∀ i j, i < j → G.submatrix (Equiv.swap i j) (Equiv.swap i j) = G →
    v j = 1 → v i = 1

theorem leader {v : Fin n → ℤ} {t : Fin n} (h : Test G H K k t v)
    (key : Product G K k) (nz : G.det ≠ 0) :
    ∃ u, Test G H K k t u ∧ Leader G u := by
  let first : Fin n := ⟨0, by have := t.isLt; omega⟩
  have start : ∃ u, Test G H K k t u ∧ u first = 1 := by
    rcases h.1 first with a|a
    · exact ⟨v,h,a⟩
    · exact ⟨-v,testNeg h,by simp [a]⟩
  obtain ⟨w,hw,fw⟩ := start
  generalize hcost : weight w = d
  induction d using Nat.strongRecOn generalizing w with
  | ind d ih =>
    by_cases good : Leader G w
    · exact ⟨w,hw,good⟩
    have fixed (i : Fin n) (hi : i.val = 0) : w i = 1 := by
      rw [show i = first from Fin.ext hi]
      exact fw
    unfold Leader at good
    have bad : ¬ ∀ i j, i < j → G.submatrix (Equiv.swap i j) (Equiv.swap i j) = G →
        w j = 1 → w i = 1 := fun prop => good ⟨fixed,prop⟩
    push Not at bad
    obtain ⟨i,j,lt,hg,hj,hi⟩ := bad
    have fi : first ≠ i := fun e => hi (e ▸ fw)
    have fj : first ≠ j := by
      have : first.val = 0 := rfl
      omega
    have step := testPerm hw key nz _ hg
    exact ih _ ((improves lt hi hj).trans_eq hcost) _ step
      (by simp [Equiv.swap_apply_of_ne_of_ne fi fj,fw]) rfl

/-- The finite obstruction only needs one empty target column for each pair.
Matching all three traces is required before looking for that column. -/
def Blocked (G H K : Sq n) (k : ℕ) : Prop :=
  (H^2).trace = (G^2).trace → (H^3).trace = (G^3).trace →
  (H^4).trace = (G^4).trace →
  ∃ j, ∀ v, Leader G v → ¬ Test G H K k j v

theorem blocked_sound (key : Product G K k) (nz : G.det ≠ 0)
    (fail : Blocked G H K k) : ¬ Passed G H K k := by
  rintro ⟨a,b,c,f⟩
  obtain ⟨j,no⟩ := fail a b c
  obtain ⟨v,hv⟩ := f j
  obtain ⟨w,hw,ok⟩ := leader hv key nz
  exact no w ok hw

theorem twins {a b : Fin n} (sym : Gᵀ = G) (diag : G a a = G b b)
    (agree : ∀ c, c ≠ a → c ≠ b → G a c = G b c) :
    G.submatrix (Equiv.swap a b) (Equiv.swap a b) = G := by
  have sy (i j) : G j i = G i j := congrArg (fun A : Sq n => A i j) sym
  ext i j
  change G (Equiv.swap a b i) (Equiv.swap a b j) = G i j
  by_cases ia : i = a
  · subst i
    rw [Equiv.swap_apply_left]
    by_cases ja : j = a
    · subst j; rw [Equiv.swap_apply_left,diag]
    by_cases jb : j = b
    · subst j; rw [Equiv.swap_apply_right]; exact sy _ _
    rw [Equiv.swap_apply_of_ne_of_ne ja jb,agree _ ja jb]
  by_cases ib : i = b
  · subst i
    rw [Equiv.swap_apply_right]
    by_cases ja : j = a
    · subst j; rw [Equiv.swap_apply_left]; exact sy _ _
    by_cases jb : j = b
    · subst j; rw [Equiv.swap_apply_right,diag]
    rw [Equiv.swap_apply_of_ne_of_ne ja jb,agree _ ja jb]
  rw [Equiv.swap_apply_of_ne_of_ne ia ib]
  by_cases ja : j = a
  · subst j; rw [Equiv.swap_apply_left,sy b i,sy a i,agree _ ia ib]
  by_cases jb : j = b
  · subst j; rw [Equiv.swap_apply_right,sy b i,sy a i,agree _ ia ib]
  rw [Equiv.swap_apply_of_ne_of_ne ja jb]

end Exact
