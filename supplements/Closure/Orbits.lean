import Closure.Congruence

namespace Exact.Quadratic
open Matrix
variable {n k : ℕ} {G H K : Sq n} {b d z : ℤ}

theorem movePower (G : Sq n) (e : Equiv.Perm (Fin n)) (r : ℕ) :
    (G.submatrix e e)^r = (G^r).submatrix e e := by
  induction r with
  | zero => rw [pow_zero,pow_zero,submatrix_one_equiv]
  | succ r ih => rw [pow_succ,pow_succ,ih,submatrix_mul_equiv]

theorem moveTrace (G : Sq n) (e : Equiv.Perm (Fin n)) (r : ℕ) :
    ((G.submatrix e e)^r).trace = (G^r).trace := by
  rw [movePower]
  exact Fintype.sum_equiv e _ _ (fun i => rfl)

theorem moveForm (G : Sq n) (e : Equiv.Perm (Fin n)) (v : Fin n → ℤ) :
    form (G.submatrix e e) v = form G (v ∘ e.symm) := by
  unfold form
  refine Fintype.sum_equiv e _ _ (fun i => ?_)
  simp only [Function.comp_apply,Equiv.symm_apply_apply]
  congr 1
  refine Fintype.sum_equiv e _ _ (fun j => ?_)
  simp

theorem moveProduct (h : Product G K k) (e : Equiv.Perm (Fin n)) :
    Product (G.submatrix e e) (K.submatrix e e) k := by
  unfold Product
  rw [submatrix_mul_equiv,show G*K = _ from h]
  change (4*(k:ℤ)^2) • ((1 : Sq n).submatrix e e) = _
  rw [submatrix_one_equiv]

theorem obstructs.relabel (h : obstructs G K k b d z) (e : Equiv.Perm (Fin n)) :
    obstructs (G.submatrix e e) (K.submatrix e e) k b d z := by
  refine ⟨by rw [moveTrace,moveTrace];exact h.1,fun v s nm => ?_⟩
  rw [moveForm] at nm
  have col := h.2 (v ∘ e.symm) (fun i => s _) nm
  rw [form_linear, movePower, moveForm, moveForm, ← form_linear]
  exact col

def Sealed (k : ℕ) (G : Sq n) :=
  0 < k ∧ G.det = cut n k ∧ ∃ K, Product G K k ∧ ∀ H, ¬ Passed G H K k

theorem sealed_of_ok {q : Duo} (pos : 0 < k) (check : q.ok n k = true)
    (e : Equiv.Perm (Fin n)) : Sealed k ((q.t.A n).submatrix e e) := by
  obtain ⟨det,p,obs⟩ := Duo.checked check
  exact ⟨pos,by rw [det_submatrix_equiv_self,det],_,moveProduct p e,(obs.relabel e).no⟩

theorem Sealed.impossible {A : Sq (n+2)} (cert : Sealed k A)
    {X : Sq (n+2)} (s : Signs X) : gram X ≠ A := by
  rintro rfl
  obtain ⟨pos,det,B,key,no⟩ := cert
  have eq : X.det.natAbs = 2^(n+1)*k := by
    have sqeq : (X.det.natAbs : ℤ)^2 = ((↑(2^(n+1)*k : ℕ)):ℤ)^2 := by
      rw [Int.natCast_natAbs,sq_abs,← gram_det]
      exact det
    exact_mod_cast (sq_eq_sq₀ (by positivity) (by positivity)).mp sqeq
  have h := match_actual s
  rw [eq] at h
  exact no _ (passes_replay pos det key h)

abbrev Batch := List (ℕ × Duo)
def certified (n : ℕ) (C : Batch) : Prop :=
  ∀ k q, (k,q) ∈ C → 0 < k ∧ q.ok n k = true
def covers (C : Batch) (k : ℕ) (G : Sq n) : Prop :=
  ∃ q, (k,q) ∈ C ∧ ∃ e : Equiv.Perm (Fin n), G = (q.t.A n).submatrix e e
def entriesOf (n : ℕ) (C : Batch) : Catalogue n := C.map fun t => (t.1,t.2.t.A n)

variable {C : Batch}
theorem certified.all (h : certified n C) (a : covers C k G) : Sealed k G := by
  obtain ⟨q,m,e,rfl⟩ := a
  obtain ⟨p,ok⟩ := h _ _ m
  exact sealed_of_ok p ok e

theorem certified.replay (h : certified n C) : Replay n (entriesOf n C) := by
  intro k G m
  obtain ⟨⟨k',q⟩,hq,mq⟩ := List.mem_map.mp m
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj mq
  obtain ⟨pos,det,K,p,no⟩ := h.all (k:=k') (G:=q.t.A n) ⟨q,hq,Equiv.refl _,rfl⟩
  exact ⟨pos,det,K,p,fun H _ => no H⟩

/-- A certified row is always eliminated, even when the other side of
the pair is not covered by any certificate. -/
def Rest (C : Batch) (L : Catalogue n) : Prop :=
  ∀ k G, (k,G) ∈ L → ¬ covers C k G →
    ∀ H, (k,H) ∈ L → ¬ Passed G H (Tree.invScale G) k

theorem residual_iff (h : certified n C) {L : Catalogue n} (valid : Tree.VerifiedInput L) :
    Replay n L ↔ Rest C L := by
  constructor
  · intro full k G mem _ H hm
    obtain ⟨pos,det,K,key,no⟩ := full _ _ mem
    have nz : G.det ≠ 0 := by rw [det]; positivity
    rw [← Tree.product_unique nz key (valid _ _ mem).2.2]
    exact no H hm
  · intro remaining k G mem
    by_cases e : covers C k G
    · obtain ⟨pos,det,K,key,no⟩ := h.all e
      exact ⟨pos,det,K,key,fun H _ => no H⟩
    obtain ⟨p,d,key⟩ := valid _ _ mem
    exact ⟨p,d,_,key,remaining k G mem e⟩
end Exact.Quadratic
