import Cover.Offset

/-!
# Verified pair masks

The two addresses of every sign completion survive their checked
mask. A zero mask provides a direct exclusion.
-/
namespace Upper29.Cover.Ends
open Sprint Matrix Exact

variable {D N u n k l d : ℕ} {G X : Sq 29} {R : Set29} {s : Sheet}
    {a : Bar} {i j : I} {r : Register} {g : Raw} {rows : List Bar}

theorem sign_factor (h : Signs X) : ∃ k : ℕ, X.det.natAbs = 2^28*k := by
  obtain ⟨k,hk⟩ := sign_dvd h
  exact ⟨k.natAbs,by rw [hk,Int.natAbs_mul];rfl⟩

theorem goal_nat : (goal.toNat:ℤ) = goal := by decide

theorem Chart.must (ch : Chart s G R i j) (c : Candidate G d)
    (b : Window s G R i j) (big : goal < G.det) (factor : ∃ k, d = 2^28*k)
    (guard : a.guard s.g D (s.reg.word ch.k) = true) (e : (D:ℤ)=vol G R) :
    rays D (49*s.reg.val ch.k*s.reg.val ch.l) (49*goal.toNat*D)
      (a.delta (expand a.bits 27) D (s.reg.word ch.l)) ≠ true := by
  intro ok
  obtain ⟨k,rfl⟩ := factor
  have pd : 0 < D := by have := vol_pos c.pd R;omega
  obtain ⟨hr,t,step⟩ := ch.congruence c b.1 guard e
  refine rays_safe ok pd hr k (7*mixed G R i j) t step ?_ ?_
  · have z := b.2.2.2.2.2.2.1
    rw [c.square] at z
    push_cast at z ⊢
    rw [ch.determinantX,ch.determinantY,e]
    linear_combination -49*z
  have m := mul_lt_mul_of_pos_right big (vol_pos c.pd R)
  rw [c.square] at m
  zify
  rw [goal_nat,e]
  push_cast at m
  linear_combination 49*m

theorem Chart.order (ch : Chart s G R i j) (b : Window s G R i j)
    (e : (D:ℤ)=vol G R) :
    s.reg.val ch.l ≤ s.reg.val ch.k ∧ goal.toNat*D < s.reg.val ch.k*s.reg.val ch.l := by
  zify
  rw [goal_nat,ch.determinantX,ch.determinantY,e]
  exact ⟨b.2.2.2.2.1,b.2.2.2.2.2.1⟩

theorem sorted_mono (ok : sorted r = true) (le : k ≤ l) (hi : l < r.size) :
    r.val l ≤ r.val k := by
  induction l,le using Nat.le_induction with
  | base => exact le_rfl
  | succ l _ ih =>
    exact (of_decide_eq_true (every_iff.mp ok l (by omega))).trans (ih (by omega))

theorem enough_bound (ok : sorted r = true) (en : enough r D n = true)
    (hi : k < r.size) (big : goal.toNat*D < r.val k*r.val k) : k<n := by
  by_contra! le
  have less := sorted_mono ok le hi
  have fail := big.trans_le (Nat.mul_le_mul less less)
  simp only [enough,Bool.or_eq_true,decide_eq_true_eq] at en
  omega

theorem Bar.scan_hits (ok : a.scan r D u k n = true)
    (lo : a.start ≤ l) (hi : l < a.start+n) : a.reject r D u k l = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    obtain ⟨h,rest⟩ := Bool.and_eq_true_iff.mp ok
    rcases eq_or_lt_of_le (show l ≤ a.start+n by omega) with e|p
    · rwa [e]
    exact ih rest p

theorem bars_at (ok : bars g r D k rows = true) (h : rows[n]? = some a) :
    a.ok g r D (k+n) = true := by
  induction rows generalizing n k with
  | nil => simp at h
  | cons b rest ih =>
    obtain ⟨hb,more⟩ := Bool.and_eq_true_iff.mp ok
    cases n with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at h
      rwa [← h,Nat.add_zero]
    | succ n =>
      rw [show k+(n+1)=k+1+n by omega]
      exact ih more (by simpa using h)

def Hit (rows : List Bar) (k l : ℕ) : Prop :=
  ∃ a, rows[k]? = some a ∧ evenFlag a.keep l = true

theorem Chart.hit (ch : Chart s G R i j) (c : Candidate G d)
    (b : Window s G R i j) (big : goal < G.det) (factor : ∃ k, d = 2^28*k)
    (cert : Certified s) (ok : dry s rows = true) : Hit rows ch.k ch.l := by
  let D := s.page.D.toNat
  have e : (D:ℤ) = vol G R := by
    unfold D
    have t := ch.place.det.trans cert.valid.det
    rw [← t,Int.toNat_of_nonneg (vol_pos c.pd R).le]
  obtain ⟨le,lt⟩ := ch.order b e
  simp only [dry,Bool.and_eq_true] at ok
  obtain ⟨⟨ord,en⟩,all⟩ := ok
  have high := lt.trans_le (Nat.mul_le_mul_left _ le)
  have n := enough_bound ord en ch.leftBound high
  let a := rows[ch.k]
  have p : rows[ch.k]?=some a := List.getElem?_eq_getElem n
  have tick := bars_at all p
  rw [zero_add] at tick
  simp only [Bar.ok,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at tick
  obtain ⟨⟨⟨⟨start,before⟩,after⟩,guard⟩,scan⟩ := tick
  have lo : a.start ≤ ch.l := by
    by_contra! no
    have h0 := before.resolve_left (by omega)
    have lim : a.start - 1 < s.reg.size := by have := ch.leftBound;omega
    exact h0.not_ge ((sorted_mono ord (show ch.l ≤ a.start-1 by omega) lim).trans le)
  have hi : ch.l < a.start+a.count := by
    by_contra! no
    have h1 := after.resolve_left (by have := ch.rightBound;omega)
    have le' := sorted_mono ord no ch.rightBound
    exact lt.not_ge ((Nat.mul_le_mul_left _ le').trans h1)
  exact ⟨a,p,(Bool.or_eq_true_iff.mp (Bar.scan_hits scan lo hi)).resolve_right
    (ch.must c b big factor guard e)⟩

theorem Hit.not_zero (h : Hit rows k l) (zero : rows.all (fun b => b.keep == 0) = true) : False := by
  obtain ⟨a,p,h⟩ := h
  have q := List.all_eq_true.mp zero a (List.mem_of_getElem? p)
  have z : a.keep=0 := beq_iff_eq.mp q
  simp [evenFlag,z] at h

end Upper29.Cover.Ends

