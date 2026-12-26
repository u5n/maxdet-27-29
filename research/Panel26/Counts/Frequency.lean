import Panel26.Counts.Walk

/-!
# From actual column multiplicities to moment identities
-/

namespace Panel26.Counts
open Exact Finset

def hit (u d : Key) := if u=d then (1:ℤ) else 0

def freq (Z : I → Key) (d : Key) := ∑ i, hit (canon (Z i)) d

theorem freq_nn (Z : I → Key) (d : Key) : 0 ≤ freq Z d := by
  apply Finset.sum_nonneg
  intro i _
  unfold hit
  split <;> decide

theorem freq_pos (Z : I → Key) (i : I) (d : Key) (e : canon (Z i) = d) :
    0 < freq Z d := by
  have p (j) (_ : j ∈ Finset.univ) : 0 ≤ hit (canon (Z j)) d := by
    unfold hit;split <;> decide
  exact lt_of_lt_of_le (by simp [hit,e]) (Finset.single_le_sum p (Finset.mem_univ i))

theorem basis (u : Key) {L : List Key} (nd : L.Nodup) (f : Key → ℤ) :
    score f (bag (hit u) L) = if u ∈ L then f u else 0 := by
  induction L with
  | nil => simp [bag,score]
  | cons d L h =>
    rw [List.nodup_cons] at nd
    change hit u d*f d + score f (bag (hit u) L) = _
    rw [h nd.2]
    by_cases e : u=d
    · subst u;simp [hit,nd.1]
    simp [hit,e]

theorem count_all (Z : I → Key) (L : List Key) (f : Key → ℤ) :
    score f (bag (freq Z) L) = ∑ i, score f (bag (hit (canon (Z i))) L) := by
  induction L with
  | nil => simp [bag,score]
  | cons d L h =>
    change freq Z d * f d + score f (bag (freq Z) L) =
      ∑ i, (hit (canon (Z i)) d * f d + score f (bag (hit (canon (Z i))) L))
    rw [h,sum_add_distrib,← sum_mul]
    rfl

def flip (x : Key) : Key := ⟨-x.p,-x.q,-x.h,-x.k⟩

theorem canonical (x : Key) : canon x = x ∨ canon x = flip x := by
  have h : x.sign = 1 ∨ x.sign = -1 := by
    unfold Key.sign;split <;> split <;> simp
  rcases h with e|e
  · left;simp [canon,e]
  right;simp [canon,flip,e]

theorem eval {Z : I → Key} {L : List Key} (nd : L.Nodup) (mem : ∀ i, canon (Z i) ∈ L)
    (f : Key → ℤ) (even : ∀ x, f (flip x) = f x) :
    score f (bag (freq Z) L) = ∑ i, f (Z i) := by
  rw [count_all]
  apply Finset.sum_congr rfl
  intro i _
  rw [basis (canon (Z i)) nd,ite_eq_left (mem i)]
  rcases canonical (Z i) with e|e
  · rw [e]
  rw [e,even]

theorem covers {M : Param} (pass : localTest M = true)
    {p q h k : ℤ} (pq : p*p+q*q=1+4*h*k)
    (pw : h*k ≤ M.w) (pp : |p| ≤ 3) (qq : |q| ≤ 3)
    (hh : |h| < M.s) (kk : |k| < M.r) (hr : M.r ≤ 3) (hs : M.s ≤ 5)
    (short : |M.a*p+M.c*q+2*M.r*h+2*M.s*k| ≤ 12) :
    canon ⟨p,q,h,k⟩ ∈ M.all := by
  simp only [localTest,List.all_eq_true] at pass
  rw [abs_le] at pp qq short
  rw [abs_lt] at hh kk
  have a : p ∈ small := by simp [small];omega
  have b : q ∈ small := by simp [small];omega
  have c : h ∈ mid := by simp [mid];omega
  have d : k ∈ tiny := by simp [tiny];omega
  have e := pass p a q b h c k d
  have o : ok M p q h k = true := by
    rw [ok,decide_eq_true_eq]
    exact ⟨by omega,by omega,pq,pw,by omega⟩
  simpa only [o,Bool.not_true,Bool.false_or,decide_eq_true_eq] using e

end Panel26.Counts
