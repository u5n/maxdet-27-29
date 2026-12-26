import Panel26.Counts.Rules
import Panel26.Hull.Family

/-!
# Soundness of the small moment checker

All weights are nonnegative integers. Every nonfree key costs at least
one unit of the first budget or two of another, so its multiplicity is
at most three. The remaining six weights are uniquely determined by
the two norms and four mixed moments.
-/
namespace Panel26.Counts
open Hull

def bag (n : Key → ℤ) (L : List Key) : Bag := L.map fun d => (d,n d)

theorem score_append (f : Key → ℤ) (L T : Bag) :
    score f (L++T) = score f L + score f T := by
  induction L with
  | nil => simp [score]
  | cons d L h =>
    obtain ⟨x,y⟩ := d
    simp only [List.cons_append,score,h,add_assoc]

theorem score_add (f : Key → ℤ) (x : Key) (n : ℤ) (L : Bag) :
    score f (add x n L) = score f L + n*f x := by
  by_cases e : n=0
  · simp [e,add]
  simp only [add,ite_eq_right e,score,add_comm]

theorem score_nonneg {n : Key → ℤ} {f : Key → ℤ} {L : List Key} (hn : ∀ d, 0 ≤ n d)
    (hf : ∀ d ∈ L, 0 ≤ f d) : 0 ≤ score f (bag n L) := by
  induction L with
  | nil => simp [bag,score]
  | cons d L h =>
    exact add_nonneg (mul_nonneg (hn d) (hf d (by simp))) (h fun u hu => hf _ (by simp [hu]))

theorem walk_sound {M : Param} {T : List Key} {n : Key → ℤ} {L : Bag}
    (hn : ∀ d, 0 ≤ n d)
    (cost : ∀ d ∈ T, 0 ≤ d.w ∧ 0 ≤ d.u ∧ 0 ≤ d.v ∧ (1 ≤ d.w ∨ 2 ≤ d.u ∨ 2 ≤ d.v))
    (w : score Key.w (bag n T) ≤ 3) (u : score Key.u (bag n T) ≤ 6)
    (v : score Key.v (bag n T) ≤ 6)
    (yes : walk M T (score Key.w (bag n T)) (score Key.u (bag n T))
      (score Key.v (bag n T)) L = true) :
    ∃ E, check M E = true ∧ ∀ f, score f E = score f L + score f (bag n T) := by
  induction T generalizing L with
  | nil =>
    refine ⟨L,?_,fun f => ?_⟩
    · simpa [walk,score,bag] using yes
    simp [bag,score]
  | cons d T ih =>
    have tail := fun x hx => cost x (List.mem_cons_of_mem d (show x ∈ T from hx))
    have pw := score_nonneg hn (L:=T) (f:=Key.w) (fun x hx => (tail x hx).1)
    have pu := score_nonneg hn (L:=T) (f:=Key.u) (fun x hx => (tail x hx).2.1)
    have pv := score_nonneg hn (L:=T) (f:=Key.v) (fun x hx => (tail x hx).2.2.1)
    obtain ⟨qw,qu,qv,e⟩ := cost d (by simp)
    have r (f : Key → ℤ) : score f (bag n (d::T)) = n d*f d + score f (bag n T) := rfl
    simp only [r] at w u v yes
    have b := hn d
    have nw := mul_nonneg b qw
    have nu := mul_nonneg b qu
    have nv := mul_nonneg b qv
    have c : n d ∈ choices := by
      have small : n d ≤ 3 := by
        rcases e with ew|eu|ev
        · nlinarith only [w,b,pw,ew]
        · nlinarith only [u,b,pu,eu]
        nlinarith only [v,b,pv,ev]
      simp only [choices,List.mem_cons,List.not_mem_nil,or_false]
      omega
    rw [walk,List.all_eq_true] at yes
    have p := yes (n d) c
    rw [ite_eq_left (by omega),add_sub_cancel_left,add_sub_cancel_left,add_sub_cancel_left] at p
    obtain ⟨E,hE,eq⟩ := ih tail (by omega) (by omega) (by omega) p
    refine ⟨E,hE,fun f => ?_⟩
    rw [eq,r,score_add,add_assoc]

theorem solve {M : Param} {n : Key → ℤ} (hn : ∀ d, 0 ≤ n d)
    (cost : costTest M = true)
    (lim : M.w ≤ 3 ∧ M.u ≤ 6 ∧ M.v ≤ 6)
    (w : score Key.w (bag n M.extra) = M.w) (u : score Key.u (bag n M.extra) = M.u)
    (v : score Key.v (bag n M.extra) = M.v)
    (yes : proved M = true) :
    ∃ E, check M E = true ∧ ∀ f, score f E = score f (bag n M.extra) := by
  simp only [costTest,List.all_eq_true,decide_eq_true_eq] at cost
  rw [proved,← w,← u,← v] at yes
  simpa only [score,zero_add] using
    walk_sound hn cost (w.trans_le lim.1) (u.trans_le lim.2.1) (v.trans_le lim.2.2) yes

end Panel26.Counts
