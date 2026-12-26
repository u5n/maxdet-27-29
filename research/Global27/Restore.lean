import Global27.Twins

/-! # Exact restoration by multiplicities

The first face stays fixed. For the second, each transposition class
contributes a prescribed multiplicity of every letter. Positions sharing
both that class and the first letter must be filled in decreasing order.
-/
namespace Global27
open Matrix Exact

def quota (g : Block) (r : ℕ) (x : Vec) (i : ℕ) (t : ℤ) : ℕ → ℤ :=
  total (fun k => if interchangeable g r i k && x k == t then 1 else 0)

def stock (g : Block) (r : ℕ) (x y : Vec) : Prop :=
  ∀ i < r, ∀ t, quota g r x i t r = quota g r y i t r

def refill (g : Block) (r : ℕ) (fixed original : Vec) (busy : Bool) :
    ℕ → ℕ → Vec → List Vec
  | 0,_,x => [x]
  | fuel+1,i,x =>
    (digits busy).flatMap fun t =>
      if can g r fixed i x t && decide (quota g r x i t i < quota g r original i t r) then
        refill g r fixed original busy fuel (i+1) (tab x i t)
      else []

def hot (r : ℕ) (x : Vec) := (List.range r).any (fun i => exceptional (x i))

def restore (g : Block) (r : ℕ) (a b : Choice) : List Choice :=
  (refill g r a.x b.x a.busy r 0 zero).map (fun y => ⟨y,b.val,a.busy || hot r y⟩)

variable {r d i n m : ℕ} {g : Block} {x y z fixed : Vec} {busy : Bool}
    {G : Sq 27} {j : I} {f : Fin r → I} {a b : Choice} {p : Equiv.Perm (Fin r)}

theorem Within.stock_of (w : Within g p) (h : Good g r)
    (ok : Fits g r (column G (f ∘ p) j) busy b) :
    stock g r (column G f j) b.x := by
  intro i hi t
  let u : Fin r := ⟨i,hi⟩
  rw [quota,quota,total_fin,total_fin,eq_comm]
  refine Fintype.sum_equiv p _ _ fun k => ?_
  have cls : interchangeable g r i k = interchangeable g r i (p k) := by
    apply Bool.eq_iff_iff.mpr
    change Twin g u k ↔ Twin g u (p k)
    exact ⟨fun e => e.trans (w k) h,fun e => e.trans (w k).symm h⟩
  rw [ok.same k k.isLt,column_apply,column_apply,cls]
  rfl

theorem quota_mono (g : Block) (r : ℕ) (x : Vec) (i : ℕ) (t : ℤ) (le : m ≤ n) :
    quota g r x i t m ≤ quota g r x i t n := by
  induction n,le using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih =>
    unfold quota at *
    rw [total]
    split <;> omega

theorem enough (hi : i < r) (same : ∀ k < i, z k = x k) (h : stock g r x y) :
    quota g r z i (x i) i < quota g r y i (x i) r := by
  have eq : quota g r z i (x i) i = quota g r x i (x i) i := by
    rw [quota,quota,total_fin,total_fin]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [same k k.isLt]
  rw [eq,← h i hi]
  apply lt_of_lt_of_le _ (quota_mono g r x i (x i) hi)
  have e : interchangeable g r i i = true := Twin.refl g ⟨i,hi⟩
  unfold quota
  rw [total]
  simp [e]

theorem refill_complete (q : stock g r x y) (band : Band r x)
    (sorted : Sorted g r fixed x) (free : busy = true → ¬ Hot r x)
    (len : i+n=r) (same : ∀ k < i, z k = x k) :
    ∃ u ∈ refill g r fixed y busy n i z, ∀ k < r, u k = x k := by
  induction n generalizing i z with
  | zero =>
    obtain rfl : i=r := by omega
    exact ⟨_,List.mem_singleton_self _,same⟩
  | succ n ih =>
    have hi : i < r := by omega
    have prev (k) (hk : k < i+1) : tab z i (x i) k = x k := by
      by_cases eq : k=i
      · rw [tab,ite_eq_left eq,eq]
      rw [tab,ite_eq_right eq,same k (by omega)]
    obtain ⟨u,hit,match'⟩ := ih (show i+1+n=r by omega) prev
    refine ⟨u,?_,match'⟩
    rw [refill,List.mem_flatMap]
    have ok : busy = true → exceptional (x i) = false :=
      fun h => Bool.eq_false_iff.mpr (fun e => free h ⟨i,hi,e⟩)
    refine ⟨x i,digit_mem (band.letters i hi) ok,?_⟩
    rw [ite_eq_left (Bool.and_eq_true_iff.mpr
      ⟨sorted.can hi same,decide_eq_true (enough hi same q)⟩)]
    exact hit

theorem restore_complete (q : stock g r x b.x) (band : Band r x)
    (sorted : Sorted g r a.x x) (free : a.busy = true → ¬Hot r x)
    (v : b.val = value g r x) :
    ∃ u ∈ restore g r a b, Fits g r x a.busy u := by
  obtain ⟨u,m,same⟩ := refill_complete q band sorted free (z:=zero)
    (Nat.zero_add r) (fun _ h => False.elim (by omega))
  refine ⟨_,List.mem_map.mpr ⟨u,m,rfl⟩,same,v,?_⟩
  intro h
  rcases Bool.or_eq_true_iff.mp h with e|e
  · exact .inl e
  simp only [hot,List.any_eq_true,List.mem_range] at e
  obtain ⟨k,hk,t⟩ := e
  exact .inr ⟨k,hk,(congrArg exceptional (same k hk)).symm.trans t⟩

end Global27
