import Global27.Algorithm
import Global27.Steps

/-! # Every sorted admissible column survives the prefix scan

Only monotonicity is required of the power test. The Newton routine can
provide a bound of any quality without affecting the theorem.
-/
namespace Global27

open Matrix Exact
open scoped Matrix

variable {r i : ℕ} {g : Block} {x fixed : Vec} {q : Gate} {busy : Bool} {d e : ℤ}

theorem Gate.lower (ha : 0 ≤ q.a) (he : 0 < e) (h : q.test e = true) (d : ℤ) :
    q.floor d < e := by
  rw [Gate.test,decide_eq_true_eq] at h
  unfold floor
  dsimp only
  split
  · rename_i chk
    by_contra! le
    exact h.not_ge ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he.le le q.m) ha).trans chk.2)
  exact he

def Hot (r : ℕ) (x : Vec) : Prop := ∃ i < r, exceptional (x i) = true

structure Band (r : ℕ) (x : Vec) : Prop where
  letters : ∀ i < r, x i = -1 ∨ x i = 3 ∨ x i = -5 ∨ x i = 7
  unique : ∀ i j, i < j → j < r → exceptional (x i) = true → exceptional (x j) = false

def Sorted (g : Block) (r : ℕ) (fixed x : Vec) : Prop :=
  ∀ k i, k < i → i < r → fixed k = fixed i → interchangeable g r k i = true → x i ≤ x k

def Top (g : Block) (r : ℕ) (x : Vec) : Prop :=
  ∀ i : Fin r, (border (mat g r) (proj x r)).adjugate (.inl i) (.inl i) ≤ (mat g r).det

structure Fits (g : Block) (r : ℕ) (x : Vec) (busy : Bool) (a : Choice) : Prop where
  same : ∀ k < r, a.x k = x k
  val : a.val = value g r x
  busyOr : a.busy = true → busy = true ∨ Hot r x

theorem digit_mem {z : ℤ} (h : z = -1 ∨ z = 3 ∨ z = -5 ∨ z = 7)
    (free : busy = true → exceptional z = false) : z ∈ digits busy := by
  rcases h with rfl|rfl|rfl|rfl <;> cases busy <;> simp [digits,exceptional] at *

theorem Sorted.can {y : Vec} (s : Sorted g r fixed x) (hi : i < r)
    (same : ∀ k < i, y k = x k) : can g r fixed i y (x i) = true := by
  rw [Global27.can,List.all_eq_true]
  intro k hk
  simp only [caps,List.mem_filter,List.mem_range,Bool.and_eq_true,beq_iff_eq] at hk
  rw [decide_eq_true_eq,same k hk.1]
  exact s k i hk.1 hi hk.2.1 hk.2.2

theorem walk_complete (good : Good g r) (band : Band r x) (s : Sorted g r fixed x)
    (top : Top g r x) (gate : q.test (value g r x) = true) (lo : ℤ)
    (lower : lo < value g r x) {fuel : ℕ} {y : Vec}
    (len : i + fuel = r) (same : ∀ k < i, y k = x k)
    (free : busy = true → ∀ k, i ≤ k → k < r → exceptional (x k) = false) :
    ∃ a ∈ walk (setup g r) g r q lo fixed fuel i busy y (value g i x), Fits g r x busy a := by
  induction fuel generalizing i y busy with
  | zero =>
    obtain rfl : i = r := by omega
    rw [walk,gate,top_test good same top]
    exact ⟨⟨y,_,busy⟩,List.mem_singleton_self _,same,rfl,Or.inl⟩
  | succ n ih =>
    have hi : i < r := by omega
    have pref (k) (hk : k < i+1) : tab y i (x i) k = x k := by
      by_cases eq : k=i
      · rw [tab,ite_eq_left eq,eq]
      · rw [tab,ite_eq_right eq,same k (by omega)]
    have fresh : (busy || exceptional (x i)) = true →
        ∀ k, i+1 ≤ k → k < r → exceptional (x k) = false := by
      intro hb k hk hr
      rcases Bool.or_eq_true_iff.mp hb with hb|hb
      · exact free hb k (by omega) hr
      exact band.unique i k hk hr hb
    obtain ⟨a,mem,ok⟩ := ih (by omega : i+1+n=r) pref fresh
    refine ⟨a,?_,ok.same,ok.val,?_⟩
    · rw [walk,List.mem_flatMap]
      refine ⟨x i,digit_mem (band.letters i hi) (fun hb => free hb i le_rfl hi),?_⟩
      have bound : lo * ((setup g r).row i).num < value g (i+1) x * (setup g r).det := by
        rw [setup_row hi,(setup_valid good).det]
        dsimp only
        rw [(setup_valid (good.down hi)).det]
        exact (mul_lt_mul_of_pos_right lower (good.down hi).pos).trans_le (value_le good hi x)
      dsimp only
      rw [ite_eq_left (s.can hi same),step_value good hi (fun k hk => pref k (by omega)),
        ite_eq_left bound]
      exact mem
    · intro ha
      rcases ok.busyOr ha with ha|ha
      · rcases Bool.or_eq_true_iff.mp ha with ha|ha
        · exact Or.inl ha
        exact Or.inr ⟨i,hi,ha⟩
      exact Or.inr ha

theorem scan_complete (good : Good g r) (band : Band r x) (s : Sorted g r fixed x)
    (top : Top g r x) (gate : q.test (value g r x) = true)
    (nonneg : 0 ≤ q.a) (pos : 0 < value g r x)
    (free : busy = true → ¬ Hot r x) :
    ∃ a ∈ scan g r q fixed busy, Fits g r x busy a := by
  have h := walk_complete good band s top gate _ (Gate.lower nonneg pos gate (setup g r).det)
    (y := zero) (Nat.zero_add r) (fun _ h => False.elim (by omega))
    (fun hb k _ hk => Bool.eq_false_iff.mpr (fun e => free hb ⟨k,hk,e⟩))
  rw [value_zero] at h
  exact h

end Global27
