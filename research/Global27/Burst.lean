import Global27.Quota
import Global27.Explore

/-! # Exhaustive profile growth using nonnegative arithmetic -/
namespace Global27.Packed.Box
open Archive27 (lane)

def best (p : Box) (i : ℕ) := (caps p.g p.r zero i).getLast?

def headMax (p : Box) (i w : ℕ) :=
  match p.best i with
  | none => 39
  | some j => lane p.w w j

def letters (busy : Bool) : List ℕ := if busy then [31,35] else [31,35,27,39]
def extra (t : ℕ) := t==27 || t==39

def burst (p : Box) (lo : ℕ) : ℕ → ℕ → Bool → ℕ → ℕ → ℕ → ℕ → List ℕ
  | 0,_,_,a,w,m,e => if p.finalCheck w m e then [a] else []
  | fuel+1,i,busy,a,w,m,e =>
    (letters busy).flatMap fun t =>
      if t ≤ p.headMax i w then
        let n := p.amount i w m e t
        if p.threshold lo i ≤ n then
          p.burst lo fuel (i+1) (busy || extra t) (a+(t <<< (6*i)))
            (w+(t <<< (p.w*i))) (m+t) (n/p.cost0 i)
        else []
      else []

def call (p : Box) (lo : ℕ) := p.burst lo p.r 0 (used p.g p.r) 0 0 0 27

variable {p : Box} {i fuel lo r : ℕ} {x : Vec} {busy : Bool}

theorem sortedMax (b : Band p.r x) (sort : Sorted p.g p.r zero x)
    (hi : i < p.r) : payload x i ≤ p.headMax i (p.packed x i) := by
  unfold headMax
  cases h : p.best i with
  | none => exact payload_bound b hi
  | some j =>
    have mem : j ∈ caps p.g p.r zero i := List.mem_of_getLast? h
    simp only [caps,List.mem_filter,List.mem_range,Bool.and_eq_true,beq_iff_eq] at mem
    have le := sort j i mem.1 hi mem.2.1 mem.2.2
    have small (k) (hk : k < i) : payload x k < 2^p.w := by
      have t : (2:ℕ)^6 ≤ 2^p.w := Nat.pow_le_pow_right (by decide) (by unfold w;omega)
      have := payload_bound b (hk.trans hi)
      omega
    change payload x i ≤ lane p.w (p.packed x i) j
    rw [packed,Archive27.lane_spread small mem.1]
    unfold payload
    omega

theorem candidateDigit (b : Band r x) (hi : i < r)
    (free : busy = true → exceptional (x i) = false) :
    payload x i ∈ letters busy ∧ extra (payload x i) = exceptional (x i) := by
  rcases b.letters i hi with h|h|h|h <;> cases busy <;>
    simp [payload,h,letters,extra,exceptional] at free ⊢

theorem burst_hit (h : p.ready=true) (g : Good p.g p.r) (b : Band p.r x)
    (s : Sorted p.g p.r zero x) (t : Top p.g p.r x) (high : (lo:ℤ) < value p.g p.r x)
    (len : i+fuel=p.r)
    (free : busy = true → ∀ k, i ≤ k → k < p.r → exceptional (x k) = false) :
    encode x p.r ∈ p.burst lo fuel i busy (encode x i) (p.packed x i)
      (weight (payload x) i) (value p.g i x).toNat := by
  have pos : 0 < value p.g p.r x := by omega
  induction fuel generalizing i busy with
  | zero =>
    obtain rfl : i=p.r := by omega
    rw [burst,ite_eq_left (final_pass h g b pos t)]
    exact List.mem_singleton_self _
  | succ n ih =>
    have hi : i < p.r := by omega
    have paid : 0 < p.cost0 i := by
      have := cost h g hi.le
      have := (g.down hi.le).pos
      omega
    have lower : p.threshold lo i ≤ p.cost0 i*(value p.g (i+1) x).toNat := by
      rw [threshold,mul_comm]
      exact Nat.mul_le_mul_left _ (lowerNat h g high hi)
    have hit := candidateDigit b hi (fun e => free e i le_rfl hi)
    rw [burst,List.mem_flatMap]
    refine ⟨payload x i,hit.1,?_⟩
    dsimp only
    rw [ite_eq_left (sortedMax b s hi),amount_eq h g b pos hi,ite_eq_left lower,
      Nat.mul_div_cancel_left _ paid,hit.2]
    have add : weight (payload x) i+payload x i=weight (payload x) (i+1) := by
      rw [weight,weight,Finset.sum_range_succ]
    rw [add]
    apply ih (by omega)
    intro hb k hk hr
    rcases Bool.or_eq_true_iff.mp hb with hb|hb
    · exact free hb k (by omega) hr
    exact b.unique i k hk hr hb

theorem emitted (h : p.ready=true) (g : Good p.g p.r) (b : Band p.r x)
    (s : Sorted p.g p.r zero x) (t : Top p.g p.r x) {u : ℤ} (l : p.lowOK u = true)
    (large : cut * (mat p.g p.r).det ^ (26-p.r) < value p.g p.r x ^ (27-p.r))
    (pos : 0 < value p.g p.r x) (free : used p.g p.r = true → ¬Hot p.r x) :
    encode x p.r ∈ p.call u.toNat := by
  have lower : (u.toNat:ℤ) < value p.g p.r x := by
    rw [lowOK,decide_eq_true_eq,final_det h g] at l
    rw [Int.toNat_of_nonneg l.1]
    by_contra! e
    exact large.not_ge ((pow_le_pow_left₀ pos.le e _).trans l.2)
  have hit := burst_hit h g b s t lower (Nat.zero_add p.r)
    (fun hb k _ hk => Bool.eq_false_iff.mpr (fun v => free hb ⟨k,hk,v⟩))
  simpa [call,encode,packed,Archive27.spread,weight,value_zero] using hit

end Global27.Packed.Box
