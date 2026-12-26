import Global27.Projection

/-! # Packed exhaustive growth with a checked integer threshold -/
namespace Global27.Packed.Box

def lowOK (p : Box) (lo : ℤ) :=
  decide (0 ≤ lo ∧ lo^(27-p.r) ≤ cut*p.det^(26-p.r))

def walk (p : Box) (lo : ℤ) : ℕ → ℕ → Bool → ℕ → ℤ → ℤ → List ℕ
  | 0,_,_,a,w,e => if p.top w e then [a] else []
  | fuel+1,i,busy,a,w,e =>
    (digits busy).flatMap fun t =>
      if can p.g p.r zero i (v a) t then
        let y := p.add w t i
        let h := p.step i y e
        if lo * p.d (i+1) < h*p.det then
          walk p lo fuel (i+1) (busy || exceptional t) (letter a t i) y h
        else []
      else []

def visit (p : Box) (lo : ℤ) := p.walk lo p.r 0 (used p.g p.r) 0 0 27

variable {p : Box} {x : Vec} {i fuel : ℕ} {busy : Bool} {lo : ℤ}

theorem walk_hit (h : p.ready=true) (g : Good p.g p.r) (b : Band p.r x)
    (s : Sorted p.g p.r zero x) (t : Top p.g p.r x) (lower : lo < value p.g p.r x)
    (len : i+fuel=p.r)
    (free : busy = true → ∀ k, i ≤ k → k < p.r → exceptional (x k) = false) :
    encode x p.r ∈ p.walk lo fuel i busy (encode x i) (poly p.w i x) (value p.g i x) := by
  induction fuel generalizing busy i with
  | zero =>
    obtain rfl : i=p.r := by omega
    rw [walk,ite_eq_left (diagonal h g b t)]
    exact List.mem_singleton_self _
  | succ n ih =>
    have hi : i < p.r := by omega
    rw [walk,List.mem_flatMap]
    refine ⟨x i,digit_mem (b.letters i hi) (fun hb => free hb i le_rfl hi),?_⟩
    have test : lo * p.d (i+1) < value p.g (i+1) x * p.det := by
      rw [determinant h g hi,final_det h g]
      exact (mul_lt_mul_of_pos_right lower (g.down hi).pos).trans_le (value_le g hi x)
    dsimp only
    rw [ite_eq_left (s.can hi (fun _ hk => encoded b hi.le hk)),next_add,
      advance h g b hi,ite_eq_left test,next_letter]
    apply ih (by omega)
    intro hb k hk hr
    rcases Bool.or_eq_true_iff.mp hb with hb|hb
    · exact free hb k (by omega) hr
    exact b.unique i k hk hr hb

theorem hit (h : p.ready=true) (g : Good p.g p.r) (b : Band p.r x)
    (s : Sorted p.g p.r zero x) (t : Top p.g p.r x) (l : p.lowOK lo = true)
    (large : cut * (mat p.g p.r).det ^ (26-p.r) < value p.g p.r x ^ (27-p.r))
    (pos : 0 < value p.g p.r x) (free : used p.g p.r = true → ¬Hot p.r x) :
    encode x p.r ∈ p.visit lo := by
  have lower : lo < value p.g p.r x := by
    rw [lowOK,decide_eq_true_eq,final_det h g] at l
    by_contra! e
    exact large.not_ge ((pow_le_pow_left₀ pos.le e _).trans l.2)
  have hit := walk_hit h g b s t lower (Nat.zero_add p.r)
    (fun hb k _ hk => Bool.eq_false_iff.mpr (fun v => free hb ⟨k,hk,v⟩))
  simpa [visit,encode,Archive27.spread,poly,value_zero] using hit

end Global27.Packed.Box
