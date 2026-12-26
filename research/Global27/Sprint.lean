import Global27.Word

/-! # Four directly dispatched branches per partial column -/
namespace Global27.Packed.Box

def sprint (p : Box) (lo : ℕ) : ℕ → ℕ → Bool → ℕ → ℕ → ℕ → ℕ → List ℕ
  | 0,_,_,a,w,m,e => if p.finalCheck w m e then [a] else []
  | fuel+1,i,busy,a,w,m,e =>
    let l := p.cap i w
    let option (t : ℕ) (q : Bool) :=
      if t ≤ l then
        let n := p.amount i w m e t
        if p.threshold lo i ≤ n then
          p.sprint lo fuel (i+1) q (a+(t <<< (6*i))) (w+(t <<< (p.w*i))) (m+t) (n/p.cost0 i)
        else []
      else []
    option 31 busy ++ option 35 busy ++ if busy then [] else option 27 true ++ option 39 true

def entriesFrom (p : Box) (lo : ℕ) := p.sprint lo p.r 0 p.unusual 0 0 0 27

variable {p : Box} {i fuel lo a w m e t k : ℕ} {x : Vec} {busy : Bool}

theorem among (o : ℕ → Bool → List ℕ) (mem : t ∈ letters busy)
    (h : k ∈ o t (busy || extra t)) : k ∈ o 31 busy ++ o 35 busy ++
      (if busy then [] else o 27 true ++ o 39 true) := by
  cases busy <;> simp only [letters,Bool.false_eq_true,ite_false,ite_true,
    List.mem_cons,List.not_mem_nil,or_false,List.mem_append] at mem ⊢
  · rcases mem with rfl|rfl|rfl|rfl
    · exact .inl (.inl h)
    · exact .inl (.inr h)
    · exact .inr (.inl h)
    exact .inr (.inr h)
  rcases mem with rfl|rfl
  · exact .inl h
  exact .inr h

theorem sprint_next (mem : t ∈ letters busy) (cap : t ≤ p.cap i w)
    (test : p.threshold lo i ≤ p.amount i w m e t)
    (h : k ∈ p.sprint lo fuel (i+1) (busy || extra t) (a+(t <<< (6*i)))
      (w+(t <<< (p.w*i))) (m+t) (p.amount i w m e t / p.cost0 i)) :
    k ∈ p.sprint lo (fuel+1) i busy a w m e := by
  rw [sprint]
  dsimp only
  refine among (fun u v => if u ≤ p.cap i w then
    if p.threshold lo i ≤ p.amount i w m e u then
      p.sprint lo fuel (i+1) v (a+(u <<< (6*i)))
        (w+(u <<< (p.w*i))) (m+u) (p.amount i w m e u / p.cost0 i)
    else [] else []) mem ?_
  rwa [ite_eq_left cap,ite_eq_left test]

theorem sprint_hit (h : p.ready=true) (g : Good p.g p.r) (b : Band p.r x)
    (s : Sorted p.g p.r zero x) (t : Top p.g p.r x) (high : (lo:ℤ) < value p.g p.r x)
    (len : i+fuel=p.r)
    (free : busy = true → ∀ k, i ≤ k → k < p.r → exceptional (x k) = false) :
    encode x p.r ∈ p.sprint lo fuel i busy (encode x i) (p.packed x i)
      (weight (payload x) i) (value p.g i x).toNat := by
  have pos : 0 < value p.g p.r x := by omega
  induction fuel generalizing i busy with
  | zero =>
    obtain rfl : i=p.r := by omega
    rw [sprint,ite_eq_left (final_pass h g b pos t)]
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
    apply sprint_next hit.1 (under_cap b s hi)
    · rwa [amount_eq h g b pos hi]
    rw [amount_eq h g b pos hi,Nat.mul_div_cancel_left _ paid,hit.2]
    have add : weight (payload x) i+payload x i=weight (payload x) (i+1) := by
      rw [weight,weight,Finset.sum_range_succ]
    rw [add]
    apply ih (by omega)
    intro hb k hk hr
    rcases Bool.or_eq_true_iff.mp hb with hb|hb
    · exact free hb k (by omega) hr
    exact b.unique i k hk hr hb

theorem includedFrom (h : p.ready=true) (g : Good p.g p.r) (b : Band p.r x)
    (s : Sorted p.g p.r zero x) (t : Top p.g p.r x) {u : ℤ} (l : p.lowOK u = true)
    (large : cut * (mat p.g p.r).det ^ (26-p.r) < value p.g p.r x ^ (27-p.r))
    (pos : 0 < value p.g p.r x) (free : used p.g p.r = true → ¬Hot p.r x) :
    encode x p.r ∈ p.entriesFrom u.toNat := by
  have lower : (u.toNat:ℤ) < value p.g p.r x := by
    rw [lowOK,decide_eq_true_eq,final_det h g] at l
    rw [Int.toNat_of_nonneg l.1]
    by_contra! e
    exact large.not_ge ((pow_le_pow_left₀ pos.le e _).trans l.2)
  have hit := sprint_hit h g b s t lower (Nat.zero_add p.r)
    (fun hb k _ hk => Bool.eq_false_iff.mpr (fun v => free hb ⟨k,hk,v⟩))
  simpa [entriesFrom,correct_unusual,encode,packed,Archive27.spread,weight,value_zero] using hit

end Global27.Packed.Box
