import Order27.BalancePair

/-! # All maximizing full-order partitions are balanced

An indifferent transfer would force all the remaining parts to be equal
to the larger part. Merging the original pair and applying the same
criterion once more would force the smaller part to be one. The integer
equation for the full size rules this out. -/
namespace Order27.Balance
variable {h a b c : ℕ} {L : List ℕ}

def Balanced (L : List ℕ) := ∀ a ∈ L, ∀ b ∈ L, a ≤ b+1

theorem tied_rest (hh : 0 < h) (hb : 0 < b) (ab : b+2 ≤ a)
    (p : Top h (a::b::c::L)) (hc : 0 < c) : c = a := by
  have tie := (p.merge_test hh (by omega) hb).antisymm (p.transfer_test hh ab)
  have q : Top h (b::c::a::L) :=
    (p.perm (List.Perm.swap b a _)).perm ((List.Perm.swap c a _).cons b)
  have v := q.merge_test hh hb hc
  rw [total_cons] at tie v
  have ac := (load_le (a:=a) (b:=c) hh).mp (by linarith only [tie,v])
  have r := (q.perm (List.Perm.swap c b _)).transfer_test hh (by omega)
  rw [total_cons] at r
  exact ((load_le hh).mp (by linarith only [tie,r] : load h c ≤ load h a)).antisymm ac

theorem equal_sum (h : ℕ) (all : ∀ c ∈ L, c = a) :
    total h L = (L.sum:ℚ)/(h+a:ℚ) ∧ a ∣ L.sum := by
  induction L with
  | nil => simp [total]
  | cons c L ih =>
    have e := all c (.head _)
    subst c
    obtain ⟨t,d⟩ := ih (fun r hr => all r (.tail _ hr))
    rw [total_cons,t,load,List.sum_cons,Nat.cast_add,add_div]
    exact ⟨rfl,dvd_add dvd_rfl d⟩

theorem Top.no_gap (p : Top h (a::b::L)) (hh : 0 < h) (v : Positive (a::b::L))
    (size : (a::b::L).sum = 4*h+3) : a ≤ b+1 := by
  by_contra! g
  have ab : b+2 ≤ a := by omega
  have hb := v.tail.head
  have tie := (p.merge_test hh v.head hb).antisymm (p.transfer_test hh ab)
  have all (c) (hc : c ∈ L) : c = a := by
    have e := (List.perm_cons_erase hc).cons b |>.cons a
    exact tied_rest hh hb ab (p.perm e) (v.tail.tail c hc)
  obtain ⟨t,d⟩ := equal_sum h all
  have eq : L.sum = 2*(h+a) := by
    rw [tie,eq_div_iff (by positivity)] at t
    exact_mod_cast t.symm
  have one : b = 1 := by
    have m := p.merge_tie hh tie
    cases L with
    | nil => simp [total] at tie
    | cons c L =>
      have e := all c (.head _)
      subst c
      rw [total_cons] at tie
      by_contra n
      have r := m.transfer_test hh (by omega)
      linarith only [r,tie,load_pos hh v.head]
  simp only [List.sum_cons] at size
  have j := Nat.dvd_sub (dvd_mul_left a 5) d
  rw [show 5*a-L.sum = 2 by omega] at j
  have := Nat.le_of_dvd (by decide : 0 < 2) j
  omega

theorem Top.balanced (p : Top h L) (hh : 0 < h) (pos : Positive L)
    (size : L.sum = 4*h+3) : Balanced L := by
  intro a ha b hb
  have e := List.perm_cons_erase ha
  rcases List.mem_cons.mp (e.mem_iff.mp hb) with t|t
  · omega
  have f := e.trans ((List.perm_cons_erase t).cons a)
  exact (p.perm f).no_gap hh (pos.perm f) (f.sum_eq.symm.trans size)

end Order27.Balance
