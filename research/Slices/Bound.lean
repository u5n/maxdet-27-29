import Slices.Proof

/-!
# No checked bit slice can be the smaller-twin side of an actual pair

For a given checked Gram candidate G, the active prefix, the linked
rows and the isolated suffix are read directly from its packet.
The opposite Gram is arbitrary except that it has a shifted column
class at least as large as that suffix.
-/
namespace Slices
open Exact Exact.Fibre Matrix

namespace Slice
variable {a : Slice} {k : ℕ} {i j : I} {X : Sq 29} {T : SetI 29}

private theorem close_eq {p q r : ℕ} (k : ℕ)
    (hp : q = r) (hq : q &&& p = q) :
    |1 + 4 * (bit p k + 2 * bit q k - 4 * bit r k)| ≤ 5 := by
  subst r
  have e := congrArg (fun n : ℕ => n.testBit k) hq
  simp only [Nat.testBit_and] at e
  simp only [bit]
  cases x : p.testBit k <;> cases y : q.testBit k <;> simp_all

theorem Valid.entry (h : Valid a) (w : a.w ≠ 0) (k : ℕ)
    (hi : i.val < a.f) (lt : j.val < i.val) :
    |1 + 4 * a.coef k i j| ≤ a.w := by
  have e := h.close.resolve_left w _ hi _ lt
  have hy := h.le
  rw [coef,ite_eq_left (show i.val < a.m ∧ j.val < a.m by omega)]
  rcases h.size with bad|⟨u|u|u,_⟩
  · exact (w bad.1).elim
  · simp [Slice.close,u] at e
    rw [e.1.1,e.1.2,e.2,bit_zero,u]
    decide
  · simp [Slice.close,u] at e
    rw [e.1,e.2,u]
    unfold bit
    split <;> decide
  simp [Slice.close,u] at e
  rw [u]
  exact close_eq k e.1 e.2

theorem Valid.off (h : Valid a) (w : a.w ≠ 0) (k : ℕ)
    (hi : i.val < a.f) (hj : j.val < a.f) (ne : i ≠ j) :
    |a.G k i j| ≤ a.w := by
  simp only [G,A,of_apply,ite_eq_right ne,zero_add]
  rcases lt_or_gt_of_ne (show i.val ≠ j.val from fun e => ne (Fin.ext e)) with g|g
  · rw [a.sym];exact h.entry w k hj g
  exact h.entry w k hi g

theorem Valid.exclude (h : Valid a) (hk : k < a.width) (s : Signs X)
    (g : gram X = a.G k) (c : Class (gram Xᵀ) 28 T)
    (big : 29 - a.m ≤ T.card) : False := by
  let F := Finset.Iio (⟨a.f,h.le.trans_lt h.small⟩ : I)
  have size : F.card = a.f := Fin.card_Iio _
  have mem (i : I) (hi : i ∈ F) : i.val < a.f := (show i < (⟨a.f,h.le.trans_lt h.small⟩ : I) from Finset.mem_Iio.mp hi)
  rcases h.size with ⟨w,e⟩|⟨pos,e⟩
  · have fs (i) (hi : i ∈ F) : Forced (shift (gram X) 28) i := by
      rw [g]
      exact h.forced hk w (mem _ hi)
    have b := c.capacity s fs (by decide)
    rw [size] at b
    have t : 28 < (a.f-1)*T.card := e.trans_le (Nat.mul_le_mul_left _ big)
    have p := h.pos
    zify at t
    rw [Nat.cast_sub (by omega : 1 ≤ a.f)] at t
    norm_num at b t
    exact t.not_ge b
  have w : a.w ≠ 0 := by omega
  have rect : Rect (shift (gram X) 28) F := by
    intro i hi j hj
    rw [g]
    exact (h.linked hk w (mem _ hi)).trans (h.linked hk w (mem _ hj)).symm
  have ne : F.Nonempty := Finset.card_pos.mp (by rw [size];exact h.pos)
  have b := c.thin s rect ne a.w (fun i hi j hj ij => by
    rw [g];exact h.off w k (mem _ hi) (mem _ hj) ij)
  rw [size,mul_comm (T.card:ℤ)] at b
  have t : 29+(a.f-1)*a.w < a.f*T.card := e.trans_le (Nat.mul_le_mul_left _ big)
  have p := h.pos
  zify at t
  rw [Nat.cast_sub (by omega : 1 ≤ a.f)] at t
  norm_num at b t
  exact t.not_ge b

end Slice
end Slices
