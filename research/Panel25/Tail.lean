import Panel25.Parseval
import Panel25.Costs
import Panel25.Cells

/-!
# A large projected row is one flip away from a missing sign row
-/
namespace Panel25
open Exact Matrix Panel26
variable {X : Sq 29} {T : SetN 29} {i j k : I} {p q r x : Row}

structure Tail (X : Sq 29) (T : SetN 29) (x : Row) : Prop where
  signed : Signed x
  broken : ∃ i ∈ T, ¬PM (X i ⬝ᵥ x)

theorem Tail.neg (t : Tail X T x) : Tail X T (-x) := by
  obtain ⟨i,hi,e⟩ := t.broken
  refine ⟨t.signed.neg,i,hi,?_⟩
  rw [dotProduct_neg]
  unfold PM at e ⊢
  omega

theorem Full.height_neg (h : Full X T j) (s : Signed x) :
    height X T j (-x) = -height X T j x := by
  have k (i : I) : z X j (-x) i = -z X j x i := (h.arm i).neg_right s
  simp only [height,k,Finset.sum_neg_distrib,Pi.neg_apply]
  ring

theorem Full.height_le (_h : Full X T j) (s : Signed x) :
    height X T j x ≤ 28 + 2 * ∑ i ∈ T, z X j x i := by
  have e := s j
  unfold PM at e
  unfold height
  omega

namespace Finish
variable (f : Finish X T j p q r)
include f

theorem costs (h : Full X T j) (s : Signed x) :
    Box.Costs T (z X j x) (coeff p x) (Box.energy (coeff p x) (coeff q x) (coeff r x)) :=
  ⟨h.size,f.energy h s,fun _ hi => f.parity h s hi⟩

theorem allowed (h : Full X T j) (s : Signed x) :
    Box.allowed (coeff p x) (coeff q x) (coeff r x) = true :=
  decide_eq_true ⟨f.ap.parity f.aq s f.pq,f.aq.parity f.ar s f.qr,
    f.ap.joint f.aq s f.pq,f.ap.joint f.ar s f.pr,f.aq.joint f.ar s f.qr,(f.costs h s).low⟩

theorem small (h : Full X T j) (t : Tail X T x) :
    Box.small (coeff p x) (coeff q x) (coeff r x) = true := by
  obtain ⟨i,hi,br⟩ := t.broken
  have den := h.two_z t.signed hi
  have u : z X j x i ≠ 0 := by
    intro eq
    have b : X i ⬝ᵥ x = x j := by omega
    exact br (b.symm ▸ t.signed j)
  have pos := mul_self_pos.mpr u
  have le := Finset.single_le_sum (f:=fun i => z X j x i * z X j x i)
    (fun i _ => mul_self_nonneg _) hi
  rw [f.energy h t.signed,Box.energy] at le
  have bound (a : ℤ) (ha : a*a < 196) : a.natAbs < 14 := by
    by_contra ne
    rcases (show a ≤ -14 ∨ 14 ≤ a by omega) with e|e <;> nlinarith
  apply decide_eq_true
  have hp := mul_self_nonneg (coeff p x)
  have hq := mul_self_nonneg (coeff q x)
  have hr := mul_self_nonneg (coeff r x)
  exact ⟨bound _ (by omega), bound _ (by omega), bound _ (by omega)⟩

theorem neg_proj (h : Full X T j) (s : Signed x) :
    proj X T j p q r (-x) = (proj X T j p q r x).neg := by
  simp only [proj,V.neg,f.ap.neg_right s,f.aq.neg_right s,f.ar.neg_right s,h.height_neg s]

theorem near (h : Full X T j) (t : Tail X T x)
    (big : 39326 < (proj X T j p q r x).N) :
    (coeff p x).natAbs = 13 ∨ (coeff q x).natAbs = 13 ∨ (coeff r x).natAbs = 13 := by
  have k := of_decide_eq_true (Box.checked (f.allowed h t.signed) (f.small h t)).1
  apply k.resolve_left
  have up := (f.costs h t.signed).global (h.height_le t.signed)
  have lo := (f.costs h t.signed.neg).global (h.height_le t.signed.neg)
  rw [h.height_neg t.signed,f.ap.neg_right t.signed,f.aq.neg_right t.signed,
    f.ar.neg_right t.signed,show (-coeff p x)%2 = coeff p x%2 by omega,
    show Box.energy (-coeff p x) (-coeff q x) (-coeff r x) =
      Box.energy (coeff p x) (coeff q x) (coeff r x) by unfold Box.energy;ring] at lo
  have b := mul_nonneg (sub_nonneg.mpr up) (sub_nonneg.mpr lo)
  simp only [proj,V.N,V.ip] at big ⊢
  intro a
  linarith only [b,big,a]

end Finish
end Panel25
