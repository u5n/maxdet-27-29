import Panel26.Hull.Core
import Panel26.Hull.Family
import Panel26.Volume

/-!
# Support functions for determinants of three projected rows

A bound on one linear functional propagates from the listed candidates
to every endpoint via rational combinations. An endpoint can be chosen
to attain the support function up to an overall sign. Apply this reduction
to the first two arguments and evaluate the third support exactly.
-/
namespace Panel26.Hull

open Exact Matrix
variable {P Q R : Row} {L : List Cell} {V : List Vec} {M : List Mix} {N : ℤ}

def project (P Q R x : Row) : Vec := ⟨x ⬝ᵥ P,x ⬝ᵥ Q,x ⬝ᵥ R⟩

theorem project_triple (P Q R x y z : Row) :
    triple P Q R x y z =
      dot (cross (project P Q R y) (project P Q R z)) (project P Q R x) := by
  simp only [triple,minor,dot,cross,project]
  ring

private theorem cyclic (u v w : Vec) :
    dot (cross u v) w = dot (cross v w) u := by
  simp only [dot,cross]
  ring

private theorem absInt (a : ℤ) : Int.ofNat a.natAbs = |a| := Int.natCast_natAbs _

private theorem support_step (d : Vec) (e : Cell) (L : List Cell) :
    support d (e :: L) = e.count * |d.x*e.a + d.y*e.b + d.z*e.c| + support d L := by
  simp only [support,total,absInt]

private theorem support_neg (d : Vec) (L : List Cell) :
    support (scale (-1) d) L = support d L := by
  induction L with
  | nil => rfl
  | cons e t ih =>
      rw [support_step,support_step d,ih]
      simp only [scale]
      rw [show (-1*d.x)*e.a + (-1*d.y)*e.b + (-1*d.z)*e.c =
          -(d.x*e.a + d.y*e.b + d.z*e.c) by ring,abs_neg]

private theorem support_cross (u v : Vec) (L : List Cell) :
    support (cross u v) L = support (cross v u) L := by
  have h : cross u v = scale (-1) (cross v u) := by
    simp only [cross,scale]
    congr 1 <;> ring
  rw [h,support_neg]

private theorem support_self (u : Vec) (L : List Cell) : support (cross u u) L = 0 := by
  induction L with
  | nil => rfl
  | cons e t ih => rw [support_step,ih]; simp [cross,mul_comm]

theorem Profile.support_le (h : Profile P Q R L) (x : Row) (sx : ∀ i, PM (x i)) (d : Vec) :
    |dot d (project P Q R x)| ≤ support d L := by
  unfold support
  rw [← h]
  · simp only [dot,project,dotProduct,Finset.mul_sum,← Finset.sum_add_distrib,absInt]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro i _
    rcases sx i with v|v
    · simp [v]
    rw [v, show d.x*(-1*P i) + d.y*(-1*Q i) + d.z*(-1*R i) =
        -(d.x*P i + d.y*Q i + d.z*R i) by ring,abs_neg]
  intro a b c
  rw [show d.x*(-a) + d.y*(-b) + d.z*(-c) = -(d.x*a + d.y*b + d.z*c) by ring]
  simp only [absInt,abs_neg]

private theorem attain (d : Vec) (L : List Cell) (a : Vec) :
    ∃ u ∈ grow L a, dot d a + support d L = dot d u := by
  induction L generalizing a with
  | nil =>
      refine ⟨a,List.mem_singleton_self _,?_⟩
      change dot d a + 0 = dot d a
      rw [add_zero]
  | cons e t ih =>
      rw [support_step]
      by_cases h : 0 ≤ d.x*e.a + d.y*e.b + d.z*e.c
      · obtain ⟨u,hu,eq⟩ := ih (plus a (segment e))
        refine ⟨u,List.mem_append.mpr (Or.inl hu),?_⟩
        rw [← eq,abs_of_nonneg h]
        simp only [dot,plus,segment]
        ring
      obtain ⟨u,hu,eq⟩ := ih (minus a (segment e))
      refine ⟨u,List.mem_append.mpr (Or.inr hu),?_⟩
      rw [← eq,abs_of_neg (lt_of_not_ge h)]
      simp only [dot,minus,segment]
      ring

private theorem endpoint (d : Vec) (L : List Cell) :
    ∃ u ∈ endpoints L, support d L ≤ |dot d u| := by
  cases L with
  | nil =>
      refine ⟨zero,List.mem_singleton_self _,?_⟩
      exact abs_nonneg _
  | cons e t =>
      rw [support_step]
      by_cases h : 0 ≤ d.x*e.a + d.y*e.b + d.z*e.c
      · obtain ⟨u,hu,eq⟩ := attain d t (segment e)
        refine ⟨u,hu,le_trans ?_ (le_abs_self _)⟩
        rw [← eq,abs_of_nonneg h]
        simp only [dot,segment]
        exact le_of_eq (by ring)
      obtain ⟨u,hu,eq⟩ := attain (scale (-1) d) t (segment e)
      rw [support_neg] at eq
      refine ⟨u,hu,le_trans ?_ (neg_le_abs _)⟩
      rw [abs_of_neg (lt_of_not_ge h)]
      simp only [dot,segment,scale] at eq ⊢
      linarith only [eq]

private theorem auxPick (pos : 0 ≤ N) (d : Vec) (b : ∀ u ∈ V, |dot d u| ≤ N)
    (i : ℕ) : |dot d (pick V i)| ≤ N := by
  unfold pick
  cases h : V[i]? with
  | none => simpa [dot,zero] using pos
  | some x => exact b x (List.mem_of_getElem? h)

private theorem eq_of_check {v w : Vec} (h : checkEq v w = true) : v = w := by
  cases v
  cases w
  simpa [checkEq,and_assoc] using h

private theorem scaled (d : Vec) (a : ℤ) (v : Vec) :
    dot d (scale a v) = a * dot d v := by
  simp only [dot,scale]
  ring

private theorem linear (d v w : Vec) :
    dot d (plus v w) = dot d v + dot d w := by
  simp only [dot,plus]
  ring

private theorem mix_le (pos : 0 ≤ N) (d : Vec) (b : ∀ u ∈ V, |dot d u| ≤ N)
    {u : Vec} {m : Mix} (ok : m.ok V u = true) : |dot d u| ≤ N := by
  simp only [Mix.ok,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨pd,norm⟩,eq⟩ := ok
  have t : |m.a| + |m.b| + |m.c| ≤ m.denom := by
    have h : ((m.a.natAbs + m.b.natAbs + m.c.natAbs : ℕ) : ℤ) ≤ (m.denom.natAbs : ℤ) :=
      Int.ofNat_le.mpr norm
    simp only [Nat.cast_add,Int.natCast_natAbs,abs_of_pos pd] at h
    exact h
  have eq' := congrArg (dot d) (eq_of_check eq)
  simp only [linear,scaled] at eq'
  have step (a : ℤ) (i : ℕ) : |a * dot d (pick V i)| ≤ |a| * N := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (auxPick pos d b i) (abs_nonneg _)
  apply le_of_mul_le_mul_left _ pd
  calc
    m.denom * |dot d u| = |m.denom * dot d u| := by rw [abs_mul,abs_of_pos pd]
    _ ≤ (|m.a| + |m.b| + |m.c|) * N := by
      rw [eq',add_mul,add_mul]
      exact (abs_add_le _ _).trans (add_le_add
        ((abs_add_le _ _).trans (add_le_add (step _ _) (step _ _))) (step _ _))
    _ ≤ m.denom * N := mul_le_mul_of_nonneg_right t pos

private theorem covers_le (pos : 0 ≤ N) (d : Vec) (b : ∀ v ∈ V, |dot d v| ≤ N)
    {E : List Vec} (ok : covers V E M = true) : ∀ u ∈ E, |dot d u| ≤ N := by
  induction E generalizing M with
  | nil => simp
  | cons u E ih =>
      cases M with
      | nil => simp [covers] at ok
      | cons m M =>
          rw [covers,Bool.and_eq_true] at ok
          intro w hw
          rcases List.mem_cons.mp hw with rfl|hw
          · exact mix_le pos d b ok.1
          exact ih ok.2 _ hw

private theorem pairs_le (pos : 0 ≤ N) (ok : pairs L N V = true) :
    ∀ u ∈ V, ∀ v ∈ V, support (cross u v) L ≤ N := by
  induction V with
  | nil => simp
  | cons w t ih =>
      rw [pairs,Bool.and_eq_true,List.all_eq_true] at ok
      intro u hu v hv
      rcases List.mem_cons.mp hu with rfl|hu' <;> rcases List.mem_cons.mp hv with rfl|hv'
      · rw [support_self]; exact pos
      · exact of_decide_eq_true (ok.1 _ hv')
      · rw [support_cross]; exact of_decide_eq_true (ok.1 _ hu')
      exact ih ok.2 _ hu' _ hv'

theorem from_certificate {r : ℤ} (prof : Profile P Q R L) (cert : Certified L r)
    (x y z : Row) (sx : ∀ i, PM (x i)) (sy : ∀ i, PM (y i)) (sz : ∀ i, PM (z i)) :
    |triple P Q R x y z| ≤ 315*224*r^3 := by
  obtain ⟨U,B,ok⟩ := cert
  simp only [verified,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨pos,coverage⟩,pairs⟩ := ok
  have move (d : Vec) (w : Row) (sw : ∀ i, PM (w i))
      (b : ∀ u ∈ U, |dot d u| ≤ 315*224*r^3) :
      |dot d (project P Q R w)| ≤ 315*224*r^3 := by
    obtain ⟨u,hu,step⟩ := endpoint d L
    exact (prof.support_le w sw d).trans (step.trans (covers_le pos d b coverage u hu))
  rw [project_triple]
  apply move _ _ sx
  intro u hu
  rw [cyclic]
  apply move _ _ sy
  intro v hv
  rw [cyclic]
  exact (prof.support_le _ sz _).trans (pairs_le pos pairs u hu v hv)

#print axioms from_certificate

end Panel26.Hull
