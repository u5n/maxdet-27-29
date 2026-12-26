import Panel26.Directions
import Panel26.Constant

/-!
# The three small parameter tuples

A saturated coordinate of an affine solution gives a constant column
and is already covered by the analytic argument. In its absence the
two positive factors of the anchor number are at least two.
-/

namespace Panel26.Anchor

open Exact Matrix Finset
variable {X : Sq 29} {T : SetN 29} {i : I}

def Short (X : Sq 29) (T : SetN 29) := ∀ i, |b X T i| ≤ 12

theorem positive_column (h : Data X T) (e : b X T i = 13) :
    ∀ j ∈ T, X j i = 1 := by
  have z : ∑ j ∈ T, (1-X j i) = 0 := by
    rw [sum_sub_distrib,← Exact.Panel.col,← h.two_b,e,sum_const,h.size]
    decide
  have pos (j : I) (_ : j ∈ T) : 0 ≤ 1 - X j i := by
    rcases h.signs j i with a|a <;> omega
  intro j hj
  have t := Finset.single_le_sum pos hj
  rw [z] at t
  rcases h.signs j i with a|a <;> omega

theorem short_or_bound (h : Data X T) :
    Short X T ∨ X.det.natAbs ≤ 2^28 * (316*7^12) := by
  by_cases f : Short X T
  · exact .inl f
  right
  unfold Short at f
  push Not at f
  obtain ⟨i,v⟩ := f
  have w := h.bound i
  by_cases t : b X T i = 13
  · exact constant h.signs h.size h.plain (positive_column h t)
  rw [abs_le] at w
  have n : b X T i = -13 := by
    rcases le_total 0 (b X T i) with e|e
    · rw [abs_of_nonneg e] at v;omega
    rw [abs_of_nonpos e] at v;omega
  have g : gram (-X) = gram X := by simp [gram]
  have d : Data (-X) T := by
    refine ⟨fun i j => ?_,h.size,by rw [g];exact h.plain⟩
    rcases h.signs i j with u|u <;> simp [u]
  have b' : b (-X) T i = 13 := by
    have e := d.two_b i
    have a : Exact.Panel.col (-X) T i = -Exact.Panel.col X T i := by
      simp [Exact.Panel.col]
    rw [a,← h.two_b,n] at e
    omega
  have u := constant d.signs d.size d.plain (positive_column d b')
  simpa [Matrix.det_neg] using u

namespace Frame

variable {F : Frame X T} {r s : ℤ} {H K : Row}

theorem Axis.strict (a : Axis F r K) (nf : Short X T) (j : I) : |K j| < r := by
  have q : ∑ i, (K i)^2 = r^2 := by simpa only [dotProduct,sq] using a.norm
  have p (i : I) (_ : i ∈ Finset.univ) : 0 ≤ (K i)^2 := sq_nonneg _
  have e := Finset.single_le_sum p (Finset.mem_univ j)
  rw [q] at e
  have le := (sq_le_sq₀ (abs_nonneg (K j)) a.pos.le).mp (by rwa [sq_abs])
  apply lt_of_le_of_ne le
  intro eq
  have vanish (i : I) (n : i ≠ j) : K i = 0 := by
    have u := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ ({i,j} : Finset I)) (f:=fun i => K i^2) (fun i _ _ => sq_nonneg _)
    rw [Finset.sum_pair n,q,← eq,sq_abs] at u
    nlinarith only [u,sq_nonneg (K i)]
  have id := a.bK
  rw [dotProduct,Finset.sum_eq_single j (fun i _ ne => by rw [vanish i ne,zero_mul])
    (by simp)] at id
  have bound := mul_le_mul_of_nonneg_left (nf j) a.pos.le
  have abs := congrArg (fun x : ℤ => |x|) id
  simp only [abs_mul,eq,abs_of_pos a.pos,abs_of_pos (by decide : 0 < (13:ℤ))] at abs
  linarith only [bound,abs,a.pos]

theorem Axis.two (a : Axis F r K) (nf : Short X T) : 2 ≤ r := by
  by_contra h
  have z (i) : K i = 0 := by have := abs_lt.mp (a.strict nf i);omega
  have e := a.norm
  simp only [dotProduct,z,mul_zero,sum_const_zero] at e
  nlinarith only [e,a.pos]

theorem options (h : Split F r s H K) (nf : Short X T) (rs : r ≤ s) :
    (F.a=2 ∧ F.c=1 ∧ r=2 ∧ s=4) ∨
    (F.a=0 ∧ F.c=3 ∧ r=3 ∧ s=3) ∨
    (F.a=2 ∧ F.c=3 ∧ r=2 ∧ s=5) := by
  have lower := h.second.two nf
  have hi : r ≤ 3 := by
    have top : F.m ≤ 13 := by have := F.range;omega
    nlinarith only [h.mul,lower,rs,top]
  have e := F.scale
  rw [h.mul] at e
  rcases F.small with a|a|a <;> rcases F.odd with c|c <;>
    rcases (show r=2 ∨ r=3 by omega) with u|u <;> rw [a,c,u] at e <;> omega

theorem Split.nonneg (h : Split F r s H K) (i : I) : 0 ≤ H i*K i := by
  nlinarith only [h.localEq i,sq_nonneg (F.p i),sq_nonneg (F.q i)]

theorem Split.sumHK (h : Split F r s H K) : ∑ i, H i*K i = r*s-7 := by
  have eq := Finset.sum_congr (s₁:=Finset.univ) rfl (fun i _ => h.localEq i)
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    sq,mul_assoc (4:ℤ),← mul_sum] at eq
  change F.p ⬝ᵥ F.p + F.q ⬝ᵥ F.q = _ at eq
  rw [F.pp,F.qq] at eq
  norm_num at eq
  linarith only [eq,F.scale,h.mul]

theorem Split.cap (h : Split F r s H K) (i : I) : H i*K i ≤ r*s-7 := by
  rw [← h.sumHK]
  exact Finset.single_le_sum (fun j _ => h.nonneg j) (Finset.mem_univ i)

theorem Split.entry (h : Split F r s H K) (i : I) :
    b X T i = F.a*F.p i + F.c*F.q i + 2*r*H i + 2*s*K i := by
  have e := F.two_d i
  rw [h.sum] at e
  linear_combination -e

#print axioms options
end Frame
end Panel26.Anchor
