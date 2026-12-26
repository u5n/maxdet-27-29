import Panel25.Coordinates
import Panel25.Rotate

/-!
# Changing the completion basis and locating the exceptional entry
-/
namespace Panel25
open Exact Matrix Panel26
variable {X : Sq 29} {T : SetN 29} {i j k : I} {p q r x : Row}

structure Flip (j l : I) (p x : Row) : Prop where
  fresh : l ≠ j
  equation : ∀ v : Row, x ⬝ᵥ v = p ⬝ᵥ v + x j * v j - 2*p l*v l

theorem Arm.flip (a : Arm j p) (s : Signed x) (h : coeff p x = 13) :
    ∃ l, Flip j l p x := by
  let U := Finset.univ.filter (fun k => x k * p k = -1)
  have e (i : I) : x i * p i = p i * p i - 2 * (if x i*p i = -1 then (1:ℤ) else 0) := by
    by_cases k : i=j
    · subst i;simp [a.zero]
    rcases a.signs i k with u|u <;> rcases s i with v|v <;> rw [u,v] <;> decide
  have d : x ⬝ᵥ p = p ⬝ᵥ p - 2*(U.card:ℤ) := by
    rw [dotProduct,dotProduct,Finset.sum_congr rfl (fun i _ => e i)]
    simp only [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.sum_filter,
      Finset.sum_const,nsmul_eq_mul,mul_one,U]
  rw [← a.two s,h,a.norm] at d
  obtain ⟨l,hl⟩ := Finset.card_eq_one.mp (show U.card = 1 by omega)
  have desc (i : I) : x i * p i = -1 ↔ i = l := by
    have z : i ∈ U ↔ i ∈ ({l} : SetN 29) := by rw [hl]
    simpa [U] using z
  have ne : l ≠ j := by
    intro t
    have b := (desc l).mpr rfl
    rw [t,a.zero,mul_zero] at b
    contradiction
  refine ⟨l,ne,?_⟩
  intro v
  have entry (i : I) : x i * v i = p i * v i +
      (if i=j then x j * v j else 0) - (if i=l then 2*p l*v l else 0) := by
    by_cases k : i=j
    · subst i;simp [a.zero,ne.symm]
    by_cases t : i=l
    · subst i
      have z := (desc l).mpr rfl
      rw [ite_eq_right k,ite_eq_left rfl]
      have xk : x l = -p l := by
        rcases a.signs l ne with u|u <;> rw [u] at z ⊢ <;> linarith
      rw [xk]
      ring
    have z := mt (desc i).mp t
    have k' : x i = p i := by
      rcases a.signs i k with u|u <;> rcases s i with w|w <;> rw [u,w] at z ⊢ <;>
        omega
    simp [k,t,k']
  rw [dotProduct,dotProduct,Finset.sum_congr rfl (fun i _ => entry i)]
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,
    Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte]

namespace Finish
variable (f : Finish X T j p q r)
include f

theorem exchange : Finish X T j q p r :=
  ⟨f.sq,f.sp,f.sr,f.zq,f.zp,f.zr,f.xq,f.xp,f.xr,f.qq,f.pp,f.rr,
   (dotProduct_comm _ _).trans f.pq,f.qr,f.pr⟩

theorem swap : Finish X T j p r q :=
  ⟨f.sp,f.sr,f.sq,f.zp,f.zr,f.zq,f.xp,f.xr,f.xq,f.pp,f.rr,f.qq,
    f.pr,f.pq,(dotProduct_comm _ _).trans f.qr⟩

theorem neg : Finish X T j (-p) q r :=
  ⟨f.ap.neg.signs,f.sq,f.sr,f.ap.neg.zero,f.zq,f.zr,
    fun i hi => by rw [dotProduct_neg,f.xp i hi,neg_zero],
    f.xq,f.xr,f.ap.neg.norm,f.qq,f.rr,by rw [neg_dotProduct,f.pq,neg_zero],
    by rw [neg_dotProduct,f.pr,neg_zero],f.qr⟩

theorem flip (s : Signed x) :
    proj X T j (-p) q r x = (proj X T j p q r x).flip := by
  simp only [proj,V.flip,f.ap.neg_left s]

end Finish

end Panel25
