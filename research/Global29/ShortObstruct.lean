import Global29.ShortLeaf
import Global29.ShortPhase

/-!
# A distance obstruction over the integral odd lattice

Once relative signs are chosen, the certificate supplies an old vector b,
a final coefficient q and an even multiplier c. Every coordinate of the
resulting vector is odd and divisible by the full product m. Its squared
length therefore cannot be strictly less than 29 m².
-/
namespace Global29.Short.Ambient
open Matrix Exact Upper29
set_option maxHeartbeats 1200000

variable {A : Sq 27} {x : Vec 27} {D E N m t p q r : ℕ} {s : ℤ}

def lift (H : Ambient A x D E N) (t : ℕ) : V := H.Yᵀ *ᵥ base t + newC t • H.z

theorem lift_length (H : Ambient A x D E N) (t : ℕ) :
    H.lift t ⬝ᵥ H.lift t = energy A x (base t) (newC t) := by
  have old : H.Y *ᵥ H.lift t = A *ᵥ base t + newC t • x := by
    rw [lift,mulVec_add,mulVec_mulVec,H.ag,mulVec_smul,H.xg]
  have new : H.z ⬝ᵥ H.lift t = base t ⬝ᵥ x + 29*newC t := by
    rw [lift,dotProduct_add,dotProduct_mulVec,vecMul_transpose,H.xg,
      dotProduct_smul,H.zg,smul_eq_mul,mul_comm (newC t),dotProduct_comm]
  conv => lhs;lhs;rw [lift]
  rw [add_dotProduct,mulVec_transpose,← dotProduct_mulVec,old,smul_dotProduct,
    new,smul_eq_mul]
  rfl

theorem lift_perp (H : Ambient A x D E N) (t : ℕ) : H.lift t ⬝ᵥ H.U=0 := by
  rw [lift,add_dotProduct,mulVec_transpose,← dotProduct_mulVec,H.uy,dotProduct_zero,
    smul_dotProduct,H.uz,smul_zero,zero_add]

def error (H : Ambient A x D E N) (s : ℤ) (t : ℕ) : V :=
  H.lift t - (s*evenC t) • H.U

theorem error_length (H : Ambient A x D E N) (hs : s^2=1) (t : ℕ) :
    H.error s t ⬝ᵥ H.error s t = energy A x (base t) (newC t) + (evenC t)^2*E := by
  rw [error,sub_dotProduct,dotProduct_sub,dotProduct_sub,smul_dotProduct,smul_dotProduct,
      dotProduct_smul,dotProduct_smul,H.lift_length,H.lift_perp,
      dotProduct_comm H.U (H.lift t),H.lift_perp,H.uu]
  simp only [smul_eq_mul]
  linear_combination (evenC t)^2*(E:ℤ)*hs

theorem error_ne (H : Ambient A x D E N) (h : Good A x m E t) (s : ℤ) (j : I) :
    H.error s t j ≠ 0 := by
  have old : 2 ∣ (H.Yᵀ *ᵥ base t) j - ∑ i, base t i := by
    rw [mulVec_transpose,vecMul,dotProduct,← Finset.sum_sub_distrib]
    apply Finset.dvd_sum
    intro i _
    rcases H.ys i j with eq|eq <;> rw [eq] <;> simp;omega
  have fresh : 2∣newC t * H.z j-newC t := by
    rcases H.zs j with eq|eq <;> rw [eq] <;> simp;omega
  have even : 2∣s*evenC t*H.U j := dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_right (even_iff_two_dvd.mp h.even) _) _
  have odd := Int.odd_iff.mp h.odd
  rw [error,lift,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
  omega

theorem lift_residual (H : Ambient A x D E N) (h : Good A x m E t) :
    (D:ℤ) • H.lift t - newC t • H.residual =
      (m:ℤ) • (H.Yᵀ *ᵥ (A.adjugate *ᵥ delta t)) := by
  have id : (D:ℤ) • base t - newC t • lastVec A x =
      (m:ℤ) • (A.adjugate *ᵥ delta t) := by
    apply mulVec_injective_of_det_ne_zero (M:=A) H.ap.ne'
    rw [mulVec_sub,mulVec_smul,mulVec_smul,mulVec_smul,last_system,
      mulVec_mulVec,mul_adjugate,smul_mulVec,one_mulVec,H.ad,neg_smul,smul_neg,sub_neg_eq_add]
    rw [smul_comm (newC t) (D:ℤ),← smul_add,h.system,smul_comm (D:ℤ) (m:ℤ)]
  rw [← mulVec_smul,id.symm,mulVec_sub,mulVec_smul,mulVec_smul,lift,
    residual,smul_add,smul_add,smul_comm (newC t) (D:ℤ)]
  abel

def Root (H : Ambient A x D E N) (s : ℤ) (t p : ℕ) : Prop :=
  ∃ a : ℤ, H.Cong p (s*a) ∧ (p:ℤ) ∣ newC t*a - (D:ℤ)*evenC t

theorem one (H : Ambient A x D E N) (s : ℤ) (t : ℕ) : H.Root s t 1 :=
  ⟨0,H.cong_one _,by simp⟩

theorem right_root (H : Ambient A x D E N) {a : ℕ}
    (c : H.Cong p (s*a)) (h : right D p a t=true) : H.Root s t p := by
  refine ⟨a,c,?_⟩
  have d := Nat.modEq_iff_dvd.mp (show last t*a+D*8388608 ≡ D*offset t [MOD p] from
    beq_iff_eq.mp h)
  push_cast at d
  rw [newC,evenC,show (last t:ℤ)*a-D*((offset t:ℤ)-8388608) =
    -((D:ℤ)*offset t - (last t*a+D*8388608)) by ring,dvd_neg]
  exact d

theorem left_root (H : Ambient A x D E N) {a : ℕ}
    (c : H.Cong p (s* -(a:ℤ))) (h : left D p a t=true) : H.Root s t p := by
  refine ⟨-(a:ℤ),c,?_⟩
  have d := Nat.modEq_iff_dvd.mp (show last t*a+D*offset t ≡ D*8388608 [MOD p] from
    beq_iff_eq.mp h)
  push_cast at d
  rw [newC,evenC,show (last t:ℤ)* -(a:ℤ)-D*((offset t:ℤ)-8388608) =
    (D:ℤ)*8388608 - (last t*a+D*offset t) by ring]
  exact d

private theorem multiple {H : Ambient A x D E N} (h : H.Root s t p) (j : I) :
    (p:ℤ)∣newC t*H.residual j-D*(s*evenC t)*H.U j := by
  obtain ⟨a,h₁,h₂⟩ := h
  rw [show newC t*H.residual j-D*(s*evenC t)*H.U j =
    newC t*(H.residual j-s*a*H.U j)+s*H.U j*(newC t*a-D*evenC t) by ring]
  exact dvd_add (dvd_mul_of_dvd_right (h₁ j) _) (dvd_mul_of_dvd_right h₂ _)

theorem obstruct (H : Ambient A x D E N) (hs : s^2=1)
    (h : Good A x (p*q*r) E t)
    (ha : p.Coprime q) (hb : Nat.Coprime (p*q) r) (hc : Nat.Coprime (p*q*r) D)
    (u : H.Root s t p) (v : H.Root s t q) (w : H.Root s t r) : False := by
  let m := p*q*r
  have div (j : I) : (m:ℤ)∣H.error s t j := by
    apply (lift_coprime hc).dvd_of_dvd_mul_left
    have a : (m:ℤ)∣newC t*H.residual j-D*(s*evenC t)*H.U j := by
      unfold m
      rw [Nat.cast_mul]
      apply (lift_coprime hb).mul_dvd _ (multiple w j)
      rw [Nat.cast_mul]
      exact (lift_coprime ha).mul_dvd (multiple u j) (multiple v j)
    have b : (m:ℤ)∣D*H.lift t j-newC t*H.residual j := by
      change (m:ℤ)∣((D:ℤ) • H.lift t - newC t • H.residual) j
      rw [H.lift_residual h,Pi.smul_apply,smul_eq_mul]
      exact dvd_mul_right _ _
    rw [error,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
      show (D:ℤ)*(H.lift t j-s*evenC t*H.U j) =
        (D*H.lift t j-newC t*H.residual j)+(newC t*H.residual j-D*(s*evenC t)*H.U j) by ring]
    exact dvd_add b a
  have low (j : I) : (m:ℤ)^2 ≤ H.error s t j * H.error s t j := by
    rw [← sq]
    exact Int.le_of_dvd (sq_pos_of_ne_zero (H.error_ne h s j))
      (pow_dvd_pow_of_dvd (div j) 2)
  have sum : 29*(m:ℤ)^2 ≤ H.error s t ⬝ᵥ H.error s t := by
    simpa [dotProduct] using Finset.sum_le_sum (s:=Finset.univ) fun j _ => low j
  rw [H.error_length hs] at sum
  exact (not_lt.mpr sum) h.short

end Global29.Short.Ambient
