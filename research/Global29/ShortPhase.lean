import Mathlib.RingTheory.Int.Basic
import Mathlib.Data.Nat.ModEq
import Global29.ShortAmbient
import Global29.ShortPrimes

/-!
# The two possible signs over a simple prime factor

Let T be the integral residual obtained from the old 27 rows and the
new one. For p∥E, modulo p it is proportional to the scaled cofactors.
The squared length of T−tU determines t up to sign.
-/
namespace Global29.Short
open Matrix Exact Upper29
set_option maxHeartbeats 1400000

theorem cancel_simple {p E z : ℤ} (hp : Prime p) (div : p∣E)
    (simple : ¬p^2∣E) (h : p^2∣z*E) : p∣z := by
  obtain ⟨a,rfl⟩ := div
  have non : ¬p∣a := fun e => simple (by rw [sq];exact mul_dvd_mul_left _ e)
  have v : p∣z*a := by
    rw [mul_left_comm z,sq] at h
    exact (mul_dvd_mul_iff_left hp.ne_zero).mp h
  exact (hp.dvd_or_dvd v).resolve_right non

theorem lift_coprime {a b : ℕ} (h : Nat.Coprime a b) : IsCoprime (a:ℤ) (b:ℤ) := by
  simpa [Int.isCoprime_iff_nat_coprime] using h

theorem simple {p u E : ℕ} (hp : p.Prime) (cp : p.Coprime u)
    (div : p*u∣E) (h : Nat.Coprime (p*u) (E/(p*u))) :
    ¬(p:ℤ)^2∣(E:ℤ) := by
  have c : p.Coprime (E/(p*u)) := h.of_dvd_left (dvd_mul_right p u)
  have non := hp.coprime_iff_not_dvd.mp (cp.mul_right c)
  intro x
  have t : p^2 ∣ E := by exact_mod_cast x
  apply non
  apply (Nat.mul_dvd_mul_iff_left hp.pos).mp
  rw [← mul_assoc,Nat.mul_div_cancel' div,← sq]
  exact t

namespace Ambient
variable {A : Sq 27} {x : Vec 27} {D E N : ℕ}

def residual (H : Ambient A x D E N) : V :=
  H.Yᵀ *ᵥ lastVec A x + (D:ℤ) • H.z

theorem old_zero (H : Ambient A x D E N) : H.Y *ᵥ H.residual=0 := by
  rw [residual,mulVec_add,mulVec_smul,mulVec_mulVec,H.ag,last_system,H.xg,
    H.ad,neg_smul,neg_add_cancel]

theorem new_dot (H : Ambient A x D E N) :
    H.z ⬝ᵥ H.residual = (N:ℤ)^2 * E := by
  rw [residual,dotProduct_add,dotProduct_mulVec,vecMul_transpose,H.xg,
    dotProduct_smul,H.zg,smul_eq_mul,← H.bd,last_eval,H.ad,mul_comm (D:ℤ)]

theorem residual_length (H : Ambient A x D E N) :
    H.residual ⬝ᵥ H.residual = (D:ℤ) * ((N:ℤ)^2 * E) := by
  conv => lhs;lhs;rw [residual]
  rw [add_dotProduct,mulVec_transpose,← dotProduct_mulVec,H.old_zero,dotProduct_zero,
    smul_dotProduct,H.new_dot,zero_add,smul_eq_mul]

theorem residual_perp (H : Ambient A x D E N) : H.residual ⬝ᵥ H.U=0 := by
  rw [residual,add_dotProduct,mulVec_transpose,← dotProduct_mulVec,H.uy,
    dotProduct_zero,smul_dotProduct,H.uz,smul_zero,zero_add]

def Cong (H : Ambient A x D E N) (p : ℕ) (r : ℤ) : Prop :=
  ∀ j, (p:ℤ)∣H.residual j-r*H.U j

theorem cong_one (H : Ambient A x D E N) (r : ℤ) : H.Cong 1 r := by
  intro j;simp

theorem phases (H : Ambient A x D E N) {p u a : ℕ}
    (ok : witness p a D N=true) (cp : p.Coprime u) (div : p*u∣E)
    (unit : Nat.Coprime (p*u) (D*N))
    (v : Nat.Coprime (p*u) (E/(p*u))) :
    H.Cong p a ∨ H.Cong p (-(a:ℤ)) := by
  rw [witness,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,beq_iff_eq] at ok
  rcases ok.1 with e|pr
  · subst p;exact Or.inl (H.cong_one _)
  have pn := prime pr
  have hp := Nat.prime_iff_prime_int.mp pn
  have cn : Nat.Coprime p N :=
    (unit.of_dvd_left (dvd_mul_right p u)).of_dvd_right (dvd_mul_left N D)
  have nd : ¬(p:ℤ)∣(N:ℤ) := by exact_mod_cast pn.coprime_iff_not_dvd.mp cn
  have pd : (p:ℤ)∣(E:ℤ) := by exact_mod_cast (dvd_mul_right p u).trans div
  have ns := simple pn cp div v
  obtain ⟨t,e⟩ := H.mod_line _ hp nd ns H.residual H.old_zero
    (by rw [H.new_dot];exact dvd_mul_of_dvd_right pd _)
  let b := H.residual - t • H.U
  have len : b ⬝ᵥ b = ((D:ℤ)*N*N+t^2)*E := by
    unfold b
    rw [sub_dotProduct,dotProduct_sub,dotProduct_sub,smul_dotProduct,smul_dotProduct,
      dotProduct_smul,dotProduct_smul,H.residual_length,H.residual_perp,
      dotProduct_comm H.U H.residual,H.residual_perp,H.uu]
    simp only [smul_eq_mul]
    ring
  have sq := dot_dvd (v:=b) e
  rw [len] at sq
  have ht := cancel_simple hp pd ns sq
  have ha : (p:ℤ)∣((a:ℤ)*a+D*N*N) := by exact_mod_cast Nat.dvd_of_mod_eq_zero ok.2
  have prod : (p:ℤ)∣(t-a)*(t+a) := by
    rw [show (t-a)*(t+a) = (D*N*N+t^2:ℤ) - (a*a+D*N*N:ℤ) by ring]
    exact dvd_sub ht ha
  rcases hp.dvd_or_dvd prod with h|h
  · left
    intro j
    rw [show H.residual j-a*H.U j = H.residual j-t*H.U j+(t-a)*H.U j by ring]
    exact dvd_add (e j) (dvd_mul_of_dvd_left h _)
  right
  intro j
  rw [show H.residual j- -(a:ℤ)*H.U j =
    H.residual j-t*H.U j+(t+a)*H.U j by ring]
  exact dvd_add (e j) (dvd_mul_of_dvd_left h _)

end Ambient
end Global29.Short
