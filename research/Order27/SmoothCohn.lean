import Order27.SmoothValue
import Order27.LocalStrict

/-! # Necessary order for equality in the seven-part expression

The final arithmetic step uses the square condition modulo sixteen.
It yields the two positive-parameter families usually attributed to Cohn.
The Gram factor may be rational.
-/
namespace Order27.Balance
open Matrix
variable {h m a : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {G : Mat ι}

def rootFactor (h m : ℕ) : ℚ :=
  (2:ℚ)^(4*h+2) * (h:ℚ)^(2*h-2) * ((h:ℚ)+m)^3

theorem smooth_factor (hh : 0 < h) (hm : 4*h+3 = 7*m) :
    smooth h = (rootFactor h m)^2 * ((4*m-3 : ℕ):ℚ) := by
  have hq : 4*(h:ℚ)+3 = 7*m := by exact_mod_cast hm
  have mm : mean h = m := by unfold mean;linarith only [hq]
  have ee : 4*(h:ℚ)-3*mean h = ((4*m-3 : ℕ):ℚ) := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    linarith only [hq,mm]
  have yy : ((2:ℚ)^(4*h+2))^2 = (4:ℚ)^(4*h+2) := by
    rw [← pow_mul,mul_comm,pow_mul]
    norm_num
  rw [smooth,ee,mm,rootFactor,mul_pow,mul_pow,yy,← pow_mul,← pow_mul,
    show (2*h-2)*2 = 4*h-4 by omega]

theorem necessary_square (hh : 0 < h) (hm : 4*h+3 = 7*m)
    (p : RationalGram G) (eq : G.det = smooth h) :
    ∃ a : ℕ, a*a+3 = 4*m := by
  obtain ⟨X,f⟩ := p
  rw [f,det_mul,det_transpose,← sq,smooth_factor hh hm] at eq
  have nz : rootFactor h m ≠ 0 := by unfold rootFactor;positivity
  have e : (X.det / rootFactor h m)^2 = ((4*m-3 : ℕ):ℚ) := by
    rw [div_pow,eq,mul_div_cancel_left₀ _ (pow_ne_zero _ nz)]
  let a := (X.det / rootFactor h m).num.natAbs
  have t : a^2 = 4*m-3 := by
    simpa [a,Int.natAbs_pow] using congrArg (fun x : ℚ => x.num.natAbs) e
  rw [sq] at t
  exact ⟨a,by omega⟩

theorem square_parameter (hm : 4*h+3 = 7*m) (ha : a*a+3 = 4*m) :
    ∃ t, 4*h+3 = 112*t^2 + 28*t + 7 ∨ 4*h+3+28*t = 112*t^2+7 := by
  have test : ∀ r : Fin 16, r.val*r.val%16 = 1 → r.val%8 = 1 ∨ r.val%8 = 7 := by decide
  have e : a*a%16 = 1 := by omega
  rw [Nat.mul_mod] at e
  have t := test ⟨a%16,by omega⟩ e
  change a%16%8 = 1 ∨ a%16%8 = 7 at t
  rcases t with u|u
  · have v : a = 8*(a/8)+1 := by omega
    rw [v] at ha
    exact ⟨a/8,Or.inl (by nlinarith only [ha,hm])⟩
  · have v : a+1 = 8*((a+1)/8) := by omega
    have y : 64*((a+1)/8)^2 = a*a+2*a+1 := by
      rw [show (64:ℕ) = 8^2 from rfl,← mul_pow,← v]
      ring
    exact ⟨(a+1)/8,Or.inr (by nlinarith only [ha,hm,v,y])⟩

theorem cohn_order (large : 15 ≤ h) (size : Fintype.card ι = 4*h+3)
    (r : Relax (4*h+3) G) (p : RationalGram G) (eq : G.det = smooth h) :
    ∃ t, 4*h+3 = 112*t^2+28*t+7 ∨ 4*h+3+28*t = 112*t^2+7 := by
  obtain ⟨m,hm⟩ := ((smooth_iff large size r).mp eq).2
  obtain ⟨a,ha⟩ := necessary_square (by omega) hm p eq
  exact square_parameter hm ha

end Order27.Balance
