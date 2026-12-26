import Cover.Run
import Cover.Pass

/-! Word arithmetic extended by one Sprint.digit for the final two steps. -/
namespace Upper29.Cover.Ends
open Sprint

variable {g : Raw} {b : Input} {i r : ℕ}
theorem digit_at (h : Page.Cap g b 27) (hi : i < r) (hr : r ≤ 27) :
    (tag b r / 16^(r-1-i))%16 = Sprint.digit b i := by
  induction r with
  | zero => omega
  | succ r ih =>
    have eq : tag b (r+1) = tag b r*16 + Sprint.digit b r := by
      rw [tag,Nat.shiftLeft_eq]
    rw [eq,Nat.add_sub_cancel]
    have lt := (digit_spec h hr).2
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with same|lt'
    · rw [same,Nat.sub_self,pow_zero,Nat.div_one,mul_comm,Nat.mul_add_mod,
        Nat.mod_eq_of_lt (by omega)]
    rw [show r-i = r-1-i+1 by omega,pow_succ,mul_comm (16^_),← Nat.div_div_eq_div_mul,
      add_comm,Nat.add_mul_div_right _ _ (by decide),Nat.div_eq_of_lt (show Sprint.digit b r < 16 by omega),zero_add]
    exact ih lt' (by omega)


theorem read (h : Page.Cap g b 27) (hi : i < r) (hr : r ≤ 27) :
    nibble (tag b r) i = Sprint.digit b (r-1-i) := by
  rw [nibble,Nat.shiftRight_eq_div_pow,pow_mul,Nat.and_two_pow_sub_one_eq_mod _ 4]
  have step := digit_at (i:=r-1-i) h (by omega) hr
  rw [show r-1-(r-1-i)=i by omega] at step
  exact step

theorem inner_small (h : Page.Cap g b 27) (x i : ℕ) (hi : i ≤ 27) :
    inner x b i ≤ i*13*B := by
  induction i with
  | zero => simp [inner]
  | succ i ih =>
    rw [inner]
    have high := (digit_spec h hi).2
    have u := Nat.mul_le_mul (small x i) high
    nlinarith only [ih (by omega),u]

theorem product_eq (h : Page.Cap g b 27) (x i : ℕ) (hi : i ≤ 27) :
    ∃ head tail : ℕ, expand x i * (wide b i * R) =
        head*R^(i+1)+inner x b i*R^i+tail ∧
      tail*R ≤ 26*i*B*R^i := by
  induction i with
  | zero => exact ⟨0,0,by simp [expand,inner],by simp⟩
  | succ i ih =>
    obtain ⟨a,z,eq,bound⟩ := ih (by omega)
    refine ⟨a+input x i * wide b i,z*R+Sprint.digit b i*(expand x i*R),?_,?_⟩
    · rw [expand,shift,inner,wide_step,pow_succ,pow_succ]
      calc
        _ = (expand x i * (wide b i * R))*R +
            (input x i*R^i)*((wide b i*R+Sprint.digit b i)*R) +
            Sprint.digit b i*(expand x i*R) := by ring
        _ = _ := by rw [eq,pow_succ];ring
    rw [pow_succ]
    have high := Nat.mul_le_mul (digit_spec h hi).2 (expand_small x i)
    rw [← mul_assoc (26*(i+1)*B)]
    apply Nat.mul_le_mul_right R
    nlinarith only [high,bound]

theorem tap_wide (h : Page.Cap g b 27) (x i : ℕ) (hi : i ≤ 27) :
    tap (expand x i) (wide b i <<< 80) i = inner x b i := by
  rw [limb,Nat.shiftLeft_eq]
  change (expand x i*(wide b i*R)/R^i)%R = _
  obtain ⟨a,z,eq,smallTail⟩ := product_eq h x i hi
  have rp : 0 < R := by decide
  have pos := pow_pos rp i
  have short : z < R^i := by
    apply lt_of_mul_lt_mul_right _ rp.le
    apply lt_of_le_of_lt smallTail
    rw [mul_comm (R^i)]
    exact Nat.mul_lt_mul_of_pos_right (by unfold R B;omega) pos
  have main := inner_small h x i hi
  have upper : inner x b i < R := by unfold R B at *;omega
  rw [eq,pow_succ,mul_comm (R^i) R,← mul_assoc,← add_mul,add_comm _ z,
    Nat.add_mul_div_right _ _ pos,Nat.div_eq_of_lt short,zero_add,
    mul_comm a R,Nat.mul_add_mod, Nat.mod_eq_of_lt upper]

theorem tap_last (h : Page.Cap g b 27) (x : ℕ) :
    tap (expand x 27) (wide b 27) 26 = inner x b 27 := by
  rw [← tap_wide h x 27 le_rfl,limb,limb,Nat.shiftLeft_eq]
  change _ = (expand x 27 * (wide b 27 * R) / R^27)%R
  rw [← mul_assoc,show R^27 = R^26*R from pow_succ _ _,
    Nat.mul_div_mul_right _ _ (show 0 < R by decide)]

end Upper29.Cover.Ends
