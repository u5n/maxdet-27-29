import Cover.Sieve
import Cover.Words

/-!
# Spreading an address into 80-bit digits

Replicate one half of the 108-bit input with spacing 76. The four
bits exposed in each 80-bit lane are exactly the associated nibble.
No estimate on a packed product is entrusted to machine arithmetic.
-/
namespace Upper29.Cover.Ends
open Sprint
set_option maxRecDepth 6000
set_option exponentiation.threshold 3200

private theorem checks : every 16 (fun j =>
    decide (B*(copies%2^(76*j)) < 2^(76*j) ∧
      copies/2^(76*j)%(16^j*16) = 1 ∧ B%(16^j*16)=0 ∧
      ((exposed >>> (80*j)) &&& 1208925819614629174706175) = 15)) = true := by
  decide +kernel

private theorem fan_digit (word : ℕ) {j : ℕ} (hj : j < 16) :
    fan word / R^j % R = word / 16^j % 16 := by
  obtain ⟨low,mid,bd,mask⟩ := of_decide_eq_true (every_iff.mp checks _ hj)
  let t := word%B
  let q : ℕ := 2^(76*j)
  have pos : 0 < q := by unfold q; positivity
  have small : t*(copies%q) < q :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mod_lt word (show 0 < B by decide)).le) low
  have split : t*copies/q = t*(copies/q) := by
    have e := Nat.mod_add_div copies q
    calc
      _ = (t*(copies%q)+q*(t*(copies/q)))/q := by rw [mul_left_comm q,← mul_add,e]
      _ = _ := by rw [Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt small,zero_add]
  have read : t*copies / R^j % 16 = word/16^j%16 := by
    have pow : R^j = q * 16^j := by
      unfold q; rw [pow_mul,← mul_pow];rfl
    rw [pow,← Nat.div_div_eq_div_mul,split,← Nat.mod_mul_right_div_self,Nat.mul_mod,
      show copies/q%(16^j*16)=1 from mid,mul_one,Nat.mod_mod]
    rw [show t=word%B from rfl,Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero bd),
      Nat.mod_mul_right_div_self]
  have data : (word &&& 18446744073709551615) = t :=
    Nat.and_two_pow_sub_one_eq_mod word 64
  have pack (v : ℕ) : v/R^j = v >>> (80*j) := by
    rw [Nat.shiftRight_eq_div_pow,pow_mul];rfl
  have eq1 (v : ℕ) : v%R = v &&& 1208925819614629174706175 :=
    (Nat.and_two_pow_sub_one_eq_mod v 80).symm
  have eq2 (v : ℕ) : v &&& 15 = v%16 := Nat.and_two_pow_sub_one_eq_mod v 4
  rw [fan,data,pack,eq1,Nat.shiftRight_and_distrib,Nat.and_assoc,mask,← pack,eq2,read]

private theorem fan_bound (word : ℕ) : fan word < R^16 :=
  lt_of_le_of_lt Nat.and_le_right (by decide)

private theorem lane {x y b j n : ℕ} (pos : 0 < b) (low : x < b^n) :
    (x+y*b^n)/b^j%b =
      if j<n then x/b^j%b else y/b^(j-n)%b := by
  split
  next h =>
    have dvd : b^j*b ∣ b^n := by rw [← pow_succ];exact pow_dvd_pow _ h
    rw [← Nat.mod_mul_right_div_self, Nat.add_mod,
      Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right dvd _),add_zero,Nat.mod_mod,
      Nat.mod_mul_right_div_self]
  next h =>
    rw [show j=n+(j-n) from (Nat.add_sub_of_le (by omega)).symm,pow_add,
      ← Nat.div_div_eq_div_mul,Nat.add_mul_div_right _ _ (by positivity),
      Nat.div_eq_of_lt low,zero_add,Nat.add_sub_cancel_left]

private theorem separate (word j : ℕ) :
    spreadWord word / R^j % R =
      if j<16 then fan word / R^j % R else fan (word >>> 64) / R^(j-16) % R := by
  unfold spreadWord
  rw [Nat.shiftLeft_eq]
  exact lane (n:=16) (j:=j) (b:=R) (x:=fan word) (y:=fan (word >>> 64)) (by decide) (fan_bound word)

private theorem restLane (word j : ℕ) (h : 16 ≤ j) :
    (word >>> 64)/16^(j-16)%16 = word/16^j%16 := by
  have num : 2^64 * 16^(j-16) = 16^j := by
    rw [show 2^64=16^16 by decide,← pow_add,Nat.add_sub_of_le h]
  rw [Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul,num]

theorem spread_lane (word : ℕ) {j : ℕ} (hj : j < 32) :
    spreadWord word / R^j % R = word/16^j%16 := by
  rw [separate]
  split
  next h => exact fan_digit word h
  next h =>
    exact (fan_digit (word >>> 64) (j:=j-16) (by omega)).trans (restLane word j (by omega))

theorem wide_bound {g : Raw} {b : Input} (c : Page.Cap g b 27) {i : ℕ} (hi : i ≤ 27) :
    wide b i < R^i ∧ tag b i < 16^i := by
  induction i with
  | zero => simp [wide,tag]
  | succ i ih =>
    obtain ⟨u,v⟩ := ih (by omega)
    have h := (digit_spec c hi).2
    rw [wide_step,tag,Nat.shiftLeft_eq,pow_succ,pow_succ]
    unfold R at *
    omega

theorem wide_lane {g : Raw} {b : Input} (c : Page.Cap g b 27) (j i : ℕ) (hi : i ≤ 27) :
    wide b i / R^j % R = tag b i /16^j%16 := by
  induction i generalizing j with
  | zero => simp [wide,tag]
  | succ i ih =>
    have digit := (digit_spec c hi).2
    rw [wide_step,tag,Nat.shiftLeft_eq]
    cases j with
    | zero =>
      rw [pow_zero,pow_zero,Nat.div_one,Nat.div_one,mul_comm (wide _ _),
        mul_comm (tag _ _),Nat.mul_add_mod,Nat.mul_add_mod,Nat.mod_eq_of_lt,
        Nat.mod_eq_of_lt] <;> (try unfold R) <;> omega
    | succ j =>
      rw [pow_succ' R j,pow_succ' 16 j,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul,
        add_comm (wide _ _*_ ),add_comm (tag _ _*_ ),Nat.add_mul_div_right _ _ (by decide),
        Nat.add_mul_div_right _ _ (by decide),Nat.div_eq_of_lt (show Sprint.digit b i < R by unfold R;omega),
        Nat.div_eq_of_lt (show Sprint.digit b i < 2^4 by omega),zero_add,zero_add]
      exact ih _ (by omega)

private theorem by_lanes {x y b n : ℕ} (pos : 0 < b) (hx : x < b^n) (hy : y < b^n)
    (lanes : ∀ j<n, x/b^j%b=y/b^j%b) : x=y := by
  induction n generalizing x y with
  | zero => simp at hx hy;omega
  | succ n ih =>
    have low : x%b=y%b := by simpa using lanes 0 (by omega)
    have high : x/b=y/b := by
      rw [pow_succ] at hx hy
      refine ih ((Nat.div_lt_iff_lt_mul pos).mpr hx) ((Nat.div_lt_iff_lt_mul pos).mpr hy) ?_
      intro j hj
      simpa only [pow_succ',Nat.div_div_eq_div_mul] using lanes (j+1) (by omega)
    rw [← Nat.mod_add_div x b,low,high,Nat.mod_add_div]

theorem spread_word {g : Raw} {b : Input} (c : Page.Cap g b 27) :
    spreadWord (tag b 27) = wide b 27 := by
  refine by_lanes (b:=R) (n:=32) (by decide) ?_ ?_ ?_
  · let w := tag b 27
    have h := fan_bound w
    have k := fan_bound (w >>> 64)
    change fan w + (fan (w >>> 64) <<< 1280) < R^32
    rw [Nat.shiftLeft_eq]
    unfold R at *;omega
  · exact (wide_bound c le_rfl).1.trans (by decide)
  intro j hj
  rw [spread_lane _ hj,wide_lane c _ _ le_rfl]

end Upper29.Cover.Ends
