import Archive27.Grid

/-!
# Guarded digit operations

A mask selects every position at which the first score is zero modulo
a power of two.  The second score can be checked either for divisibility
by 31, or for a prescribed sign bit.  The guard on the packed quotient
proves that multiplication by 31 has no carries between positions.
-/

namespace Archive27

variable {w i n r : ℕ}

theorem lane_zero (w z : ℕ) : lane w z 0 = z % 2^w := by simp [lane]

theorem lane_succ (w z i : ℕ) : lane w z (i+1) = lane w (z / 2^w) i := by
  rw [lane,lane,Nat.div_div_eq_div_mul,← pow_add,Nat.mul_succ,Nat.add_comm (w*i)]

theorem lane_lt (w z i : ℕ) : lane w z i < 2^w := Nat.mod_lt _ (Nat.two_pow_pos _)

theorem lane_add (x y : ℕ) (h : ∀ j ≤ i, lane w x j + lane w y j < 2^w) :
    lane w (x+y) i = lane w x i + lane w y i := by
  induction i generalizing x y with
  | zero =>
    rw [lane_zero,lane_zero,lane_zero,Nat.add_mod]
    exact Nat.mod_eq_of_lt (by simpa only [lane_zero] using h 0 le_rfl)
  | succ i ih =>
    have b := h 0 (by omega)
    rw [lane_zero,lane_zero] at b
    have e : (x+y) / 2^w = x / 2^w + y / 2^w := by
      apply ((Nat.div_mod_unique (Nat.two_pow_pos w)).mpr
        (show (x % 2^w + y % 2^w) + 2^w * (x / 2^w + y / 2^w) = x+y ∧
            x % 2^w + y % 2^w < 2^w from ⟨?_, b⟩)).1
      rw [Nat.mul_add]
      have hx := Nat.mod_add_div x (2^w)
      have hy := Nat.mod_add_div y (2^w)
      omega
    rw [lane_succ,lane_succ,lane_succ,e]
    exact ih _ _ (fun j hj => by rw [← lane_succ,← lane_succ]; exact h _ (by omega))

theorem lane_mul (x b : ℕ) (h : ∀ j ≤ i, lane w x j * b < 2^w) :
    lane w (x*b) i = lane w x i * b := by
  induction i generalizing x with
  | zero =>
    rw [lane_zero,lane_zero]
    rw [← Nat.mod_mul_mod]
    exact Nat.mod_eq_of_lt (by simpa only [lane_zero] using h 0 le_rfl)
  | succ i ih =>
    have u := h 0 (by omega)
    rw [lane_zero] at u
    have e : (x*b) / 2^w = x / 2^w * b := by
      apply ((Nat.div_mod_unique (Nat.two_pow_pos w)).mpr
        (show (x % 2^w)*b + 2^w * (x / 2^w * b) = x*b ∧
            x % 2^w*b < 2^w from ⟨?_,u⟩)).1
      rw [← Nat.mul_assoc,← Nat.add_mul,Nat.mod_add_div]
    rw [lane_succ,lane_succ,e]
    exact ih _ (fun j hj => by rw [← lane_succ];exact h _ (by omega))

theorem lane_and (x y : ℕ) :
    lane w (x &&& y) i = (lane w x i &&& lane w y i) := by
  rw [lane,Nat.and_div_two_pow,Nat.and_mod_two_pow];rfl

theorem lane_xor (x y : ℕ) :
    lane w (x ^^^ y) i = (lane w x i ^^^ lane w y i) := by
  simp only [lane, ← Nat.shiftRight_eq_div_pow,Nat.shiftRight_xor_distrib,
    Nat.xor_mod_two_pow]

theorem broadcast {b : ℕ} (hw : 0 < w) (hi : i < n) (hb : b < 2^w) :
    lane w (ones w n * b) i = b := by
  have h (j : ℕ) (hj : j ≤ i) : lane w (ones w n) j * b < 2^w := by
    rwa [lane_ones hw (lt_of_le_of_lt hj hi), one_mul]
  rw [lane_mul _ _ h,lane_ones hw hi,one_mul]

theorem lane_shift (z : ℕ) (hr : r < w) :
    lane w (z >>> r) i % 2 = (lane w z i) / 2^r % 2 := by
  have hw : 1 ≤ w := by omega
  rw [lane,lane,Nat.shiftRight_eq_div_pow,
    Nat.mod_mod_of_dvd _ (show 2 ∣ 2^w by simpa using Nat.pow_dvd_pow 2 hw)]
  have eq : 2^w = 2^r * 2^(w-r) := by rw [← pow_add,Nat.add_sub_of_le hr.le]
  rw [eq,Nat.mod_mul_right_div_self,
      Nat.mod_mod_of_dvd _ (show 2 ∣ 2^(w-r) by
        simpa using Nat.pow_dvd_pow 2 (show 1 ≤ w-r by omega)),
      Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,Nat.mul_comm (2^r)]

theorem nonzero_le (hw : 0 < w) (hi : i < n) (r q : ℕ) :
    lane w (nonzero w n r q) i ≤ 1 := by
  unfold nonzero
  rw [lane_and,lane_ones hw hi]
  exact Nat.and_le_right

theorem nonzero_zero {q : ℕ} (hr : r < w) (hi : i < n)
    (hz : lane w q i % 2^r = 0) : lane w (nonzero w n r q) i = 0 := by
  let m := 2^r-1
  let mask := ones w n*m
  have hw : 0 < w := by omega
  have p : 2^r + 2^r ≤ 2^w := by
    simpa [pow_succ,Nat.mul_two] using Nat.pow_le_pow_right
      (show 0<2 by decide) (Nat.succ_le_of_lt hr)
  have hpos := Nat.two_pow_pos r
  have hlt : m < 2^w := by unfold m; omega
  have add (j : ℕ) (hj : j ≤ i) :
      lane w (q &&& mask) j + lane w mask j < 2^w := by
    have h := broadcast hw (lt_of_le_of_lt hj hi) hlt
    rw [lane_and,h]
    have t : lane w q j &&& m ≤ m := Nat.and_le_right
    unfold m at *
    omega
  unfold nonzero
  simp only [Nat.shiftLeft_eq,one_mul]
  rw [lane_and,lane_ones hw hi,Nat.and_one_is_mod,lane_shift _ hr,lane_add _ _ add,
    lane_and,broadcast hw hi hlt]
  unfold m
  rw [Nat.and_two_pow_sub_one_eq_mod,hz,zero_add,Nat.div_eq_of_lt (by omega),Nat.zero_mod]

theorem keep_lane {q : ℕ} (hr : r < w) (hi : i < n)
    (hz : lane w q i % 2^r = 0) (p : ℕ) :
    lane w (keep w n r q p) i = lane w p i := by
  have hw : 0 < w := by omega
  have hlt : 2^w-1 < 2^w := by have := Nat.two_pow_pos w; omega
  have h (j : ℕ) (hj : j ≤ i) :
      lane w (nonzero w n r q) j * (2^w-1) < 2^w := by
    have e := Nat.mul_le_mul_right (2^w-1) (nonzero_le hw (lt_of_le_of_lt hj hi) r q)
    rw [one_mul] at e
    exact lt_of_le_of_lt e hlt
  unfold keep
  simp only [Nat.shiftLeft_eq,one_mul]
  rw [lane_and,lane_xor,lane_mul _ _ h,nonzero_zero hr hi hz,zero_mul,
    Nat.zero_xor,broadcast hw hi hlt,Nat.and_two_pow_sub_one_of_lt_two_pow (lane_lt w p i)]

theorem multiple31_lane (hw : 5 ≤ w) (hi : i < n) {a : ℕ}
    (ok : multiple31 w n a = true) : 31 ∣ lane w a i := by
  let c := a / 31
  simp only [multiple31,Bool.and_eq_true,decide_eq_true_eq,Nat.shiftLeft_eq,one_mul] at ok
  have hlt : 2^(w-5)-1 < 2^w := by
    have t := Nat.two_pow_pos (w-5)
    have e := Nat.pow_le_pow_right (show 0 < 2 by decide) (show w-5 ≤ w by omega)
    omega
  have h (j : ℕ) (hj : j ≤ i) : lane w c j * 31 < 2^w := by
    have ec := congrArg (fun x => lane w x j) ok.2
    change lane w (c &&& _) j = lane w c j at ec
    rw [lane_and,broadcast (by omega) (lt_of_le_of_lt hj hi) hlt] at ec
    have ub : lane w c j ≤ 2^(w-5)-1 := ec ▸ Nat.and_le_right
    have b : 2^w = 2^(w-5)*32 := by
      calc
        2^w = 2^(w-5+5) := congrArg _ (by omega)
        _ = _ := by rw [pow_add]; rfl
    have t := Nat.two_pow_pos (w-5)
    omega
  rw [← ok.1,lane_mul _ _ h]
  exact dvd_mul_left _ _

theorem below_lane (ht : r < w) (hi : i < n) {a : ℕ}
    (ok : below w n a r = true) : lane w a i % 2^(r+1) < 2^r := by
  have hlt : 2^r < 2^w := Nat.pow_lt_pow_right (by decide) ht
  simp only [below,decide_eq_true_eq,Nat.shiftLeft_eq,one_mul] at ok
  have h := congrArg (fun z => lane w z i) ok
  rw [lane_and,broadcast (by omega) hi hlt] at h
  have z : lane w 0 i = 0 := by simp [lane]
  rw [z] at h
  have t := congrArg (fun z : ℕ => z.testBit r) h
  simp only [Nat.testBit_and,Nat.testBit_two_pow_self,Bool.and_true,
    Nat.zero_testBit] at t
  simp only [Nat.testBit_eq_decide_div_mod_eq,decide_eq_false_iff_not] at t
  rw [pow_succ]
  have a₁ := Nat.mod_mul_right_div_self (lane w a i) (2^r) 2
  have p := Nat.mod_lt (lane w a i / 2^r) (show 0 < 2 by decide)
  have ez : lane w a i % (2^r*2) / 2^r = 0 := by omega
  exact (Nat.div_eq_zero_iff.mp ez).resolve_left (Nat.two_pow_pos r).ne'

end Archive27
