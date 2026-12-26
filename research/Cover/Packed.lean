import Cover.Sprint
import Upper29.Traversal

/-!
# Exact packed dot products

The next digit of a profile lies in 0,…,13. Every packed coefficient
is less than 2^64. At most 26 products enter any limb. The induction
below bounds the full tail below the extracted limb as well as the
central limb itself, without relying on a machine word convention.
-/
namespace Upper29.Cover.Sprint

variable {i r : ℕ} {b : Input} {g : Raw}

def R : ℕ := 1208925819614629174706176
def B : ℕ := 18446744073709551616
def digit (b : Input) (i : ℕ) := (b i+7).toNat

def wide (b : Input) : ℕ → ℕ
| 0 => 0
| n+1 => (wide b n <<< 80) + digit b n

def tag (b : Input) : ℕ → ℕ
| 0 => 0
| n+1 => (tag b n <<< 4) + digit b n

def sumD (b : Input) : ℕ → ℕ
| 0 => 0
| n+1 => sumD b n + digit b n

def inner (x : ℕ) (b : Input) : ℕ → ℕ
| 0 => 0
| n+1 => inner x b n + input x n * digit b n

theorem digit_spec (h : Page.Cap g b r) (hi : i < r) :
    (digit b i : ℤ) = b i+7 ∧ digit b i ≤ 13 := by
  obtain ⟨lo,high,_⟩ := h i hi
  unfold digit
  omega

theorem shift (n i : ℕ) : (n <<< (80*i)) = n*R^i := by
  rw [Nat.shiftLeft_eq,pow_mul]
  rfl

theorem wide_step (b : Input) (i : ℕ) :
    wide b (i+1) = wide b i * R + digit b i := by
  rw [wide,Nat.shiftLeft_eq]
  rfl

theorem small (x i : ℕ) : input x i ≤ B := by
  exact le_trans Nat.and_le_right (by decide)

theorem expand_small (x i : ℕ) : expand x i * R ≤ 2*B*R^i := by
  induction i with
  | zero => simp [expand]
  | succ i ih =>
    rw [expand,shift,add_mul,pow_succ]
    have bound := Nat.mul_le_mul_left (R^i*R) (small x i)
    have large := Nat.mul_le_mul_right (B*R^i) (show 2 ≤ R by decide)
    nlinarith only [bound,large,ih]

theorem inner_small (h : Page.Cap g b 26) (x i : ℕ) (hi : i ≤ 26) :
    inner x b i ≤ i*13*B := by
  induction i with
  | zero => simp [inner]
  | succ i ih =>
    rw [inner]
    have high := (digit_spec h hi).2
    have u := Nat.mul_le_mul (small x i) high
    nlinarith only [ih (by omega),u]

theorem product_eq (h : Page.Cap g b 26) (x i : ℕ) (hi : i ≤ 26) :
    ∃ head tail : ℕ, expand x i * (wide b i * R) =
        head*R^(i+1)+inner x b i*R^i+tail ∧
      tail*R ≤ 26*i*B*R^i := by
  induction i with
  | zero => exact ⟨0,0,by simp [expand,inner],by simp⟩
  | succ i ih =>
    obtain ⟨a,z,eq,bound⟩ := ih (by omega)
    refine ⟨a+input x i * wide b i,z*R+digit b i*(expand x i*R),?_,?_⟩
    · rw [expand,shift,inner,wide_step,pow_succ,pow_succ]
      calc
        _ = (expand x i * (wide b i * R))*R +
            (input x i*R^i)*((wide b i*R+digit b i)*R) +
            digit b i*(expand x i*R) := by ring
        _ = _ := by rw [eq,pow_succ];ring
    rw [pow_succ]
    have high := Nat.mul_le_mul (digit_spec h hi).2 (expand_small x i)
    rw [← mul_assoc (26*(i+1)*B)]
    apply Nat.mul_le_mul_right R
    nlinarith only [high,bound]

theorem limb (x y i : ℕ) : tap x y i = (x*y/R^i)%R := by
  rw [tap,Nat.shiftRight_eq_div_pow,pow_mul]
  exact Nat.and_two_pow_sub_one_eq_mod _ 80

theorem tap_wide (h : Page.Cap g b 26) (x i : ℕ) (hi : i ≤ 26) :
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

theorem tap_last (h : Page.Cap g b 26) (x : ℕ) :
    tap (expand x 26) (wide b 26) 25 = inner x b 26 := by
  rw [← tap_wide h x 26 le_rfl,limb,limb,Nat.shiftLeft_eq]
  change _ = (expand x 26 * (wide b 26 * R) / R^26)%R
  rw [← mul_assoc,show R^26 = R^25*R from pow_succ _ _,
    Nat.mul_div_mul_right _ _ (show 0 < R by decide)]

end Upper29.Cover.Sprint
