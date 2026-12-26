import Global27.Witt

/-! # The normalized oddity modulo four

Write n = 2^e u with u odd. Our mark is (u-1)/2 plus twice the
product of the parity of e and the indicator of u ≡ 3 or 5 modulo 8.
-/
namespace Global27.Two

abbrev Code := Bool × Fin 8

def red (n : ℕ) : Fin 8 := ⟨n%8,by omega⟩
def parity (n : ℕ) := decide (n%2=1)
def mult (x y : Code) : Code := (x.1 ^^ y.1,x.2*y.2)
def odd (u : Fin 8) : Bool := decide (u.val%2=1)
def score (x : Code) : Fin 4 :=
  ⟨(x.2.val/2 + if x.1 && (x.2 == 3 || x.2 == 5) then 2 else 0)%4,by omega⟩

def tag (n : ℕ) : Code :=
  if _h : 0 < n ∧ 2 ∣ n then mult (true,1) (tag (n/2))
  else (false,red n)
termination_by n
decreasing_by omega

variable {e f u v m n : ℕ}

theorem red_mul (m n : ℕ) : red (m*n) = red m * red n := Fin.ext (Nat.mul_mod m n 8)
theorem red_add (m n : ℕ) : red (m+n) = red m + red n := Fin.ext (Nat.add_mod m n 8)
theorem parity_add (m n : ℕ) : parity (m+n) = (parity m ^^ parity n) := by
  unfold parity
  rw [Nat.add_mod]
  rcases (show m%2=0 ∨ m%2=1 by omega) with hm|hm <;>
    rcases (show n%2=0 ∨ n%2=1 by omega) with hn|hn <;> rw [hm,hn] <;> decide

theorem odd_red (h : ¬ 2 ∣ u) : odd (red u) = true := by
  rw [odd,decide_eq_true_eq,red]
  dsimp only
  omega

theorem factor (e : ℕ) (hu : ¬ 2 ∣ u) : tag (2^e*u) = (parity e,red u) := by
  induction e with
  | zero =>
    rw [pow_zero,one_mul,tag,dite_eq_right (fun h => hu h.2)]
    rfl
  | succ e ih =>
    have pos : 0 < u := by omega
    have h : 0 < 2*(2^e*u) ∧ 2 ∣ 2*(2^e*u) :=
      ⟨by positivity,dvd_mul_right _ _⟩
    rw [pow_succ',mul_assoc,tag,dite_eq_left h,Nat.mul_div_cancel_left _ (by decide),
      ih,parity_add]
    apply Prod.ext
    · change (true ^^ parity e) = (parity e ^^ true)
      cases parity e <;> decide
    · exact (show ∀ a : Fin 8, 1*a=a by decide) _

theorem tag_mul (hm : 0 < m) (hn : 0 < n) : tag (m*n) = mult (tag m) (tag n) := by
  obtain ⟨e,u,hu,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.ne' 2 (by decide)
  obtain ⟨f,v,hv,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' 2 (by decide)
  rw [mul_mul_mul_comm,←pow_add,factor _ (Nat.prime_two.not_dvd_mul hu hv),
    factor _ hu,factor _ hv,red_mul,parity_add]
  rfl

theorem scale (hm : 0 < m) (hn : 0 < n) : tag (m*n^2) = tag m := by
  have hu : odd (tag n).2 = true := by
    obtain ⟨f,v,hv,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' 2 (by decide)
    rw [factor _ hv]
    exact odd_red hv
  rw [sq,tag_mul hm (Nat.mul_pos hn hn),tag_mul hn hn]
  have side : ∀ x : Code, odd x.2 = true → mult x x = (false,1) := by decide
  rw [side _ hu]
  exact (show ∀ a : Code, mult a (false,1) = a by decide) _

def admissible (x : Fin 8) (l : Bool) : Bool :=
  x == 0 || (x == 2 && l) || (x == 4 && !l)

theorem allowed (k : ℕ) (hk : 0 < k) : admissible (red (2^k)) (parity k) = true := by
  by_cases a : k = 1
  · rw [a];decide
  by_cases b : k = 2
  · rw [b];decide
  obtain ⟨t,e⟩ := Nat.exists_eq_add_of_le (by omega : 3 ≤ k)
  rw [e,pow_add,red_mul,show red (2^3) = 0 by decide]
  exact (show ∀ y : Fin 8, ∀ d, admissible (0*y) d = true by decide) _ _

end Global27.Two
