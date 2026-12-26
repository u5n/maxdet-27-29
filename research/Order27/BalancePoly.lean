import Order27.BalanceWeight

/-! # A small certificate language for positive polynomial differences

Coefficient lists are in ascending degree. All construction and checking
on the data side uses natural numbers. Evaluations in the soundness proof
are rational, at an arbitrary nonnegative integer argument. -/
namespace Order27.Balance.Poly

abbrev Coeff := List ℕ
abbrev Line := ℕ × ℕ

def eval (t : ℕ) : Coeff → ℚ
  | [] => 0
  | x::xs => x + (t:ℚ)*eval t xs

def atNat (t : ℕ) (f : Line) := f.1 + f.2*t

def plus : Coeff → Coeff → Coeff
  | [],ys => ys
  | xs,[] => xs
  | x::xs,y::ys => (x+y)::plus xs ys

def times (a : ℕ) (p : Coeff) := p.map (a*·)
def linear (f : Line) (p : Coeff) := plus (times f.1 p) (0::times f.2 p)
def add (f g : Line) : Line := (f.1+g.1,f.2+g.2)

def le : Coeff → Coeff → Bool
  | [],_ => true
  | x::xs,[] => decide (x=0) && le xs []
  | x::xs,y::ys => decide (x ≤ y) && le xs ys

def lt : Coeff → Coeff → Bool
  | x::xs,y::ys => decide (x < y) && le xs ys
  | _,_ => false

variable {p q : Coeff}

theorem nonneg (t : ℕ) (p : Coeff) : 0 ≤ eval t p := by
  induction p with
  | nil => exact le_rfl
  | cons x p ih =>
    rw [eval]
    positivity

theorem eval_plus (t : ℕ) (p q : Coeff) : eval t (plus p q) = eval t p + eval t q := by
  induction p generalizing q with
  | nil => simp [plus,eval]
  | cons x p ih =>
    cases q with
    | nil => simp [plus,eval]
    | cons y q =>
      rw [plus,eval,eval,eval,ih,Nat.cast_add]
      ring

theorem eval_times (t a : ℕ) (p : Coeff) : eval t (times a p) = a * eval t p := by
  unfold times
  induction p with
  | nil => simp [eval]
  | cons x p ih =>
    rw [List.map_cons,eval,eval,ih,Nat.cast_mul]
    ring

theorem eval_linear (t : ℕ) (f : Line) (p : Coeff) :
    eval t (linear f p) = atNat t f * eval t p := by
  rw [linear,eval_plus,eval,eval_times,eval_times,atNat]
  push_cast
  ring

theorem at_add (t : ℕ) (f g : Line) : atNat t (add f g) = atNat t f + atNat t g := by
  simp only [atNat,add]
  ring

theorem sound_le (t : ℕ) (h : le p q = true) : eval t p ≤ eval t q := by
  induction p generalizing q with
  | nil => exact nonneg t q
  | cons x p ih =>
    cases q with
    | nil =>
      simp only [le,Bool.and_eq_true,decide_eq_true_eq] at h
      simp only [eval,h.1,Nat.cast_zero,zero_add]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (ih h.2)
    | cons y q =>
      simp only [le,Bool.and_eq_true,decide_eq_true_eq] at h
      rw [eval,eval]
      exact add_le_add (by exact_mod_cast h.1) (mul_le_mul_of_nonneg_left (ih h.2) (by positivity))

theorem sound_lt (t : ℕ) (h : lt p q = true) : eval t p < eval t q := by
  cases p <;> cases q <;> simp only [lt,Bool.false_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  rw [eval,eval]
  exact add_lt_add_of_lt_of_le (by exact_mod_cast h.1)
    (mul_le_mul_of_nonneg_left (sound_le t h.2) (by positivity))

end Order27.Balance.Poly
