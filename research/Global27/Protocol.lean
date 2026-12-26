import Global27.Box

/-! # The arithmetic checks on the two stacked arrays -/
namespace Global27.Packed.Box
open Exact Matrix

def d (p : Box) (i : ℕ) := if i=p.r then p.det else p.readAt i i
def a (p : Box) (i j : ℕ) := p.readAt (p.r+i) j

def lower (p : Box) (i : ℕ) :=
  stride p.w 1 (p.r-1-i) (p.big >>> (p.w*(i*p.r))) p.center

def zeroes (p : Box) (y s n : ℕ) :=
  stride p.w p.r n (y >>> (p.w*(s*p.r+(p.r-1)))) (bias p.w)

def test (p : Box) (j : ℕ) :=
  let y := p.prod (p.wide (p.row j))
  p.lower j &&
    (p.atRow y j == p.d (j+1)) &&
    p.zeroes y (j+1) (p.r-1-j) &&
    p.zeroes y p.r j &&
    (p.atRow y (p.r+j) == p.det) &&
    p.zeroes y (p.r+(j+1)) (p.r-1-j)

def ready (p : Box) := p.fits && (p.d 0 == 1) && all p.r p.test

variable {p : Box} {i j s n y : ℕ}

theorem rules (h : p.ready = true) : (p.fits = true ∧ p.d 0=1) ∧
    ∀ j < p.r, p.test j = true := by
  simpa only [ready,Bool.and_eq_true,beq_iff_eq,all_true] using h

theorem tests (h : p.ready = true) (hj : j < p.r) :
    let y := p.prod (p.wide (p.row j))
    ((((p.lower j = true ∧ p.atRow y j = p.d (j+1)) ∧
      p.zeroes y (j+1) (p.r-1-j) = true) ∧
      p.zeroes y p.r j = true) ∧ p.atRow y (p.r+j) = p.det) ∧
      p.zeroes y (p.r+(j+1)) (p.r-1-j) = true := by
  simpa only [test,Bool.and_eq_true,beq_iff_eq] using (rules h).2 j hj

theorem triangular (h : p.ready = true) (lt : i < j) (hj : j < p.r) :
    p.readAt i j = 0 := by
  have b := (tests h (lt.trans hj)).1.1.1.1.1
  have lim : p.center < 2^p.w := by have := p.space;omega
  have q := stride_spec p.width (by decide : 0 < 1) lim b (i:=p.r-1-j) (by omega)
  rw [Nat.mul_one,shift] at q
  rw [readAt,digit,q,sub_self]

theorem zeros (hr : 0 < p.r) (h : p.zeroes y s n = true)
    (low : s ≤ i) (high : i < s+n) : p.atRow y i = 0 := by
  have lim : bias p.w < 2^p.w := by have eq := twice p.width;have := Nat.two_pow_pos p.w;omega
  have q := stride_spec p.width hr lim h (i:=i-s) (by omega)
  have pos : s*p.r+(p.r-1)+(i-s)*p.r=i*p.r+(p.r-1) := by
    rw [Nat.sub_mul,Nat.add_right_comm _ (p.r-1),Nat.add_sub_of_le (Nat.mul_le_mul_right p.r low)]
  rw [shift,pos] at q
  rw [atRow,balanced,q,sub_self]

theorem matrix_tri (h : p.ready = true) {i j : Fin p.r} (le : j ≤ i) :
    (∑ k : Fin p.r, p.readAt i k * cell p.g j k) = if i=j then p.d (i.val+1) else 0 := by
  have t := (tests h j.isLt).1.1.1
  have hi : i.val < p.count := by unfold count;omega
  rw [←matrix (rules h).1.1 j hi]
  rcases le.eq_or_lt with rfl|lt
  · rw [ite_eq_left rfl]
    exact t.1.2
  rw [ite_eq_right lt.ne']
  exact zeros (by omega) t.2 (by omega) (by omega)

theorem matrix_adj (h : p.ready = true) (i j : Fin p.r) :
    (∑ k : Fin p.r, p.a i k * cell p.g j k) = if i=j then p.det else 0 := by
  have t := tests h j.isLt
  have hi : p.r+i.val < p.count := by unfold count;omega
  simp only [a]
  rw [←matrix (rules h).1.1 j hi]
  rcases lt_trichotomy i j with lt|rfl|gt
  · rw [ite_eq_right lt.ne]
    exact zeros (by omega) t.1.1.2 (by omega) (by omega)
  · rw [ite_eq_left rfl]
    exact t.1.2
  rw [ite_eq_right gt.ne']
  exact zeros (by omega) t.2 (by omega) (by omega)

end Global27.Packed.Box
