import Panel26.Basic

/-!
# Splitting a common integer divisor of a product of linear forms

The pair (m,0) and all pairs (hᵢ,kᵢ) generate a set of integral pairs
closed under subtracting a multiple. Every generated pair has product
divisible by m. Minimize its positive first coordinate r and put s=m/r.
Division with remainder and the mixed divisibilities force r to divide
each hᵢ and s to divide each kᵢ. No primality or nonvanishing hypothesis
on either linear form is needed.
-/

namespace Panel26

namespace Factor

inductive Pair (h k : Row) (m : ℤ) : ℤ → ℤ → Prop
  | col (i : I) : Pair h k m (h i) (k i)
  | base : Pair h k m m 0
  | submul {a b c d : ℤ} (p : Pair h k m a b) (q : Pair h k m c d) (t : ℤ) :
      Pair h k m (a - c*t) (b - d*t)

variable {h k : Row} {m a b c d : ℤ}

theorem Pair.test (p : Pair h k m a b)
    (cross : ∀ i j, m ∣ h i * k j + h j * k i) (i : I) :
    m ∣ a * k i + h i * b := by
  induction p with
  | col j => exact cross j i
  | base => simp
  | @submul x y z w _ _ t u v =>
    rw [show (x-z*t)*k i + h i*(y-w*t) =
      (x*k i+h i*y) - (z*k i+h i*w)*t by ring]
    exact dvd_sub u (dvd_mul_of_dvd_left v _)

theorem Pair.mixed (p : Pair h k m a b) (q : Pair h k m c d)
    (cross : ∀ i j, m ∣ h i * k j + h j * k i) :
    m ∣ a*d + c*b := by
  induction q with
  | col i => exact p.test cross i
  | base => simp
  | @submul x y z w _ _ t u v =>
    rw [show a*(y-w*t) + (x-z*t)*b =
      (a*y+x*b) - (a*w+z*b)*t by ring]
    exact dvd_sub u (dvd_mul_of_dvd_left v _)

theorem Pair.product (p : Pair h k m a b)
    (diag : ∀ i, m ∣ h i * k i)
    (cross : ∀ i j, m ∣ h i * k j + h j * k i) : m ∣ a*b := by
  induction p with
  | col i => exact diag i
  | base => simp
  | @submul x y z w p q t u v =>
    rw [show (x-z*t)*(y-w*t) = x*y - (x*w+z*y)*t + (z*w)*t^2 by ring]
    exact dvd_add (dvd_sub u (dvd_mul_of_dvd_left (p.mixed q cross) _))
      (dvd_mul_of_dvd_left v _)

theorem least (h k : Row) (hm : 0 < m) :
    ∃ r z : ℤ, 0 < r ∧ Pair h k m r z ∧ ∀ a b, Pair h k m a b → r ∣ a := by
  classical
  let candidate (n : ℕ) := 0 < n ∧ ∃ z : ℤ, Pair h k m n z
  have exists_c : ∃ n, candidate n :=
    ⟨m.toNat,by omega,0,by rw [Int.toNat_of_nonneg hm.le];exact .base⟩
  let u := Nat.find exists_c
  have hu : candidate u := Nat.find_spec exists_c
  obtain ⟨positive,z,p⟩ := hu
  let r := (u:ℤ)
  have hr : 0 < r := by unfold r;omega
  refine ⟨r,z,hr,p,?_⟩
  intro a b s
  have t : Pair h k m (a % r) (b-z*(a/r)) := by
    rw [Int.emod_def]
    exact s.submul p _
  have lower := Int.emod_nonneg a (ne_of_gt hr)
  have upper := Int.emod_lt_of_pos a hr
  apply Int.dvd_of_emod_eq_zero
  by_contra ne
  have q : candidate (a % r).toNat :=
    ⟨by omega,_,by rw [Int.toNat_of_nonneg lower];exact t⟩
  have e : u ≤ (a % r).toNat := Nat.find_min' exists_c q
  unfold r at *
  omega

end Factor

theorem divide (h k : Row) (m : ℤ) (hm : 0 < m)
    (diag : ∀ i, m ∣ h i * k i)
    (cross : ∀ i j, m ∣ h i * k j + h j * k i) :
    ∃ r s : ℤ, ∃ H K : Row, 0 < r ∧ 0 < s ∧ m = r*s ∧
      (∀ i, h i = r * H i) ∧ ∀ i, k i = s * K i := by
  obtain ⟨r,z,hr,p,div⟩ := Factor.least h k hm
  obtain ⟨s,e⟩ := div _ _ .base
  have hs : 0 < s := pos_of_mul_pos_right (e ▸ hm : 0 < r*s) hr.le
  have dr (i : I) : r ∣ h i := div _ _ (.col i)
  have dz : s ∣ z := by
    have t := p.product diag cross
    rw [e] at t
    exact (mul_dvd_mul_iff_left (ne_of_gt hr)).mp t
  have ds (i : I) : s ∣ k i := by
    have t := p.test cross i
    have q : m ∣ h i * z := by rw [e];exact mul_dvd_mul (dr i) dz
    have y : m ∣ r * k i := (dvd_add_left q).mp t
    rw [e] at y
    exact (mul_dvd_mul_iff_left (ne_of_gt hr)).mp y
  choose H he using dr
  choose K ke using ds
  exact ⟨r,s,H,K,hr,hs,e,he,ke⟩

#print axioms divide

end Panel26
