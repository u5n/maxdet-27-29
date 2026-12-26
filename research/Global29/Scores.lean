import Global29.Prefix

/-!
# A lower bound for the price of distinguishing old twins

Digits are z with off-diagonal Gram entry 1+4z. The price (3z²+z)/2
takes the values 0,1,2,5,7,… at z=0,−1,1,−2,2,… .
When all fibers have size at most t, at most t rows have price zero
and at most |J|t rows have price one on any distinguishing set J.
-/

namespace Global29
open Exact Matrix Fibre

def digit (x : ℤ) := (x-1)/4

def pay (x : ℤ) := (3*digit x^2+digit x)/2

theorem pay_eq (x : ℤ) : 2*pay x = 3*digit x^2+digit x := by
  apply Int.mul_ediv_cancel'
  rcases (digit x).even_or_odd with ⟨z,h⟩|⟨z,h⟩
  · rw [h]
    exact ⟨6*z^2+z,by ring⟩
  rw [h]
  exact ⟨6*z^2+7*z+2,by ring⟩

theorem cheap (z : ℤ) : -z ≤ z^2 ∧ z ≤ z^2 := by
  have a : z ≤ 0 ∨ 1 ≤ z := by omega
  constructor
  · rcases show z ≤ -1 ∨ 0 ≤ z by omega with h|h
    · nlinarith
    linarith [sq_nonneg z]
  rcases a with h|h
  · linarith [sq_nonneg z]
  nlinarith

theorem pay_nonneg (x : ℤ) : 0 ≤ pay x := by
  have := cheap (digit x)
  have := sq_nonneg (digit x)
  have := pay_eq x
  omega

variable {X G : Sq 29} {R U F J T : FSet} {d : ℕ} {i j : I}

theorem digit_eq (c : Candidate G d) (i j : I) : G i j = 1+4*digit (G i j) := by
  have := c.residue i j
  unfold digit
  omega

theorem pay_min (c : Candidate G d) (h : G i j ≠ 1) : 1 ≤ pay (G i j) := by
  have g := digit_eq c i j
  have z := pay_eq (G i j)
  have b := cheap (digit (G i j))
  omega

theorem pay_second (c : Candidate G d) (h : G i j ≠ 1) (k : G i j ≠ -3) :
    2 ≤ pay (G i j) := by
  have g := digit_eq c i j
  have z := pay_eq (G i j)
  have b := cheap (digit (G i j))
  omega

def expense (G : Sq 29) (F : FSet) (j : I) := ∑ i ∈ F, pay (G i j)

def unitWord (x y : I) : ℤ := if x=y then -3 else 1

open scoped Classical
noncomputable def fiber (G : Sq 29) (F J : FSet) (v : I → ℤ) :=
  by
    classical
    exact F.filter fun i => ∀ j ∈ J, G i j = v j

theorem Cut.capacity (cut : Cut X R U J T) (sub : F ⊆ R)
    (tw : TwinsOn (A X) R F) (v : I → ℤ) :
    (fiber (gram X) F J v).card ≤ T.card := by
  refine cut.bound tw (Finset.filter_subset _ _) ?_
  intro i hi j hj k hk
  have a := Finset.mem_filter.mp hi
  have b := Finset.mem_filter.mp hj
  have ki : i ≠ k := fun e => Finset.mem_compl.mp (cut.outside hk) (e ▸ sub a.1)
  have kj : j ≠ k := fun e => Finset.mem_compl.mp (cut.outside hk) (e ▸ sub b.1)
  simp [A,rat,shift,ki,kj,a.2 k hk,b.2 k hk]

theorem row_price (c : Candidate G d) (hi : i ∈ F) (J : FSet) :
    1 ≤ (∑ j ∈ J, pay (G i j)) + (if i ∈ fiber G F J (fun _ => 1) then (1:ℤ) else 0) ∧
    2 ≤ (∑ j ∈ J, pay (G i j)) + (if i ∈ fiber G F J (fun _ => 1) then (2:ℤ) else 0) +
      ∑ j ∈ J, if i ∈ fiber G F J (unitWord j) then (1:ℤ) else 0 := by
  have price := Finset.sum_nonneg (s:=J) fun j _ => pay_nonneg (G i j)
  have num : (0:ℤ) ≤ ∑ j ∈ J, if i ∈ fiber G F J (unitWord j) then (1:ℤ) else 0 :=
    Finset.sum_nonneg fun _ _ => by split <;> decide
  by_cases zero : ∀ j ∈ J, G i j = 1
  · have mem : i ∈ fiber G F J (fun _ => 1) := Finset.mem_filter.mpr ⟨hi,zero⟩
    rw [ite_eq_left mem,ite_eq_left mem]
    omega
  push Not at zero
  obtain ⟨k,hk,bad⟩ := zero
  have val := pay_min c bad
  have low : pay (G i k) ≤ ∑ j ∈ J, pay (G i j) :=
    Finset.single_le_sum (f:=fun j => pay (G i j)) (fun _ _ => pay_nonneg _) hk
  by_cases high : 2 ≤ ∑ j ∈ J, pay (G i j)
  · split <;> omega
  have mk : i ∈ fiber G F J (unitWord k) := by
    apply Finset.mem_filter.mpr
    refine ⟨hi,fun j hj => ?_⟩
    unfold unitWord
    split
    next e =>
      subst j
      by_contra ne
      have := pay_second c bad ne
      omega
    next e =>
      by_contra ne
      have q : pay (G i j) ≤ ∑ z ∈ J.erase k, pay (G i z) :=
        Finset.single_le_sum (f:=fun z => pay (G i z)) (fun _ _ => pay_nonneg _)
          (Finset.mem_erase.mpr ⟨Ne.symm e,hj⟩)
      rw [← Finset.add_sum_erase _ _ hk] at high
      have := pay_min c ne
      omega
  have extra := Finset.single_le_sum
    (f:=fun j => if i ∈ fiber G F J (unitWord j) then (1:ℤ) else 0)
    (fun _ _ => by split <;> decide) hk
  rw [ite_eq_left mk] at extra
  have enough : 1 ≤ ∑ j ∈ J, if i ∈ fiber G F J (unitWord j) then (1:ℤ) else 0 := extra
  split <;> omega

theorem bill (G : Sq 29) (F J : FSet) (v : I → ℤ) (q : ℤ) :
    (∑ i ∈ F, if i ∈ fiber G F J v then q else 0) =
      (fiber G F J v).card*q := by
  rw [← Finset.sum_filter]
  have eq : F.filter (fun i => i ∈ fiber G F J v) = fiber G F J v := by
    ext i
    simp [fiber]
  rw [eq,Finset.sum_const,nsmul_eq_mul]

theorem Cut.payments (cut : Cut X R U J T) (c : Candidate (gram X) d) (sub : F ⊆ R)
    (tw : TwinsOn (A X) R F) :
    (F.card:ℤ) ≤ (∑ j ∈ J, expense (gram X) F j) + T.card ∧
    2*(F.card:ℤ) ≤ (∑ j ∈ J, expense (gram X) F j) + ((J.card:ℤ)+2)*T.card := by
  have lo := Finset.sum_le_sum fun i (hi : i ∈ F) => (row_price c hi J).1
  have hi := Finset.sum_le_sum fun i (hi : i ∈ F) => (row_price c hi J).2
  have e : (∑ i ∈ F, ∑ j ∈ J, pay (gram X i j)) = ∑ j ∈ J, expense (gram X) F j :=
    Finset.sum_comm
  have add (v : I → ℤ) : ((fiber (gram X) F J v).card:ℤ) ≤ T.card :=
    by exact_mod_cast cut.capacity sub tw v
  have a := add (fun _ => 1)
  have b : (∑ i ∈ F, ∑ j ∈ J, if i ∈ fiber (gram X) F J (unitWord j) then (1:ℤ) else 0)
      ≤ (J.card:ℤ)*T.card := by
    rw [Finset.sum_comm]
    simp only [bill,mul_one]
    exact (Finset.sum_le_sum fun j (_ : j ∈ J) => add (unitWord j)).trans_eq
      (by rw [Finset.sum_const,nsmul_eq_mul])
  simp only [Finset.sum_add_distrib,e,bill,Finset.sum_const,nsmul_eq_mul] at lo hi
  constructor <;> linarith only [a,b,lo,hi]

#check Cut.payments
#print axioms Cut.payments
end Global29
