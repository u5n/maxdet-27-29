import Global29.Plane

/-!
# An integral obstruction in a centered 14 by 14 rectangle

Two sign rows of length 14 with zero sums have dot product 2 modulo 4.
The square of that dot product is 4 modulo 32. Summing 14 of these
squares contradicts the diagonal value 28·14 forced by the cubic.
-/
namespace Global29
open Exact Matrix Overlap

variable {n : ℕ} {U V : SetN n} {X : Sq n} {S P B : Q n}

def shell (X : Sq n) (U V : SetN n) : Sq n :=
  Matrix.of fun i j => if i ∈ U ∧ j ∈ V then X i j else 0

theorem shell_rat (X : Sq n) (U V : SetN n) :
    rat (shell X U V) = mask U*rat X*mask V := by
  ext i j
  rw [mul_mask,mask_mul]
  by_cases hi : i ∈ U <;> by_cases hj : j ∈ V <;> simp [rat,shell,hi,hj]

theorem shell_cubic (X : Sq n) :
    rat (X*Xᵀ*X) = rat X*(rat X)ᵀ*rat X := by
  rw [rat,Matrix.map_mul,Matrix.map_mul]
  rfl

theorem shell_balanced (Y : Q n) (l : Trim B V S) (a : Anchor B V)
    (eq : Y*S=rat (shell X U V)) : ∀ i ∈ U, ∑ j ∈ V, X i j = 0 := by
  intro i hi
  apply Int.cast_injective (α:=ℚ)
  rw [Int.cast_sum,Int.cast_zero]
  have h : ∑ j ∈ V, (Y*S) i j=0 := by
    simp only [Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum,l.sums a,mul_zero,Finset.sum_const_zero]
  rw [eq] at h
  exact (Finset.sum_congr rfl (fun j hj => by simp [rat,shell,hi,hj])).trans h

theorem shell_real {Y : Sq n} (i j : Fin n) (d : ℤ)
    (h : rat Y*(rat Y)ᵀ*rat Y=(d:ℚ) • rat Y) :
    (Y*Yᵀ*Y) i j=d*Y i j := by
  rw [← shell_cubic] at h
  apply Int.cast_injective (α:=ℚ)
  simpa [rat] using congrArg (fun M : Q n => M i j) h

theorem shell_dot {i k : Fin n} (hi : i ∈ U) (hk : k ∈ U) (V : SetN n) (X : Sq n) :
    (shell X U V*(shell X U V)ᵀ) i k = ∑ j ∈ V, X i j*X k j := by
  simp [Matrix.mul_apply,shell,hi,hk,ite_mul,mul_ite]

theorem dot_mod (s : Signs X) (v : V.card=14) (i k : Fin n)
    (x : ∑ j ∈ V, X i j = 0) (y : ∑ j ∈ V, X k j = 0) :
    32 ∣ (∑ j ∈ V, X i j*X k j)^2 - 4 := by
  have val (j) (_ : j ∈ V) : 4 ∣ X i j*X k j+X i j+X k j+1 := by
    rcases s i j with a|a <;> rcases s k j with b|b <;> rw [a,b] <;> decide
  have t := Finset.dvd_sum val
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,x,y,
    Finset.sum_const,nsmul_eq_mul,v] at t
  let z := ∑ j ∈ V, X i j*X k j
  have dv : 4 ∣ z-2 := by unfold z;omega
  obtain ⟨a,ha⟩ := dv
  have e : z=4*a+2 := by omega
  change 32 ∣ z^2-4
  rw [e]
  rcases a.even_or_odd with ⟨b,h⟩|⟨b,h⟩
  · exact ⟨2*b^2+b,by rw [h];ring⟩
  exact ⟨2*b^2+3*b+1,by rw [h];ring⟩

theorem no_fourteen (s : Signs X) (u : U.card=14) (v : V.card=14)
    (sum : ∀ i ∈ U, ∑ j ∈ V, X i j = 0)
    (cubic : rat (shell X U V)*(rat (shell X U V))ᵀ*rat (shell X U V) =
      (28:ℚ) • rat (shell X U V)) : False := by
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < U.card by omega)
  let Y := shell X U V
  let D := Y*Yᵀ
  have sym : Dᵀ = D := by simp [D]
  have diag : D i i=14 := by
    rw [show D i i = _ from shell_dot hi hi V X]
    have sq (j) (_ : j ∈ V) : X i j * X i j=1 := by
      rcases s i j with h|h <;> rw [h] <;> decide
    rw [Finset.sum_congr rfl sq,Finset.sum_const,nsmul_eq_mul,v];norm_num
  have row (k) (hk : k ∈ U) : 32 ∣ D i k ^ 2 - 4 := by
    rw [show D i k = _ from shell_dot hi hk V X]
    exact dot_mod s v i k (sum i hi) (sum k hk)
  have t := Finset.dvd_sum row
  rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,u] at t
  have e : D*Y=(28:ℤ) • Y := by
    ext j k
    exact shell_real j k 28 (by push_cast;exact cubic)
  have eq : (∑ k ∈ U, D i k ^ 2)=28*D i i := by
    have all : D*D=(28:ℤ) • D := by
      change D*(Y*Yᵀ)=_
      rw [← Matrix.mul_assoc,e,Matrix.smul_mul]
    have extr (k) (hk : k ∉ U) : D i k=0 := by
      simp [D,Y,shell,Matrix.mul_apply,hk]
    rw [← smul_eq_mul,← Matrix.smul_apply,← all,Matrix.mul_apply]
    have z (k) (_ : k ∈ U) : D i k ^ 2 = D i k * D k i := by
      have b : D k i=D i k := congrArg (fun M : Sq n => M i k) sym
      rw [b,sq]
    rw [Finset.sum_congr rfl z]
    exact Finset.sum_subset (Finset.subset_univ _) (fun k _ hk => by rw [extr k hk,zero_mul])
  rw [eq,diag] at t
  exact (by decide : ¬ (32:ℤ) ∣ 28*14-(14:ℕ)*(4:ℤ)) t

#check no_fourteen
#print axioms no_fourteen
end Global29
