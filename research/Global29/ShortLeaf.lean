import Global29.ShortRows
import Upper29.Place

/-! Signed equations from the packed positive-integer checks. -/
namespace Global29.Short
open Matrix Exact Upper29
set_option maxHeartbeats 1400000

def base (t : ℕ) : Vec 27 := fun i => (coef t i:ℤ)-M
def delta (t : ℕ) : Vec 27 := fun i => (quot t i:ℤ)-128
def edge (word : ℕ) : Vec 27 := fun i => 4*(digit word i:ℤ)-27
def newC (t : ℕ) : ℤ := last t
def evenC (t : ℕ) : ℤ := (offset t:ℤ)-8388608

def energy (A : Sq 27) (x b : Vec 27) (q : ℤ) :=
  b ⬝ᵥ (A *ᵥ b + q • x) + q*(b ⬝ᵥ x + 29*q)

structure Good (A : Sq 27) (x : Vec 27) (m E t : ℕ) : Prop where
  odd : Odd ((∑ i, base t i) + newC t)
  even : Even (evenC t)
  system : A *ᵥ base t + newC t • x = (m:ℤ) • delta t
  short : energy A x (base t) (newC t) + (evenC t)^2 * E < 29*(m:ℤ)^2

variable {g : Raw} {word m t E : ℕ}

private theorem raw (check : (units g).all small=true) (i j : Fin 27) :
    g.mat 27 j i = 4*(coeff (g.col i) j:ℤ)-127 + if j=i then 28 else 0 := by
  have lo := range_val check i j i.isLt j.isLt
  simp only [Raw.mat,Matrix.of_apply,Raw.cell,Fin.val_inj,coeff]
  omega

private theorem expand (check : (units g).all small=true) (t : ℕ) (i : Fin 27) :
    ∑ j, base t j * g.mat 27 j i =
       4*(inner g t i:ℤ) - 127*count t - 4*M*(mass g i:ℤ) +
       3429*M + 28*base t i := by
  have term (j : Fin 27) :
      base t j * g.mat 27 j i =
        4*((coef t j:ℤ)*coeff (g.col i) j) - 127*coef t j -
        4*M*(coeff (g.col i) j:ℤ) + 127*M + (if j=i then 28*base t i else 0) := by
    rw [raw check]
    unfold base
    split
    · rename_i h;rw [h];ring
    ring
  simp only [term,inner,count,mass,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte,← Finset.mul_sum,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_sum,Nat.cast_mul]
  ring

theorem exact_system (check : (units g).all small=true) (hm : m<274877906944)
    (sy : (g.mat 27)ᵀ=g.mat 27) (ok : checkRows g word m E t=true) :
    g.mat 27 *ᵥ base t + newC t • edge word = (m:ℤ) • delta t := by
  funext i
  have eq := congrArg (Nat.cast : ℕ → ℤ) (row_eq check hm ok i)
  simp only [lhs,rhs,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] at eq
  rw [Pi.add_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,
    ← sy,mulVec_transpose,vecMul,dotProduct,expand check]
  unfold newC edge delta base
  linear_combination eq

private theorem parity (ok : checkRows g word m E t=true) :
    Odd ((∑ i, base t i) + newC t) ∧ Even (evenC t) := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
  rw [spread_eq,count_eq,beq_iff_eq] at a
  rw [beq_iff_eq] at b
  simp only [Int.odd_iff,Int.even_iff,base,newC,evenC,Finset.sum_sub_distrib,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← Nat.cast_sum]
  unfold count at a
  unfold M
  omega

private theorem dot1 (t : ℕ) :
    base t ⬝ᵥ delta t =
      (∑ i : Fin 27, (coef t i:ℤ)*quot t i) + 3456*M -
        (128*(count t:ℤ) + M*(∑ i : Fin 27, (quot t i:ℤ))) := by
  have h (i : Fin 27) : base t i * delta t i =
      (coef t i:ℤ)*quot t i + 128*M - (128*coef t i + M*(quot t i:ℤ)) := by
    unfold base delta;ring
  simp only [dotProduct,h,count,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_sum]
  ring

private theorem dot2 (t word : ℕ) :
    base t ⬝ᵥ edge word =
      4*(∑ i : Fin 27, (coef t i:ℤ)*digit word i) + 729*M -
        (4*M*(∑ i : Fin 27, (digit word i:ℤ)) + 27*count t) := by
  have h (i : Fin 27) : base t i * edge word i =
      4*((coef t i:ℤ)*digit word i) + 27*M -
        (4*M*(digit word i:ℤ) + 27*coef t i) := by
    unfold base edge;ring
  simp only [dotProduct,h,count,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_sum]
  ring

private theorem norm (ok : checkRows g word m E t=true)
    (sys : g.mat 27 *ᵥ base t + newC t • edge word = (m:ℤ) • delta t) :
    energy (g.mat 27) (edge word) (base t) (newC t) + (evenC t)^2 * E < 29*(m:ℤ)^2 := by
  have cut := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).2
  have b (i : ℕ) (_ : i<27) := coef_le t i
  have d (i : ℕ) (_ : i<27) : quot t i≤1099511627776 := le_trans (quot_le t i) (by decide)
  have x (i : ℕ) (_ : i<27) : digit word i≤1099511627776 :=
    le_trans (digit_le word i) (by decide)
  rw [spread_eq,qforward,xforward,qback,xback,count_eq,
    total_low d le_rfl,total_low x le_rfl,tap_eq b d,tap_eq b x] at cut
  have bound := Int.ofNat_lt.mpr cut
  have j : ((offset t-8388608+(8388608-offset t):ℕ):ℤ) = |evenC t| := by
    unfold evenC
    rw [abs_eq_max_neg]
    omega
  simp only [j,Nat.cast_add,Nat.cast_mul,Nat.cast_sum,Nat.cast_ofNat] at bound
  rw [energy,sys,dotProduct_smul,smul_eq_mul,dot1,dot2,newC]
  have sq := sq_abs (evenC t)
  linear_combination bound - (E:ℤ)*sq

theorem good (check : (units g).all small=true) (hm : m<274877906944)
    (sy : (g.mat 27)ᵀ=g.mat 27) (ok : checkRows g word m E t=true) :
    Good (g.mat 27) (edge word) m E t := by
  obtain ⟨a,b⟩ := parity ok
  have sys := exact_system check hm sy ok
  exact ⟨a,b,sys,norm ok sys⟩

end Global29.Short
