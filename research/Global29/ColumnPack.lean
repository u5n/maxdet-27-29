import Global29.ColumnKernel
import Global29.ShortPack

/-! Exact packed class sums for the mixed complementary minor. -/
namespace Global29.Column
open Upper29
set_option exponentiation.threshold 2048
set_option maxRecDepth 7000
set_option maxHeartbeats 1500000
namespace Core
open Short in
theorem tap8_eq {f h : ℕ → ℕ} (s : ∀ i<8, f i≤1099511627776) (t : ∀ i<8, h i≤1099511627776) :
    tap8 (low f 8) (high h 8) = ∑ i : Fin 8, f i*h i := by
  obtain ⟨a,z,eq,bd⟩ := window s t (by decide)
  have pos := pow_pos radixPos 8
  have short : z<radix^8 := by
    apply lt_of_mul_lt_mul_right _ radixPos.le
    apply lt_of_le_of_lt bd
    rw [mul_comm (radix^8)]
    exact Nat.mul_lt_mul_of_pos_right (by decide) pos
  have bound : dots f h 8 ≤ 8 * (1099511627776*1099511627776) := by
    simpa [dots] using Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
      Nat.mul_le_mul (s (i:Fin 8) i.isLt) (t i i.isLt)
  have main : dots f h 8 < radix := lt_of_le_of_lt bound (by decide)
  rw [tap8,Nat.shiftRight_eq_div_pow,show 2^1792=radix^7 by rw [radix,← pow_mul],
    radixCut,show ∀ x : ℕ, x &&& (radix-1)=x%radix from
      fun x => Nat.and_two_pow_sub_one_eq_mod x 256]
  change low f 8 * high h 8 / radix^7 % radix = dots f h 8
  rw [← Nat.mul_div_mul_right _ _ radixPos, mul_assoc,← pow_succ,eq,
    pow_succ radix 8,mul_comm (radix^8) radix,← mul_assoc,
    ← add_mul,add_comm _ z,Nat.add_mul_div_right _ _ pos,
    Nat.div_eq_of_lt short,zero_add,mul_comm a radix,Nat.mul_add_mod,
    Nat.mod_eq_of_lt main]

def bounded (x : ℕ) : Prop := ∃ f : ℕ → ℕ,
    x = Short.low f 8 ∧ ∀ i<8, f i≤1099511627776

variable {a : Core} {x y : ℕ} {f : ℕ → ℕ}

theorem digit_low (hf : ∀ i<8, f i≤1099511627776) (i : ℕ) (hi : i<8) :
    digit (Short.low f 8) i = (f i:ℤ)-32 := by
  have sm (j) (hj : j<8) : f j<Short.radix := lt_of_le_of_lt (hf j hj) (by decide)
  rw [digit,Nat.shiftRight_eq_div_pow,pow_mul,Short.radixCut,
    show ∀ x : ℕ, x &&& (Short.radix-1)=x%Short.radix from
      fun x => Nat.and_two_pow_sub_one_eq_mod x 256]
  exact congrArg (fun n : ℕ => (n:ℤ)-32) (Short.low_lane sm hi)

theorem total_eq (hx : bounded x) :
    (Short.total x : ℤ) = 256 + ∑ i : Fin 8, digit x i := by
  obtain ⟨f,ef,hf⟩ := hx
  rw [ef]
  rw [Short.total_low hf (by decide)]
  simp [digit_low hf _ (Fin.isLt _),Finset.sum_sub_distrib]

theorem shifted_eq (al : a.aligned x = true) (i : ℕ) (hi : i<8) :
    (a.shifted x i:ℤ) = a.cov x i + 34359738368 ∧ a.shifted x i ≤ 1099511627776 := by
  have ⟨_,_⟩ := of_decide_eq_true (every_iff.mp al i hi)
  unfold shifted
  omega

theorem dense_eq (al : a.aligned x = true) (hy : bounded y) :
    (tap8 y (a.dense x):ℤ) = total (fun i => a.cov x i * digit y i) 8 +
       32*total (a.cov x) 8+34359738368*(Short.total y:ℤ) := by
  obtain ⟨f,ef,hf⟩ := hy
  rw [ef]
  rw [dense,tap8_eq hf (fun i h => (shifted_eq al i h).2),total_fin,total_fin,
    Short.total_low hf (by decide),Nat.cast_sum,Nat.cast_sum,Finset.mul_sum,
    Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Nat.cast_mul,(shifted_eq al i i.isLt).1,digit_low hf i i.isLt]
  ring

theorem mixed_eq (pos : 0 < a.q) (al : a.aligned x = true) (hy : bounded y) :
    (a.mixed x y:ℤ) = (total (fun i => a.cov x i * digit y i) 8 -
      (a.q:ℤ)*(27+(Short.total x:ℤ)-(Short.total y:ℤ)))%(4*(a.q:ℤ)) := by
  have hp : 0 < (4*(a.q:ℤ)) := by omega
  unfold mixed phase shift
  push_cast
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hp.ne'),
    Int.toNat_of_nonneg (Int.emod_nonneg _ hp.ne'),dense_eq al hy,
    Int.add_emod_emod,add_right_comm _ (_ % _) _,Int.add_emod_emod]
  congr 1
  ring

end Core
end Global29.Column
