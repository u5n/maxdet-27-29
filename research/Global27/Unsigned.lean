import Global27.Digits

/-! # Nonnegative convolution with no carries at any digit -/
namespace Global27.Packed
open Archive27 (lane spread)
open Finset
variable {w m n k q i : ℕ} {f g : ℕ → ℕ}

theorem term_nat (m : ℕ) (f g : ℕ → ℕ) (k j : ℕ) :
    0 ≤ term m (fun t => (f t:ℤ)) (fun t => (g t:ℤ)) k j := by
  unfold term
  split <;> positivity

theorem unsigned_product {a b : ℕ}
    (bound : n*(a*b) < 2^w) (hf : ∀ i < m, f i ≤ a)
    (hg : ∀ i < n, g i ≤ b) (hk : k < m+n) :
    (lane w (spread w f m * spread w g n) k : ℤ) =
      coeff m n (fun t => (f t:ℤ)) (fun t => (g t:ℤ)) k := by
  let h := coeff m n (fun t => (f t:ℤ)) (fun t => (g t:ℤ))
  have pos (j) : 0 ≤ h j := Finset.sum_nonneg (fun u _ => term_nat m f g j u)
  have low (j) (_ : j < m+n) : (h j).toNat < 2^w := by
    rw [Int.toNat_lt (pos j)]
    refine (le_abs_self _).trans_lt (lt_of_le_of_lt
      (coeff_abs (a:=(a:ℤ)) (b:=(b:ℤ)) (by positivity) (by positivity)
        (fun x hx => ?_) (fun y hy => ?_) j) (by exact_mod_cast bound))
    · rw [Int.abs_natCast];exact_mod_cast hf x hx
    rw [Int.abs_natCast];exact_mod_cast hg y hy
  have eq : spread w f m * spread w g n = spread w (fun j => (h j).toNat) (m+n) := by
    apply Int.ofNat_inj.mp
    rw [Nat.cast_mul,spread_poly,spread_poly,spread_poly,convolution]
    have z : (fun j => (((h j).toNat:ℕ):ℤ)) = h := funext fun j => Int.toNat_of_nonneg (pos j)
    rw [z]
  rw [eq,Archive27.lane_spread low hk,Int.toNat_of_nonneg (pos k)]

theorem unsigned_row {a b : ℕ} (hi : i < q) (hn : 0 < n)
    (bound : n*(a*b) < 2^w) (hf : ∀ i < q*n, f i ≤ a)
    (hg : ∀ i < n, g i ≤ b) :
    (lane w (spread w f (q*n)*spread w g n) (i*n+(n-1)) : ℤ) =
      ∑ j ∈ range n, (f (i*n+(n-1-j)):ℤ)*g j := by
  have e : i*n+n ≤ q*n := by rw [←Nat.succ_mul];exact Nat.mul_le_mul_right n hi
  rw [unsigned_product bound hf hg (by omega : i*n+(n-1) < q*n+n),coeff]
  refine Finset.sum_congr rfl fun j hj => ?_
  have h := mem_range.mp hj
  rw [term,ite_eq_left (by omega),show i*n+(n-1)-j=i*n+(n-1-j) by omega]

theorem repeat_one (hw : 0 < w) (n : ℕ) :
    Archive27.ones w n = spread w (fun _ => 1) n := by
  rw [Archive27.ones,Nat.shiftLeft_eq,Nat.shiftLeft_eq,one_mul,one_mul,
    ←Archive27.spread_geom,Nat.add_sub_cancel,
    Nat.mul_div_cancel _ (by have := Nat.one_lt_two_pow hw.ne';omega)]

end Global27.Packed
