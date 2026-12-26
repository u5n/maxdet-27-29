import Global27.Poly

/-! # Reading a row of dot products via one integer multiplication -/
namespace Global27.Packed
open Finset Archive27

def bias (w : ℕ) := 1 <<< (w-1)

def balanced (w x i : ℕ) : ℤ := (lane w x i:ℤ) - bias w

def padded (w n : ℕ) (x : ℤ) : ℕ := (x + (ones w n:ℤ)*bias w).toNat

def thin (w n x a : ℕ) :=
  decide (x < 1 <<< (w*n) ∧ (x &&& (ones w n * a)) = x)

variable {w m n i k a x y : ℕ} {f g : FunctionZ}

theorem twice (hw : 0 < w) : 2^w = 2*bias w := by
  rw [bias,Nat.shiftLeft_eq,one_mul,←pow_succ',Nat.sub_add_cancel hw]

theorem get_balanced (hw : 0 < w) (h : ∀ i < n, |f i| < (bias w:ℤ)) (hi : i < n) :
    balanced w (padded w n (poly w n f)) i = f i := by
  let p := fun k => (f k + (bias w:ℤ)).toNat
  have cast (k) (hk : k < n) : (p k:ℤ) = f k + (bias w:ℤ) :=
    Int.toNat_of_nonneg (by have := abs_lt.mp (h k hk);omega)
  have small (k) (hk : k < n) : p k < 2^w := by
    have := abs_lt.mp (h k hk)
    rw [twice hw]
    have := cast k hk
    omega
  have eq : padded w n (poly w n f) = spread w p n := by
    rw [padded,ones_poly hw,←Int.toNat_natCast (spread w p n),spread_poly]
    congr 1
    unfold poly
    rw [←Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    dsimp only
    rw [cast j (mem_range.mp hj),add_mul]
  rw [balanced,eq,lane_spread small hi,cast i hi]
  ring

theorem thin_spec (hw : 0 < w) (ha : a < 2^w) (h : thin w n x a = true) :
    x < 2^(w*n) ∧ ∀ i < n, lane w x i ≤ a := by
  rw [thin,decide_eq_true_eq,Nat.shiftLeft_eq,one_mul] at h
  refine ⟨h.1,fun i hi => ?_⟩
  have at_i := congrArg (fun z => lane w z i) h.2
  rw [lane_and,broadcast hw hi ha] at at_i
  exact at_i.symm.trans_le Nat.and_le_right

theorem product (hw : 0 < w) {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (bound : n*(a*b) < (bias w:ℤ))
    (hf : ∀ i < m, |f i| ≤ a) (hg : ∀ i < n, |g i| ≤ b) (hk : k < m+n) :
    balanced w (padded w (m+n) (poly w m f * poly w n g)) k =
      coeff m n f g k := by
  rw [convolution]
  exact get_balanced hw (fun j _ => (coeff_abs ha hb hf hg j).trans_lt bound) hk

theorem read_row {q : ℕ} (hw : 0 < w) (hi : i < q)
    {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (bound : n*(a*b) < (bias w:ℤ)) (hf : ∀ i < q*n, |f i| ≤ a)
    (hg : ∀ i < n, |g i| ≤ b) (hn : 0 < n) :
    balanced w (padded w (q*n+n) (poly w (q*n) f * poly w n g)) (i*n+(n-1)) =
      ∑ j ∈ range n, f (i*n+(n-1-j))*g j := by
  have e : i*n+n ≤ q*n := by rw [←Nat.succ_mul];exact Nat.mul_le_mul_right n hi
  rw [product hw ha hb bound hf hg (by omega)]
  refine Finset.sum_congr rfl fun j hj => ?_
  have h := mem_range.mp hj
  rw [term,ite_eq_left (by omega),show i*n+(n-1)-j=i*n+(n-1-j) by omega]

theorem shift (w x n i : ℕ) : lane w (x >>> (w*n)) i = lane w x (n+i) := by
  rw [lane,lane,Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul,←pow_add,Nat.mul_add]

def stride (w d n x a : ℕ) :=
  decide ((x &&& (ones (w*d) n * ((1 <<< w)-1))) = ones (w*d) n * a)

theorem stride_spec {d : ℕ} (hw : 0 < w) (hd : 0 < d)
    (ha : a < 2^w) (h : stride w d n x a = true) (hi : i < n) :
    lane w x (i*d) = a := by
  have wide : 2^w ≤ 2^(w*d) := Nat.pow_le_pow_right (by decide)
    (Nat.le_mul_of_pos_right _ hd)
  have pos := Nat.mul_pos hw hd
  rw [stride,decide_eq_true_eq,Nat.shiftLeft_eq,one_mul] at h
  have eq := congrArg (fun z => lane (w*d) z i) h
  rw [lane_and,broadcast pos hi (show 2^w-1<2^(w*d) by omega),
    broadcast pos hi (ha.trans_le wide),Nat.and_two_pow_sub_one_eq_mod] at eq
  rw [←Nat.add_zero (i*d),←lane_nested (by omega : 0 < d),lane_zero]
  exact eq

end Global27.Packed
