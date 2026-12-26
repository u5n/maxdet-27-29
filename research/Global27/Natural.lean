import Global27.Offsets

/-! # Scalar correctness of a nonnegative-integer profile engine -/
namespace Global27.Packed.Box
open Exact Matrix
open Archive27 (spread lane)

def payload (x : Vec) (i : ℕ) := (x i+32).toNat
def spare (x : Vec) (i j : ℕ) := if j < i then payload x j else 0
def packed (p : Box) (x : Vec) (i : ℕ) := spread p.w (payload x) i

variable {p : Box} {i j r : ℕ} {x : Vec}

theorem letter_eq (b : Band r x) (hj : j < r) : (payload x j:ℤ) = x j+32 := by
  have := b.letters j hj
  rw [payload,Int.toNat_of_nonneg (by omega)]

theorem payload_bound (b : Band r x) (hj : j < r) : payload x j ≤ 39 := by
  have := b.letters j hj
  have := letter_eq b hj
  omega

theorem spare_bound (b : Band r x) (i j : ℕ) (hj : j < r) : spare x i j ≤ 39 := by
  unfold spare
  split
  · exact payload_bound b hj
  decide

theorem padding_raw (ht : i ≤ r) (w : ℕ) (x : Vec) :
    spread w (payload x) i = spread w (spare x i) r ∧
    weight (payload x) i = weight (spare x i) r := by
  induction r,ht using Nat.le_induction with
  | base =>
    have h (n) (h : n ≤ i) :
        spread w (payload x) n = spread w (spare x i) n ∧
        weight (payload x) n = weight (spare x i) n := by
      induction n with
      | zero => exact ⟨rfl,rfl⟩
      | succ n ih =>
        obtain ⟨a,b⟩ := ih (by omega)
        have e : spare x i n = payload x n := ite_eq_left h
        rw [spread,spread,a,e]
        refine ⟨rfl,?_⟩
        rw [weight,weight,Finset.sum_range_succ,Finset.sum_range_succ,e]
        exact congrArg (· + payload x n) b
    exact h i le_rfl
  | succ n hn ih =>
    rw [spread,show spare x i n=0 from ite_eq_right hn.not_gt,Nat.zero_shiftLeft,add_zero]
    refine ⟨ih.1,?_⟩
    rw [weight,weight,Finset.sum_range_succ,show spare x i n=0 from ite_eq_right hn.not_gt,add_zero]
    exact ih.2

theorem cost (h : p.ready=true) (g : Good p.g p.r) (hi : i ≤ p.r) :
    (p.cost0 i:ℤ) = (mat p.g i).det := by
  rw [cost0,determinant h g hi,Int.toNat_of_nonneg (g.down hi).pos.le]

theorem coords (h : p.ready=true) (b : Band p.r x) (hi : i < p.r) :
    (↑(lane p.w (p.blockAt i * p.packed x i) (p.r-1) + p.bias0):ℤ) -
      ↑(p.quota i + p.center * weight (payload x) i) =
      (∑ k : Fin i, p.readAt i k * x k) - p.d i * 32 := by
  have l : 0 < p.r := by omega
  have t : i < p.count := by unfold count;omega
  have pad := padding_raw hi.le p.w x
  let f := spare x i
  rw [packed,pad.1,pad.2,rawShort h l t (spare_bound b i),
    rawEvaluation h l t (spare_bound b i)]
  have q := truncate h hi (fun k => (f k:ℤ)-32)
  change (∑ k : Fin p.r, p.readAt i k * ((f k:ℤ)-32)) = _
  rw [q,show f i=0 from ite_eq_right (Nat.lt_irrefl _),Nat.cast_zero,zero_sub,mul_neg,
    ←sub_eq_add_neg]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show f k=payload x k from ite_eq_left k.isLt,letter_eq b (k.isLt.trans hi)]
  ring

def prefixMag (p : Box) (i w m t : ℕ) :=
  let u := lane p.w (p.blockAt i*w) (p.r-1)+p.bias0
  let v := p.quota i+p.center*m
  mag (u+p.cost0 i*t) v

def amount (p : Box) (i w m e t : ℕ) :=
  let z := p.prefixMag i w m t
  p.cost0 (i+1)*e-z*z

theorem prefix_square (h : p.ready=true) (g : Good p.g p.r) (b : Band p.r x)
    (hi : i < p.r) :
    let z := p.prefixMag i (p.packed x i) (weight (payload x) i) (payload x i)
    ((z*z:ℕ):ℤ) =
      ((mat p.g i).det*x i - ((mat p.g i).adjugate *ᵥ proj (chart p.g i) i) ⬝ᵥ proj x i)^2 := by
  dsimp only [prefixMag]
  rw [mag_sq,Nat.cast_add,Nat.cast_mul,cost h g hi.le,letter_eq b hi]
  have eq := coords h b hi
  have q : (∑ k : Fin i, p.readAt i k * x k) = p.lead i ⬝ᵥ proj x i := rfl
  rw [q,vector h g hi (determinant h g hi.le),neg_dotProduct,determinant h g hi.le] at eq
  congr 1
  linarith only [eq]

end Global27.Packed.Box
