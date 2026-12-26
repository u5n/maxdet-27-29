import Global29.ShortPack

/-!
# Expansion from compact storage to separated lanes

Each fan multiplies by a fixed copy word and keeps an indicated range.
The check bounds the total carry from the lower copies, including the
copies discarded at each end.
-/
namespace Global29.Short
open Upper29 Upper29.Cover.Ends
set_option exponentiation.threshold 9000
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

def get (t w i : ℕ) := (t >>> (w*i)) &&& ((1 <<< w)-1)

def index (r : Bool) (n i : ℕ) := if r then n-1-i else i

def Fan.good (a : Fan) (n w : ℕ) (r : Bool) :=
  decide (w < 256 ∧ a.cut=2^(w*n)-1 ∧ a.mask < radix^n) &&
  every n (fun i =>
    let j := index r n i
    let b := 2^(a.offset+256*i-w*j)
    decide (w*j ≤ a.offset+256*i ∧
      2^(w*n)*(a.copies%b) < b ∧ a.copies/b % 2^(w*n)=1 ∧
      a.mask/radix^i%radix=2^w-1))

private theorem get_eq (t w i : ℕ) : get t w i=t/2^(w*i)%2^w := by
  rw [get,Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,one_mul,
    Nat.and_two_pow_sub_one_eq_mod]

private theorem fan_lane {a : Fan} {n w i : ℕ} {r : Bool}
    (ok : a.good n w r=true) (t : ℕ) (hi : i<n) :
    a.read t / radix^i % radix = get t w (index r n i) := by
  rw [Fan.good,Bool.and_eq_true,decide_eq_true_eq] at ok
  let j := index r n i
  have hj : j<n := by unfold j index;split<;> omega
  let b := 2^(a.offset+256*i-w*j)
  obtain ⟨off,low,mid,mask⟩ := of_decide_eq_true (every_iff.mp ok.2 i hi)
  let v := t%2^(w*n)
  have cut : t &&& a.cut=v := by
    rw [ok.1.2.1]
    exact Nat.and_two_pow_sub_one_eq_mod _ _
  have bp : 0 < b := by unfold b; positivity
  have small : v*(a.copies%b)<b :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mod_lt t (by positivity)).le) low
  have split : v*a.copies/b = v*(a.copies/b) := by
    calc
      _ = (v*(a.copies%b)+b*(v*(a.copies/b)))/b := by
        rw [mul_left_comm b,← mul_add,Nat.mod_add_div]
      _ = _ := by rw [Nat.add_mul_div_left _ _ bp,Nat.div_eq_of_lt small,zero_add]
  have dv : 2^(w*j)*2^w ∣ 2^(w*n) := by
    rw [← pow_add,← mul_add_one]
    exact pow_dvd_pow _ (Nat.mul_le_mul_left _ hj)
  have read : ((v*a.copies) >>> a.offset)/radix^i%2^w = t/2^(w*j)%2^w := by
    have pw : 2^a.offset*radix^i=b*2^(w*j) := by
      unfold radix b
      rw [← pow_mul,← pow_add,← pow_add,Nat.sub_add_cancel off]
    have red : a.copies/b % (2^(w*j)*2^w)=1 := by
      rw [← Nat.mod_mod_of_dvd _ dv,show a.copies/b%2^(w*n)=1 from mid]
      have wn : 0<w := by
        by_contra! no
        have mw : a.copies/b%2^(w*n)=1 := mid
        simp [show w=0 by omega] at mw
        omega
      apply Nat.mod_eq_of_lt
      rw [← pow_add]
      exact Nat.one_lt_two_pow (by omega)
    rw [Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul,pw,
      ← Nat.div_div_eq_div_mul,split,← Nat.mod_mul_right_div_self,Nat.mul_mod,
      red,mul_one,Nat.mod_mod,show v=t%2^(w*n) from rfl,Nat.mod_mod_of_dvd _ dv,
      Nat.mod_mul_right_div_self]
  have lane (v : ℕ) : v/radix^i=v >>> (256*i) := by
    rw [Nat.shiftRight_eq_div_pow,pow_mul];rfl
  have eq (v : ℕ) : v%radix=v &&& (radix-1) :=
    (Nat.and_two_pow_sub_one_eq_mod v 256).symm
  have eq2 (v : ℕ) : v &&& (2^w-1)=v%2^w := Nat.and_two_pow_sub_one_eq_mod v w
  rw [lane,eq] at mask
  rw [Fan.read,cut,lane,eq,Nat.shiftRight_and_distrib,Nat.and_assoc,
    mask,← lane,eq2,get_eq]
  exact read

private theorem whole {a : Fan} {n w : ℕ} {r : Bool} (ok : a.good n w r=true) (t : ℕ) :
    a.read t = low (fun i => get t w (index r n i)) n := by
  have good := (of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1)
  have small (i : ℕ) (_ : i<n) : get t w (index r n i)<radix := by
    rw [get_eq]
    exact lt_of_lt_of_le (Nat.mod_lt _ (by positivity))
      (Nat.pow_le_pow_right (by decide : 0<2) good.1.le)
  refine eq_lanes (lt_of_le_of_lt Nat.and_le_right good.2.2) (low_small small) ?_
  exact fun i hi => (fan_lane ok _ hi).trans (low_lane small hi).symm

private theorem pass5 : fan40_5.good 5 40 false=true := by decide +kernel
private theorem pass2 : fan40_2.good 2 40 false=true := by decide +kernel
private theorem pass4 : fan4_27.good 27 4 false=true := by decide +kernel
private theorem pass4R : fan4_27R.good 27 4 true=true := by decide +kernel
private theorem pass8 : fan8_27.good 27 8 false=true := by decide +kernel
private theorem pass8R : fan8_27R.good 27 8 true=true := by decide +kernel

private theorem low_congr {f h : ℕ → ℕ} {n : ℕ} (eq : ∀ i<n, f i=h i) :
    low f n=low h n := by
  rw [low_sum,low_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [eq i i.isLt]

private theorem cat (f : ℕ → ℕ) (k n : ℕ) :
    low f (k+n) = low f k + (low (fun j => f (k+j)) n <<< (256*k)) := by
  rw [shift]
  induction n with
  | zero => simp [low]
  | succ n ih =>
    rw [← Nat.add_assoc,low_step,ih,low_step,pow_add]
    ring

private theorem get_after (t k i : ℕ) :
    get (t >>> (40*k)) 40 i=coef t (k+i) := by
  rw [get,coef,← Nat.shiftRight_add,mul_add]
  rfl

private theorem pass_next (t k : ℕ) :
    fan40_5.read (t >>> (40*k)) = low (fun i => coef t (k+i)) 5 := by
  rw [whole pass5]
  exact low_congr fun i _ => get_after t k i

theorem spread_eq (t : ℕ) : spread t=low (coef t) 27 := by
  have final : fan40_2.read (t >>> 1000)=low (fun i => coef t (25+i)) 2 := by
    rw [whole pass2]
    exact low_congr fun i _ => get_after t 25 i
  have first : fan40_5.read t=low (coef t) 5 := by
    rw [whole pass5]
    exact low_congr fun i _ => rfl
  rw [cat (coef t) 25 2,cat (coef t) 20 5,cat (coef t) 15 5,cat (coef t) 10 5,
      cat (coef t) 5 5,← pass_next t 5,← pass_next t 10,← pass_next t 15,
      ← pass_next t 20,← final,← first]
  rfl

private theorem qread (t i : ℕ) : get (t >>> 1080) 8 i=quot t i := by
  rw [get,quot,← Nat.shiftRight_add]
  rfl

theorem qforward (t : ℕ) : fan8_27.read (t >>> 1080) = low (quot t) 27 := by
  rw [whole pass8]
  exact low_congr fun i _ => qread t i

theorem qback (t : ℕ) : fan8_27R.read (t >>> 1080) = high (quot t) 27 := by
  rw [whole pass8R,high_low]
  exact low_congr fun i _ => qread t (27-1-i)

theorem xforward (t : ℕ) : fan4_27R.read t = low (digit t) 27 := by
  rw [whole pass4R]
  exact low_congr fun i _ => rfl

theorem xback (t : ℕ) : fan4_27.read t = high (digit t) 27 := by
  rw [whole pass4,high_low]
  refine low_congr fun i hi => ?_
  rw [digit,show 26-(27-1-i)=i by omega]
  rfl

end Global29.Short
