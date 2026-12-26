import Global29.ShortKernel
import Upper29.Traversal

/-!
# Exact arithmetic in 256-bit lanes

The encoded coefficients are nonnegative. The signed equations are recovered
later by subtracting the fixed offsets on each side.
-/
namespace Global29.Short
open Upper29
set_option exponentiation.threshold 7700

def radix : ℕ := 2^256

theorem radixPos : 0 < radix := by decide

theorem radixCut : modBase = radix-1 := rfl

variable {i n : ℕ} {f h : ℕ → ℕ}

theorem shift (x i : ℕ) : x <<< (256*i) = x*radix^i := by
  rw [Nat.shiftLeft_eq,pow_mul]
  rfl

theorem low_step (f : ℕ → ℕ) (i : ℕ) :
    low f (i+1)=low f i+f i*radix^i := by rw [low,shift]

theorem high_step (f : ℕ → ℕ) (i : ℕ) :
    high f (i+1)=high f i*radix+f i := by
  rw [high,Nat.shiftLeft_eq]
  rfl

theorem low_sum (f : ℕ → ℕ) (n : ℕ) :
    low f n = ∑ i : Fin n, f i*radix^(i:ℕ) := by
  induction n with
  | zero => simp [low]
  | succ n ih => rw [low_step,ih,Fin.sum_univ_castSucc];rfl

theorem high_sum (f : ℕ → ℕ) (n : ℕ) :
    high f n = ∑ i : Fin n, f i*radix^(n-1-(i:ℕ)) := by
  induction n with
  | zero => simp [high]
  | succ n ih =>
    rw [high_step,ih,Fin.sum_univ_castSucc,Finset.sum_mul]
    apply congrArg₂ (· + ·)
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fin.val_castSucc,show n+1-1-i.val=n-1-i.val+1 by omega,pow_succ,mul_assoc]
    simp

theorem high_low (f : ℕ → ℕ) (n : ℕ) :
    high f n = low (fun i => f (n-1-i)) n := by
  rw [high_sum,low_sum]
  refine Fintype.sum_equiv (Fin.revPerm (n:=n)) _ _ fun i => ?_
  simp only [Fin.revPerm_apply,Fin.val_rev]
  rw [show n-(i.val+1)=n-1-i.val by omega,show n-1-(n-1-i.val)=i.val by omega]

theorem low_small (s : ∀ i<n, f i<radix) : low f n<radix^n := by
  induction n with
  | zero => simp [low]
  | succ n ih =>
    have a := ih (fun i h => s i (by omega))
    have b := Nat.mul_le_mul_right (radix^n) (s n (by omega))
    rw [low_step,pow_succ']
    nlinarith only [a,b]

theorem low_lane (s : ∀ i<n, f i<radix) (hi : i<n) :
    low f n/radix^i%radix=f i := by
  induction n with
  | zero => omega
  | succ n ih =>
    have old (j) (h : j<n) := s j (by omega)
    rw [low_step]
    by_cases e : i=n
    · subst i
      rw [Nat.add_mul_div_right _ _ (pow_pos radixPos n),Nat.div_eq_of_lt (low_small old),
        zero_add,Nat.mod_eq_of_lt (s n (by omega))]
    have dv : radix^i*radix ∣ radix^n := by rw [← pow_succ];exact pow_dvd_pow _ (by omega)
    rw [← Nat.mod_mul_right_div_self,Nat.add_mod,Nat.mod_eq_zero_of_dvd
      (dvd_mul_of_dvd_right dv (f n)),add_zero,Nat.mod_mod,Nat.mod_mul_right_div_self]
    exact ih old (by omega)

theorem eq_lanes {x y : ℕ} (hx : x<radix^n) (hy : y<radix^n)
    (eq : ∀ j<n, x/radix^j%radix=y/radix^j%radix) : x=y := by
  induction n generalizing x y with
  | zero => simp at hx hy;omega
  | succ n ih =>
    have a : x%radix=y%radix := by simpa using eq 0 (by omega)
    have b : x/radix=y/radix := by
      rw [pow_succ] at hx hy
      refine ih ((Nat.div_lt_iff_lt_mul radixPos).mpr hx)
        ((Nat.div_lt_iff_lt_mul radixPos).mpr hy) ?_
      intro j hj
      simpa only [pow_succ',Nat.div_div_eq_div_mul] using eq (j+1) (by omega)
    rw [← Nat.mod_add_div x radix,a,b,Nat.mod_add_div]

theorem total_low (s : ∀ i<n, f i≤1099511627776) (hn : n≤27) :
    total (low f n) = ∑ i : Fin n, f i := by
  have bound : (∑ i : Fin n, f i) ≤ n*1099511627776 := by
    simpa using Finset.sum_le_sum (s:=Finset.univ) fun i _ => s (i:Fin n) i.isLt
  have small : (∑ i : Fin n, f i) < modBase :=
    lt_of_le_of_lt bound (lt_of_le_of_lt (Nat.mul_le_mul_right _ hn) (by decide))
  have one : radix % modBase=1 := by decide
  rw [total,low_sum]
  have eq : ∀ i : Fin n, f i*radix^(i:ℕ) % modBase = f i % modBase := by
    intro i
    rw [Nat.mul_mod,Nat.pow_mod,one,one_pow,show 1%modBase=1 by decide,mul_one,Nat.mod_mod]
  rw [Finset.sum_nat_mod]
  simp_rw [eq]
  rw [← Finset.sum_nat_mod,Nat.mod_eq_of_lt small]

theorem total_high (s : ∀ i<n, f i≤1099511627776) (hn : n≤27) :
    total (high f n) = ∑ i : Fin n, f i := by
  rw [high_low,total_low (fun _ _ => s _ (by omega)) hn]
  refine Fintype.sum_equiv (Fin.revPerm (n:=n)) _ _ fun i => ?_
  simp;congr 1;omega

def dots (f h : ℕ → ℕ) (n : ℕ) := ∑ i : Fin n, f i*h i

theorem lo_prod (s : ∀ i<n, f i≤1099511627776) (hn : n≤27) :
    low f n * radix ≤ 2 * 1099511627776 * radix^n := by
  induction n with
  | zero => simp [low]
  | succ n ih =>
    have a := ih (fun i h => s i (by omega)) (by omega)
    have b := Nat.mul_le_mul_right (radix^n * radix) (s n (by omega))
    have c := Nat.mul_le_mul_right (1099511627776*radix^n) (show 2≤radix by decide)
    rw [low_step,pow_succ]
    nlinarith only [a,b,c]

theorem window (s : ∀ i<n, f i≤1099511627776) (t : ∀ i<n, h i≤1099511627776)
    (hn : n≤27) :
    ∃ a z : ℕ, low f n*(high h n*radix) =
      a*radix^(n+1)+dots f h n*radix^n+z ∧
      z*radix ≤ 2*n*1099511627776^2*radix^n := by
  induction n with
  | zero => exact ⟨0,0,by simp [low,high,dots],by simp⟩
  | succ n ih =>
    have old (i) (u : i<n) := s i (by omega)
    obtain ⟨a,z,eq,bound⟩ := ih old (fun i u => t i (by omega)) (by omega)
    refine ⟨a+f n*high h n,z*radix+h n*(low f n*radix),?_,?_⟩
    · rw [low_step,high_step]
      have d : dots f h (n+1)=dots f h n+f n*h n := by
        rw [dots,dots,Fin.sum_univ_castSucc];rfl
      rw [d]
      calc
        _ = (low f n*(high h n*radix))*radix +
            (f n*radix^n)*((high h n*radix+h n)*radix)+h n*(low f n*radix) := by ring
        _ = _ := by rw [eq,pow_succ];ring
    rw [pow_succ radix n,← mul_assoc (2*(n+1)*1099511627776^2)]
    apply Nat.mul_le_mul_right
    have a := Nat.mul_le_mul (t n (by omega)) (lo_prod old (by omega))
    nlinarith only [a,bound]

theorem tap_eq (s : ∀ i<27, f i≤1099511627776) (t : ∀ i<27, h i≤1099511627776) :
    tap (low f 27) (high h 27) = ∑ i : Fin 27, f i*h i := by
  obtain ⟨a,z,eq,bd⟩ := window s t le_rfl
  have pos := pow_pos radixPos 27
  have short : z<radix^27 := by
    apply lt_of_mul_lt_mul_right _ radixPos.le
    apply lt_of_le_of_lt bd
    rw [mul_comm (radix^27)]
    exact Nat.mul_lt_mul_of_pos_right (by decide) pos
  have bound : dots f h 27 ≤ 27 * (1099511627776*1099511627776) := by
    simpa [dots] using Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
      Nat.mul_le_mul (s (i:Fin 27) i.isLt) (t i i.isLt)
  have main : dots f h 27 < radix := lt_of_le_of_lt bound (by decide)
  rw [tap,Nat.shiftRight_eq_div_pow,show 2^6656=radix^26 by rw [radix,← pow_mul],
    radixCut,show ∀ x : ℕ, x &&& (radix-1)=x%radix from
      fun x => Nat.and_two_pow_sub_one_eq_mod x 256]
  change low f 27 * high h 27 / radix^26 % radix = dots f h 27
  rw [← Nat.mul_div_mul_right _ _ radixPos, mul_assoc,← pow_succ,eq,
    pow_succ radix 27,mul_comm (radix^27) radix,← mul_assoc,
    ← add_mul,add_comm _ z,Nat.add_mul_div_right _ _ pos,
    Nat.div_eq_of_lt short,zero_add,mul_comm a radix,Nat.mul_add_mod,
    Nat.mod_eq_of_lt main]

end Global29.Short
