import Global29.ShortFan

/-! Decoding the simultaneous congruences for all old rows. -/
namespace Global29.Short
open Upper29 Upper29.Cover.Ends
set_option maxRecDepth 5000
set_option maxHeartbeats 1200000

variable {g : Raw} {word m t E : ℕ}

theorem unit_mem (g : Raw) (i : ℕ) (hi : i<27) : g.col i∈units g :=
  List.mem_eraseDups.mpr (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩)

theorem range_val (check : (units g).all small=true) (i j : ℕ)
    (hi : i<27) (hj : j<27) : -31 ≤ value (g.col i) j ∧ value (g.col i) j ≤ 31 :=
  of_decide_eq_true (every_iff.mp (List.all_eq_true.mp check _ (unit_mem g i hi)) j hj)

theorem coef_le (t i : ℕ) : coef t i ≤ 1099511627776 :=
  le_trans Nat.and_le_right (by decide)

theorem quot_le (t i : ℕ) : quot t i ≤ 255 := Nat.and_le_right

theorem last_le (t : ℕ) : last t ≤ 1099511627776 :=
  le_trans Nat.and_le_right (by decide)

theorem digit_le (word i : ℕ) : digit word i ≤ 15 := Nat.and_le_right

theorem coeff_le (check : (units g).all small=true) (i j : ℕ)
    (hi : i<27) (hj : j<27) : coeff (g.col i) j ≤ 63 := by
  have := range_val check i j hi hj
  unfold coeff
  omega

private theorem nodup (L C : List Sparse) (h : C.Nodup) :
    (List.eraseDupsBy.loop (· == ·) L C).Nodup := by
  induction L generalizing C with
  | nil => simpa [List.eraseDupsBy.loop] using h
  | cons v L ih =>
    unfold List.eraseDupsBy.loop
    split
    · exact ih _ h
    next no =>
      refine ih _ (List.nodup_cons.mpr ⟨?_,h⟩)
      intro mem
      exact Bool.false_ne_true (no.symm.trans (List.any_eq_true.mpr ⟨v,mem,by simp⟩))

theorem combine_eq (g : Raw) (f : Sparse → ℕ) :
    combine g f=low (fun i => f (g.col i)) 27 := by
  have uniq : (units g).Nodup := nodup _ [] (by simp)
  rw [combine,← List.sum_toFinset _ uniq, low_sum]
  simp only [mask,low_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have mem := List.mem_toFinset.mpr (unit_mem g i i.isLt)
  rw [Finset.sum_eq_single_of_mem _ mem]
  · simp [mul_comm]
  intro v _ h
  simp [h.symm]

def inner (g : Raw) (t i : ℕ) := ∑ j : Fin 27, coef t j * coeff (g.col i) j

def mass (g : Raw) (i : ℕ) := ∑ j : Fin 27, coeff (g.col i) j

def count (t : ℕ) := ∑ i : Fin 27, coef t i

theorem count_eq (t : ℕ) : total (low (coef t) 27) = count t :=
  total_low (fun i _ => coef_le t i) le_rfl

theorem cross_eq (check : (units g).all small=true) (t : ℕ) :
    cross g (low (coef t) 27) = low (inner g t) 27 := by
  rw [cross,combine_eq,low_sum,low_sum (inner g t)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h (j) (hj : j<27) : coeff (g.col i) j ≤ 1099511627776 :=
    le_trans (coeff_le check i j i.isLt hj) (by decide)
  rw [weights,tap_eq (fun k _ => coef_le t k) h]
  rfl

theorem bias_eq (check : (units g).all small=true) :
    bias g = low (mass g) 27 := by
  rw [bias,combine_eq,low_sum,low_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h (j) (hj : j<27) : coeff (g.col i) j ≤ 1099511627776 :=
    le_trans (coeff_le check i j i.isLt hj) (by decide)
  rw [weights,total_high h le_rfl]
  rfl

def lhs (g : Raw) (word m t i : ℕ) :=
  28*coef t i + 4*inner g t i + 4*last t*digit word i + (3401*M+128*m)*1

def rhs (g : Raw) (m t i : ℕ) :=
  m*quot t i + (127*count t+27*last t)*1 + 4*M*mass g i

private theorem lhs_bound (check : (units g).all small=true) (hm : m<274877906944)
    (word t i : ℕ) (hi : i<27) : lhs g word m t i < radix := by
  have h : inner g t i ≤ 27*(1099511627776 * 63) := by
    simpa [inner] using Finset.sum_le_sum (s:=Finset.univ) fun j _ =>
      Nat.mul_le_mul (coef_le t (j:Fin 27)) (coeff_le check i j hi j.isLt)
  have f := Nat.mul_le_mul (Nat.mul_le_mul_left 4 (last_le t)) (digit_le word i)
  have c := coef_le t i
  unfold lhs M radix
  omega

private theorem rhs_bound (check : (units g).all small=true) (hm : m<274877906944)
    (t i : ℕ) (hi : i<27) : rhs g m t i < radix := by
  have h : mass g i ≤ 27*63 := by
    simpa [mass] using Finset.sum_le_sum (s:=Finset.univ) fun j _ =>
      coeff_le check i (j:Fin 27) hi j.isLt
  have a : count t ≤ 27*1099511627776 := by
    simpa [count] using Finset.sum_le_sum (s:=Finset.univ) fun j _ => coef_le t (j:Fin 27)
  have f := Nat.mul_le_mul hm.le (quot_le t i)
  have c := last_le t
  unfold rhs M radix
  omega

private theorem plus (f h : ℕ → ℕ) : low f 27+low h 27=low (fun i => f i+h i) 27 := by
  rw [low_sum,low_sum,low_sum]
  simp [add_mul,Finset.sum_add_distrib]

private theorem times (x : ℕ) (f : ℕ → ℕ) : x*low f 27=low (fun i => x*f i) 27 := by
  rw [low_sum,low_sum]
  simp [mul_assoc,Finset.mul_sum]

theorem row_eq (check : (units g).all small=true) (hm : m<274877906944)
    (ok : checkRows g word m E t=true) (i : Fin 27) : lhs g word m t i = rhs g m t i := by
  have eq := beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2
  rw [spread_eq,qforward,xforward,count_eq,cross_eq check,bias_eq check,ones] at eq
  simp only [times,plus] at eq
  have h : low (lhs g word m t) 27 = low (rhs g m t) 27 := eq
  rw [← low_lane (lhs_bound check hm word t) i.isLt,h,low_lane (rhs_bound check hm t) i.isLt]

end Global29.Short
