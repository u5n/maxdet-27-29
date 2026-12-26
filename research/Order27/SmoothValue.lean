import Order27.SmoothCompare

/-! # The equal-size closed form and its equality condition -/
namespace Order27.Balance
variable {h : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {G : Mat ι}

def mean (h : ℕ) : ℚ := (4*(h:ℚ)+3)/7

/-- The equal-size expression, without rounding any part. -/
def smooth (h : ℕ) :=
  (4:ℚ)^(4*h+2) * (h:ℚ)^(4*h-4) * ((h:ℚ)+mean h)^6 * (4*h-3*mean h)

theorem equal_formula (hh : 0 < h) :
    (h:ℚ)^7 * equalIndex h = ((h:ℚ)+mean h)^6 * (4*h-3*mean h) := by
  simp only [equalIndex,index,volume,total,List.map_replicate,List.prod_replicate,
    List.sum_replicate,nsmul_eq_mul,load,gain,mean]
  push_cast
  field_simp
  ring

theorem smooth_eq (hh : 0 < h) :
    4*smooth h = (4:ℚ)^(4*h+3)*(h:ℚ)^(4*h+3)*equalIndex h := by
  have e : (h:ℚ)^(4*h+3) = (h:ℚ)^(4*h-4)*h^7 := by
    rw [← pow_add,show 4*h-4+7 = 4*h+3 by omega]
  rw [e,show 4*h+3 = 4*h+2+1 by rfl,pow_succ (4:ℚ),mul_assoc _ _ (equalIndex h),
    mul_assoc _ _ (equalIndex h),equal_formula hh,smooth]
  ring

theorem smooth_comparison (large : 15 ≤ h) :
    bound h ≤ smooth h ∧ (bound h = smooth h ↔ 7 ∣ 4*h+3) := by
  have hh : 0 < h := by omega
  obtain ⟨le,iff⟩ := discrete_le large
  have pos : 0 < (4:ℚ)^(4*h+3)*(h:ℚ)^(4*h+3) := by positivity
  constructor
  · apply le_of_mul_le_mul_left _ (by norm_num : (0:ℚ)<4)
    rw [bound_eq hh,smooth_eq hh]
    exact mul_le_mul_of_nonneg_left le pos.le
  · rw [← iff]
    constructor
    · intro e
      have t := congrArg ((4:ℚ)*·) e
      rw [bound_eq hh,smooth_eq hh] at t
      exact mul_left_cancel₀ pos.ne' t
    · intro e
      apply mul_left_cancel₀ (by norm_num : (4:ℚ) ≠ 0)
      rw [bound_eq hh,smooth_eq hh,e]

theorem smooth_bound (large : 15 ≤ h) (size : Fintype.card ι = 4*h+3)
    (r : Relax (4*h+3) G) : G.det ≤ smooth h :=
  (relaxed_bound (by omega) size r).trans (smooth_comparison large).1

theorem smooth_iff (large : 15 ≤ h) (size : Fintype.card ι = 4*h+3)
    (r : Relax (4*h+3) G) :
    G.det = smooth h ↔ G.det = bound h ∧ 7 ∣ 4*h+3 := by
  obtain ⟨le,e⟩ := smooth_comparison large
  have b := relaxed_bound (by omega) size r
  constructor
  · intro eq
    have t := le.antisymm (eq ▸ b)
    exact ⟨eq.trans t.symm,e.mp t⟩
  · rintro ⟨a,c⟩
    exact a.trans (e.mpr c)

end Order27.Balance
