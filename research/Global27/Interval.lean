import Global27.Spacing

/-! # Testing the whole short congruence interval before restoring a pair -/
namespace Global27.Spacing

def trial (D F z : ℤ) := (F-z^2)/D
def radius (D F : ℤ) := (F-cut*D).toNat.sqrt
def scan (D F a : ℤ) (m : ℕ) :=
  let r := radius D F
  let t := (a+(r:ℤ))%(m:ℤ)
  (List.range (2*r/m+1)).any fun j =>
    possible (trial D F (t+(↑(m*j):ℤ)-r))

variable {D F z a : ℤ} {m r : ℕ}

theorem inside (d : 0 < D) (h : possible (trial D F z) = true) :
    z.natAbs ≤ radius D F := by
  simp only [possible,trial] at h
  have h := of_decide_eq_true h
  have t := (mul_lt_mul_of_pos_right h.1 d).trans_le (Int.ediv_mul_le _ d.ne')
  rw [radius,Nat.le_sqrt']
  apply Int.ofNat_le.mp
  rw [Nat.cast_pow,Int.natCast_natAbs,sq_abs]
  omega

theorem point (eq : (m:ℤ) ∣ z-a) (h : z.natAbs ≤ r) :
    ∃ j ∈ List.range (2*r/m+1), (a+(r:ℤ))%(m:ℤ)+(↑(m*j):ℤ)-r = z := by
  let n := (z+r).toNat
  have nval : (n:ℤ)=z+r := by unfold n;omega
  have small : n ≤ 2*r := by omega
  have cong : (n:ℤ)%(m:ℤ)=(a+r)%(m:ℤ) := by
    rw [nval,Int.emod_eq_emod_iff_emod_sub_eq_zero,add_sub_add_right_eq_sub]
    exact Int.emod_eq_zero_of_dvd eq
  have cast : (↑(n%m):ℤ)=(a+r)%(m:ℤ) := by rw [Int.natCast_emod,cong]
  refine ⟨n/m,List.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right small)),?_⟩
  rw [←cast,←Nat.cast_add,Nat.mod_add_div,nval,add_sub_cancel_right]

theorem tested (d : 0 < D)
    (eq : (m:ℤ) ∣ z-a) (h : possible (trial D F z) = true) :
    scan D F a m = true := by
  obtain ⟨j,hj,t⟩ := point eq (inside d h)
  exact List.any_eq_true.mpr ⟨j,hj,by rw [t];exact h⟩

end Global27.Spacing
