import Global29.ShortKernel
import Upper29.Traversal

/-!
# Trial division in one greatest common divisor

The integers in Table can be arbitrary. The only property used is explicit
divisibility by all positive numbers up to the indicated bound.
-/
namespace Global29.Short
open Upper29 Table

set_option maxRecDepth 12000
set_option maxHeartbeats 0

private def covers (A n : ℕ) : Bool :=
  every n (fun i => every 16 (fun j => A % (16*i+j+1)==0))

private theorem cert16 : covers m16 1 = true := by decide +kernel
private theorem cert256 : covers m256 16 = true := by decide +kernel
private theorem cert1024 : covers m1024 64 = true := by decide +kernel
private theorem cert4096 : covers m4096 256 = true := by decide +kernel
private theorem cert16384 : covers m16384 1024 = true := by decide +kernel
private theorem cert65536 : covers m65536 4096 = true := by decide +kernel

private theorem certPrime {A n p : ℕ} (c : covers A n=true) (lo : 2≤p)
    (hi : p ≤ (16*n)^2) (h : (Nat.gcd p A == 1)=true) : p.Prime := by
  refine Nat.prime_def_le_sqrt.mpr ⟨lo,fun m two root dvd => ?_⟩
  have bound : m ≤ 16*n := by
    have r : m*m ≤ (16*n)^2 := (Nat.le_sqrt.mp root).trans hi
    nlinarith
  have f := (every_iff.mp (every_iff.mp c ((m-1)/16) (by omega))
    ((m-1)%16) (by omega))
  rw [show 16*((m-1)/16)+(m-1)%16+1=m by omega] at f
  have z := Nat.dvd_gcd dvd (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp f))
  rw [beq_iff_eq.mp h,Nat.dvd_one] at z
  omega

theorem prime {p : ℕ} (h : smallPrime p=true) : p.Prime := by
  unfold smallPrime at h
  by_cases b : p ≤ 16
  · interval_cases p <;> first | decide | (exfalso;exact absurd h (by decide))
  simp only [ite_eq_right (show ¬p≤2 by omega), ite_eq_right (show ¬p≤3 by omega),
    ite_eq_right (show ¬p≤5 by omega), ite_eq_right (show ¬p≤7 by omega),
    ite_eq_right (show ¬p≤11 by omega),ite_eq_right b] at h
  split at h
  · exact certPrime cert16 (by omega) (by norm_num; omega) h
  split at h
  · exact certPrime cert256 (by omega) (by norm_num; omega) h
  split at h
  · exact certPrime cert1024 (by omega) (by norm_num; omega) h
  split at h
  · exact certPrime cert4096 (by omega) (by norm_num; omega) h
  split at h
  · exact certPrime cert16384 (by omega) (by norm_num; omega) h
  obtain ⟨top,gcd⟩ := Bool.and_eq_true_iff.mp h
  exact certPrime cert65536 (by omega) (of_decide_eq_true top) gcd

#print axioms prime
end Global29.Short
