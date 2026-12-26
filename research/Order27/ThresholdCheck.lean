import Order27.Threshold

/-! # Exhaustion of the three residual partition orders -/
namespace Order27.Forced
open Exact.Blocks
set_option maxRecDepth 30000
set_option maxHeartbeats 100000000
set_option Elab.async false

theorem all23 : census 23 47 23 23 [] = true := by decide +kernel
theorem all24 : census 24 49 24 24 [] = true := by decide +kernel
theorem all25 : census 25 51 25 25 [] = true := by decide +kernel

variable {L : List ℕ}

theorem pass23 (v : fits 23 L = true) (s : L.sum = 23) :
    negTest 23 (prodPart 6 L) (partSum 6 L) L = true := by
  have h := census_sound all23 L v s
  rw [List.reverse_nil,List.nil_append,check,ite_eq_right (by decide : 23≠24),
    ite_eq_right (by decide : 23≠25)] at h
  exact h

theorem pass24 (v : fits 24 L = true) (s : L.sum = 24) :
    sharedTest (prodPart 6 L) (partSum 6 L) = true := by
  have h := census_sound all24 L v s
  rw [List.reverse_nil,List.nil_append,check,ite_eq_left rfl] at h
  exact h

theorem pass25 (v : fits 25 L = true) (s : L.sum = 25) :
    negTest 25 (prodPart 6 L) (partSum 6 L) L = true ∧
    posTest (prodPart 6 L) (partSum 6 L) L = true := by
  have h := census_sound all25 L v s
  rw [List.reverse_nil,List.nil_append,check,ite_eq_right (by decide : 25≠24),
    ite_eq_left rfl,Bool.and_eq_true] at h
  exact h

end Order27.Forced
