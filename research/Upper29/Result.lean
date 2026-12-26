import Upper29.Stem

/-!
# A certified strict order-29 threshold

This proof uses a self-contained generation graph at the natural
threshold 7^15. No coverage assumption about an external archive occurs.
The known lower bound remains 320 · 7^12 in normalized units.
-/
namespace Upper29
open Matrix Exact

theorem global : Upper 29 (2^28 * (7^15-1)) := closed Search.d1_0

theorem interval :
    Attained 29 1188957517256767569920 ∧ Upper 29 (2^28 * (7^15-1)) :=
  ⟨attained29,global⟩

theorem strict (X : Sq 29) (s : Signs X) : X.det.natAbs < 2^28 * 7^15 :=
  (global X s).trans_lt (by decide)

theorem above_record {X : Sq 29} (s : Signs X)
    (more : 1188957517256767569920 < X.det.natAbs) :
    ∃ k : ℕ, X.det.natAbs = 2^28*k ∧ 320*7^12 < k ∧ k < 7^15 := by
  obtain ⟨k,eq⟩ := sign_dvd s
  have fac : X.det.natAbs = 2^28 * k.natAbs := by rw [eq,Int.natAbs_mul];rfl
  have hi := strict X s
  refine ⟨k.natAbs, fac, ?_⟩
  rw [fac] at hi more
  omega

#check global
#print axioms global
#print axioms strict
#print axioms interval
#print axioms above_record

end Upper29
