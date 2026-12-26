import Types29.Kernel

namespace Types29.Scalar

def shapes : List Shape :=
  ([1,2,3,4,5] : List Int).flatMap fun e =>
  ([1,2,3,4,5,6,7] : List Int).flatMap fun d =>
  ([1,2,3,4,5,6,7,8,9] : List Int).flatMap fun c =>
  ([1,2,3,4,5,6,7,8,9,10,11,12,13] : List Int).filterMap fun b =>
    let a := 29-b-c-d-e
    if e ≤ d ∧ d ≤ c ∧ c ≤ b ∧ b ≤ a then some ⟨a,b,c,d,e⟩ else none

theorem partition (s : Shape) (sum : s.a+s.b+s.c+s.d+s.e = 29)
    (ordered : s.e ≤ s.d ∧ s.d ≤ s.c ∧ s.c ≤ s.b ∧ s.b ≤ s.a) (pos : 0 < s.e) :
    s ∈ shapes := by
  refine List.mem_flatMap.mpr ⟨s.e,?_,List.mem_flatMap.mpr
    ⟨s.d,?_,List.mem_flatMap.mpr ⟨s.c,?_,List.mem_filterMap.mpr ⟨s.b,?_,?_⟩⟩⟩⟩
  all_goals try simp only [List.mem_cons,List.not_mem_nil]; omega
  dsimp only
  rw [show 29-s.b-s.c-s.d-s.e = s.a by omega,ite_eq_left ordered]

set_option maxRecDepth 16000 in
theorem total : shapes.length = 333 := by decide +kernel

end Types29.Scalar
