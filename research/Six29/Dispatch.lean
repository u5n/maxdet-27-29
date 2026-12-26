import Six29.Reject
import Six29.Fields

namespace Six29
open Exact Matrix Scalar
variable {X : Sq 29} {f : I → J}

set_option maxHeartbeats 12000000
set_option maxRecDepth 20000

theorem reject_all : ∀ a ∈ known, Model X f a.1.expand a.2.expand → False := by
  simp only [known,List.forall_mem_cons,List.not_mem_nil,false_implies]
  exact ⟨reject00,
    reject01,
    reject02,
    reject03,
    reject04,
    reject05,
    reject06,
    reject07,
    reject08,
    reject09,
    reject10,
    reject11,
    reject12,
    reject13,
    reject14,
    reject15,
    reject16,
    reject17,
    reject18,
    reject19,
    reject20,
    reject21,
    reject22,
    reject23,
    reject24,
    reject25,
    reject26,
    reject27,
    reject28,
    reject29,
    reject30,
    reject31,
    reject32,
    reject33,
    reject34,
    reject35,
    reject36,
    reject37,
    reject38,
    reject39,
    reject40,fun _ => trivial⟩

#print axioms reject_all
end Six29
