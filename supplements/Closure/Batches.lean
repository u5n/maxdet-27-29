import Closure.Orbits
import Closure.Wide27
import Closure.Wide29
namespace Exact.Quadratic
open Exact.Tree

theorem certified_nil (n : ℕ) : certified n [] := by simp [certified]

theorem certified_cons {n k : ℕ} {q : Duo} {C : Batch}
    (pos : 0 < k) (h : q.ok n k = true) (ht : certified n C) :
    certified n ((k,q)::C) := by
  intro l a mem
  rcases List.mem_cons.mp mem with eq|mem
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact ⟨pos,h⟩
  · exact ht l a mem

def batch27 : Batch := [(201715163136,w27i1557),
  (201674852352,w27i1576)]

theorem checked27 : certified 27 batch27 := by
  unfold batch27
  refine certified_cons (by decide) wide27i1557 ?_
  refine certified_cons (by decide) wide27i1576 ?_
  exact certified_nil _

theorem impossible27 {k : ℕ} {G X : Sq 27}
    (c : covers batch27 k G) (sg : Signs X) : gram X ≠ G :=
  Sealed.impossible (n:=25) (checked27.all c) sg

theorem batchReplay27 : Replay 27 (entriesOf 27 batch27) :=
  checked27.replay

theorem remaining27 : Replay 27 live27 ↔ Rest batch27 live27 :=
  residual_iff checked27 (fun _ _ mem => generated_product27 mem)

def batch29 : Batch := [(4941339530757,w29i866823),
  (4941339530757,w29i866869),
  (4913656956355,w29i866783),
  (4872133094752,w29i866848),
  (4844450520350,w29i866851),
  (4844450520350,w29i866871)]

theorem checked29 : certified 29 batch29 := by
  unfold batch29
  refine certified_cons (by decide) wide29i866823 ?_
  refine certified_cons (by decide) wide29i866869 ?_
  refine certified_cons (by decide) wide29i866783 ?_
  refine certified_cons (by decide) wide29i866848 ?_
  refine certified_cons (by decide) wide29i866851 ?_
  refine certified_cons (by decide) wide29i866871 ?_
  exact certified_nil _

theorem impossible29 {k : ℕ} {G X : Sq 29}
    (c : covers batch29 k G) (sg : Signs X) : gram X ≠ G :=
  Sealed.impossible (n:=27) (checked29.all c) sg

theorem batchReplay29 : Replay 29 (entriesOf 29 batch29) :=
  checked29.replay

theorem remaining29 : Replay 29 live29 ↔ Rest batch29 live29 :=
  residual_iff checked29 (fun _ _ mem => generated_product29 mem)

end Exact.Quadratic
