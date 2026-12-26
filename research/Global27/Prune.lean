import Global27.Preflight
import Global27.Branches

/-! # Terminating an order-25 job using a local obstruction alone -/
namespace Global27.Packed
open Exact Matrix

theorem noTail {S : List Sensor} {p : Box} {d : ℕ} {G : Sq 27} {s : Set27}
    {f : Fin 25 → I} (vote : Box.veto S p=true) (c : Candidate G d)
    (a : Active G s) (size : s.card=25) (b : Place G s (mat (unpack 25 p.small) 25) f) :
    False := by
  simp only [Box.veto,Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq] at vote
  obtain ⟨⟨r,ok⟩,veto⟩ := vote
  have e : p.g=unpack 25 p.small := by rw [←r];rfl
  rw [←e] at b
  cases a with
  | prev gr _ tail =>
    have h := tail.size
    rw [Finset.card_insert_of_notMem gr.1] at h
    omega
  | last h =>
    have l : p.possible S=true :=
      Box.possible_of_place r ok b c h.left.1 h.right.1 h.different
        ((Finset.insert_comm _ _ _).trans h.complete)
    simp [veto] at l

theorem preflight {S : List Sensor} {L : List Box} {A : List ℕ}
    (ok : (L.map Box.small == A && L.all (Box.veto S))=true) :
    Solved 25 A := by
  rw [Bool.and_eq_true,beq_iff_eq] at ok
  rintro _ _ _ c _ _ a size ⟨x,m,f,b⟩
  rw [←ok.1] at m
  obtain ⟨p,h,rfl⟩ := List.mem_map.mp m
  exact (noTail (List.all_eq_true.mp ok.2 p h) c a size b).elim

end Global27.Packed
