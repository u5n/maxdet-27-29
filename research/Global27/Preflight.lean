import Global27.Values

/-!
# A local rejection at order 25 without any border enumeration

The final two diagonal entries have classes e·D and e when the full
determinant is square. The prime 2 gives eight possible classes for e.
Each odd prime gives only four. Failure for every class at just one
place rules out the parent regardless of the next two borders.
-/
namespace Global27
open Order27.Three (Code mix)
open Exact Matrix

structure Sensor where
  C : Witt
  rates : ℕ → List (Fin 4)
  live : ∀ {e d}, 0 < e → 0 < d → C.eval (e*d) + C.eval e ∈ rates d

namespace Sensor

def oddClasses : List Code := [(false,false),(false,true),(true,false),(true,true)]

def odd (B : Residue) : Sensor where
  C := B.test
  rates d := oddClasses.map (fun c =>
    Residue.score B.neg (mix c (B.tag d)) + Residue.score B.neg c)
  live := by
    intro e d he hd
    have h : B.tag e ∈ oddClasses := (show ∀ x : Code, x ∈ oddClasses by decide) _
    change Residue.score B.neg (B.tag (e*d)) + Residue.score B.neg (B.tag e) ∈ _
    rw [B.tag_mul he hd]
    exact List.mem_map.mpr ⟨B.tag e,h,rfl⟩

def evenClasses : List Two.Code :=
  [(false,1),(false,3),(false,5),(false,7),(true,1),(true,3),(true,5),(true,7)]

theorem dyadic {e : ℕ} (he : 0 < e) : Two.tag e ∈ evenClasses := by
  obtain ⟨k,u,hu,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd he.ne' 2 (by decide)
  rw [Two.factor k hu]
  exact (show ∀ x : Two.Code, Two.odd x.2 = true → x ∈ evenClasses by decide)
    _ (Two.odd_red hu)

def two : Sensor where
  C := Two.test
  rates d := evenClasses.map (fun c =>
    Two.score (Two.mult c (Two.tag d)) + Two.score c)
  live := by
    intro e d he hd
    change Two.score (Two.tag (e*d)) + Two.score (Two.tag e) ∈ _
    rw [Two.tag_mul he hd]
    exact List.mem_map.mpr ⟨Two.tag e,dyadic he,rfl⟩

def places : List Sensor := [two,odd residue3,odd residue5,odd residue7,odd residue11,
  odd residue13,odd residue17,odd residue19,odd residue23,odd residue29,odd residue31,
  odd residue37,odd residue41,odd residue43,odd residue47]

def openAt (s : Sensor) (t : Fin 4) (d : ℕ) :=
  (s.rates d).any fun z => t+z==0

theorem accept (s : Sensor) (t : Fin 4) {e d : ℕ} (he : 0 < e) (hd : 0 < d)
    (h : t+s.C.eval (e*d)+s.C.eval e = 0) : s.openAt t d = true := by
  exact List.any_eq_true.mpr ⟨_,s.live he hd,beq_iff_eq.mpr (by rwa [←add_assoc])⟩

end Sensor

namespace Packed.Box

def possible (p : Box) (S : List Sensor) :=
  S.all fun s => s.openAt (p.points s.C p.r) p.det.natAbs

variable {p : Box} {S : List Sensor} {e : ℤ} {G : Sq 27} {s : Set27}
    {f : Fin 25 → I} {d : ℕ} {i j : I}

theorem possible_of_front (ok : p.ready=true) (g : Good p.g p.r) (he : 0 < e)
    (h : front (S.map Sensor.C) (setup p.g p.r) p.r e=true) :
    p.possible S=true := by
  have pos : 0 < p.det := by rw [final_det ok g];exact g.pos
  rw [possible,List.all_eq_true]
  intro u m
  have hit := List.all_eq_true.mp h u.C (List.mem_map_of_mem m)
  rw [beq_iff_eq,(setup_valid g).det,←final_det ok g] at hit
  rw [markers ok g _ le_rfl]
  exact Sensor.accept u _ (Int.natAbs_pos.mpr he.ne') (Int.natAbs_pos.mpr pos.ne') hit

theorem possible_of_place (r : p.r=25) (ok : p.ready=true)
    (h : Place G s (mat p.g 25) f) (c : Candidate G d) (hi : i ∉ s) (hj : j ∉ s)
    (ne : i ≠ j) (full : insert j (insert i s) = Finset.univ) :
    p.possible S=true := by
  have good : Good p.g p.r := r.symm ▸ h.good c
  apply possible_of_front ok good (vol_pos c.pd (insert i s))
  rw [r]
  exact h.precheck c hi hj ne full _

def veto (S : List Sensor) (p : Box) :=
  p.r==25 && p.ready && !(p.possible S)

end Packed.Box
end Global27
