import Global27.Panel08

/-! # Graph structure of every largest order-eight principal block -/
namespace Global27.Envelope
open Exact Matrix Packed
open Upper29.Cover (Maximum)

def clusters (r x : ℕ) :=
  let B := fun i j => (cell (unpack r x) i j:ℚ)
  all r fun i => all r fun j => all r fun k =>
  decide ((i ≠ j → B i j = -1 ∨ B i j = 3) ∧
    (i ≠ j → B i j = 3 → k ≠ i → k ≠ j → B k i = B k j))

theorem clustered {G : Sq 27} {s : Set27} {r : ℕ} {A : List ℕ}
    (ok : A.all (clusters r)=true) (rep : Held G s r A) :
    Order27.Clustered (core G s) := by
  obtain ⟨x,m,f,z⟩ := rep
  have t := List.all_eq_true.mp ok x m
  simp only [clusters,all_true,decide_eq_true_eq] at t
  have c : Order27.Clustered (Order27.liftQ (mat (unpack r x) r)) :=
    ⟨fun i j ne => (t i i.isLt j j.isLt i i.isLt).1 (fun h => ne (Fin.ext h)),
     fun i j ne ij k ki kj => (t i i.isLt j j.isLt k k.isLt).2 (fun h => ne (Fin.ext h))
       ij (fun h => ki (Fin.ext h)) (fun h => kj (Fin.ext h))⟩
  let e := z.index.symm
  have use (i : s) : f (e i)=i.val := congrArg Subtype.val (z.index.apply_symm_apply i)
  have eq : core G s = (Order27.liftQ (mat (unpack r x) r)).submatrix e e := by
    ext i j
    change (G i.val j.val:ℚ) = (mat (unpack r x) r (e i) (e j):ℚ)
    rw [←z.cell,use,use]
  rw [eq]
  exact c.restrict e.injective

set_option maxHeartbeats 100000000 in
theorem checked : Panel08.labels.all (clusters 8)=true := by decide +kernel

theorem every_eight {G : Sq 27} {s : Set27} {k : ℕ} (c : Candidate G (2^26*k))
    (hk : 198087192576 ≤ k) (size : s.card=8) (m : Maximum G s) :
    Order27.Clustered (core G s) :=
  clustered checked (Panel08.maximum c hk size m)

theorem both_eight {X : Sq 27} (x : Signs X) (n : Normal X)
    (big : 13293406466724593664 ≤ X.det.natAbs) :
    (∀ s : Set27, s.card=8 → Maximum (gram X) s → Order27.Clustered (core (gram X) s)) ∧
    (∀ s : Set27, s.card=8 → Maximum (gram Xᵀ) s → Order27.Clustered (core (gram Xᵀ) s)) := by
  have row {Y : Sq 27} (sy : Signs Y) (ny : Normal Y) (b : 13293406466724593664 ≤ Y.det.natAbs)
      (s : Set27) (z : s.card=8) (m : Maximum (gram Y) s) :
      Order27.Clustered (core (gram Y) s) := by
    obtain ⟨k,hk,eq⟩ := step_above sy 198087192575 (by omega)
    have c := candidate sy ny (fun e => by rw [e] at b;omega)
    rw [eq] at c
    exact every_eight c hk z m
  exact ⟨row x n big,row (trans_sign x) (trans_normal n) (by rw [det_transpose];exact big)⟩

end Global27.Envelope
