import Cover.Cascade
import Cover.Front

/-!
# Soundness of the registration table

Either a geometric-mean threshold or a reciprocal threshold suffices.
A larger extension crosses the former and its table entry certifies an
upper bound on the determinant. This bound is used for the smaller
extension, which can then be taken from the very same table.
-/
namespace Upper29.Cover.Ends
open Exact Matrix Global29 Sprint

variable {g : Raw} {b : Input} {p : Page} {a : Gate} {reg : Register}
    {peak : ℕ} {accept : ℕ → Bool} {E D e W H : ℤ} {X : Sq 29} {R : FSet}
    {i j : I} {w : Fin 27 → I} {d : ℕ}

def Large (peak : ℕ) (D e : ℤ) := goal*D < e^2 ∨ goal*D < peak*e

theorem funded (hd : 0 < D) (hw : 0 < W) (he : 0 < e)
    (first : D*H^2 ≤ goal*W^2) (other : H*peak ≤ goal*W)
    (eq : W*e=D*E) (big : Large peak D e) : H < E := by
  rcases big with h|h
  · exact floor_safe (n:=1) hd hw he first eq (by simpa using h)
  by_contra! lo
  apply h.not_ge
  apply le_of_mul_le_mul_right _ hw
  calc
    _ = (E*peak)*D := by rw [mul_assoc (peak:ℤ),mul_comm e,eq];ring
    _ ≤ H*peak*D := by gcongr
    _ ≤ goal*W*D := by gcongr
    _ = _ := by ring

def Stored (reg : Register) (z : ℕ) (e : ℤ) :=
  ∃ k < reg.size, reg.word k=z ∧ (reg.val k:ℤ)=e

theorem record (v : p.Valid g 27 goal) (cap : Page.Cap g b 27)
    (ok : a.check g = true) (guard : Bound a g b)
    (seen : span a reg accept p peak = true)
    (sy : (g.mat 27)ᵀ=g.mat 27) (pd : 0 < (g.mat 27).det)
    (top : Top (g.mat 27) (values b 27))
    (eq : e = (border (g.mat 27) (values b 27)).det)
    (pos : 0 < e) (allowed : accept e.toNat = true)
    (big : Large peak (g.mat 27).det e) : e ≤ peak ∧ Stored reg (tag b 27) e := by
  have energy := v.energy sy pd.ne' (values b 27)
  rw [v.total_price,← eq] at energy
  have limit := v.threshold
  rw [← v.det] at limit
  have step := (Bool.and_eq_true_iff.mp seen).1
  have less := funded pd v.positive pos limit (of_decide_eq_true step) energy big
  have hit := walk_safe v cap ok guard seen (by omega)
  let E := 29*p.W-total (p.price b) 27
  have hE : 0 ≤ E := v.floor_nonneg.trans less.le
  have all : p.probes.all (fun z => probe z p.W.toNat E.toNat (wide b 27) (sumD b 27)) =
      true := by
    refine List.all_eq_true.mpr fun z member => check_probe v cap member hE ?_
    obtain ⟨lt,sum,pass⟩ := Probe.dual (v.probes z member)
    let i : Fin 27 := ⟨z.index,lt⟩
    rw [eq] at energy
    have le := test_deletion sy _ _ i _ (pass i rfl) pd (top i) v.positive energy
    rw [as_sum,← sum] at le
    exact decide_eq_true le
  have de : p.D.toNat * E.toNat / p.W.toNat = e.toNat := by
    rw [← v.det,← Int.toNat_mul pd.le hE,show (g.mat 27).det * E = p.W*e from energy.symm,
      Int.toNat_mul v.positive.le pos.le,Nat.mul_div_cancel_left _ (by have := v.positive;omega)]
  rw [checkEnd,show (29*p.W-p.floor-total (p.price b) 27).toNat+p.floor.toNat =
      E.toNat by unfold E;have := v.floor_nonneg;omega,de,allowed,all] at hit
  simp only [Bool.not_true,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq,Register.hit,
    beq_iff_eq] at hit
  obtain ⟨upper,⟨lt,tag⟩,det⟩ := hit
  exact ⟨by omega,_,lt,tag,by omega⟩

structure Certified (s : Sheet) : Prop where
  valid : s.page.Valid s.g 27 goal
  shape : s.a.check s.g = true
  accept : ∀ {X : Sq 29} {d : ℕ} {R : FSet} {w : Fin 27 → I} {j : I},
    Candidate (gram X) d → Place (gram X) R (s.g.mat 27) w → j ∉ R →
    s.screen.allow (vol (gram X) (insert j R)).toNat = true
  run : span s.a s.reg s.screen.allow s.page s.peak = true

def Registered (s : Sheet) (G : Sq 29) (R : FSet) (i : I) :=
  ∃ (w : Fin 27 → I) (b : Input), Place G R (s.g.mat 27) w ∧
    Page.Cap s.g b 27 ∧ row G w i=values b 27 ∧
    Stored s.reg (tag b 27) (vol G (insert i R))

variable {s : Sheet}

theorem Certified.one (cert : Certified s) (c : Candidate (gram X) d) (fit : Fits X)
    (place : Place (gram X) R (s.g.mat 27) w) (gr : Greedy (gram X) R i)
    (big : Large s.peak (vol (gram X) R) (vol (gram X) (insert i R))) :
    vol (gram X) (insert i R) ≤ s.peak ∧ Registered s (gram X) R i := by
  obtain ⟨u,old,b,cap,x⟩ := place.capped c gr.1
  have top := old.top c gr
  have grown := old.grow c gr.1
  rw [x] at top grown
  have pd := vol_pos c.pd R
  rw [place.det] at pd big
  obtain ⟨peak,found⟩ := record cert.valid cap cert.shape (bound cert.shape fit gr.1 old cap x)
    cert.run (old.sym c) pd top grown.det (vol_pos c.pd _) (cert.accept c old gr.1) big
  exact ⟨peak,u,b,old,cap,x,found⟩

theorem Certified.both (cert : Certified s) (c : Candidate (gram X) d) (fit : Fits X)
    (place : Place (gram X) R (s.g.mat 27) w) (pair : Joined (gram X) goal R i j) :
    Registered s (gram X) R i ∧ Registered s (gram X) R j := by
  have hi := pair.large
  rcases le_total (vol (gram X) (insert j R)) (vol (gram X) (insert i R)) with h|h
  · rw [max_eq_left h] at hi
    obtain ⟨up,first⟩ := cert.one c fit place pair.left (.inl hi)
    exact ⟨first,(cert.one c fit place pair.right (.inr (pair.pair.trans_le
      (mul_le_mul_of_nonneg_right up (vol_pos c.pd _).le)))).2⟩
  rw [max_eq_right h] at hi
  obtain ⟨up,last⟩ := cert.one c fit place pair.right (.inl hi)
  have b := pair.pair
  rw [mul_comm (vol (gram X) (insert i R))] at b
  exact ⟨(cert.one c fit place pair.left (.inr (b.trans_le
    (mul_le_mul_of_nonneg_right up (vol_pos c.pd _).le)))).2,last⟩

end Upper29.Cover.Ends
