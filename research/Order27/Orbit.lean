import Order27.Column
import Order27.Clusters

/-! # Simultaneous permutations of extensions -/
namespace Order27.Extensions
open Matrix
variable {ι κ τ : Type} {G : Mat ι} {H : Mat κ} {K : Mat τ} {L : List ℕ}

def Orbit (G : Mat ι) (H : Mat κ) := ∃ e : κ ≃ ι, G.submatrix e e = H

theorem Orbit.refl (G : Mat ι) : Orbit G G := ⟨Equiv.refl ι,rfl⟩

theorem Orbit.symm (h : Orbit G H) : Orbit H G := by
  obtain ⟨e,rfl⟩ := h
  exact ⟨e.symm, by ext; simp⟩

theorem Orbit.trans (a : Orbit G H) (b : Orbit H K) : Orbit G K := by
  obtain ⟨e,rfl⟩ := a
  obtain ⟨f,rfl⟩ := b
  exact ⟨f.trans e,rfl⟩

theorem Orbit.det [DecidableEq ι] [Fintype ι] [DecidableEq κ] [Fintype κ]
    (h : Orbit G H) : G.det = H.det := by
  obtain ⟨e,rfl⟩ := h
  exact (det_submatrix_equiv_self e _).symm

theorem Orbit.clustered (h : Orbit G H) (c : Clustered G) : Clustered H := by
  obtain ⟨e,rfl⟩ := h
  exact c.restrict e.injective

theorem Orbit.relax {n : ℕ} (h : Orbit G H) (r : Relax n G) : Relax n H := by
  obtain ⟨e,rfl⟩ := h
  exact r.restrict e.injective

theorem face_orbit (x : ι → ℚ) (n : ℚ) (e : κ ≃ ι) (he : G.submatrix e e = H) :
    Orbit (face G x n) (face H (x ∘ e) n) := by
  subst H
  refine ⟨Equiv.sumCongr e (Equiv.refl Unit), ?_⟩
  ext (i|⟨⟩) (j|⟨⟩) <;> rfl

theorem digits_equiv {x y : Fin L.sum → ℚ} (hx : Ordinary x) (hy : Ordinary y)
    (eq : digits L x = digits L y) :
    ∃ e : Equiv.Perm (Fin L.sum), (packed 6 L).submatrix e e = packed 6 L ∧ x ∘ e = y := by
  induction L with
  | nil => exact ⟨Equiv.refl _,rfl,funext (fun i => Fin.elim0 i)⟩
  | cons r L ih =>
    simp only [digits,List.cons.injEq] at eq
    obtain ⟨a,ea⟩ := block_equiv hx.head hy.head eq.1
    obtain ⟨b,hb,eb⟩ := ih hx.tail hy.tail eq.2
    let d := divide r L
    let s := Equiv.sumCongr a b
    let e := d.trans (s.trans d.symm)
    have main : (join (dense 6 (Fin r)) (packed 6 L)).submatrix s s =
        join (dense 6 (Fin r)) (packed 6 L) := by
      change (fromBlocks (dense 6 _) 0 0 (packed 6 L)).submatrix (Sum.map a b) (Sum.map a b) = _
      rw [fromBlocks_submatrix_sumMap,dense_reindex,hb]
      rfl
    refine ⟨e,?_,?_⟩
    · ext i j
      have eq := congrArg (fun M => M (d i) (d j)) main
      simp only [packed,submatrix_apply,e,Equiv.trans_apply,d,Equiv.apply_symm_apply]
      exact eq
    · funext i
      obtain ⟨i,rfl⟩ := d.symm.surjective i
      simp only [Function.comp_apply,e,Equiv.trans_apply,Equiv.apply_symm_apply]
      rcases i with i|i
      · exact congrFun ea i
      · exact congrFun eb i

theorem digits_orbit {x y : Fin L.sum → ℚ} (hx : Ordinary x) (hy : Ordinary y)
    (eq : digits L x = digits L y) (n : ℚ) :
    Orbit (face (model 6 L) x n) (face (model 6 L) y n) := by
  obtain ⟨e,he,rfl⟩ := digits_equiv hx hy eq
  apply face_orbit
  ext i j
  simp only [model,submatrix_apply,Matrix.sub_apply,ones_entry]
  exact congrArg (fun M => M i j - 1) he

end Order27.Extensions
