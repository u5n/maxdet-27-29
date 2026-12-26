import Cover.Puncture
import Global29.RankBridge
import Six29.Result

/-!
# The compact and punctured terminals

Each model is rejected after an arbitrary simultaneous permutation.
For a punctured model the permutation transports the placement of the
28-point obstruction into the original orientation of the sign matrix.
-/
namespace Upper29.Cover.OddLift
open Exact Matrix Global29

variable {G X : Sq 29} {e : Equiv.Perm I}

def Compact.label (a : Compact) (i : I) : Fin 6 :=
  ⟨((a.labels >>> (3*i.val)) &&& 7)%6,Nat.mod_lt _ (by decide)⟩

def Compact.block (a : Compact) (i j : Fin 6) : ℤ :=
  edge a.blocks (6*i.val+j.val)

def Compact.mat (a : Compact) : Sq 29 :=
  Matrix.of fun i j => (if i=j then 28 else 0) + a.block (a.label i) (a.label j)

theorem Compact.small (a : Compact) (eq : G.submatrix e e = a.mat) :
    Six29.rowCount G ≤ 6 := by
  let rows : Fin 6 → I → ℤ := fun t i => a.block t (a.label (e.symm i))
  refine le_trans (Finset.card_le_card (t:=Finset.univ.image rows) ?_)
    (Finset.card_image_le.trans (by simp))
  intro v hv
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
  refine Finset.mem_image.mpr ⟨a.label (e.symm i),Finset.mem_univ _,?_⟩
  funext j
  have b := congrArg (fun M : Sq 29 => M (e.symm i) (e.symm j)) eq
  simp only [Matrix.submatrix_apply,Equiv.apply_symm_apply,Compact.mat,Matrix.of_apply,
    EmbeddingLike.apply_eq_iff_eq] at b
  simp only [Six29.shifted,Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul,
    b,rows]
  split <;> simp

theorem Compact.reject (a : Compact) (s : Signs X) (n : Normal X)
    (high : 1188957517256767569920 < X.det.natAbs) :
    (gram X).submatrix e e ≠ a.mat := by
  intro eq
  exact high.not_ge (Six29.bound s n (Or.inl (a.small eq)))

def Puncture.mat (a : Puncture) : Sq 29 :=
  Matrix.of fun i j =>
    if i.val < 28 then
      if j.val < 28 then a.raw.cell i.val j.val else edge a.boundary i.val
    else
      if j.val < 28 then edge a.boundary j.val else 29

theorem Puncture.reject (a : Puncture) (ok : a.test = true) (fit : Fits X) :
    (gram X).submatrix e e ≠ a.mat := by
  intro eq
  let f := fun i : Fin 28 => e i.castSucc
  let s := Finset.univ.image f
  have place : Place (gram X) s (a.raw.mat 28) f := by
    refine ⟨fun i j h => Fin.castSucc_injective _ (e.injective h),?_,?_⟩
    · intro v
      simp [s]
    intro i j
    have b := congrArg (fun M : Sq 29 => M i.castSucc j.castSucc) eq
    simpa only [f,Matrix.submatrix_apply,Puncture.mat,Matrix.of_apply,Fin.val_castSucc,
      i.isLt,j.isLt,↓reduceIte,Raw.mat] using b
  exact Mark.impossible ok fit place

end Upper29.Cover.OddLift
