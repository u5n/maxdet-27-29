import Types29.Compression
import Types29.Represent
import Types29.Fields
import Types29.Formulas
import Panel26.Witness

/-!
# The 18,4,3,3,1 model and its realization
-/
namespace Types29
open Exact Matrix
section
variable {X : Sq 29} {f : I → J}

def terminalRow (f : I → J) (a : J) : I → ℤ := fun j => C320 a (f j)

theorem Model.row (h : Model X f s320 C320) (i : I) :
    shifted (gram X) i = terminalRow f (f i) := by
  funext j
  rw [shifted,h.gram_eq,add_sub_cancel_left,entry]
  rfl

theorem Model.five (h : Model X f s320 C320) : rowCount (gram X) = 5 := by
  have sur : Function.Surjective f := by
    intro a
    have d : 0 < sizes f a := by
      rw [h.counts]
      exact (by decide : ∀ i, 0 < s320 i) a
    have p : 0 < (members f a).card := by unfold sizes at d;omega
    obtain ⟨i,hi⟩ := Finset.card_pos.mp p
    exact ⟨i,(Finset.mem_filter.mp hi).2⟩
  have inj : Function.Injective (terminalRow f) := by
    intro a b e
    have distinct : ∀ z : J × J, (∀ k, C320 z.1 k = C320 z.2 k) → z.1 = z.2 := by
      decide +kernel
    apply distinct (a,b)
    intro k
    obtain ⟨i,rfl⟩ := sur k
    exact congrFun e i
  have eq : (Finset.univ.image fun i => shifted (gram X) i) =
      Finset.univ.image (terminalRow f) := by
    ext v
    constructor
    · intro hv
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
      exact Finset.mem_image.mpr ⟨f i,Finset.mem_univ _,(h.row i).symm⟩
    intro hv
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨i,rfl⟩ := sur a
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,h.row i⟩
  rw [rowCount,eq,Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin]

theorem terminal_value : (compressed s320 C320).det = 26214400 := by
  let A : Sq 5 := !![46,4,3,3,1;
             18,32,3,3,-3;
             18,4,31,15,1;
             18,4,15,31,1;
             18,-12,3,3,29]
  have eq : compressed s320 C320 = A := by
    ext i j
    have tt : ∀ z : J × J, compressed s320 C320 z.1 z.2 = A z.1 z.2 := by decide +kernel
    exact tt (i,j)
  rw [eq]
  change A.det = _
  simp only [A,Matrix.det_succ_row_zero (n:=4),Fin.sum_univ_five,
    Matrix.det_succ_row_zero (n:=3),Fin.sum_univ_four,Matrix.det_fin_three,
    Matrix.submatrix_apply]
  decide +kernel

theorem Model.value (h : Model X f s320 C320) :
    X.det.natAbs = 1188957517256767569920 := by
  have k := h.det
  rw [terminal_value] at k
  have b : |X.det| = 1188957517256767569920 :=
    (sq_eq_sq₀ (abs_nonneg X.det) (by decide)).mp (by rw [sq_abs,k];decide)
  rw [← Int.natCast_natAbs] at b
  omega

end
namespace Witness

def X : Sq 29 := -Panel26.Example.X
def label (i : I) : J :=
  if i < 3 then 2 else if i < 6 then 3 else if i = 6 then 4 else if i < 11 then 1 else 0

set_option maxHeartbeats 16000000
set_option maxRecDepth 16000

theorem normal : Normal X := by
  unfold Normal
  decide +kernel

theorem model : Model X label s320 C320 := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i j
    change PM (-Panel26.Example.X i j)
    rcases Panel26.Example.signs i j with a|a <;> simp [PM,a]
  · have n := Panel26.Example.value
    have nz : Panel26.Example.X.det ≠ 0 := by omega
    rw [X,Matrix.det_neg]
    exact mul_ne_zero (by decide) nz
  · funext i
    exact (by decide +kernel : ∀ i, sizes label i = s320 i) i
  ext i j
  rw [Matrix.add_apply,entry]
  have e : ∀ z : I × I, gram X z.1 z.2 =
      ((28:ℤ) • (1 : Sq 29)) z.1 z.2 + C320 (label z.1) (label z.2) := by decide +kernel
  exact e (i,j)

end Witness

#print axioms Model.value
#print axioms Witness.model
end Types29
