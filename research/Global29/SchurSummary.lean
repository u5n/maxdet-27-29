import Global29.SchurMoments

/-!
# Exact evaluation of the projected Schur complement

Write x = 1 + 4z, v = 1 + 4w. The expression xᵀ U v is W plus a
multiple of the bilinear form of the diagonal blocks, minus 64 times
the product of the two shifted row sums. Only the pair term is dropped
in the mixed entry. Its integral coefficient is the search stride.
-/
namespace Global29.Schur
open Matrix Exact Upper29

def line (z : Vec 27) : Vec 27 := fun i => 1+4*z i

theorem row_line {G : Sq 29} {d : ℕ} (c : Candidate G d) (w : Fin 27 → I) (j : I) :
    ∃ z, Upper29.row G w j = line z := by
  refine ⟨fun i => (G (w i) j-1)/4,?_⟩
  ext i
  have := c.residue (w i) j
  change G (w i) j = 1+4*((G (w i) j-1)/4)
  omega

namespace Data
variable {p : Plan}

theorem alpha (h : Data p) (z : Vec 27) :
    8*(p.summary z).alpha = 48*p.a - 4*(p.rid ⬝ᵥ z) := by
  rw [h.rid_dot]
  unfold Plan.summary Plan.view
  dsimp only
  ring

theorem mat_line (h : Data p) (z : Vec 27) (i : Fin 27) :
    (p.mat *ᵥ line z) i = 4*(p.blocks *ᵥ z) i + 8*(p.summary z).alpha*p.rid i := by
  have proj : (p.blocks *ᵥ z) i = (p.mat *ᵥ z) i + p.rid i*(p.rid ⬝ᵥ z) := by
    simp only [Matrix.mulVec,dotProduct,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    change (p.mat i j+p.rid i*p.rid j)*z j = _
    ring
  have shift : (p.mat *ᵥ line z) i = 48*p.a*p.rid i+4*(p.mat *ᵥ z) i := by
    rw [← h.rows i]
    simp only [Matrix.mulVec,dotProduct,Finset.mul_sum,← Finset.sum_add_distrib,line]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [proj,shift,h.alpha]
  ring

theorem out (h : Data p) (z : Vec 27) (j : Fin p.n) :
    (p.mat *ᵥ line z) (p.H j) = p.out (p.summary z) j := by
  rw [h.mat_line,h.block_h,h.h,Plan.out]
  change 4*(192*p.b*p.ky (p.rest z) j) + 8*(p.summary z).alpha*(48*entry p.t j) =
    768*p.b*p.ky (p.rest z) j + 384*(p.summary z).alpha*entry p.t j
  ring

theorem sum_line (h : Data p) (z : Vec 27) :
    (∑ i, (p.mat *ᵥ line z) i) = p.W - 384*p.a*(p.summary z).alpha := by
  have norm := h.norm
  calc
    _ = ∑ i, 48*p.a*p.rid i*(1+4*z i) := by
      simp only [Matrix.mulVec,dotProduct]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_mul,← h.rows i]
      congr 1
      exact Finset.sum_congr rfl fun j _ => congrArg (fun M : Sq 27 => M i j) h.sym
    _ = 48*p.a*((∑ i, p.rid i)+4*(p.rid ⬝ᵥ z)) := by
      simp only [dotProduct,Finset.mul_sum,mul_add,Finset.sum_add_distrib,mul_one]
      congr 1
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by linear_combination norm + 48*p.a * h.alpha z

theorem bilinear (h : Data p) (z v : Vec 27) :
    line z ⬝ᵥ (p.mat *ᵥ line v) =
    p.W + p.stride*p.prod z v + 3072*p.b*p.dot (p.rest z) (p.rest v)
      -64*(p.summary z).alpha*(p.summary v).alpha := by
  let y := p.mat *ᵥ line v
  have shift : line z ⬝ᵥ y = (∑ i, y i) + 4*(z ⬝ᵥ y) := by
    rw [dotProduct,dotProduct,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by unfold line;ring
  have eval : z ⬝ᵥ y = 4*(z ⬝ᵥ (p.blocks *ᵥ v)) + 8*(p.summary v).alpha*(p.rid ⬝ᵥ z) := by
    simp only [dotProduct,Finset.mul_sum,← Finset.sum_add_distrib,y]
    exact Finset.sum_congr rfl fun i _ => by rw [h.mat_line];ring
  rw [shift,eval,show (∑ i, y i) = _ from h.sum_line v,h.block_dot,Plan.stride]
  linear_combination 8*(p.summary v).alpha*h.alpha z

theorem diagonal (h : Data p) (z : Vec 27) :
    schurE p.mat p.W (line z) = (p.summary z).E := by
  rw [schurE,h.bilinear,p.self]
  unfold Plan.summary Plan.view
  dsimp only [quad]
  ring

theorem residue {G : Sq 29} (h : Data p) (w : Fin 27 → I)
    {i j : I} {z v : Vec 27} (zi : Upper29.row G w i = line z)
    (vj : Upper29.row G w j = line v) :
    p.stride ∣ edge p.mat p.W G w i j - p.residue (p.summary z) (p.summary v) := by
  rw [edge,zi,vj,h.bilinear,Plan.residue]
  change p.stride ∣ p.W * G i j -
    (p.W + p.stride*p.prod z v + 3072*p.b*p.dot (p.rest z) (p.rest v)
      -64*(p.summary z).alpha*(p.summary v).alpha) -
    (64*(p.summary z).alpha*(p.summary v).alpha - 3072*p.b*p.dot (p.rest z) (p.rest v))
  refine ⟨12*(G i j-1)-p.prod z v,?_⟩
  rw [Plan.W,Plan.stride]
  ring

#print axioms diagonal
#print axioms residue
end Data
end Global29.Schur
