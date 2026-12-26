import Global27.Protocol
import Global27.Steps

/-! # Soundness of the packed triangular and adjugate data -/
namespace Global27.Packed.Box
open Exact Matrix

variable {p : Box} {i j : ℕ}

def lead (p : Box) (i : ℕ) : IVec i := fun k => p.readAt i k

theorem truncate (h : p.ready = true) (hi : i < p.r) (x : Vec) :
    (∑ k : Fin p.r, p.readAt i k * x k) =
    (∑ k : Fin i, p.readAt i k * x k) + p.d i * x i := by
  let v := fun j => p.readAt i j * x j
  change (∑ k : Fin p.r, v k) = (∑ k : Fin i, v k) + _
  rw [Fin.sum_univ_eq_sum_range,Fin.sum_univ_eq_sum_range,d,ite_eq_right hi.ne]
  change _ = _ + v i
  rw [←Finset.sum_range_succ]
  apply (Finset.sum_subset (Finset.range_mono hi) ?_).symm
  intro k hk hm
  rw [Finset.mem_range] at hk hm
  unfold v
  rw [triangular h (by omega) hk,zero_mul]

theorem row_rule (h : p.ready = true) (hi : i < p.r) (hj : j ≤ i) :
    (∑ k : Fin i, p.readAt i k * cell p.g j k) + p.d i * cell p.g j i =
      if i=j then p.d (i+1) else 0 := by
  let a : Fin p.r := ⟨i,hi⟩
  let b : Fin p.r := ⟨j,hj.trans_lt hi⟩
  have q := matrix_tri h (i:=a) (j:=b) hj
  change (∑ k : Fin p.r, p.readAt i k * cell p.g j k) =
    (if a=b then p.d (i+1) else 0) at q
  rw [truncate h hi (cell p.g j)] at q
  simpa only [show a=b ↔ i=j from Fin.ext_iff] using q

theorem vector (h : p.ready = true) (g : Good p.g p.r) (hi : i < p.r)
    (d : p.d i = (mat p.g i).det) :
    p.lead i = -((mat p.g i).adjugate *ᵥ proj (chart p.g i) i) := by
  have v := g.down hi.le
  rw [←eval_last v.pos.ne']
  apply mulVec_injective_of_det_ne_zero v.pos.ne'
  rw [last_system]
  ext j
  have q := row_rule h hi j.isLt.le
  rw [ite_eq_right j.isLt.ne',d] at q
  rw [mulVec,dotProduct,Pi.smul_apply,smul_eq_mul,neg_mul]
  refine Eq.trans ?_ (eq_neg_of_add_eq_zero_left q)
  simp only [mat,of_apply,lead]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem determinant (h : p.ready = true) (g : Good p.g p.r)
    (hi : i ≤ p.r) : p.d i = (mat p.g i).det := by
  induction i with
  | zero => rw [(rules h).1.2,Matrix.det_isEmpty]
  | succ i ih =>
    have d := ih (Nat.le_of_succ_le hi)
    have q := row_rule h hi le_rfl
    rw [ite_eq_left rfl,g.diag _ hi,d] at q
    let x := chart p.g i
    have e : (∑ k : Fin i, p.readAt i k * cell p.g i k) =
        proj x i ⬝ᵥ p.lead i := by
      refine Finset.sum_congr rfl fun k _ => ?_
      have w := congrArg (fun A : Sq p.r => A ⟨i,hi⟩ ⟨k,k.isLt.trans hi⟩) g.sym
      change cell p.g k i = cell p.g i k at w
      change _ = cell p.g k i * p.readAt i k
      rw [w,mul_comm]
    rw [←q,e,vector h g hi d,dotProduct_neg,←(g.down hi).step_value]
    change -(proj x i ⬝ᵥ ((mat p.g i).adjugate *ᵥ proj x i)) + _ =
      27 * (mat p.g i).det - proj x i ⬝ᵥ ((mat p.g i).adjugate *ᵥ proj x i)
    ring

theorem final_det (h : p.ready = true) (g : Good p.g p.r) :
    p.det = (mat p.g p.r).det := by
  have q := determinant h g le_rfl
  rw [d,ite_eq_left rfl] at q
  exact q

theorem adjugate (h : p.ready = true) (g : Good p.g p.r) (i j : Fin p.r) :
    p.a i j = (mat p.g p.r).adjugate i j := by
  let A := mat p.g p.r
  let v := fun k : Fin p.r => p.a i k
  let w := fun k : Fin p.r => A.adjugate k i
  have eq : A *ᵥ v = A *ᵥ w := by
    ext l
    have t := matrix_adj h i l
    have rhs : (A *ᵥ w) l = (if i=l then p.det else 0) := by
      change (A*A.adjugate) l i = _
      rw [mul_adjugate,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,
        mul_ite,mul_one,mul_zero,final_det h g]
      simp [A,eq_comm]
    rw [rhs,←t,mulVec,dotProduct]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  exact (congrFun (mulVec_injective_of_det_ne_zero g.pos.ne' eq) j).trans
    (congrArg (fun M : Sq p.r => M i j) (adj_sym g.sym))

end Global27.Packed.Box
