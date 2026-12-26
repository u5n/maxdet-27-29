import Panel26.Counts.Source
import Panel26.Counts.Pack

/-!
# From a split complement to the three resource budgets
-/
namespace Panel26.Counts
open Exact Anchor Anchor.Frame Matrix Finset
variable {X : Sq 29} {T : SetN 29} {F : Frame X T} {H K : Row} {M : Param}

theorem Fits.u (z : Fits F H K M) : ∑ i, (raw F H K i).u = M.u := by
  have e (i : I) : (raw F H K i).u =
      H i*H i + H i*F.p i + H i*F.q i + 2*(H i*K i) := by
    simp only [raw,Key.u];ring
  rw [sum_congr rfl (fun i _ => e i),sum_add_distrib,sum_add_distrib,sum_add_distrib,
    ← mul_sum,z.split.sumHK]
  change H ⬝ᵥ H + H ⬝ᵥ F.p + H ⬝ᵥ F.q + _ = _
  rw [z.split.first.norm,z.split.first.pK,z.split.first.qK,Param.u,Param.w,z.a,z.c]
  ring

theorem Fits.v (z : Fits F H K M) : ∑ i, (raw F H K i).v = M.v := by
  have e (i : I) : (raw F H K i).v =
      K i*K i + K i*F.p i + K i*F.q i + 2*(H i*K i) := by
    simp only [raw,Key.v];ring
  rw [sum_congr rfl (fun i _ => e i),sum_add_distrib,sum_add_distrib,sum_add_distrib,
    ← mul_sum,z.split.sumHK]
  change K ⬝ᵥ K + K ⬝ᵥ F.p + K ⬝ᵥ F.q + _ = _
  rw [z.split.second.norm,z.split.second.pK,z.split.second.qK,Param.v,Param.w,z.a,z.c]
  ring

theorem Fits.measure (z : Fits F H K M) : Measure M (freq (raw F H K)) := by
  have e := eval z.nodup z.local_mem
  refine ⟨freq_nn _,left z.split,right z.split,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [e Key.pp (by intro x;simp [Key.pp,flip]),z.a,← sq]
    exact F.pp
  · rw [e Key.qq (by intro x;simp [Key.qq,flip]),z.c,← sq]
    exact F.qq
  · rw [e Key.pq (by intro x;simp [Key.pq,flip]),z.a,z.c]
    exact F.pq
  · rw [e Key.ph (by intro x;simp [Key.ph,flip]),z.a,← z.split.first.pK,dotProduct_comm H]
    rfl
  · rw [e Key.qh (by intro x;simp [Key.qh,flip]),z.c,← z.split.first.qK,dotProduct_comm H]
    rfl
  · rw [e Key.pk (by intro x;simp [Key.pk,flip]),z.a,← z.split.second.pK,dotProduct_comm K]
    rfl
  · rw [e Key.qk (by intro x;simp [Key.qk,flip]),z.c,← z.split.second.qK,dotProduct_comm K]
    rfl
  · rw [e Key.w (by intro x;simp [Key.w,flip])]
    exact z.split.sumHK
  · rw [e Key.u (by intro x;simp only [Key.u,flip];ring)]
    exact z.u
  rw [e Key.v (by intro x;simp only [Key.v,flip];ring)]
  exact z.v

def first (F : Frame X T) (r : ℤ) (K : Row) : Row := r • F.p + F.a • K
def second (F : Frame X T) (r : ℤ) (K : Row) : Row := r • F.q + F.c • K
def third (X : Sq 29) (T : SetN 29) (r : ℤ) (K : Row) : Row :=
  (2*r) • b X T - (54:ℤ) • K

theorem Fits.profile (z : Fits F H K M)
    (cost : costTest M = true) (ub : M.u ≤ 6) (vb : M.v ≤ 6) (yes : proved M = true) :
    ∃ L ∈ Hull.family M.r,
      Hull.Profile (first F M.r K) (second F M.r K) (third X T M.r K) L := by
  obtain ⟨L,t,g⟩ := z.measure.pack_mem cost ⟨z.w,ub,vb⟩ yes
  refine ⟨L,t,fun f h => ?_⟩
  have even (x : Key) : f (P M (flip x)) (Q M (flip x)) (R M (flip x)) =
      f (P M x) (Q M x) (R M x) := by
    rw [← h (P M x) (Q M x) (R M x)]
    congr 1 <;> simp only [P,Q,R,flip] <;> ring
  rw [← g f h,eval z.nodup z.local_mem _ even]
  apply sum_congr rfl
  intro i _
  simp only [first,second,third,P,Q,R,raw,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,
    smul_eq_mul,z.a,z.c,z.split.entry i]

end Panel26.Counts
