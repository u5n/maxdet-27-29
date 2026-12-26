import Six29.Compression
import Six29.Represent
import Six29.Fields

/-!
# Principal-minor filters for the six compressed classes
-/
namespace Six29
open Exact Matrix
variable {X : Sq 29} {f : I → J} {C : Sq 6} {M : Sq 6}

theorem Frame.positive (t : Frame X f C) : (moment (sizes f) C).PosDef := by
  have inj : Function.Injective (inc f).mulVec := by
    intro u v h
    funext i
    obtain ⟨j,hj⟩ := t.sur i
    have d := congrFun h j
    simpa [mulVec,dotProduct,inc,hj] using d
  have p := (gram_pd X t.nz).conjTranspose_mul_mul_same inj
  rw [← t.mom]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using p

theorem Frame.mirror (t : Frame X f C) :
    (moment (sizes f) C)ᵀ = moment (sizes f) C := by
  rw [← t.mom]
  simp only [Matrix.transpose_mul,Matrix.transpose_transpose,
    show (gram X)ᵀ = gram X by simp [gram],Matrix.mul_assoc]

theorem Frame.goal (t : Frame X f C) (high : 1188957517256767569920 ≤ X.det.natAbs) :
    Scalar.target (Scalar.shape (sizes f)) ≤ (moment (sizes f) C).det := by
  rw [moment_det,mul_comm]
  have pos (i : J) (_ : i ∈ Finset.univ) : 0 ≤ sizes f i := (count_positive t.sur i).le
  have h := mul_le_mul_of_nonneg_right (t.lower high) (Finset.prod_nonneg pos)
  rw [Fin.prod_univ_six] at h ⊢
  exact h

private theorem one_more (p : M.PosDef) (sy : Mᵀ = M)
    {S : SetN 6} {i : J} (hi : i ∉ S) :
    vol M (insert i S) ≤ vol M S * M i i := by
  have h := ratio_mono p sy (Finset.empty_subset _) hi
  rw [vol_empty, one_mul,show insert i (∅ : SetN 6) = {i} from rfl,vol_one] at h
  exact h

theorem finish_one (p : M.PosDef) (sy : Mᵀ = M)
    {S : SetN 6} {i : J} (hi : i ∉ S) (eq : insert i S = Finset.univ) :
    M.det ≤ vol M S * M i i := by
  have h := one_more p sy hi
  rw [eq,vol_all] at h
  exact h

theorem finish_two (p : M.PosDef) (sy : Mᵀ = M)
    {S : SetN 6} {i j : J} (hi : i ∉ S) (hj : j ∉ insert i S)
    (eq : insert j (insert i S) = Finset.univ) :
    M.det ≤ vol M S * M i i * M j j := by
  have dj : 0 < M j j := by rw [← vol_one M j]; exact vol_pos p _
  exact (finish_one p sy hj eq).trans (mul_le_mul_of_nonneg_right (one_more p sy hi) dj.le)

theorem finish_three (p : M.PosDef) (sy : Mᵀ = M)
    {S : SetN 6} {i j k : J} (hi : i ∉ S) (hj : j ∉ insert i S)
    (hk : k ∉ insert j (insert i S))
    (eq : insert k (insert j (insert i S)) = Finset.univ) :
    M.det ≤ vol M S * M i i * M j j * M k k := by
  have dj : 0 < M j j := by rw [← vol_one M j]; exact vol_pos p _
  have dk : 0 < M k k := by rw [← vol_one M k]; exact vol_pos p _
  exact (finish_two p sy hj hk eq).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (one_more p sy hi) dj.le) dk.le)

theorem Frame.pair (t : Frame X f C) (high : 1188957517256767569920 ≤ X.det.natAbs)
    (a b c d e g : J) (ab : a ≠ b) (hc : c ∉ ({a,b} : SetN 6))
    (hd : d ∉ ({c,a,b} : SetN 6)) (he : e ∉ ({d,c,a,b} : SetN 6))
    (hg : g ∉ ({e,d,c,a,b} : SetN 6))
    (all : ({g,e,d,c,a,b} : SetN 6) = Finset.univ) :
    C a b ∈ Scalar.rangeFor (Scalar.shape (sizes f)) (sizes f a) (sizes f b)
      (sizes f c) (sizes f d) (sizes f e) (sizes f g) := by
  apply List.mem_filter.mpr
  constructor
  · have k := t.off a b ab
    simp only [Scalar.outside,List.mem_cons,List.not_mem_nil]
    omega
  apply decide_eq_true
  let G := moment (sizes f) C
  have p := t.positive
  have sy := t.mirror
  have dd (i : J) : 0 ≤ G i i := by
    rw [← vol_one G i]
    exact (vol_pos p _).le
  have h := (t.goal high).trans ((finish_three p sy hd he hg all).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (one_more p sy hc) (dd d)) (dd e)) (dd g)))
  have ba : G b a = G a b := congrArg (fun A : Sq 6 => A a b) sy
  unfold G at ba
  rw [vol_pair _ ab,ba,moment_off _ _ ab] at h
  have diag (i : J) := moment_diag (sizes f) C i (t.self i)
  simp only [diag] at h
  exact h

end Six29
