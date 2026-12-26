import Panel26.Counts.Measure
import Panel26.Counts.Check8
import Panel26.Counts.Check9
import Panel26.Counts.Check10

/-!
# The complete list of projected column profiles

For a 26-row panel without a constant column, the orthogonal projections
have one of the 102 three-dimensional column multisets, up to independent
changes of sign. All three projections use the same integral scale r.
-/
namespace Panel26.Counts
open Exact Anchor Anchor.Frame Matrix
variable {X : Sq 29} {T : SetN 29} {F : Frame X T} {H K : Row} {r s : ℤ}

theorem classification (h : Split F r s H K) (nf : Short X T) (rs : r ≤ s) :
    ∃ L ∈ Hull.family r,
      Hull.Profile (first F r K) (second F r K) (third X T r K) L := by
  rcases options h nf rs with ⟨a,c,rfl,rfl⟩|⟨a,c,rfl,rfl⟩|⟨a,c,rfl,rfl⟩
  · have z : Fits F H K m8 :=
      ⟨h,nf,a.symm,c.symm,grid8.1,grid8.2.2,by decide,by decide,by decide⟩
    exact z.profile grid8.2.1 (by decide) (by decide) tested8
  · have z : Fits F H K m9 :=
      ⟨h,nf,a.symm,c.symm,grid9.1,grid9.2.2,by decide,by decide,by decide⟩
    exact z.profile grid9.2.1 (by decide) (by decide) tested9
  have z : Fits F H K m10 :=
    ⟨h,nf,a.symm,c.symm,grid10.1,grid10.2.2,by decide,by decide,by decide⟩
  exact z.profile grid10.2.1 (by decide) (by decide) tested10

theorem null_first (z : Axis F r K) : Null X T (first F r K) := by
  intro i hi
  rw [first,dotProduct_add,dotProduct_smul,dotProduct_smul,F.xp hi,dotProduct_comm _ K,
    z.xK i hi,smul_eq_mul,smul_eq_mul]
  ring

theorem null_second (z : Axis F r K) : Null X T (second F r K) := by
  intro i hi
  rw [second,dotProduct_add,dotProduct_smul,dotProduct_smul,F.xq hi,dotProduct_comm _ K,
    z.xK i hi,smul_eq_mul,smul_eq_mul]
  ring

theorem null_third (z : Axis F r K) : Null X T (third X T r K) := by
  intro i hi
  rw [third,dotProduct_sub,dotProduct_smul,dotProduct_smul,dotProduct_comm _ K,
    z.xK i hi,smul_eq_mul,smul_eq_mul,show X i ⬝ᵥ b X T = 27 from F.toData.line hi]
  ring

theorem orthonormal (z : Axis F r K) :
    triple (first F r K) (second F r K) (third X T r K)
      (first F r K) (second F r K) (third X T r K) = 14^2 * 1512 * (r^3)^2 := by
  have pp : first F r K ⬝ᵥ first F r K = 14*r^2 := by
    simp only [first,add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,
      smul_eq_mul,F.pp,dotProduct_comm F.p K,z.pK,z.norm]
    ring
  have qq : second F r K ⬝ᵥ second F r K = 14*r^2 := by
    simp only [second,add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,
      smul_eq_mul,F.qq,dotProduct_comm F.q K,z.qK,z.norm]
    ring
  have rr : third X T r K ⬝ᵥ third X T r K = 1512*r^2 := by
    have bb : b X T ⬝ᵥ b X T = 351 := by simp only [dotProduct,← sq,F.toData.mass]
    simp only [third,sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,
      smul_eq_mul,bb,dotProduct_comm (b X T) K,z.bK,z.norm]
    ring
  have pq : first F r K ⬝ᵥ second F r K = 0 := by
    simp only [first,second,add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,
      smul_eq_mul,F.pq,dotProduct_comm F.p K,z.pK,z.qK,z.norm]
    ring
  have pr : first F r K ⬝ᵥ third X T r K = 0 := by
    simp only [first,third,add_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,
      smul_eq_mul,F.pb,dotProduct_comm F.p K,z.pK,z.bK,z.norm]
    ring
  have qr : second F r K ⬝ᵥ third X T r K = 0 := by
    simp only [second,third,add_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,
      smul_eq_mul,F.qb,dotProduct_comm F.q K,z.qK,z.bK,z.norm]
    ring
  simp only [triple,minor,pp,qq,rr,pq,pr,qr,
    dotProduct_comm (third X T r K) (first F r K),dotProduct_comm (third X T r K) (second F r K),
    dotProduct_comm (second F r K) (first F r K)]
  ring

theorem volume (z : Axis F r K) (nz : X.det ≠ 0)
    (cap : ∀ x y z, Sign x → Sign y → Sign z →
      |triple (first F r K) (second F r K) (third X T r K) x y z| ≤ 315*224*r^3) :
    X.det.natAbs ≤ 2^28 * (315*7^12) := by
  obtain ⟨i,j,k,t⟩ := missing F.size
  have d := t.identity _ _ _ (null_first z) (null_second z) (null_third z) nz
  rw [panel_volume F.signs nz F.size F.plain,orthonormal z] at d
  have e := pow_le_pow_left₀ (abs_nonneg _) (cap _ _ _ (F.signs i) (F.signs j) (F.signs k)) 2
  rw [sq_abs] at e
  zify
  apply (sq_le_sq₀ (abs_nonneg _) (by decide)).mp
  rw [sq_abs]
  have p : 0 < r := z.pos
  apply le_of_mul_le_mul_right _ (show 0 < (r^3)^2 by positivity)
  norm_num at d e ⊢
  linarith only [e,d]

#print axioms classification
#print axioms volume
end Panel26.Counts
