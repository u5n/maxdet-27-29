import Joint.Result

/-!
# One large class suffices for the residual search

At combined class size 35 the rank is at most six. One side already
has a class of size at least 18. This file reduces the sharp sum
conjecture to a one-sided inverse-form computation.
-/
namespace Joint
open Exact Matrix Fibre Overlap

variable {X : Sq 29} {F T : SetN 29}

theorem cardinality (F : SetN 29) : F.card ≤ 29 := by
  simpa only [Finset.card_univ,Fintype.card_fin] using Finset.card_le_card (Finset.subset_univ F)

theorem total_six (s : Signs X) (hf : Class (gram X) 28 F) (ht : Class (gram Xᵀ) 28 T)
    (large : 35 ≤ F.card + T.card) : rank29 X ≤ 6 := by
  have a := cardinality F
  have b := cardinality T
  have k := smaller s hf ht (show 0 < F.card by omega) (show 0 < T.card by omega) le_rfl le_rfl
  have h : 28 * ((F.card:ℤ) + T.card + rank29 X) ≤ 868 + F.card * (T.card:ℤ) := by
    exact_mod_cast k
  by_contra! r
  have z : 7 ≤ (rank29 X:ℤ) := by omega
  have m : 0 ≤ ((F.card:ℤ)+T.card-35)*(77-((F.card:ℤ)+T.card)) :=
    mul_nonneg (by omega) (by omega)
  linarith only [z,m,h,sq_nonneg ((F.card:ℤ)-T.card)]

theorem model_limit {f : Types29.I → Types29.J}
    (m : Types29.Model X f Types29.s320 Types29.C320)
    (hf : Class (gram X) 28 F) : F.card ≤ 18 := by
  by_cases hs : F.Nonempty
  · obtain ⟨a,ha⟩ := hs
    have subs : F ⊆ Types29.members f (f a) := by
      intro b hb
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
      have injective : ∀ z : Types29.J × Types29.J,
          (∀ i, Types29.C320 i z.1 = Types29.C320 i z.2) → z.1 = z.2 := by decide +kernel
      apply injective (f b,f a)
      intro i
      have t : 0 < Types29.sizes f i := by
        rw [m.counts]
        exact (by decide : ∀ j, 0 < Types29.s320 j) i
      have u : 0 < (Types29.members f i).card := by unfold Types29.sizes at t;omega
      obtain ⟨j,hj⟩ := Finset.card_pos.mp u
      have e : f j = i := (Finset.mem_filter.mp hj).2
      have w (z : Fin 29) : shift (gram X) 28 j z = Types29.C320 (f j) (f z) := by
        rw [shift,of_apply,m.gram_eq,Matrix.add_apply,Types29.entry]
        simp only [Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,mul_ite,mul_one,mul_zero]
        ring
      have eq := hf b hb a ha j
      rw [w,w,e] at eq
      exact eq
    have h := Finset.card_le_card subs
    have t : Types29.sizes f (f a) ≤ 18 := by
      rw [m.counts]
      exact (by decide : ∀ i, Types29.s320 i ≤ 18) _
    unfold Types29.sizes at t
    omega
  have := Finset.not_nonempty_iff_eq_empty.mp hs
  simp [this]

structure OneSide (X : Sq 29) (q : ℕ) : Prop where
  signs : Signs X
  normal : Normal X
  heavy : Heavy X
  rankLower : 4 ≤ rank29 X
  rankUpper : rank29 X ≤ 6
  budget : Energy.defect X ≤ 64
  lower : 320 ≤ q
  upper : q < 343
  value : X.det.natAbs = 2^28 * q * 7^12
  rows : 7 ≤ Six29.rowCount (gram X)

theorem one_side (s : Signs X) (n : Normal X)
    (high : 1188957517256767569920 ≤ X.det.natAbs) (h : Heavy X)
    (r : rank29 X ≤ 6) (many : 7 ≤ Six29.rowCount (gram X)) :
    ∃ q : ℕ, OneSide X q := by
  obtain ⟨q,u⟩ := rank_six s r
  have z := Upper29.strict X s
  have t := Tetra.at_least_four s high
  have e := Energy.budget29 s high
  rw [u] at high z
  exact ⟨q,s,n,h,t,r,e,by omega,by omega,by rw [u];ring,many⟩

def Empty : Prop := ¬ ∃ (Y : Sq 29) (q : ℕ), OneSide Y q

theorem total_if_empty (empty : Empty)
    (s : Signs X) (n : Normal X) (high : 1188957517256767569920 ≤ X.det.natAbs)
    (hf : Class (gram X) 28 F) (ht : Class (gram Xᵀ) 28 T)
    (large : 35 ≤ F.card + T.card) :
    X.det.natAbs = 1188957517256767569920 ∧ F.card ≤ 18 ∧ T.card ≤ 18 ∧
      ∃ f g, Types29.SolomonFrame X f g := by
  have r := total_six s hf ht large
  by_cases few : Six29.Few X
  · obtain ⟨v,_,_,f,g,m⟩ := (Six29.precise s n high).mp few
    exact ⟨v,model_limit m.rows hf,model_limit m.cols ht,f,g,m⟩
  unfold Six29.Few at few
  exfalso
  apply empty
  by_cases a : 18 ≤ F.card
  · exact ⟨X,one_side s n high ⟨F,hf,a⟩ r (by omega)⟩
  have nz : X.det ≠ 0 := by intro e;rw [e] at high;exact absurd high (by decide)
  exact ⟨Xᵀ,one_side (trans_sign s) (trans_normal n) (by rwa [det_transpose])
    ⟨T,ht,by omega⟩ (by rwa [← Tetra.rank_transposed nz]) (by omega)⟩

theorem sharp_if_empty (empty : Empty) :
    (∀ X : Sq 29, Signs X → Normal X → 1188957517256767569920 ≤ X.det.natAbs →
      ∀ F T : SetN 29, Class (gram X) 28 F → Class (gram Xᵀ) 28 T →
      F.card + T.card ≤ 36) ∧
    (∃ X : Sq 29, Signs X ∧ Normal X ∧ X.det.natAbs = 1188957517256767569920 ∧
      ∃ F T : SetN 29, Class (gram X) 28 F ∧ Class (gram Xᵀ) 28 T ∧
        F.card + T.card = 36) := by
  constructor
  · intro Y s n h F T l r
    by_contra! big
    obtain ⟨_,a,b,_⟩ := total_if_empty empty s n h l r (by omega)
    omega
  obtain ⟨Y,s,n,⟨⟨F,l,a⟩,⟨T,r,b⟩⟩,h⟩ := witness
  obtain ⟨_,c,d,_⟩ := total_if_empty empty s n h.ge l r (by omega)
  exact ⟨Y,s,n,h,F,T,l,r,by omega⟩

#print OneSide
#print Empty
#check total_six
#check total_if_empty
#check sharp_if_empty
#print axioms total_six
#print axioms total_if_empty
#print axioms sharp_if_empty
end Joint
