import Global27.Mending
import Global27.Incidence

/-!
# A high relaxation has no fifteen pairwise −1 indices

The estimate includes the equality threshold and allows the exceptional
pair. It applies to every principal subset, whether greedy or not.
-/
namespace Global27.Width
open Order27 Order27.Extensions Matrix Hull
variable {α : Type} [Fintype α] [DecidableEq α]
    {S : Finset α} {G : Mat α} {f : α → α}

abbrev Inside (S : Finset α) := {i // i ∈ S}
abbrev Other (S : Finset α) := {i // i ∉ S}

theorem no_fifteen (c : Calm G S) (k : Pinned G S f)
    (o : OrdinaryMatrix G) (size : S.card=15) : False := by
  let e := Equiv.sumCompl (fun i => i ∈ S)
  have fixed : Fintype.card (Inside S)=15 := (Fintype.card_coe S).trans size
  have count := Fintype.card_congr e
  rw [Fintype.card_sum,k.original.size] at count
  have other : Fintype.card (Other S)=12 := by
    change Fintype.card (Inside S) + Fintype.card (Other S) = 27 at count
    omega
  let T := pull G f
  let X : Matrix (Inside S) (Other S) ℚ := Matrix.of (fun i j => T i.val j.val)
  let Y : Mat (Other S) := Matrix.of (fun i j => T i.val j.val)
  let Z : Matrix (Inside S) α ℚ := Matrix.of (fun i j => G i.val j)
  let u : Other S → α := fun j => f j.val
  have a : Incidence X Y Z u := by
    constructor
    · exact fun i j => k.profile i.val i.property j.val j.property
    · intro i j
      have h : i.val ≠ f j.val := fun t => k.away _ j.property (t ▸ i.property)
      change T i.val j.val = -1 ∨ T i.val j.val = 3
      dsimp only [T]
      rw [k.profile _ i.property _ j.property]
      exact o _ _ h
    intro i j
    change pull G f i.val j.val+1=_
    by_cases ne : i=j
    · subst j
      rw [Hull.diag,atDiag,ite_eq_left rfl,ite_eq_left rfl]
      norm_num
    rw [k.tail _ i.property _ j.property (fun h => ne (Subtype.ext h)),atDiag,ite_eq_right ne]
    by_cases h : u i=u j
    · rw [ite_eq_left h,ite_eq_left (show f i.val=f j.val from h)]
      norm_num
    rw [ite_eq_right h,ite_eq_right (show f i.val ≠ f j.val from h)]
    norm_num
  have eq : T.submatrix e e = fromBlocks (head (Inside S)) X Xᵀ Y := by
    ext (i|i) (j|j)
    · change pull G f i.val j.val = head (Inside S) i j
      rw [k.principal _ i.property _ j.property,head,plain]
      by_cases ne : i=j
      · subst j
        norm_num [k.original.diag]
      rw [c _ i.property _ j.property (fun t => ne (Subtype.ext t))]
      norm_num [Matrix.one_apply,ne]
    · rfl
    · exact mirror k.high.pd _ _
    rfl
  have pd : (T.submatrix e e).PosDef := k.high.pd.submatrix e.injective
  rw [eq] at pd
  have z := a.excluded fixed other pd
  rw [←eq,det_submatrix_equiv_self] at z
  exact z.not_ge (level_low_iff.mp k.high.large)

theorem bound (p : High G) (a : Calm G S) : S.card ≤ 14 := by
  by_contra! large
  obtain ⟨L,h,e⟩ := Finset.exists_subset_card_eq (show 15 ≤ S.card by omega)
  have t : Calm G L := fun i hi j hj => a i (h hi) j (h hj)
  obtain ⟨H,q,b,o⟩ := heal p t
  obtain ⟨g,k⟩ := pinned q L
  exact no_fifteen b k o e

open Exact
variable {A X : Sq 27} {m : ℕ}

def Independent (A : Sq 27) (s : Set27) :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → A i j = -1

theorem candidate_bound (c : Candidate A (2^26*m)) (hk : 198087192576 ≤ m)
    {s : Set27} (h : Independent A s) : s.card ≤ 14 := by
  apply bound (candidate_high c hk)
  intro i hi j hj ne
  rw [liftQ_apply,h i hi j hj ne]
  norm_num

theorem sign_bound (s : Signs X) (n : Normal X) (big : 13293406466724593664 ≤ X.det.natAbs)
    {t : Set27} (h : Independent (gram X) t) : t.card ≤ 14 := by
  obtain ⟨k,hk,eq⟩ := step_above s 198087192575 (by omega)
  have c := candidate s n (fun e => by rw [e] at big;omega)
  rw [eq] at c
  exact candidate_bound c hk h

theorem both (s : Signs X) (n : Normal X) (big : 13293406466724593664 ≤ X.det.natAbs) :
    (∀ t, Independent (gram X) t → t.card ≤ 14) ∧
    (∀ t, Independent (gram Xᵀ) t → t.card ≤ 14) :=
  ⟨fun _ => sign_bound s n big,
    fun _ => sign_bound (trans_sign s) (trans_normal n) (by rw [det_transpose];exact big)⟩

end Global27.Width
