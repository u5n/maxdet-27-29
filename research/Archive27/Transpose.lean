import Archive27.LineClasses

/-!
# Forgetting the order of the two line distributions

Transposition exchanges the two degrees in the corner code and swaps
the two marks. Exactly 21 paired distributions remain up to this symmetry.
-/
namespace Archive27.Contrast.Corner
open Matrix
open Exact (Sq)

def mirror (v : Spec) : Spec :=
  ((v.1.2.1,v.1.1,v.1.2.2),v.2.2,v.2.1)

def criterion (v : Spec) : Bool :=
  decide (v.1.1 < v.1.2.1 ∨ (v.1.1 = v.1.2.1 ∧ (v.2.1 = true → v.2.2 = true)))

def canonical (v : Spec) : Spec := if criterion v then v else mirror v

def indices : List Spec := profiles.filter fun v => decide (canonical v = v)

theorem twenty_one : indices.length = 21 ∧ indices.Nodup := by decide +kernel

theorem mirror_mirror (v : Spec) : mirror (mirror v) = v := rfl

theorem reflect (v : Spec) : canonical (mirror v) = canonical v := by
  obtain ⟨⟨a,b,c⟩,u,w⟩ := v
  rcases lt_trichotomy a b with h|h|h
  · simp [canonical,criterion,mirror,h,ne_of_lt h,ne_of_gt h,not_lt_of_ge h.le]
  · subst b;cases u <;> cases w <;> simp [canonical,criterion,mirror]
  simp [canonical,criterion,mirror,h,ne_of_lt h,ne_of_gt h,not_lt_of_ge h.le]

theorem canonical_iff (a b : Spec) :
    canonical a = canonical b ↔ a = b ∨ a = mirror b := by
  constructor
  · intro e
    unfold canonical at e
    split at e <;> split at e
    · exact .inl e
    · exact .inr e
    · exact .inr (congrArg mirror e)
    exact .inl (congrArg mirror e)
  rintro (rfl|rfl)
  · rfl
  exact reflect b

variable {Y Z : Sq 27} {o p : Bool}

theorem opposite (m : Model Y o) : describe Yᵀ = mirror (describe Y) := by
  have a := cross_count m
  have b := cross_count m.transpose
  rw [Matrix.transpose_transpose] at b
  have e := total Yᵀ
  rw [defects_transpose] at e
  have t := total Y
  have h : amount Yᵀ 0 = amount Y 0 := by omega
  simp only [describe,code,mirror,Matrix.transpose_transpose,a,b,h]

def unordered (Y : Sq 27) := canonical (describe Y)

theorem unordered_mem (m : Model Y o) : unordered Y ∈ indices := by
  have e (v : Spec) : canonical (canonical v) = canonical v := by
    conv => lhs;arg 1; unfold canonical
    split
    · rfl
    exact reflect _
  apply List.mem_filter.mpr
  refine ⟨?_,decide_eq_true (e _)⟩
  rw [unordered,canonical]
  split
  · exact admissible m
  rw [← opposite m]
  exact admissible m.transpose

theorem unordered_iff (m : Model Y o) (n : Model Z p) :
    unordered Y = unordered Z ↔ lines Y = lines Z ∨ lines Y = lines Zᵀ := by
  rw [unordered,unordered,canonical_iff,decode_lines m n,decode_lines m n.transpose,opposite n]

theorem unoriented (c : Spec) :
    c ∈ indices ↔ ∃ (Y : Sq 27) (o : Bool), Model Y o ∧ unordered Y = c := by
  constructor
  · intro h
    obtain ⟨t,q⟩ := List.mem_filter.mp h
    obtain ⟨Y,_,m,_,v⟩ := realize_profile t
    exact ⟨Y,false,m,by rw [unordered,v];exact of_decide_eq_true q⟩
  rintro ⟨Y,o,m,rfl⟩
  exact unordered_mem m

theorem twenty_one_examples :
    ∃ f : {c : Spec // c ∈ indices} → Sq 27,
      (∀ c, Switch.Reach Switch.seed (f c) ∧ Model (f c) false ∧
        (f c).det.natAbs = 13293406466724593664 ∧ describe (f c) = c.val) ∧
      ∀ c d, c ≠ d → ¬ SignedEquivalent (f c) (f d) ∧ ¬ SignedEquivalent (f c) (f d)ᵀ := by
  choose f hf using fun c : {c : Spec // c ∈ indices} =>
    realize_profile (List.mem_filter.mp c.property).1
  refine ⟨f,hf,?_⟩
  intro c d ne
  have label (c) : unordered (f c) = c.val := by
    rw [unordered,(hf c).2.2.2]
    exact of_decide_eq_true (List.mem_filter.mp c.property).2
  have t : unordered (f c) ≠ unordered (f d) := by
    rw [label,label]
    exact fun e => ne (Subtype.ext e)
  have m := (hf c).2.1
  have n := (hf d).2.1
  constructor
  · intro e
    exact t (congrArg canonical (stable m n e))
  intro e
  have u := stable m n.transpose e
  rw [opposite n] at u
  exact t ((canonical_iff _ _).mpr (.inr u))

#print axioms twenty_one
#print axioms unordered_iff
#print axioms unoriented
#print axioms twenty_one_examples

end Archive27.Contrast.Corner
