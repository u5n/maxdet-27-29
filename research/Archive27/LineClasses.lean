import Archive27.Classification
import Archive27.Frequency

/-!
# Exact classification of the paired row and column sum distributions

In the oriented two-sided frame there are precisely 31 ordered pairs
of line-sum multisets. Each pair determines the trailing corner up to
row and column permutations. All 31 can be reached from the same
matrix by closed quadruple switches. This classifies the indicated
invariants, leaving open the full matrix classification within a type.
-/
namespace Archive27.Contrast.Corner
open Matrix
open Exact (Sq)

variable {Y Z : Sq 27} {o p : Bool}

/-- Encoding a multiset by its sums against integer-valued test functions. -/
def lines (Y : Sq 27) := (Blocks.distribution Y,Blocks.distribution Yᵀ)

theorem cross_count (m : Model Y o) : amount Y 1 = amount Yᵀ 2 :=
  amount_transpose m false

theorem decode_lines (m : Model Y o) (n : Model Z p) :
    lines Y = lines Z ↔ describe Y = describe Z := by
  simp only [lines,describe,code,Prod.mk.injEq]
  constructor
  · rintro ⟨a,b⟩
    obtain ⟨d,r,t⟩ := Blocks.parameters m n a
    obtain ⟨_,c,u⟩ := Blocks.parameters m.transpose n.transpose b
    rw [← cross_count m,← cross_count n] at c
    have x := total Y
    have y := total Z
    exact ⟨⟨c,r,by omega⟩,t,u⟩
  rintro ⟨⟨c,r,k⟩,t,u⟩
  have d : defects Y = defects Z := by rw [← total,← total,c,r,k]
  have a : amount Yᵀ 2 = amount Zᵀ 2 := by rw [← cross_count m,← cross_count n,c]
  constructor
  · rw [Blocks.formula m,Blocks.formula n,d,r,Blocks.rowMark,Blocks.rowMark,t]
  rw [Blocks.formula m.transpose,Blocks.formula n.transpose,defects_transpose,defects_transpose,
    d,a,Blocks.rowMark,Blocks.rowMark,u]

theorem corner_of_lines (m : Model Y o) (n : Model Z p) (h : lines Y = lines Z) :
    Equivalent Y Z :=
  same_code m n (congrArg Prod.fst ((decode_lines m n).mp h))

theorem realize_profile {c : Spec} (hc : c ∈ profiles) :
    ∃ Y : Sq 27, Switch.Reach Switch.seed Y ∧ Model Y false ∧
      Y.det.natAbs = 13293406466724593664 ∧ describe Y = c := by
  obtain ⟨Y,path,e⟩ := Switch.reachable hc
  have m := path.preserves Switch.seed_model
  exact ⟨Y,path,m,winner_det m.rows,e⟩

theorem profile_iff (c : Spec) :
    c ∈ profiles ↔ ∃ (Y : Sq 27) (o : Bool), Model Y o ∧ describe Y = c := by
  constructor
  · intro h
    obtain ⟨Y,_,m,_,e⟩ := realize_profile h
    exact ⟨Y,false,m,e⟩
  rintro ⟨Y,o,m,rfl⟩
  exact admissible m

theorem thirty_one_classes :
    profiles.length = 31 ∧ profiles.Nodup ∧
    (∀ c : Spec, c ∈ profiles ↔ ∃ (Y : Sq 27) (o : Bool), Model Y o ∧ describe Y = c) ∧
    (∀ {Y Z : Sq 27} {o p : Bool}, Model Y o → Model Z p →
      (lines Y = lines Z ↔ describe Y = describe Z)) :=
  ⟨thirty_one.1,thirty_one.2,profile_iff,fun m n => decode_lines m n⟩

theorem thirty_one_examples :
    ∃ f : {c : Spec // c ∈ profiles} → Sq 27,
      (∀ c, Switch.Reach Switch.seed (f c) ∧ Model (f c) false ∧
        (f c).det.natAbs = 13293406466724593664 ∧ describe (f c) = c.val) ∧
      ∀ c d, c ≠ d → lines (f c) ≠ lines (f d) ∧ ¬ SignedEquivalent (f c) (f d) := by
  choose f hf using fun c : {c : Spec // c ∈ profiles} => realize_profile c.property
  refine ⟨f,hf,?_⟩
  intro c d ne
  have t : describe (f c) ≠ describe (f d) := by
    rw [(hf c).2.2.2,(hf d).2.2.2]
    exact fun e => ne (Subtype.ext e)
  have m := (hf c).2.1
  have n := (hf d).2.1
  exact ⟨fun a => t ((decode_lines m n).mp a),fun a => t (stable m n a)⟩

#print axioms corner_of_lines
#print axioms thirty_one_classes
#print axioms thirty_one_examples

end Archive27.Contrast.Corner
