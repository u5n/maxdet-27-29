import Global29.Odd
import Global29.Prefix

/-!
# Exclusion of two simultaneously saturated sides

Besides positive scores we exclude a score of zero at width 14
and a score of −1 at widths 13 and 15, provided the tested set
admits an anchor. The two selected sets need not have equal sizes.
-/
namespace Global29
open Exact Matrix Overlap

abbrev Mat := Q 29

noncomputable def defect (X : Sq 29) : Mat := delta (rat X) 28

theorem defect_t (X : Sq 29) : defect Xᵀ = delta (rat X)ᵀ 28 := rfl

theorem defect_eq (X : Sq 29) : defect X=A X := by
  simpa only [defect,A,Int.cast_ofNat] using delta_rat X 28

noncomputable def surplus (X : Sq 29) (U : FSet) := ceiling (defect X) 28 U

noncomputable def edge (X : Sq 29) (P S : Mat) : ℚ :=
  28*(P.trace+S.trace+(defect X).rank-29)

noncomputable def flow (X : Sq 29) (P S : Mat) :=
  Projection.energy P (rat X) S

variable {X : Sq 29} {P S : Mat} {U V : FSet}

structure Data (X : Sq 29) (U V : FSet) (P S : Mat) : Prop where
  sign : Signs X
  row : Trim (defect X) U P
  col : Trim (defect Xᵀ) V S

theorem Data.flip (z : Data X U V P S) : Data Xᵀ V U S P :=
  ⟨fun i j => z.sign j i,z.col,by rw [transpose_transpose];exact z.row⟩

theorem Data.level (z : Data X U V P S) :
    edge X P S ≤ flow X P S :=
  one_energy (by norm_num : (0:ℚ)<28) z.row.proj z.col.proj z.row.killed z.col.killed

theorem Data.back (z : Data X U V P S) :
    edge Xᵀ S P ≤ flow X P S := by
  have l := z.flip.level
  exact l.trans_eq (energy_flip S (rat X) P)

theorem Data.upper (z : Data X U V P S) :
    flow X P S ≤ (U.card:ℚ)*V.card :=
  ((mask_proj U).mono z.col.proj z.row.other z.col.other (rat X)).trans_eq
    (mask_energy U V (sign_sq z.sign))

theorem Data.odd_upper' (z : Data X U V P S) (o : Odd U.card) (a : Anchor (defect X) U) :
    (U.card:ℚ)*flow X P S + V.card ≤ (U.card:ℚ)*((U.card:ℚ)*V.card) := by
  have high := odd_upper z.sign o V
  have up := (center_proj U).mono z.col.proj (z.row.centered a) z.col.other (rat X)
  exact (add_le_add_left (mul_le_mul_of_nonneg_left up (Nat.cast_nonneg _)) _).trans high

theorem Data.tally (z : Data X U V P S) :
    (surplus X U:ℚ)+(surplus Xᵀ V:ℚ)+((U.card:ℚ)-V.card)^2 =
      edge X P S + edge Xᵀ S P - 2*(U.card:ℚ)*V.card := by
  unfold surplus ceiling edge
  rw [z.row.tr,z.col.tr]
  push_cast
  ring

theorem Data.exact_energy (z : Data X U V P S) {x y κ : ℤ}
    (left : x ≤ surplus X U) (right : y ≤ surplus Xᵀ V)
    (need : -2*κ ≤ x+y+((U.card:ℤ)-V.card)^2)
    (cap : flow X P S ≤ (U.card:ℚ)*V.card-κ) :
    flow X P S = (U.card:ℚ)*V.card-κ ∧ flow X P S = edge X P S := by
  have le : -2*(κ:ℚ) ≤ (surplus X U:ℚ)+(surplus Xᵀ V:ℚ)+((U.card:ℚ)-V.card)^2 := by
    exact_mod_cast need.trans (add_le_add_left (add_le_add left right) _)
  rw [z.tally] at le
  constructor <;> linarith only [z.level,z.back,le,cap]

theorem Data.cubic (z : Data X U V P S) (eq : flow X P S=edge X P S) :
    (P*rat X*S)*(P*rat X*S)ᵀ*(P*rat X*S)=(28:ℚ) • (P*rat X*S) :=
  saturated (by norm_num : (0:ℚ)<28) z.row.proj z.col.proj z.row.killed z.col.killed eq

theorem Data.ordinary (z : Data X U V P S) {x y : ℤ}
    (left : x ≤ surplus X U) (right : y ≤ surplus Xᵀ V)
    (need : 0 ≤ x+y+((U.card:ℤ)-V.card)^2) :
    flow X P S = (U.card:ℚ)*V.card ∧ flow X P S = edge X P S := by
  simpa using z.exact_energy (κ:=0) left right (by simpa) (by simpa using z.upper)

theorem Data.odd_gap (z : Data X U V P S) {x y : ℤ}
    (left : x ≤ surplus X U) (right : y ≤ surplus Xᵀ V)
    (o : Odd U.card) (a : Anchor (defect X) U) (pos : 0 < V.card)
    (need : 0 ≤ x+y+((U.card:ℤ)-V.card)^2) : False := by
  have l := z.odd_upper' o a
  rw [(z.ordinary left right need).1] at l
  have p : (0:ℚ)<V.card := by exact_mod_cast pos
  linarith only [p,l]

theorem Data.odd_equal (z : Data X U V P S)
    (left : -1 ≤ surplus X U) (right : -1 ≤ surplus Xᵀ V)
    (o : Odd U.card) (a : Anchor (defect X) U)
    (h : Anchor (defect Xᵀ) V) (len : V.card=U.card) : (U.card:ℤ) ∣ 27 := by
  have up := z.odd_upper' o a
  have cap : flow X P S ≤ (U.card:ℚ)*V.card-(1:ℤ) := by
    apply le_of_mul_le_mul_left _ (show (0:ℚ)<U.card by exact_mod_cast o.pos)
    rw [len] at up ⊢
    push_cast
    linarith only [up]
  obtain ⟨energy,eq⟩ := z.exact_energy left right
    (by linarith only [sq_nonneg ((U.card:ℤ)-V.card)]) cap
  rw [len,← sq,Int.cast_one] at energy
  exact divides_odd z.sign o len energy z.row a z.col h (z.cubic eq)

theorem Data.even_equal (z : Data X U V P S)
    (left : 0 ≤ surplus X U) (right : 0 ≤ surplus Xᵀ V)
    (u : U.card=14) (v : V.card=14) (a : Anchor (defect Xᵀ) V) : False := by
  obtain ⟨full,eq⟩ := z.ordinary left right (by simp [sq_nonneg])
  have mat := rectangle_eq z.sign z.row z.col full
  rw [← shell_rat] at mat
  have cubic := z.cubic eq
  rw [mat] at cubic
  exact no_fourteen z.sign u v (shell_balanced _ z.col a mat) cubic

#check Data.odd_equal
#check Data.even_equal
#print axioms Data.odd_equal
#print axioms Data.even_equal
end Global29
