import Six29.Prefix

/-!
The Schur ratio for adding label n to a full prefix is bounded by
the ratio on each shorter prefix. Consequently we can stop before
choosing the rest of the new row if this partial test fails.
-/
namespace Six29.Frame
open Exact Matrix Scalar
variable {X : Sq 29} {f : I → J} {C : Sq 6}
variable (t : Frame X f C)
include t

theorem prefix3 (high : 1188957517256767569920 ≤ X.det.natAbs) :
    Scalar.target (shape (sizes f)) ≤
      D3 (shape (sizes f)) (C 0 1) (C 0 2) (C 1 2) * Scalar.diag (sizes f 3) * Scalar.diag (sizes f 4) * Scalar.diag (sizes f 5) := by
  have b := finish_three t.positive t.mirror (S:={2,1,0}) (i:=3) (j:=4) (k:=5)
    (by decide) (by decide) (by decide) (by decide)
  rw [t.formula3,moment_diag _ _ 3 (t.self 3),moment_diag _ _ 4 (t.self 4),moment_diag _ _ 5 (t.self 5)] at b
  exact (t.goal high).trans b

theorem prefix4 (high : 1188957517256767569920 ≤ X.det.natAbs) :
    Scalar.target (shape (sizes f)) ≤
      D4 (shape (sizes f)) (C 0 1) (C 0 2) (C 1 2) (C 0 3) (C 1 3) (C 2 3) * Scalar.diag (sizes f 4) * Scalar.diag (sizes f 5) := by
  have b := finish_two t.positive t.mirror (S:={3,2,1,0}) (i:=4) (j:=5)
    (by decide) (by decide) (by decide)
  rw [t.formula4,moment_diag _ _ 4 (t.self 4),moment_diag _ _ 5 (t.self 5)] at b
  exact (t.goal high).trans b

theorem prefix5 (high : 1188957517256767569920 ≤ X.det.natAbs) :
    Scalar.target (shape (sizes f)) ≤
      D5 (shape (sizes f)) (C 0 1) (C 0 2) (C 1 2) (C 0 3) (C 1 3) (C 2 3) (C 0 4) (C 1 4) (C 2 4) (C 3 4) * Scalar.diag (sizes f 5) := by
  have b := finish_one t.positive t.mirror (S:={4,3,2,1,0}) (i:=5)
    (by decide) (by decide)
  rw [t.formula5,moment_diag _ _ 5 (t.self 5)] at b
  exact (t.goal high).trans b

theorem prefix6 (high : 1188957517256767569920 ≤ X.det.natAbs) :
    Scalar.target (shape (sizes f)) ≤
      D6 (shape (sizes f)) (C 0 1) (C 0 2) (C 1 2) (C 0 3) (C 1 3) (C 2 3) (C 0 4) (C 1 4) (C 2 4) (C 3 4) (C 0 5) (C 1 5) (C 2 5) (C 3 5) (C 4 5) := by
  exact (t.goal high).trans_eq t.formula6

theorem formula6_vol : vol (moment (sizes f) C) {5,4,3,2,1,0} =
    D6 (shape (sizes f)) (C 0 1) (C 0 2) (C 1 2) (C 0 3) (C 1 3) (C 2 3) (C 0 4) (C 1 4) (C 2 4) (C 3 4) (C 0 5) (C 1 5) (C 2 5) (C 3 5) (C 4 5) := by
  rw [show ({5,4,3,2,1,0}:SetN 6) = Finset.univ by decide,vol_all,t.formula6]

theorem partial20 (high : 1188957517256767569920 ≤ X.det.natAbs) :
    ¬ (D2 (shape (sizes f)) (C 0 1) * D2_2 (shape (sizes f)) (C 0 2) * Scalar.diag (sizes f 3) * Scalar.diag (sizes f 4) * Scalar.diag (sizes f 5) < Scalar.diag (sizes f 0) * Scalar.target (shape (sizes f))) := by
  have r := ratio_mono t.positive t.mirror
    (t:={0}) (s:={1,0}) (j:=2)
    (by decide) (by decide)
  have p := vol_pos t.positive {0}
  rw [t.formula1,t.formula3,t.formula2,t.formula2_2] at r
  rw [t.formula1] at p
  have b := mul_le_mul_of_nonneg_left (t.prefix3 high) p.le
  rw [← mul_assoc,← mul_assoc,← mul_assoc] at b
  have p3 : 0 ≤ Scalar.diag (sizes f 3) := by
    unfold Scalar.diag
    have k := count_positive t.sur 3
    exact mul_nonneg k.le (by omega)
  have p4 : 0 ≤ Scalar.diag (sizes f 4) := by
    unfold Scalar.diag
    have k := count_positive t.sur 4
    exact mul_nonneg k.le (by omega)
  have p5 : 0 ≤ Scalar.diag (sizes f 5) := by
    unfold Scalar.diag
    have k := count_positive t.sur 5
    exact mul_nonneg k.le (by omega)
  exact (b.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right r p3) p4) p5)).not_gt

theorem partial30 (high : 1188957517256767569920 ≤ X.det.natAbs) :
    ¬ (D3 (shape (sizes f)) (C 0 1) (C 0 2) (C 1 2) * D2_3 (shape (sizes f)) (C 0 3) * Scalar.diag (sizes f 4) * Scalar.diag (sizes f 5) < Scalar.diag (sizes f 0) * Scalar.target (shape (sizes f))) := by
  have r := ratio_mono t.positive t.mirror
    (t:={0}) (s:={2,1,0}) (j:=3)
    (by decide) (by decide)
  have p := vol_pos t.positive {0}
  rw [t.formula1,t.formula4,t.formula3,t.formula2_3] at r
  rw [t.formula1] at p
  have b := mul_le_mul_of_nonneg_left (t.prefix4 high) p.le
  rw [← mul_assoc,← mul_assoc] at b
  have p4 : 0 ≤ Scalar.diag (sizes f 4) := by
    unfold Scalar.diag
    have k := count_positive t.sur 4
    exact mul_nonneg k.le (by omega)
  have p5 : 0 ≤ Scalar.diag (sizes f 5) := by
    unfold Scalar.diag
    have k := count_positive t.sur 5
    exact mul_nonneg k.le (by omega)
  exact (b.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right r p4) p5)).not_gt

theorem partial31 (high : 1188957517256767569920 ≤ X.det.natAbs) :
    ¬ (D3 (shape (sizes f)) (C 0 1) (C 0 2) (C 1 2) * D3_3 (shape (sizes f)) (C 0 1) (C 0 3) (C 1 3) * Scalar.diag (sizes f 4) * Scalar.diag (sizes f 5) < D2 (shape (sizes f)) (C 0 1) * Scalar.target (shape (sizes f))) := by
  have r := ratio_mono t.positive t.mirror
    (t:={1,0}) (s:={2,1,0}) (j:=3)
    (by decide) (by decide)
  have p := vol_pos t.positive {1,0}
  rw [t.formula2,t.formula4,t.formula3,t.formula3_3] at r
  rw [t.formula2] at p
  have b := mul_le_mul_of_nonneg_left (t.prefix4 high) p.le
  rw [← mul_assoc,← mul_assoc] at b
  have p4 : 0 ≤ Scalar.diag (sizes f 4) := by
    unfold Scalar.diag
    have k := count_positive t.sur 4
    exact mul_nonneg k.le (by omega)
  have p5 : 0 ≤ Scalar.diag (sizes f 5) := by
    unfold Scalar.diag
    have k := count_positive t.sur 5
    exact mul_nonneg k.le (by omega)
  exact (b.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right r p4) p5)).not_gt

theorem partial40 (high : 1188957517256767569920 ≤ X.det.natAbs) :
    ¬ (D4 (shape (sizes f)) (C 0 1) (C 0 2) (C 1 2) (C 0 3) (C 1 3) (C 2 3) * D2_4 (shape (sizes f)) (C 0 4) * Scalar.diag (sizes f 5) < Scalar.diag (sizes f 0) * Scalar.target (shape (sizes f))) := by
  have r := ratio_mono t.positive t.mirror
    (t:={0}) (s:={3,2,1,0}) (j:=4)
    (by decide) (by decide)
  have p := vol_pos t.positive {0}
  rw [t.formula1,t.formula5,t.formula4,t.formula2_4] at r
  rw [t.formula1] at p
  have b := mul_le_mul_of_nonneg_left (t.prefix5 high) p.le
  rw [← mul_assoc] at b
  have p5 : 0 ≤ Scalar.diag (sizes f 5) := by
    unfold Scalar.diag
    have k := count_positive t.sur 5
    exact mul_nonneg k.le (by omega)
  exact (b.trans (mul_le_mul_of_nonneg_right r p5)).not_gt

theorem partial41 (high : 1188957517256767569920 ≤ X.det.natAbs) :
    ¬ (D4 (shape (sizes f)) (C 0 1) (C 0 2) (C 1 2) (C 0 3) (C 1 3) (C 2 3) * D3_4 (shape (sizes f)) (C 0 1) (C 0 4) (C 1 4) * Scalar.diag (sizes f 5) < D2 (shape (sizes f)) (C 0 1) * Scalar.target (shape (sizes f))) := by
  have r := ratio_mono t.positive t.mirror
    (t:={1,0}) (s:={3,2,1,0}) (j:=4)
    (by decide) (by decide)
  have p := vol_pos t.positive {1,0}
  rw [t.formula2,t.formula5,t.formula4,t.formula3_4] at r
  rw [t.formula2] at p
  have b := mul_le_mul_of_nonneg_left (t.prefix5 high) p.le
  rw [← mul_assoc] at b
  have p5 : 0 ≤ Scalar.diag (sizes f 5) := by
    unfold Scalar.diag
    have k := count_positive t.sur 5
    exact mul_nonneg k.le (by omega)
  exact (b.trans (mul_le_mul_of_nonneg_right r p5)).not_gt

theorem partial42 (high : 1188957517256767569920 ≤ X.det.natAbs) :
    ¬ (D4 (shape (sizes f)) (C 0 1) (C 0 2) (C 1 2) (C 0 3) (C 1 3) (C 2 3) * D4_4 (shape (sizes f)) (C 0 1) (C 0 2) (C 1 2) (C 0 4) (C 1 4) (C 2 4) * Scalar.diag (sizes f 5) < D3 (shape (sizes f)) (C 0 1) (C 0 2) (C 1 2) * Scalar.target (shape (sizes f))) := by
  have r := ratio_mono t.positive t.mirror
    (t:={2,1,0}) (s:={3,2,1,0}) (j:=4)
    (by decide) (by decide)
  have p := vol_pos t.positive {2,1,0}
  rw [t.formula3,t.formula5,t.formula4,t.formula4_4] at r
  rw [t.formula3] at p
  have b := mul_le_mul_of_nonneg_left (t.prefix5 high) p.le
  rw [← mul_assoc] at b
  have p5 : 0 ≤ Scalar.diag (sizes f 5) := by
    unfold Scalar.diag
    have k := count_positive t.sur 5
    exact mul_nonneg k.le (by omega)
  exact (b.trans (mul_le_mul_of_nonneg_right r p5)).not_gt

theorem partial50 (high : 1188957517256767569920 ≤ X.det.natAbs) :
    ¬ (D5 (shape (sizes f)) (C 0 1) (C 0 2) (C 1 2) (C 0 3) (C 1 3) (C 2 3) (C 0 4) (C 1 4) (C 2 4) (C 3 4) * D2_5 (shape (sizes f)) (C 0 5) < Scalar.diag (sizes f 0) * Scalar.target (shape (sizes f))) := by
  have r := ratio_mono t.positive t.mirror
    (t:={0}) (s:={4,3,2,1,0}) (j:=5)
    (by decide) (by decide)
  have p := vol_pos t.positive {0}
  rw [t.formula1,t.formula6_vol,t.formula5,t.formula2_5] at r
  rw [t.formula1] at p
  have b := mul_le_mul_of_nonneg_left (t.prefix6 high) p.le
  exact (b.trans r).not_gt

theorem partial51 (high : 1188957517256767569920 ≤ X.det.natAbs) :
    ¬ (D5 (shape (sizes f)) (C 0 1) (C 0 2) (C 1 2) (C 0 3) (C 1 3) (C 2 3) (C 0 4) (C 1 4) (C 2 4) (C 3 4) * D3_5 (shape (sizes f)) (C 0 1) (C 0 5) (C 1 5) < D2 (shape (sizes f)) (C 0 1) * Scalar.target (shape (sizes f))) := by
  have r := ratio_mono t.positive t.mirror
    (t:={1,0}) (s:={4,3,2,1,0}) (j:=5)
    (by decide) (by decide)
  have p := vol_pos t.positive {1,0}
  rw [t.formula2,t.formula6_vol,t.formula5,t.formula3_5] at r
  rw [t.formula2] at p
  have b := mul_le_mul_of_nonneg_left (t.prefix6 high) p.le
  exact (b.trans r).not_gt

theorem partial52 (high : 1188957517256767569920 ≤ X.det.natAbs) :
    ¬ (D5 (shape (sizes f)) (C 0 1) (C 0 2) (C 1 2) (C 0 3) (C 1 3) (C 2 3) (C 0 4) (C 1 4) (C 2 4) (C 3 4) * D4_5 (shape (sizes f)) (C 0 1) (C 0 2) (C 1 2) (C 0 5) (C 1 5) (C 2 5) < D3 (shape (sizes f)) (C 0 1) (C 0 2) (C 1 2) * Scalar.target (shape (sizes f))) := by
  have r := ratio_mono t.positive t.mirror
    (t:={2,1,0}) (s:={4,3,2,1,0}) (j:=5)
    (by decide) (by decide)
  have p := vol_pos t.positive {2,1,0}
  rw [t.formula3,t.formula6_vol,t.formula5,t.formula4_5] at r
  rw [t.formula3] at p
  have b := mul_le_mul_of_nonneg_left (t.prefix6 high) p.le
  exact (b.trans r).not_gt

theorem partial53 (high : 1188957517256767569920 ≤ X.det.natAbs) :
    ¬ (D5 (shape (sizes f)) (C 0 1) (C 0 2) (C 1 2) (C 0 3) (C 1 3) (C 2 3) (C 0 4) (C 1 4) (C 2 4) (C 3 4) * D5_5 (shape (sizes f)) (C 0 1) (C 0 2) (C 1 2) (C 0 3) (C 1 3) (C 2 3) (C 0 5) (C 1 5) (C 2 5) (C 3 5) < D4 (shape (sizes f)) (C 0 1) (C 0 2) (C 1 2) (C 0 3) (C 1 3) (C 2 3) * Scalar.target (shape (sizes f))) := by
  have r := ratio_mono t.positive t.mirror
    (t:={3,2,1,0}) (s:={4,3,2,1,0}) (j:=5)
    (by decide) (by decide)
  have p := vol_pos t.positive {3,2,1,0}
  rw [t.formula4,t.formula6_vol,t.formula5,t.formula5_5] at r
  rw [t.formula4] at p
  have b := mul_le_mul_of_nonneg_left (t.prefix6 high) p.le
  exact (b.trans r).not_gt

end Six29.Frame
