import Archive27.Contrast
import Mathlib.Tactic.FinCases

/-!
# Seven possible column signatures

Each contrast triple is either (−7,−7,−7) or a permutation of (7,1,−1).
Integrality of the pairwise Gram entries forces all the latter permutations
to have the same parity.  Seven possible signatures thus give four actual
column types.  No search over the entries of the sign matrix is needed.
-/

namespace Archive27.Contrast

open Matrix
open Exact (Sq Signs gram)

def label (p : Fin 7) : Fin 4 :=
  if p.val = 6 then 3 else ⟨p.val % 3,by omega⟩

def parity (p : Fin 7) : Bool := decide (p.val < 3)

def recipe (o : Bool) (k : Fin 4) (i : Fin 3) : ℤ :=
  if k.val = 3 then -7
  else if k.val = i.val then 7
  else if decide (i.val = (k.val + 1) % 3) = o then 1 else -1

def pattern (p : Fin 7) : Triple := recipe (parity p) (label p)

def tag (x y z : ℤ) : Fin 7 :=
  if x = 7 then if y = 1 then 0 else 3
  else if y = 7 then if z = 1 then 1 else 4
  else if z = 7 then if x = 1 then 2 else 5
  else 6

def code (x : Triple) := tag (x 0) (x 1) (x 2)

def quadratic (x y z : ℤ) := 49 * (x*x+y*y+z*z) - 12*(x+y+z)*(x+y+z)

private def recognizes (x y z : ℤ) : Bool :=
  if (x+y+z)%4 = 3 then
    if quadratic x y z = 1911 then
      let p := tag x y z
      decide (x = pattern p 0 ∧ y = pattern p 1 ∧ z = pattern p 2)
    else true
  else true

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 20000 in
private theorem table : each (fun i => each (fun j => each (fun k =>
    recognizes ((i:ℤ)-13) ((j:ℤ)-13) ((k:ℤ)-13)) 27) 27) 27 = true := by
  decide +kernel

private def in_range (x : ℤ) (h : |x| ≤ 13) : Fin 27 :=
  ⟨(x+13).toNat,by have := abs_le.mp h;omega⟩

private theorem recover (x : ℤ) (h : |x| ≤ 13) :
    ((in_range x h).val : ℤ) - 13 = x := by
  have := abs_le.mp h
  change ((x+13).toNat : ℤ) - 13 = x
  omega

theorem signature_shape {x : Triple} (b : ∀ i, |x i| ≤ 13)
    (r : (x 0 + x 1 + x 2) % 4 = 3) (q : score x x = 1911) :
    x = pattern (code x) := by
  have p := table
  simp only [each_iff] at p
  specialize p (in_range _ (b 0)) (in_range _ (b 1)) (in_range _ (b 2))
  change quadratic (x 0) (x 1) (x 2) = 1911 at q
  simp only [recover,recognizes, r, q,ite_true,decide_eq_true_eq] at p
  funext i
  fin_cases i
  · exact p.1
  · exact p.2.1
  · exact p.2.2

theorem pair_table : ∀ p q : Fin 7,
    637 ∣ score (pattern p) (pattern q) →
      score (pattern p) (pattern q) = (if label p = label q then 1911 else -637) ∧
      (label p = 3 ∨ label q = 3 ∨ parity p = parity q) := by
  decide +kernel

theorem axis_table : ∀ (p : Fin 7) (i : Fin 3),
    pattern p i * pattern p i =
      1 + 48 * (if label p = i.castSucc then 1 else 0) +
          48 * (if label p = 3 then 1 else 0) := by
  decide +kernel

variable {X : Sq 27}

def signatureCode (X : Sq 27) (j : Fin 27) := code (signature X j)

def color (X : Sq 27) (j : Fin 27) := label (signatureCode X j)

theorem decode (s : Signs X) (h : ∀ j, ∏ i, X i j = 1) (hg : gram X = winner)
    (j : Fin 27) : signature X j = pattern (signatureCode X j) :=
  signature_shape (bounded s j) (total_residue s h j) (score_self hg s j)

theorem pairs (s : Signs X) (h : ∀ j, ∏ i, X i j = 1) (hg : gram X = winner)
    (i j : Fin 27) :
    gram Xᵀ i j = (if i = j then 27 else if color X i = color X j then 3 else -1) ∧
      (color X i = 3 ∨ color X j = 3 ∨ parity (signatureCode X i) = parity (signatureCode X j)) := by
  have m := score_eq hg i j
  rw [decode s h hg i,decode s h hg j] at m
  have dvd : 637 ∣ score (pattern (signatureCode X i)) (pattern (signatureCode X j)) := by
    rw [m]
    split <;> omega
  obtain ⟨e,p⟩ := pair_table _ _ dvd
  refine ⟨?_,p⟩
  unfold color
  by_cases eq : i = j
  · subst j
    rw [Exact.gram_diag (Exact.trans_sign s),ite_eq_left rfl]
    rfl
  · rw [ite_eq_right eq] at m ⊢
    split at e <;> split <;> omega

theorem common_parity (s : Signs X) (h : ∀ j, ∏ i, X i j = 1) (hg : gram X = winner) :
    ∃ o : Bool, ∀ j, signature X j = recipe o (color X j) := by
  classical
  by_cases existsClass : ∃ i, color X i ≠ 3
  · obtain ⟨i,hi⟩ := existsClass
    refine ⟨parity (signatureCode X i),fun j => ?_⟩
    rw [decode s h hg]
    rcases (pairs s h hg i j).2 with e|e|e
    · exact False.elim (hi e)
    · change recipe _ (color X j) = _
      rw [e]
      rfl
    · rw [e];rfl
  · refine ⟨false,fun j => ?_⟩
    have hc : color X j = 3 := Classical.byContradiction fun e => existsClass ⟨j,e⟩
    rw [decode s h hg]
    change recipe _ (color X j) = _
    rw [hc]
    rfl

end Archive27.Contrast
