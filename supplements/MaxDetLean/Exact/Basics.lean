import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A certificate for a concrete integer determinant. The lower triangular
left multiplier need not be unimodular. Its diagonal product must be nonzero.
The checker recomputes the lower half of the product, including its diagonal. -/
namespace Exact
open Matrix
abbrev Sq (n : ℕ) := Matrix (Fin n) (Fin n) ℤ
def Signs {n : ℕ} (X : Sq n) := ∀ i j, X i j = 1 ∨ X i j = -1
def Attained (n d : ℕ) := ∃ X : Sq n, Signs X ∧ X.det.natAbs = d
def Upper (n d : ℕ) := ∀ X : Sq n, Signs X → X.det.natAbs ≤ d
def Optimal (n d : ℕ) := Attained n d ∧ Upper n d

abbrev Bits := List Nat
abbrev Coeff := List (List Int)
def entry (x : Bits) (i j : ℕ) : ℤ :=
  if ((x[i]?.getD 0).testBit j) then -1 else 1
def matrix (n : ℕ) (x : Bits) : Sq n := Matrix.of (fun i j => entry x i.val j.val)
theorem isSign (n : ℕ) (x : Bits) : Signs (matrix n x) := by
  intro i j
  change entry x i.val j.val = 1 ∨ entry x i.val j.val = -1
  unfold entry
  split <;> simp

def lval (a : Coeff) (i k : ℕ) : ℤ :=
  if k ≤ i then ((a[i]?.getD [])[k]?.getD 0) else 0
def lower (n : ℕ) (a : Coeff) : Sq n := Matrix.of (fun i j => lval a i.val j.val)
def dot (a : Coeff) (x : Bits) (i j : ℕ) : ℕ → ℤ
 | 0 => 0
 | k+1 => dot a x i j k + lval a i k * entry x k j
def prod (f : ℕ → ℤ) : ℕ → ℤ
 | 0 => 1
 | k+1 => prod f k * f k
def pass (n : ℕ) (a : Coeff) (x : Bits) (d : ℕ) : Bool :=
 ((List.range n).all (fun i =>
   (List.range i).all (fun j => dot a x i j n == 0))) &&
 (let l := prod (fun i => lval a i i) n
  let r := prod (fun i => dot a x i i n) n
  (l != 0) && (r.natAbs == l.natAbs * d))

theorem dot_eq (a : Coeff) (x : Bits) (i j k : ℕ) :
    dot a x i j k = ∑ b ∈ Finset.range k, lval a i b * entry x b j := by
  induction k with
  | zero => simp [dot]
  | succ k ih => rw [dot, ih, Finset.sum_range_succ]
theorem prod_eq (f : ℕ → ℤ) (k : ℕ) : prod f k = ∏ i : Fin k, f i.val := by
  rw [Fin.prod_univ_eq_prod_range]
  induction k with
  | zero => simp [prod]
  | succ k ih => rw [prod, ih, Finset.prod_range_succ]

theorem check (n : ℕ) (a : Coeff) (x : Bits) (d : ℕ) (cert : pass n a x d = true) :
    (matrix n x).det.natAbs = d := by
  let L := lower n a
  let X := matrix n x
  have hv (i j : Fin n) : (L * X) i j = dot a x i.val j.val n := by
    rw [Matrix.mul_apply, dot_eq]
    exact Fin.sum_univ_eq_sum_range (fun k => lval a i.val k * entry x k j.val) n
  simp only [pass, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq,
    bne_iff_ne, prod_eq] at cert
  obtain ⟨hu, hl, he⟩ := cert
  have lo : L.IsLowerTriangular := by
    intro i j hij
    change i.val < j.val at hij
    change lval a i.val j.val = 0
    exact ite_eq_right (Nat.not_le.mpr hij)
  have up : (L * X).IsUpperTriangular := by
    intro i j h
    rw [hv]
    exact hu i.val i.isLt j.val h
  have ld : L.det = ∏ i : Fin n, lval a i.val i.val := L.det_of_isLowerTriangular lo
  have ud : (L * X).det = ∏ i : Fin n, dot a x i.val i.val n := by
    rw [Matrix.det_of_isUpperTriangular up]
    simp only [hv]
  rw [← ld] at hl
  rw [← ld, ← ud, Matrix.det_mul, Int.natAbs_mul] at he
  exact Nat.eq_of_mul_eq_mul_left (Int.natAbs_pos.mpr hl) he

theorem realize (n : ℕ) (a : Coeff) (x : Bits) (d : ℕ) (cert : pass n a x d = true) :
    Attained n d := ⟨matrix n x, isSign n x, check n a x d cert⟩
end Exact

namespace Exact

def rows27 : Bits := [32761793, 121044168, 47900699, 131018192, 56513344, 93810711, 89767424, 25133214, 117308358, 109012541, 121889070, 60661869, 91021427, 4668139, 1486710, 4578653, 51109623, 67810269, 1668602, 17592207, 131372987, 97536764, 120654683, 57686453, 105907399, 100277615, 65025630]
def left27 : Coeff := [
  [1],
  [-1, -1],
  [0, 1, 1],
  [0, -1, 0, 1],
  [0, 0, 0, -1, 1],
  [0, 1, 0, 0, 0, 1],
  [0, 0, 0, 0, -1, 0, 1],
  [1, -1, 0, 0, 0, -1, 0, 1],
  [2, -3, 0, -1, 3, -2, -1, 3, -1],
  [-1, 0, 3, 2, -3, -2, 2, -3, 5, 3],
  [2, -3, -6, -7, 9, 1, -4, 9, -10, -6, -3],
  [0, 1, -1, -1, 1, 1, -1, 0, -1, 0, 0, -1],
  [-4, 3, -3, -4, 3, 4, -4, -3, -4, -3, -3, -3, -3],
  [1, 1, -1, 8, 1, 6, 1, -1, 1, 6, 6, -1, -1, 7],
  [-6, 11, 6, -14, -6, -19, -6, -11, 28, 15, -2, -11, 23, -25, -17],
  [12, -89, -79, 28, -55, -96, 146, 89, 78, 37, 71, -45, 155, 50, -100, 134],
  [-4, 7, -2, -15, -10, -2, -9, -7, 8, -1, -18, -2, 5, -11, 5, -5, -17],
  [-6, -6, -25, -17, -26, -14, 3, 6, 34, 15, -27, -14, 35, 0, -9, 20, -42, -11],
  [0, 1, -3, 0, -1, 0, 0, 1, 0, 1, 1, -3, 3, 2, 0, 2, -2, 0, -2],
  [-14, -3, -8, 17, 15, -6, 17, 5, -14, -4, 18, 1, 18, 2, -11, 2, 20, 11, -2, 20],
  [-20, -3, -77, 14, -3, -24, 50, 29, -56, -7, 63, -77, 99, 44, -26, 44, 8, 44, -26, 44, -36],
  [0, 0, 0, -1, -1, -1, -1, 0, 1, 1, -1, -1, 0, 0, 0, 0, -1, 0, 0, -1, -1, -1],
  [-33, 56, -29, 39, 3, 24, 3, -29, 3, 7, 43, 24, 7, -44, -27, -44, 45, 9, -27, 9, 36, 0, 53],
  [0, 1, -1, 0, 1, 0, 1, 1, -1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 1],
  [-33, 39, -12, 39, 3, 7, 3, -29, 20, 24, 43, 7, 7, -27, -27, -27, 28, 9, -27, -8, 36, 0, 36, 0, 17],
  [-52, 39, 7, 39, 3, -12, -16, -48, 39, 43, 43, 7, -12, -27, -27, -27, 28, 9, -27, -27, 36, -19, 36, 0, 36, -19],
  [52, -39, 48, -39, 52, -43, -39, 48, -39, -43, -43, 48, -43, 27, 27, 27, 27, -64, 27, 27, -36, -36, -36, 55, -36, -36, 55]]

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 30000 in
theorem attained27 : Attained 27 13293406466724593664 := by
  apply realize 27 left27 rows27 13293406466724593664
  decide +kernel

#print axioms attained27

def rows29 : Bits := [14909509, 320086083, 201873478, 125962328, 273453160, 137453680, 2047, 154574528, 290155456, 514655680, 114358080, 39144588, 342246930, 84358436, 338762505, 329274020, 436391201, 491815316, 214182561, 276937874, 189339153, 174207370, 86566025, 33033506, 102466210, 36481812, 10375569, 159761162, 412755468]
def left29 : Coeff := [
  [1],
  [1, -1],
  [-1, 0, -1],
  [-1, -1, -1, -1],
  [0, 0, 0, -1, 1],
  [-1, -1, -1, -3, 1, 1],
  [-1, -1, -1, -1, -1, -1, -2],
  [1, 1, 1, 1, 1, 1, -2, -4],
  [0, 0, 0, 0, 0, 0, 0, 1, -1],
  [0, 0, 0, 0, 0, 0, 0, 0, 1, -1],
  [-1, -1, -1, -1, -1, -1, 2, 6, -14, 6, 6],
  [1, -3, 1, 1, 1, -3, -2, 2, -2, 2, -2, -4],
  [3, -5, 1, 1, 3, -5, -2, 2, -2, 4, -4, -6, 2],
  [-3, 1, 1, -5, -3, 7, -2, -4, -2, -2, 8, 6, -4, -6],
  [-3, -1, 5, -7, -3, 11, 2, -2, -4, 2, 4, 6, -2, -6, 6],
  [11, -11, -5, -5, 11, -11, -10, -2, 8, -2, -4, -6, 6, -2, -10, -8],
  [-67, 103, -35, 217, -67, -149, 2, -50, -52, -14, 116, -42, -66, -14, -106, 160, 72],
  [-1, 1, 1, -3, 1, 3, 2, 2, 0, -2, 0, 2, 0, 0, 2, -2, 0, 2],
  [27, -71, 23, 43, -9, -55, -42, -78, -36, 78, 36, -38, 6, -22, -38, 4, -24, -36, 64],
  [-11, 26, -8, -17, 3, 21, 14, 30, 12, -28, -14, 14, -2, 8, 14, -3, 8, 14, -23, -2],
  [11, -19, 1, 17, -17, -7, -14, -16, -26, 28, 14, -14, 2, -8, 0, 10, -8, -14, 16, 2, -14],
  [-2, 5, -3, 2, 1, -3, 0, -1, 3, -1, -1, 0, -1, 1, 0, 4, 1, 0, -4, 2, 0, -3],
  [1, -2, 1, -1, 0, 1, 0, 0, -1, 0, 1, 1, 0, -1, -1, -2, 0, 0, 2, -1, 1, 2, -1],
  [1, 9, -17, 19, -9, -17, -14, -16, -8, 12, 12, 0, -10, -10, -10, 22, 0, -10, -4, 4, 0, -4, -10, 4],
  [0, 2, -2, 0, 1, -1, 0, 0, 2, -1, -1, 0, 0, 0, 0, 2, 0, 0, -2, 1, 0, -1, 0, 1, -1],
  [0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, -1, -1, 1, 1, -1, -1, 0, 1, 1, -1, 0, 0, 1],
  [-13, -13, 19, 5, -13, 1, -14, -2, -16, 16, 2, -14, 4, 4, 4, -14, 0, 18, 18, -14, 0, 0, 4, -14, 4, -14, -14],
  [0, -1, 1, 0, -1, 1, 0, 1, -1, 0, 0, 0, -1, 0, -1, -1, 0, 0, 1, -1, 1, 1, 0, 0, 0, 0, 0, 1],
  [13, -19, 13, 13, -19, 13, 14, 16, -16, -16, 16, 14, -18, 14, -18, -18, -18, -18, 14, -18, 14, 14, 14, 14, 14, 14, 14, 14, -18]]

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 30000 in
theorem attained29 : Attained 29 1188957517256767569920 := by
  apply realize 29 left29 rows29 1188957517256767569920
  decide +kernel

#print axioms attained29

end Exact

namespace Exact
open Matrix
variable {n : ℕ}
def PM (z : ℤ) : Prop := z = 1 ∨ z = -1
lemma pm_mul {a b : ℤ} (ha : PM a) (hb : PM b) : PM (a*b) := by
  rcases ha with h|h <;> rcases hb with k|k <;> simp [PM, h, k]
lemma pm_sq {a : ℤ} (ha : PM a) : a*a = 1 := by rcases ha with h|h <;> simp [h]
lemma pm_odd {a : ℤ} (ha : PM a) (h : Odd n) : a^n = a := by
  rcases ha with e|e
  · simp [e]
  · rw [e, h.neg_one_pow]

lemma pm_prod {ι : Type} (f : ι → ℤ) (s : Finset ι) (hf : ∀ i, PM (f i)) :
    PM (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [PM]
  | @insert a s h ih => rw [Finset.prod_insert h]; exact pm_mul (hf a) ih

lemma pm_mod {ι : Type} (f : ι → ℤ) (s : Finset ι) (hf : ∀ i, PM (f i)) :
    4 ∣ ((∑ i ∈ s, f i) - s.card + 1 - ∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s h ih =>
    rw [Finset.prod_insert h, Finset.sum_insert h, Finset.card_insert_of_notMem h, Nat.cast_add,
      Nat.cast_one]
    rcases hf a with e|e <;> rcases pm_prod f s hf with u|u <;>
      rw [e, u] <;> rw [u] at ih <;> omega

def gram (X : Sq n) := X * Xᵀ
def Normal (X : Sq n) : Prop := (∀ i, ∏ j, X i j = 1) ∧ (∀ j, ∏ i, X i j = 1)
lemma trans_normal {X : Sq n} (h : Normal X) : Normal Xᵀ := ⟨h.2,h.1⟩
lemma trans_sign {X : Sq n} (h : Signs X) : Signs Xᵀ := fun i j => h j i

/-- Use the products of each row, each column and all entries.
For odd order all of the new row and column products are one. -/
theorem normalise (hn : Odd n) (X : Sq n) (s : Signs X) :
    ∃ Y : Sq n, Signs Y ∧ Y.det.natAbs = X.det.natAbs ∧ Normal Y := by
  let r (i : Fin n) := ∏ j, X i j
  let c (j : Fin n) := ∏ i, X i j
  let t := ∏ i, r i
  have ht : ∏ j, c j = t := Finset.prod_comm
  have hr (i) : PM (r i) := pm_prod _ _ (s i)
  have hc (j) : PM (c j) := pm_prod _ _ (fun i => s i j)
  have hp : PM t := pm_prod r _ hr
  let a (i) := t * r i
  have ha i : PM (a i) := pm_mul hp (hr i)
  have hA : ∏ i, a i = 1 := by
    unfold a
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      pm_odd hp hn]
    exact pm_sq hp
  let U : Sq n := Matrix.of fun i j => a i * X i j
  let Y : Sq n := Matrix.of fun i j => c j * U i j
  refine ⟨Y, fun i j => pm_mul (hc j) (pm_mul (ha i) (s i j)), ?_, ?_, ?_⟩
  · have eq : Y.det = (∏ j, c j) * ((∏ i, a i)*X.det) := by
      rw [← Matrix.det_mul_column a X]
      exact Matrix.det_mul_row c U
    rw [eq, hA, ht, one_mul]
    rcases hp with e|e <;> simp [e]
  · intro i
    change ∏ j, c j * (a i * X i j) = 1
    rw [Finset.prod_mul_distrib, ht, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, pm_odd (ha i) hn]
    change t * (t * r i * r i) = 1
    rw [mul_assoc t (r i), pm_sq (hr i), mul_one, pm_sq hp]
  · intro j
    change ∏ i, c j * (a i * X i j) = 1
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      pm_odd (hc j) hn, Finset.prod_mul_distrib, hA, one_mul]
    exact pm_sq (hc j)

lemma gram_entry (X : Sq n) (i j) : gram X i j = ∑ k, X i k * X j k := by
  simp [gram, Matrix.mul_apply]
lemma gram_det (X : Sq n) : (gram X).det = X.det ^ 2 := by
  rw [gram, Matrix.det_mul, Matrix.det_transpose, sq]
lemma gram_diag {X : Sq n} (s : Signs X) (i) : gram X i i = n := by
  rw [gram_entry]
  simp [pm_sq (s i _)]
lemma gram_mod {X : Sq n} (s : Signs X) (h : Normal X) (i j) :
    4 ∣ (gram X i j - n) := by
  have e := pm_mod (fun k => X i k * X j k) Finset.univ (fun k => pm_mul (s i k) (s j k))
  rw [Finset.prod_mul_distrib, h.1 i, h.1 j, one_mul, add_sub_cancel_right,
    Finset.card_univ,Fintype.card_fin] at e
  rw [gram_entry]
  exact e

theorem gram_strict {X : Sq n} (s : Signs X) (h : X.det ≠ 0) {i j : Fin n} (hij : i ≠ j) :
    -(n:ℤ) < gram X i j ∧ gram X i j < n := by
  have diff : ∃ k, X i k ≠ X j k := by
    by_contra! e
    exact h (Matrix.det_zero_of_row_eq hij (funext e))
  have same : ∃ k, X i k = X j k := by
    by_contra! e
    apply h
    rw [← Matrix.det_updateRow_add_self X hij]
    apply Matrix.det_eq_zero_of_row_eq_zero i
    intro k
    simp only [Matrix.updateRow_self, Pi.add_apply]
    have a := e k
    rcases s i k with b|b <;> rcases s j k with c|c <;> omega
  obtain ⟨u,hu⟩ := diff
  obtain ⟨v,hv⟩ := same
  have bound (k) : -1 ≤ X i k * X j k ∧ X i k * X j k ≤ 1 := by
    rcases pm_mul (s i k) (s j k) with a|a <;> omega
  rw [gram_entry]
  constructor
  · have e : ∑ _ : Fin n, (-1:ℤ) < ∑ k, X i k * X j k := by
      apply Finset.sum_lt_sum (fun k _ => (bound k).1)
      exact ⟨v, Finset.mem_univ _, by rw [hv, pm_sq (s j v)]; decide⟩
    simpa using e
  · have e : ∑ k, X i k * X j k < ∑ _ : Fin n, (1:ℤ) := by
      apply Finset.sum_lt_sum (fun k _ => (bound k).2)
      refine ⟨u, Finset.mem_univ _, ?_⟩
      rcases s i u with b|b <;> rcases s j u with c|c <;> rw [b,c] <;> omega
    simpa using e
end Exact

namespace Exact
open Matrix
variable {n : ℕ}

/-- Each indexed row can be cleared of a common factor after subtracting
a reference row. The induction keeps the reference and every unused row. -/
theorem divide_rows (A : Sq n) (q : ℤ) (r : Fin n) (s : Finset (Fin n))
    (hr : r ∉ s) (diff : ∀ i ∈ s, ∀ j, q ∣ A i j - A r j) :
    q ^ s.card ∣ A.det := by
  induction s using Finset.induction_on generalizing A with
  | empty => simp
  | @insert i s hi ih =>
    have ir : i ≠ r := by
      intro e
      exact hr (by simp [e])
    obtain ⟨v,hv⟩ := Classical.axiomOfChoice (fun j => diff i (Finset.mem_insert_self _ _) j)
    let B := A.updateRow i v
    have d : q ^ s.card ∣ B.det := by
      apply ih B (fun a => hr (Finset.mem_insert_of_mem a))
      intro k hk j
      have ki : k ≠ i := by rintro rfl; contradiction
      simpa only [B, updateRow_ne ki, updateRow_ne ir.symm] using
        diff k (Finset.mem_insert_of_mem hk) j
    have eq : A i + (-1:ℤ) • A r = q • v := by
      funext j
      simpa [sub_eq_add_neg] using hv j
    have step := Matrix.det_updateRow_add_smul_self A ir (-1)
    rw [eq, Matrix.det_updateRow_smul] at step
    rw [Finset.card_insert_of_notMem hi, pow_succ', ← step]
    exact mul_dvd_mul_left q d

theorem divide_square (A : Sq n) (q : ℤ) (diff : ∀ i k j, q ∣ A i j - A k j) :
    q ^ (n-1) ∣ A.det := by
  cases n with
  | zero => simp
  | succ n =>
    have e := divide_rows A q 0 (Finset.univ.erase 0) (by simp) (fun i _ j => diff i 0 j)
    simpa using e

theorem sign_dvd {X : Sq n} (s : Signs X) : (2:ℤ)^(n-1) ∣ X.det := by
  apply divide_square
  intro i k j
  rcases s i j with e|e <;> rcases s k j with f|f <;> rw [e,f] <;> norm_num

theorem minor_dvd {G : Sq n} (same : ∀ i j, 4 ∣ (G i j - n))
    {m : ℕ} (I J : Fin m → Fin n) : (4:ℤ)^(m-1) ∣ (G.submatrix I J).det := by
  apply divide_square
  intro i k j
  simpa using dvd_sub (same (I i) (J j)) (same (I k) (J j))

theorem sign_adj {X : Sq (n+1)} (s : Signs X) (i j : Fin (n+1)) :
    (2:ℤ)^(n-1) ∣ X.adjugate i j := by
  rw [adjugate_fin_succ_eq_det_submatrix]
  apply dvd_mul_of_dvd_right
  exact sign_dvd (X := X.submatrix j.succAbove i.succAbove) (fun k l => s _ _)

theorem step_above {X : Sq n} (s : Signs X) (r : ℕ)
    (lt : 2^(n-1) * r < X.det.natAbs) :
    ∃ k : ℕ, r < k ∧ X.det.natAbs = 2^(n-1) * k := by
  obtain ⟨w,d⟩ := sign_dvd s
  have e : X.det.natAbs = 2^(n-1) * w.natAbs := by rw [d];simp [Int.natAbs_mul]
  rw [e] at lt
  exact ⟨_,Nat.lt_of_mul_lt_mul_left lt,e⟩

end Exact
