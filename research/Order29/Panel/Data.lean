import Closure.Panel

/-!
# A co-dimension two panel at order 29

Fix 27 rows with mutual inner products 1.  Column signs have been chosen
so that their products on those rows are all +1.  This choice preserves
the full row Gram and the absolute determinant.  We use the notation
`col` and `inner` from the co-dimension one argument in `Closure.Panel`.
-/
namespace Exact.DoublePanel
open Matrix hiding col
open Exact.Panel (col inner)
abbrev I := Fin 29
abbrev V := I → ℤ
variable {X : Sq 29} {T : SetN 29} {i j k l : I}

structure Data (X : Sq 29) (T : SetN 29) : Prop where
  signs : Signs X
  nz : X.det ≠ 0
  size : T.card = 27
  plain : Flat.Plain (gram X) T 1
  orient : ∀ j, ∏ i ∈ T, X i j = 1

/-- Orient the columns using the product on the panel only. -/
theorem orient (s : Signs X) (nz : X.det ≠ 0) (size : T.card = 27)
    (pl : Flat.Plain (gram X) T 1) :
    ∃ Y : Sq 29, Data Y T ∧ gram Y = gram X ∧ Y.det.natAbs = X.det.natAbs := by
  let f (j : I) := ∏ i ∈ T, X i j
  have hf j : PM (f j) := pm_prod _ _ (fun i => s i j)
  let Y : Sq 29 := Matrix.of fun i j => f j * X i j
  have eq : gram Y = gram X := by
    ext i j
    rw [gram_entry,gram_entry]
    refine Finset.sum_congr rfl fun k _ => ?_
    change (f k * X i k) * (f k * X j k) = _
    rw [mul_mul_mul_comm, pm_sq (hf k),one_mul]
  have det : Y.det.natAbs = X.det.natAbs := by
    have e : Y.det = (∏ j, f j) * X.det := Matrix.det_mul_row f X
    rw [e]
    rcases pm_prod f Finset.univ hf with u|u <;> simp [u]
  refine ⟨Y,⟨fun i j => pm_mul (hf j) (s i j),?_,size,eq.symm ▸ pl,?_⟩,eq,det⟩
  · intro e
    rw [e] at det
    omega
  intro j
  change ∏ i ∈ T, f j * X i j = 1
  rw [Finset.prod_mul_distrib,Finset.prod_const,size,pm_odd (hf j) (by decide)]
  exact pm_sq (hf j)

def Digit (x : ℤ) : Prop := -25 ≤ x ∧ x ≤ 27 ∧ 4 ∣ x - 27

theorem digit_of_sum (sz : T.card = 27) (f : V) (sf : ∀ i, PM (f i))
    (one : ∏ i ∈ T, f i = 1) : Digit (∑ i ∈ T, f i) := by
  have h := pm_mod f T sf
  rw [one,sz] at h
  have up := Finset.sum_le_sum (s:=T) (f:=f) (g:=fun _ => (1:ℤ))
    (fun i _ => by rcases sf i with e|e <;> omega)
  have lo := Finset.sum_le_sum (s:=T) (f:=fun _ => (-1:ℤ)) (g:=f)
    (fun i _ => by rcases sf i with e|e <;> omega)
  norm_num [sz] at up lo
  rw [add_sub_cancel_right] at h
  change (4:ℤ) ∣ (∑ i ∈ T, f i) - 27 at h
  have db (x : ℤ) (l : -27 ≤ x) (b : (4:ℤ) ∣ x - 27) : -25 ≤ x := by omega
  exact ⟨db _ lo h,up,h⟩

theorem Data.col_digit (h : Data X T) (j : I) : Digit (col X T j) :=
  digit_of_sum h.size (fun i => X i j) (fun i => h.signs i j) (h.orient j)

theorem Data.inner_digit (h : Data X T) (j k : I) : Digit (inner X T j k) := by
  refine digit_of_sum h.size (fun i => X i j * X i k)
    (fun i => pm_mul (h.signs i j) (h.signs i k)) ?_
  rw [Finset.prod_mul_distrib,h.orient,h.orient,mul_one]

theorem Digit.cost {x : ℤ} (h : Digit x) : 1 ≤ x^2 := by
  unfold Digit at h
  have h' : x ≤ -1 ∨ 1 ≤ x := by omega
  rcases h' with e|e <;> nlinarith

theorem Digit.exception {x : ℤ} (h : Digit x) (n : x ≠ -1) : 9 ≤ x^2 := by
  unfold Digit at h
  have h' : x ≤ -5 ∨ 3 ≤ x := by omega
  rcases h' with e|e <;> nlinarith

theorem Data.diag (h : Data X T) (j : I) : inner X T j j = 27 := by
  simp [inner,pm_sq (h.signs _ j),h.size]

theorem sym (X : Sq 29) (T : SetN 29) (j k : I) : inner X T j k = inner X T k j := by
  simp only [inner,mul_comm]

theorem Data.entry (h : Data X T) (hi : i ∈ T) (hl : l ∈ T) :
    gram X i l = (if i=l then 28 else 0) + 1 := by
  by_cases e : i=l
  · subst l;rw [gram_diag h.signs];norm_num
  · rw [h.plain i hi l hl e,ite_eq_right e,zero_add]

theorem Data.line (h : Data X T) (hi : i ∈ T) : ∑ j, X i j * col X T j = 55 := by
  rw [Panel.weight, Flat.weight, Finset.sum_congr rfl (fun _ hl => h.entry hi hl)]
  norm_num [Finset.sum_add_distrib,hi,h.size]

theorem Data.mass (h : Data X T) : ∑ j, col X T j ^ 2 = 1485 := by
  have e (j) : col X T j ^ 2 = ∑ i ∈ T, X i j * col X T j := by
    rw [← Finset.sum_mul,sq]; rfl
  simp only [e]
  rw [Finset.sum_comm,Finset.sum_congr rfl (fun _ hi => h.line hi)]
  norm_num [h.size]

theorem Data.contract (h : Data X T) (hi : i ∈ T) (k : I) :
    ∑ j, X i j * inner X T j k = 28 * X i k + col X T k := by
  have e : ∑ j, X i j * inner X T j k = ∑ l ∈ T, gram X i l * X l k := by
    simp only [inner,Finset.mul_sum,← mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul]
    rfl
  rw [e,Finset.sum_congr rfl (fun l hl => congrArg (· * X l k) (h.entry hi hl))]
  simp [col,add_mul,ite_mul,Finset.sum_add_distrib,hi]

theorem Data.first (h : Data X T) (j : I) :
    ∑ k, inner X T j k * col X T k = 55 * col X T j := by
  unfold inner
  simp only [Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun i hi => congrArg (X i j * ·) (h.line hi)),
    ← Finset.sum_mul,mul_comm]
  rfl

theorem Data.second (h : Data X T) (j k : I) :
    ∑ l, inner X T j l * inner X T l k = 28 * inner X T j k + col X T j * col X T k := by
  have e (l) : inner X T j l * inner X T l k =
      ∑ i ∈ T, X i j * (X i l * inner X T l k) := by
    rw [show inner X T j l = ∑ i ∈ T, X i j * X i l by rfl,Finset.sum_mul]
    simp only [mul_assoc]
  simp only [e]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun i hi => congrArg (X i j * ·) (h.contract hi k))]
  simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,
    show ∀ i, X i j * (28 * X i k) = 28 * (X i j * X i k) by intros;ring,← Finset.mul_sum]
  rfl

theorem Data.energy (h : Data X T) (j : I) :
    ∑ k, inner X T j k ^ 2 = 756 + col X T j ^ 2 := by
  have e := h.second j j
  rw [h.diag] at e
  simpa only [sq,show (28:ℤ)*27=756 by decide,
    show ∀ k, inner X T k j = inner X T j k from fun k => sym _ _ k j] using e

def others (j : I) := Finset.univ.erase j

theorem others_card (j : I) : (others j).card = 28 := by
  simp [others]

theorem split_sum (f : V) (j : I) : ∑ k, f k = f j + ∑ k ∈ others j, f k :=
  (Finset.add_sum_erase _ _ (Finset.mem_univ j)).symm

theorem Data.rest (h : Data X T) (j : I) :
    ∑ k ∈ others j, (inner X T j k ^ 2 - 1) = col X T j ^ 2 - 1 := by
  have e := h.energy j
  rw [split_sum _ j,h.diag] at e
  rw [Finset.sum_sub_distrib,Finset.sum_const,others_card]
  norm_num at e ⊢
  omega

theorem Data.ceiling (h : Data X T) (ne : k ≠ j) :
    inner X T j k ^ 2 ≤ col X T j ^ 2 := by
  have e := Finset.single_le_sum (s:=others j) (f:=fun i => inner X T j i ^ 2 - 1)
    (fun i _ => sub_nonneg.mpr (h.inner_digit j i).cost)
    (show k ∈ others j by simp [others,ne])
  rw [h.rest] at e
  omega

end Exact.DoublePanel
