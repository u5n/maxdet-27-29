import Global29.Check
import Global29.Scalar
import Upper29.Place

/-!
# Determinants and deletion bounds for compressed elimination rows

The checker uses a common coefficient on the old isolated columns.
On the first f rows the lower triangular matrix is fixed. Its i-th
diagonal is 28+i (zero-based), and earlier coefficients are −1.
-/
namespace Global29
open Exact Matrix Upper29

variable {r f n i data : ℕ} {g : Raw} {rows : List ℕ} {D : ℤ}

theorem total_concat (u : ℕ → ℤ) (f n : ℕ) :
    Upper29.total u (f+n) = Upper29.total u f + Upper29.total (fun k => u (f+k)) n := by
  induction n with
  | zero => simp [Upper29.total]
  | succ n ih => rw [← Nat.add_assoc,Upper29.total,ih,Upper29.total,add_assoc]

theorem total_const (u : ℕ → ℤ) (i : ℕ) (a : ℤ) (eq : ∀ j < i, u j = a) :
    Upper29.total u i = i*a := by
  induction i with
  | zero => simp [Upper29.total]
  | succ i ih =>
    rw [Upper29.total,eq i (by omega),ih (fun j h => eq j (by omega)),Nat.cast_add,Nat.cast_one,
      add_mul,one_mul]

theorem total_congr (u v : ℕ → ℤ) (i : ℕ) (eq : ∀ j < i, u j = v j) :
    Upper29.total u i = Upper29.total v i := by
  rw [Upper29.total_fin,Upper29.total_fin]
  exact Finset.sum_congr rfl (fun j _ => eq _ j.isLt)

theorem anchor (h : blank g f = true) (j : ℕ) (hj : j < f) : g.col j = [] := by
  exact beq_iff_eq.mp ((every_iff.mp h) j hj)

theorem coeff_sum (hi : f ≤ i) (ir : i < r) (test : checkSum f i data = true) :
    Upper29.total (coeff f i data) r = -28 * unpacked data 0 := by
  have eq : Upper29.total (coeff f i data) (i+1) = Upper29.total (coeff f i data) r :=
    total_extend ir fun k h => ite_eq_left (by omega)
  rw [← eq,show i+1 = f+(i+1-f) by omega,total_concat]
  have first : Upper29.total (coeff f i data) f = f * unpacked data 0 :=
    total_const _ _ _ fun k h => by
      simp only [coeff,ite_eq_right (show ¬ i < k by omega),ite_eq_left h]
  have rest : Upper29.total (fun k => coeff f i data (f+k)) (i+1-f) =
      Upper29.total (fun k => unpacked data (k+1)) (i+1-f) := by
    apply total_congr
    intro k hk
    simp only [coeff,ite_eq_right (show ¬ i < f+k by omega),
      ite_eq_right (show ¬ f+k < f by omega),Nat.add_sub_cancel_left]
  rw [first,rest]
  exact beq_iff_eq.mp test

theorem evaluate (hi : f ≤ i) (ir : i < r) (test : checkSum f i data = true)
    (j : Fin r) :
    ((fun k : Fin r => coeff f i data k) ᵥ* g.mat r) j = dot g f i data j := by
  have vanish : ∀ k, r ≤ k → coeff f i data k = 0 := fun k h => ite_eq_left (by omega)
  rw [g.rule j vanish,coeff_sum hi ir test]
  rfl

theorem dot_old (h : blank g f = true) (hi : f ≤ i) (j : ℕ) (hj : j < f) :
    dot g f i data j = 0 := by
  simp only [dot,Raw.cross,anchor h _ hj,applySparse,coeff,
    ite_eq_right (show ¬ i < j by omega),ite_eq_left hj]
  ring

def row (rows : List ℕ) (f i k : ℕ) : ℤ :=
  if i < f then if i < k then 0 else if i=k then 28+(i:ℤ) else -1
  else coeff f i (rowData rows f i) k

def lower (rows : List ℕ) (f r : ℕ) : Sq r :=
  Matrix.of fun i k => row rows f i k

theorem lower_tri (rows : List ℕ) (f r : ℕ) :
    (lower rows f r).IsLowerTriangular := by
  intro i j hj
  change i.val < j.val at hj
  simp only [lower,Matrix.of_apply,row,coeff,ite_eq_left hj,ite_self]

theorem lower_diag (rows : List ℕ) (f : ℕ) (i : Fin r) :
    lower rows f r i i = main rows f i := by
  simp only [lower,Matrix.of_apply,row,main,coeff,lt_self_iff_false,↓reduceIte]
  split <;> simp_all

theorem old_value (h : blank g f = true) (i j : Fin r) (hi : i.val < f) (hj : j ≤ i) :
    (lower rows f r * g.mat r) i j = if j=i then 28*(29+(i.val:ℤ)) else 0 := by
  let u := row rows f i
  have vanish (k : ℕ) (hk : i.val+1 ≤ k) : u k = 0 := by
    unfold u row
    rw [ite_eq_left hi,ite_eq_left (show i.val < k by omega)]
  have sum : Upper29.total u r = 28 := by
    have head : Upper29.total u i = i.val*(-1) :=
      total_const _ _ _ (fun k hl => by
        simp only [u,row,ite_eq_left hi,ite_eq_right (not_lt.mpr hl.le),
          ite_eq_right (Ne.symm (ne_of_lt hl))])
    rw [← total_extend i.isLt vanish,Upper29.total,head]
    simp [u,row,hi]
  have eq : (lower rows f r * g.mat r) i j = g.cross u (Upper29.total u r) j :=
    g.rule j fun k hk => vanish k (by omega)
  rw [eq,sum,Raw.cross,anchor h j (lt_of_le_of_lt hj hi),applySparse]
  have e : ¬ i.val < j.val := not_lt.mpr hj
  simp only [u,row,ite_eq_left hi,ite_eq_right e,Fin.val_inj]
  by_cases a : i=j
  · subst j;simp;ring
  simp [a,Ne.symm a]

theorem new_value (h : blank g f = true)
    (checks : ∀ k < n, checkRow g f (f+k) (rowData rows f (f+k)) = true)
    (size : f+n=r) (i j : Fin r) (hi : f ≤ i.val) (hj : j ≤ i) :
    (lower rows f r * g.mat r) i j = if j=i then leading g rows f i else 0 := by
  have test := checks (i.val-f) (by omega)
  rw [Nat.add_sub_of_le hi,checkRow,Bool.and_eq_true,every_iff] at test
  let data := rowData rows f i
  have eq : (lower rows f r * g.mat r) i j = dot g f i data j := by
    have e : lower rows f r i = fun k : Fin r => coeff f i data k := by
      funext k
      exact ite_eq_right (not_lt.mpr hi)
    change (lower rows f r i ᵥ* g.mat r) j = _
    rw [e]
    exact evaluate hi i.isLt test.1 _
  rw [eq]
  by_cases a : j=i
  · subst j;rw [ite_eq_left rfl];exact (ite_eq_right (not_lt.mpr hi)).symm
  rw [ite_eq_right a]
  by_cases b : j.val < f
  · exact dot_old h hi _ b
  have lt : j.val < i.val := show j < i from lt_of_le_of_ne hj a
  have x := beq_iff_eq.mp (test.2 (j.val-f) (by omega))
  rw [Nat.add_sub_of_le (not_lt.mp b)] at x
  exact x

theorem determinant (h : blank g f = true) (size : f+n=r)
    (test : triangle g rows f n D = true) : (g.mat r).det = D := by
  simp only [triangle,size,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,every_iff] at test
  obtain ⟨⟨nz,det⟩,checks⟩ := test
  have diag : (lower rows f r).det = product (main rows f) r := by
    rw [Matrix.det_of_isLowerTriangular _ (lower_tri ..),product_fin]
    simp only [lower_diag]
  have eq (i j : Fin r) (hj : j ≤ i) :
      (lower rows f r * g.mat r) i j = if j=i then leading g rows f i else 0 := by
    rcases lt_or_ge i.val f with hi|hi
    · rw [old_value h i j hi hj,leading,ite_eq_left hi]
    exact new_value h checks size i j hi hj
  have up : (lower rows f r * g.mat r).IsUpperTriangular := by
    intro i j hj
    change j < i at hj
    rw [eq i j (le_of_lt hj),ite_eq_right (ne_of_lt hj)]
  apply mul_right_cancel₀ (show (lower rows f r).det ≠ 0 by rwa [diag])
  rw [mul_comm _ (lower rows f r).det,← Matrix.det_mul,Matrix.det_of_isUpperTriangular up,
    diag,det,product_fin]
  exact Finset.prod_congr rfl fun i _ => (eq i i le_rfl).trans (ite_eq_left rfl)

#check determinant
#print axioms determinant
end Global29
