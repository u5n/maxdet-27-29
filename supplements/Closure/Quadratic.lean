import Closure.Pairs

/-! A column obstruction using a linear combination of two moments.
An independent grouped enumeration checks a quadratic form over the
possible signed sums of a partition of the coordinates. -/
namespace Exact.Quadratic
open Matrix
abbrev Kernel := ℕ → ℕ → ℤ
abbrev Lin := ℕ → ℤ
variable {n m : ℕ}

def digits (c : ℕ) : List ℤ :=
  (List.range (c+1)).map (fun t : ℕ => 2*(t:ℤ) - c)

def score (a : Kernel) (b : Lin) (v : Fin m → ℤ) :=
  ∑ i, v i * (b i.val + ∑ j, a i.val j.val * v j)

def shrink (a : Kernel) : Kernel := fun i j => a (i+1) (j+1)
def shift (a : Kernel) (b : Lin) (x : ℤ) : Lin :=
  fun i => b (i+1) + (a (i+1) 0 + a 0 (i+1)) * x

theorem score_step (a : Kernel) (b : Lin) (v : Fin (m+1) → ℤ) :
    score a b v = v 0 * (b 0 + a 0 0 * v 0) +
      score (shrink a) (shift a b (v 0)) (fun i : Fin m => v i.succ) := by
  unfold score
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ (fun j => a (0 : Fin (m+1)).val j.val * v j)]
  simp only [Fin.val_zero, Fin.val_succ, shrink, shift]
  rw [← add_assoc, mul_add (v 0) (b 0 + a 0 0 * v 0), add_assoc, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero,Fin.val_succ]
  ring

def clear : List ℕ → Kernel → Lin → ℤ → Bool
  | [], _, _, target => decide (0 ≠ target)
  | c::cs, a, b, target =>
    (digits c).all fun x =>
      clear cs (shrink a) (shift a b x) (target - x * (b 0 + a 0 0 * x))

theorem clear_sound {cs : List ℕ} {a : Kernel} {b : Lin} {target : ℤ}
    (check : clear cs a b target = true) (v : Fin cs.length → ℤ)
    (box : ∀ i, v i ∈ digits cs[i]) : score a b v ≠ target := by
  induction cs generalizing a b target with
  | nil => simpa [score,clear] using check
  | cons c cs ih =>
    rw [clear] at check
    have h := List.all_eq_true.mp check (v 0) (box 0)
    have tail (i : Fin cs.length) : v i.succ ∈ digits cs[i] := box i.succ
    have step := ih h (fun i => v i.succ) tail
    intro eq
    rw [score_step] at eq
    exact step (by omega)

def sumPart (f : Fin n → Fin m) (v : Fin n → ℤ) (a : Fin m) :=
  ∑ i, if f i = a then v i else 0

def amount (f : Fin n → Fin m) (a : Fin m) :=
  ∑ i, if f i = a then 1 else (0:ℕ)

theorem sumPart_box (f : Fin n → Fin m) {v : Fin n → ℤ} (sign : ∀ i, PM (v i)) (a) :
    sumPart f v a ∈ digits (amount f a) := by
  let t := fun i => if f i = a ∧ v i = 1 then 1 else (0:ℕ)
  have le : (∑ i, t i) ≤ amount f a := by
    unfold amount
    apply Finset.sum_le_sum
    intro i _
    unfold t
    split_ifs <;> grind
  rw [digits,List.mem_map]
  refine ⟨_,List.mem_range.mpr (Nat.lt_succ_of_le le),?_⟩
  simp only [amount, Nat.cast_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,sumPart]
  apply Finset.sum_congr rfl
  intro i _
  rcases sign i with pos|neg <;> by_cases h : f i = a <;> norm_num [t,h, *]

theorem collect (f : Fin n → Fin m) (v : Fin n → ℤ) (u : Fin m → ℤ) :
    ∑ a, sumPart f v a * u a = ∑ i, v i * u (f i) := by
  simp only [sumPart,Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [ite_mul]

theorem expand (f : Fin n → Fin m) (v : Fin n → ℤ) (a : Kernel) :
    score a (fun _ => 0) (sumPart f v) =
    ∑ i, v i * ∑ j, a (f i).val (f j).val * v j := by
  simp only [score,zero_add]
  rw [collect]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  simpa only [mul_comm] using collect f v (fun x => a (f i).val x.val)

theorem decompose (f : Fin n → Fin m) {v : Fin n → ℤ} (sign : ∀ i, PM (v i))
    (a : Kernel) (D : Fin n → ℤ) (M : Sq n)
    (entry : ∀ i j, M i j = a (f i).val (f j).val + if i = j then D i else 0) :
    form M v = score a (fun _ => 0) (sumPart f v) + ∑ i, D i := by
  rw [expand,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [entry,add_mul,ite_mul,zero_mul,Finset.sum_add_distrib,
    Finset.sum_ite_eq,Finset.mem_univ,↓reduceIte]
  rcases sign i with pos|neg <;> simp [*,add_comm]

end Exact.Quadratic
