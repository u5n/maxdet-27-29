import Archive27.Switch

/-!
# Executable certificates for a switch

Rows are stored in one packed natural number, with a set bit denoting
a negative sign. The auxiliary vectors encode a signed quadruple and
one quarter of its sum along each perpendicular coordinate.
-/

namespace Archive27.Contrast.Switch
open Matrix
open Exact (Sq Signs gram)

def atSign (x : ℕ) (i j : ℕ) : ℤ :=
  if digit 1 x (27*i+j) = 0 then 1 else -1

def readSign (rev : Bool) (x i j : ℕ) : ℤ :=
  if rev then atSign x j i else atSign x i j

def decode (rev : Bool) (x : ℕ) : Sq 27 :=
  Matrix.of fun i j => readSign rev x i j

def mat := decode false

def axis (w : ℕ) : Axis := Matrix.of fun i _ => signed 2 w i

theorem sign (rev : Bool) (x : ℕ) : Signs (decode rev x) := by
  intro i j
  simp only [decode,Matrix.of_apply,readSign,atSign]
  split <;> split <;> simp

def test (rev : Bool) (x z w b : ℕ) : Bool :=
  each (fun i => decide (-1 ≤ signed 2 w i ∧ signed 2 w i ≤ 1)) 27 &&
  decide (total (fun i => signed 2 w i * signed 2 w i) 27 = 4) &&
  each (fun g => decide (total (fun i => cell g i * signed 2 w i) 27 = 0)) 3 &&
  each (fun j =>
    decide (total (fun i => signed 2 w i * readSign rev x i j) 27 = 4 * signed 2 b j) &&
    each (fun i => decide
      (readSign rev z i j = readSign rev x i j - 2 * signed 2 w i * signed 2 b j)) 27) 27

theorem sound {rev : Bool} {x z w b : ℕ} (h : test rev x z w b = true) :
    Reflect (decode rev x) (decode rev z) (axis w) := by
  simp only [test,Bool.and_eq_true,each_iff,decide_eq_true_eq,total_fin] at h
  obtain ⟨⟨⟨rng,norm⟩,ann⟩,cols⟩ := h
  have value (j : Fin 27) : ((axis w)ᵀ * decode rev x) 0 j = 4 * signed 2 b j :=
    (cols j).1
  refine ⟨sign rev z,rng,?_,?_,fun j => ⟨signed 2 b j,value j⟩,?_⟩
  · ext i j
    rw [Subsingleton.elim i j,Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one]
    exact norm
  · ext i j
    exact ann i
  ext i j
  rw [A,Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_assoc,
    Matrix.sub_apply,Matrix.smul_apply,Matrix.smul_apply,Matrix.mul_apply,
    Fin.sum_univ_one,value]
  simp only [axis,decode,Matrix.of_apply,smul_eq_mul]
  rw [(cols j).2 i]
  ring

theorem step {S : Sq 27} {x : ℕ} (h : Reach S (mat x)) (rev : Bool) (z w b : ℕ)
    (ok : test rev x z w b = true) : Reach S (mat z) := by
  cases rev
  · exact h.rows (sound ok)
  · exact h.cols (sound ok)

def standardGram (rev : Bool) (x : ℕ) : Bool :=
  each (fun i => each (fun j => decide
    (total (fun k => readSign rev x i k * readSign rev x j k) 27 =
      if i = j then 27 else if i/7 = j/7 then 3 else -1)) 27) 27

theorem gram_shape {rev : Bool} {x : ℕ} (h : standardGram rev x = true) :
    gram (decode rev x) = winner := by
  simp only [standardGram,each_iff,decide_eq_true_eq,total_fin] at h
  ext i j
  simp only [gram,Matrix.mul_apply,winner,Matrix.of_apply,Fin.ext_iff]
  exact h i j

def standardFrame (x : ℕ) : Bool :=
  each (fun g => each (fun j => decide
    (total (fun k => cell g k * atSign x k j) 27 =
      if j/7 = 3 then -7 else if j/7 = g then 7 else
        if decide (g = (j/7+1)%3) = false then 1 else -1)) 27) 3

theorem frame_shape {x : ℕ} (h : standardFrame x = true) :
    F * mat x = T false * F := by
  simp only [standardFrame,each_iff,decide_eq_true_eq,total_fin] at h
  ext i j
  rw [T_frame]
  exact h i j

theorem model {x : ℕ} (a : standardGram false x = true)
    (b : standardGram true x = true) (c : standardFrame x = true) :
    Model (mat x) false :=
  ⟨sign false x,gram_shape a,gram_shape b,frame_shape c,invariant (gram_shape a) (frame_shape c)⟩

#print axioms step
#print axioms model

end Archive27.Contrast.Switch
