import Order27.DuoSurvey
import Order27.PermuteBlocks

/-! # Encoding and decoding simultaneous extensions -/
namespace Order27.Duo
open Matrix
open Extensions (Ordinary Orbit head tail)
open Four (Box Letters box digits)
variable {ι κ : Type} {L : List ℕ} {r : ℕ}

def code (x y : ι → ℚ) : ι → ℚ := fun i => 2*y i - x i

def decodeX (t : ℚ) := if t = 3 ∨ t = -5 then (3:ℚ) else -1
def decodeY (t : ℚ) := if t = 3 ∨ t = 7 then (3:ℚ) else -1

theorem letters {x y : ι → ℚ} (a : Ordinary x) (b : Ordinary y) : Letters (code x y) := by
  intro i
  rcases a i with l|l <;> rcases b i with r|r <;> norm_num [code,l,r]

theorem inverse {x y : ι → ℚ} (a : Ordinary x) (b : Ordinary y) (i) :
    decodeX (code x y i) = x i ∧ decodeY (code x y i) = y i := by
  rcases a i with l|l <;> rcases b i with r|r <;> norm_num [decodeX,decodeY,code,l,r]

theorem joint_box {x y : Fin r → ℚ} (a : Ordinary x) (b : Ordinary y) :
    fst (box (code x y)) = Extensions.count x ∧ snd (box (code x y)) = Extensions.count y := by
  have f := Four.sum_four (letters a b) (fun t => if decodeX t = 3 then 1 else 0)
  have g := Four.sum_four (letters a b) (fun t => if decodeY t = 3 then 1 else 0)
  simp only [(fun i => (inverse a b i).1)] at f
  simp only [(fun i => (inverse a b i).2)] at g
  rw [← Four.freq_sum x 3 1] at f
  rw [← Four.freq_sum y 3 1] at g
  norm_num [decodeX,decodeY] at f g
  exact ⟨by unfold fst; exact_mod_cast f.symm,by unfold snd; exact_mod_cast g.symm⟩

theorem joint_digits {x y : Fin L.sum → ℚ} (a : Ordinary x) (b : Ordinary y) :
    (digits L (code x y)).map fst = Extensions.digits L x ∧
    (digits L (code x y)).map snd = Extensions.digits L y := by
  induction L with
  | nil => exact ⟨rfl,rfl⟩
  | cons r L ih =>
    have e : head r L (code x y) = code (head r L x) (head r L y) := rfl
    have f : tail r L (code x y) = code (tail r L x) (tail r L y) := rfl
    obtain ⟨h,k⟩ := joint_box a.head b.head
    obtain ⟨l,m⟩ := ih a.tail b.tail
    simp only [digits,List.map_cons,e,f,Extensions.digits,h,k,l,m,and_self]

theorem pair_orbit {G : Mat ι} {H : Mat κ} (x y : ι → ℚ) (t : ℚ)
    (e : κ ≃ ι) (he : G.submatrix e e = H) :
    Orbit (pair G x y 27 t) (pair H (x ∘ e) (y ∘ e) 27 t) := by
  subst H
  refine ⟨Equiv.sumCongr e (Equiv.refl _),?_⟩
  ext (i|i) (j|j) <;> rfl

theorem pair_swap (G : Mat ι) (x y : ι → ℚ) (t : ℚ) :
    Orbit (pair G x y 27 t) (pair G y x 27 t) := by
  let sw : Fin 2 ≃ Fin 2 := ⟨![1,0],![1,0],by intro i;fin_cases i <;> rfl,
    by intro i;fin_cases i <;> rfl⟩
  refine ⟨Equiv.sumCongr (Equiv.refl _) sw,?_⟩
  ext (i|i) (j|j)
  · rfl
  · fin_cases j <;> rfl
  · fin_cases i <;> rfl
  · fin_cases i <;> fin_cases j <;> rfl

theorem same_code {x y u v : Fin L.sum → ℚ} (a : Ordinary x) (b : Ordinary y)
    (c : Ordinary u) (d : Ordinary v) (t : ℚ)
    (eq : digits L (code x y) = digits L (code u v)) :
    Orbit (pair (model 6 L) x y 27 t) (pair (model 6 L) u v 27 t) := by
  obtain ⟨e,he,h⟩ := Four.same_of_digits (letters a b) (letters c d) eq
  have f (i) : code x y (e i) = code u v i := congrFun h i
  have le : x ∘ e = u := funext (fun i => (inverse a b (e i)).1.symm.trans
    ((congrArg decodeX (f i)).trans (inverse c d i).1))
  have ri : y ∘ e = v := funext (fun i => (inverse a b (e i)).2.symm.trans
    ((congrArg decodeY (f i)).trans (inverse c d i).2))
  rw [← le,← ri]
  apply pair_orbit
  ext i j
  simp only [model,submatrix_apply,Matrix.sub_apply,ones_entry]
  exact congrArg (fun M => M i j - 1) he

end Order27.Duo
