import Order27.BalancePoly

/-! # Certifying weighted products for affine families of partitions -/
namespace Order27.Balance.Poly

/-- The two components are the product and its first-order correction. -/
def build (H : Line) : List Line → Coeff × Coeff
  | [] => ([1],[])
  | a::L =>
    let q := build H L
    (linear (add H a) q.1, plus (linear (add H a) q.2) (linear a q.1))

def compare (H : Line) (L R : List Line) :=
  let p := build H L
  let q := build H R
  lt (plus (times 4 p.1) q.2) (plus (times 4 q.1) p.2)

def unscaled (h : ℕ) (L : List ℕ) := (L.map (fun x : ℕ => (h:ℚ)+x)).prod

theorem eval_build (t : ℕ) (H : Line) (L : List Line) (pos : 0 < atNat t H) :
    eval t (build H L).1 = unscaled (atNat t H) (L.map (atNat t)) ∧
    eval t (build H L).2 = unscaled (atNat t H) (L.map (atNat t)) *
      total (atNat t H) (L.map (atNat t)) := by
  induction L with
  | nil => simp [build,eval,unscaled,total]
  | cons a L ih =>
    rw [build,List.map_cons]
    have s (h x M) : unscaled h (x::M) = ((h:ℚ)+x) * unscaled h M := rfl
    simp only [eval_plus,eval_linear,at_add,Nat.cast_add,ih.1,ih.2,s,total_cons,load]
    refine ⟨trivial,?_⟩
    field_simp
    ring

theorem eval_index (t : ℕ) (H : Line) (L : List Line) (pos : 0 < atNat t H) :
    4 * eval t (build H L).1 - eval t (build H L).2 =
      (atNat t H:ℚ)^L.length * index (atNat t H) (L.map (atNat t)) := by
  obtain ⟨a,b⟩ := eval_build t H L pos
  rw [a,b,index,← mul_assoc,← List.length_map (f:=atNat t) (as:=L),
    volume_formula pos,unscaled]
  ring

theorem sound_compare {H : Line} {L R : List Line} (cert : compare H L R = true)
    (len : L.length = R.length) (t : ℕ) (pos : 0 < atNat t H) :
    index (atNat t H) (L.map (atNat t)) < index (atNat t H) (R.map (atNat t)) := by
  unfold compare at cert
  have h := sound_lt t cert
  rw [eval_plus,eval_plus,eval_times,eval_times,Nat.cast_ofNat] at h
  have a := eval_index t H L pos
  have b := eval_index t H R pos
  rw [← len] at b
  apply lt_of_mul_lt_mul_left _ (show (0:ℚ) ≤ (atNat t H:ℚ)^L.length by positivity)
  linarith only [h,a,b]

end Order27.Balance.Poly
