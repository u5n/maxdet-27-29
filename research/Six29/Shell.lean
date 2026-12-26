import Six29.ShellAlgebra

/-!
# Separating the energy shell from the required second moments

The sixth class is a singleton. Negate a column if necessary to put
its last class sum at one. Both quadratic forms are unchanged. This
halves the finite search and avoids any assumption on column products.
-/
namespace Six29.Shell
open Exact Matrix Finset
open Archive27 (each each_iff)

variable {X : Sq 29} {f : I → J} {s : Vector} {C Q D : Sq 6} {t : ℤ}

def orient (u : Vector) : Vector := fun a => u 5 * u a

theorem signed (h : Model X f s C) (last : s 5 = 1) (j : I) :
    PM (values X f j 5) := by
  obtain ⟨i,p⟩ := index h j 5
  have t := i.isLt
  rw [coord] at p
  unfold PM
  omega

theorem final (h : Model X f s C) (last : s 5 = 1) (j : I) :
    orient (values X f j) 5 = 1 := pm_sq (signed h last j)

theorem oriented_index (h : Model X f s C) (last : s 5 = 1) (j : I) (a : J) :
    ∃ i : Fin ((s a).toNat+1), coord (s a) i = orient (values X f j) a := by
  obtain ⟨i,p⟩ := index h j a
  have t := i.isLt
  have b : 0 ≤ s a := by
    rw [← h.counts]
    exact Nat.cast_nonneg _
  unfold orient
  rcases signed h last j with eq|eq
  · rw [eq,one_mul]
    exact ⟨i,p⟩
  rw [eq,neg_one_mul]
  refine ⟨⟨(s a).toNat-i.val,by omega⟩,?_⟩
  simp only [coord] at p ⊢
  omega

theorem orient_score (h : Model X f s C) (last : s 5 = 1) (j : I) (R : Sq 6) :
    score R (orient (values X f j)) (orient (values X f j)) =
      score R (values X f j) (values X f j) := by
  rcases signed h last j with p|p <;> simp [orient,score,p]

def test (s : Vector) (F : ℤ → ℤ → ℤ → ℤ → ℤ → Bool) :=
  each (fun e => each (fun d => each (fun c => each (fun b => each (fun a =>
    F (coord (s 0) a) (coord (s 1) b) (coord (s 2) c) (coord (s 3) d) (coord (s 4) e))
    ((s 0).toNat+1)) ((s 1).toNat+1)) ((s 2).toNat+1)) ((s 3).toNat+1)) ((s 4).toNat+1)

theorem tested (h : Model X f s C) (last : s 5 = 1)
    {F : ℤ → ℤ → ℤ → ℤ → ℤ → Bool} (g : test s F = true) (j : I) :
    let v := orient (values X f j)
    F (v 0) (v 1) (v 2) (v 3) (v 4) = true := by
  dsimp only
  simp only [test,each_iff] at g
  obtain ⟨a,ha⟩ := oriented_index h last j 0
  obtain ⟨b,hb⟩ := oriented_index h last j 1
  obtain ⟨c,hc⟩ := oriented_index h last j 2
  obtain ⟨d,hd⟩ := oriented_index h last j 3
  obtain ⟨e,he⟩ := oriented_index h last j 4
  rw [← ha,← hb,← hc,← hd,← he]
  exact g e d c b a

def quadratic (Q : Sq 6) (a b c d e z : ℤ) :=
  a * (Q 0 0 * a +
       ((Q 0 1 + Q 1 0)*b + (Q 0 2 + Q 2 0)*c + (Q 0 3 + Q 3 0)*d +
        (Q 0 4 + Q 4 0)*e + (Q 0 5 + Q 5 0)*z)) +
  (b * (Q 1 1 * b +
       ((Q 1 2 + Q 2 1)*c + (Q 1 3 + Q 3 1)*d + (Q 1 4 + Q 4 1)*e + (Q 1 5 + Q 5 1)*z)) +
  (c * (Q 2 2 * c + ((Q 2 3 + Q 3 2)*d + (Q 2 4 + Q 4 2)*e + (Q 2 5 + Q 5 2)*z)) +
  (d * (Q 3 3 * d + ((Q 3 4 + Q 4 3)*e + (Q 3 5 + Q 5 3)*z)) +
  (e * (Q 4 4 * e + (Q 4 5 + Q 5 4)*z) + z * (Q 5 5*z)))))

set_option maxHeartbeats 3000000 in
theorem quadratic_eq (Q : Sq 6) (v : Vector) :
    quadratic Q (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) = score Q v v := by
  simp only [quadratic,score,Fin.sum_univ_succ,Fin.sum_univ_zero]
  norm_num
  ring

def predicate (Q : Sq 6) (t : ℤ) (D : Sq 6) (a b c d e : ℤ) :=
  if quadratic Q a b c d e 1 = t then decide (quadratic D a b c d e 1 = 0) else true

def required (s : Vector) (C D : Sq 6) := ∑ i, ∑ j, D i j * moment s C i j

theorem reject (h : Model X f s C) (last : s 5 = 1)
    (ok : Certificate s C Q t) (nz : t ≠ 0)
    (shell : test s (predicate Q t D) = true) (miss : required s C D ≠ 0) : False := by
  have zero (j : I) : score D (values X f j) (values X f j) = 0 := by
    have a := tested h last shell j
    dsimp only [predicate] at a
    have eq (R : Sq 6) :
        let v := orient (values X f j)
        quadratic R (v 0) (v 1) (v 2) (v 3) (v 4) 1 =
          score R (values X f j) (values X f j) := by
      have e := quadratic_eq R (orient (values X f j))
      rw [final h last,orient_score h last] at e
      exact e
    dsimp only at eq
    rw [eq,energy h ok nz,ite_eq_left rfl,decide_eq_true_eq,eq] at a
    exact a
  have z : ∑ j, score D (values X f j) (values X f j) = 0 :=
    Finset.sum_eq_zero (fun j _ => zero j)
  apply miss
  rw [← z]
  unfold score required
  rw [Finset.sum_comm (s := univ) (t := univ)
    (f := fun k a => ∑ b, values X f k a * (D a b * values X f k b))]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm (s := univ) (t := univ)
    (f := fun k b => values X f k a * (D a b * values X f k b))]
  apply Finset.sum_congr rfl
  intro b _
  rw [← moments h,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

#print axioms tested
#print axioms reject

end Six29.Shell
