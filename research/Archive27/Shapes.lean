import Archive27.Graph

/-!
# At most nineteen corner shapes

Count edges at a multiple column, at a multiple row, and at neither.
The resulting triple belongs to an explicit list of nineteen possibilities.
Its value determines the signed corner up to independent permutations of
the six rows and the six columns. No assertion of attainability for every
entry of the list is needed.
-/

namespace Archive27.Contrast.Corner

open Matrix Finset
open Exact (Sq)

variable {Y Z : Sq 27} {o p : Bool}

def amount (Y : Sq 27) (c : Fin 3) := Fintype.card {e : Edge Y // color e = c}

def code (Y : Sq 27) : ℕ × ℕ × ℕ := (amount Y 1,amount Y 2,amount Y 0)

def menu : List (ℕ × ℕ × ℕ) := [
  (0,0,0),(0,0,1),(0,0,2),(0,0,3),(0,0,4),(0,0,5),(0,0,6),
  (2,0,0),(2,0,1),(2,0,2),(2,0,3),
  (0,2,0),(0,2,1),(0,2,2),(0,2,3),
  (2,2,0),(2,2,1),(3,0,0),(0,3,0)]

theorem nineteen : menu.length = 19 ∧ menu.Nodup := by decide +kernel

theorem total (Y : Sq 27) : amount Y 1 + amount Y 2 + amount Y 0 = defects Y := by
  have e := Fintype.card_congr (Equiv.sigmaFiberEquiv (@color Y))
  rw [Fintype.card_sigma,card] at e
  change ∑ c, amount Y c = defects Y at e
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero] at e
  rw [← e]
  change amount Y 1 + amount Y 2 + amount Y 0 = amount Y 0 + (amount Y 1 + amount Y 2)
  omega

private def allowed (n a : ℕ) : Prop :=
  a = 0 ∨ (a = 2 ∧ n < 6) ∨ (a = 3 ∧ n = 3)

private instance (n a : ℕ) : Decidable (allowed n a) := by
  unfold allowed
  infer_instance

private theorem restriction (m : Model Y o) (b : Bool) :
    allowed (defects Y) (amount Y (tag b)) := by
  by_cases h : amount Y (tag b) = 0
  · exact .inl h
  have pos : 0 < Fintype.card {e : Edge Y // color e = tag b} := Nat.pos_of_ne_zero h
  obtain ⟨⟨e,he⟩⟩ := Fintype.card_pos_iff.mp pos
  have rel (f : Edge Y) : color f = tag b ↔ project b f = project b e := by
    rw [same_endpoint m,he]
    constructor
    · exact fun u => .inr ⟨u,rfl⟩
    · rintro (rfl | ⟨u,_⟩)
      · exact he
      · exact u
  have d : amount Y (tag b) = degree Y b (project b e) := by
    rw [← fibre_card]
    exact Fintype.card_congr (Equiv.subtypeEquivRight rel)
  have lo : 1 < degree Y b (project b e) := (color_tag m b e).mp he
  rw [d]
  unfold degree at lo ⊢
  have w := model m b
  have hi := w.degree (project b e)
  have n : defects (side b Y) = defects Y := by
    cases b
    · rfl
    · exact defects_transpose _
  have low := m.small_corner
  by_cases g : colDefects (side b Y) (project b e) = 3
  · have a := w.three_star _ g
    rw [n] at a
    exact .inr (.inr ⟨g,a⟩)
  · have lt : defects Y < 6 := by
      by_contra! a
      have t : defects (side b Y) = 6 := n.trans (by omega)
      have q := w.boundary_column t _ (project b e).property
      omega
    exact .inr (.inl ⟨by omega,lt⟩)

private def test (t : Fin 7 × Fin 7 × Fin 7) : Bool :=
  let a := t.1.val
  let b := t.2.1.val
  let c := t.2.2.val
  if a+b+c ≤ 6 ∧ allowed (a+b+c) a ∧ allowed (a+b+c) b then
    decide ((a,b,c) ∈ menu) else true

private theorem table : ∀ t : Fin 7 × Fin 7 × Fin 7, test t = true := by decide +kernel

theorem code_mem (m : Model Y o) : code Y ∈ menu := by
  have a : allowed (defects Y) (amount Y 1) := restriction m false
  have b : allowed (defects Y) (amount Y 2) := restriction m true
  have c := m.small_corner
  rw [← total Y] at a b c
  have h := table (⟨amount Y 1,by omega⟩,⟨amount Y 2,by omega⟩,⟨amount Y 0,by omega⟩)
  simp only [test,c,a,b,and_self,↓reduceIte,decide_eq_true_eq] at h
  exact h

def Equivalent (Y Z : Sq 27) : Prop :=
  ∃ r s : Equiv.Perm Vertex, ∀ i j : Vertex, Y i j = Z (r i) (s j)

theorem same_code (m : Model Y o) (n : Model Z p) (h : code Y = code Z) :
    Equivalent Y Z := by
  simp only [code,Prod.mk.injEq] at h
  have q (c : Fin 3) : amount Y c = amount Z c := by
    fin_cases c
    · exact h.2.2
    · exact h.1
    · exact h.2.1
  obtain ⟨f,w⟩ := Matching.colors (@color Y) (@color Z) q
  have name (b : Bool) : ∃ r : Equiv.Perm Vertex,
      ∀ e : Edge Y, r (project b e) = project b (f e) := by
    apply Matching.rename (project b) (fun e => project b (f e))
    intro e u
    rw [same_endpoint m,same_endpoint n,w,w,f.injective.eq_iff]
  obtain ⟨r,rows⟩ := name true
  obtain ⟨s,cols⟩ := name false
  refine ⟨r,s,?_⟩
  intro i j
  have relation : Y i j = -1 ↔ Z (r i) (s j) = -1 := by
    constructor
    · intro neg
      let e : Edge Y := ⟨(i,j),neg⟩
      change Z (r (project true e)) (s (project false e)) = -1
      rw [rows,cols]
      exact (f e).property
    · intro neg
      let a : Edge Z := ⟨(r i,s j),neg⟩
      obtain ⟨e,he⟩ := f.surjective a
      have ri := rows e
      have sj := cols e
      rw [he] at ri sj
      have u : project true e = i := r.injective ri
      have v : project false e = j := s.injective sj
      rw [← u,← v]
      exact e.property
  rcases m.signs i j with a|a <;> rcases n.signs (r i) (s j) with b|b <;> omega

#print axioms nineteen
#print axioms code_mem
#print axioms same_code

end Archive27.Contrast.Corner
