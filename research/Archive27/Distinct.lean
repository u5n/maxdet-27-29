import Archive27.NoStar

/-!
# The code distinguishes normalized corners

Within the two-sided model the three counts characterize the trailing
corner modulo permutations of its rows and columns. They are also
invariant under signed permutations of the full matrices.
-/

namespace Archive27.Contrast.Corner
open Matrix
open Exact (Sq Signs gram PM)

variable {Y Z : Sq 27} {o p : Bool}

theorem Equivalent.code_eq (q : Equivalent Y Z) : code Y = code Z := by
  obtain ⟨r,s,eq⟩ := q
  let e : Edge Y ≃ Edge Z := Equiv.subtypeEquiv (Equiv.prodCongr r s) (by
    rintro ⟨i,j⟩
    change Y i j = -1 ↔ Z (r i) (s j) = -1
    rw [eq])
  have h (a f : Edge Y) (b : Bool) :
      project b a = project b f ↔ project b (e a) = project b (e f) := by
    cases b
    · exact s.injective.eq_iff.symm
    · exact r.injective.eq_iff.symm
  have v (a : Edge Y) (b : Bool) : valency b a = valency b (e a) := by
    rw [valency,valency,← fibre_card,← fibre_card]
    exact Fintype.card_congr (Equiv.subtypeEquiv e (fun f => h f a b))
  have col (a : Edge Y) : color a = color (e a) := by
    simp only [color,v]
  have count (c : Fin 3) : amount Y c = amount Z c :=
    Fintype.card_congr (Equiv.subtypeEquiv e (fun a => by rw [col a]))
  simp only [code,count]

theorem equivalent_iff (m : Model Y o) (n : Model Z p) :
    Equivalent Y Z ↔ code Y = code Z :=
  ⟨Equivalent.code_eq,same_code m n⟩

abbrev Index := Fin 27

def SignedEquivalent (Y Z : Sq 27) : Prop :=
  ∃ (r s : Equiv.Perm Index) (a b : Index → ℤ), (∀ i, PM (a i)) ∧ (∀ j, PM (b j)) ∧
    ∀ i j, Y i j = a i * b j * Z (r i) (s j)

private theorem weight : ∀ i : Index, ∑ j, |winner i j| = if 21 ≤ i.val then 63 else 65 := by
  decide +kernel

private theorem fixed {a b : Index → ℤ} {r s : Equiv.Perm Index}
    (m : gram Y = winner) (n : gram Z = winner)
    (ha : ∀ i, PM (a i)) (hb : ∀ i, PM (b i))
    (eq : ∀ i j, Y i j = a i * b j * Z (r i) (s j)) :
    (∀ i, a i = a 0) ∧ (∀ i, 21 ≤ i.val ↔ 21 ≤ (r i).val) := by
  have g (i j : Index) : winner i j = (a i * a j) * winner (r i) (r j) := by
    calc
      _ = ∑ k, Y i k * Y j k := by rw [← m,Exact.gram_entry]
      _ = ∑ k, (a i * a j) * (Z (r i) (s k) * Z (r j) (s k)) := by
        apply Finset.sum_congr rfl
        intro k _
        rw [eq,eq]
        rcases hb k with t|t <;> rw [t] <;> ring
      _ = _ := by
        rw [← Finset.mul_sum,← n,Exact.gram_entry]
        exact congrArg ((a i * a j) * ·) (Equiv.sum_comp s (fun k => Z (r i) k * Z (r j) k))
  have c (i : Index) : a i = a 0 := by
    have t := g i 0
    rcases ha i with x|x <;> rcases ha 0 with y|y <;> rw [x,y] at t ⊢
    all_goals simp only [winner,Matrix.of_apply] at t; split_ifs at t <;> norm_num at t
  refine ⟨c,?_⟩
  intro i
  have t : ∑ j, |winner i j| = ∑ j, |winner (r i) j| := by
    rw [← Equiv.sum_comp r (fun j => |winner (r i) j|)]
    apply Finset.sum_congr rfl
    intro j _
    rw [g i j,c i,c j]
    rcases ha 0 with u|u <;> simp [u]
  rw [weight,weight] at t
  split_ifs at t <;> omega

private theorem corner_sum (Y : Sq 27) :
    cornerSum Y = ∑ j, ∑ i, (small i * Y i j) * small j := by
  simp only [cornerSum,colSum,Matrix.mul_apply,Finset.sum_mul,E,Matrix.of_apply]

private theorem positive (m : Model Y o) : 0 < cornerSum Y := by
  have h := m.small_corner
  have t := corner_count m.signs
  omega

theorem rigid (m : Model Y o) (n : Model Z p) (q : SignedEquivalent Y Z) :
    ∃ r s : Equiv.Perm Index, (∀ i, 21 ≤ i.val ↔ 21 ≤ (r i).val) ∧
      (∀ j, 21 ≤ j.val ↔ 21 ≤ (s j).val) ∧ ∀ i j, Y i j = Z (r i) (s j) := by
  obtain ⟨r,s,a,b,ha,hb,eq⟩ := q
  obtain ⟨ac,ar⟩ := fixed m.rows n.rows ha hb eq
  obtain ⟨bc,bs⟩ := fixed (r:=s) (s:=r) m.cols n.cols hb ha
    (fun i j => by rw [Matrix.transpose_apply,Matrix.transpose_apply,eq,mul_comm (b i)])
  have t : cornerSum Y = a 0 * b 0 * cornerSum Z := by
    rw [corner_sum,corner_sum,← Equiv.sum_comp s (fun j => ∑ i, (small i * Z i j) * small j),
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Equiv.sum_comp r (fun i => (small i * Z i (s j)) * small (s j)),Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [eq,ac,bc]
    simp only [small,ar i,bs j]
    ring
  have e : a 0 * b 0 = 1 := by
    have g := positive m
    have f := positive n
    rcases ha 0 with u|u <;> rcases hb 0 with w|w <;> rw [u,w] at t ⊢ <;>
      norm_num at t ⊢ <;> omega
  exact ⟨r,s,ar,bs,fun i j => by rw [eq,ac,bc,e,one_mul]⟩

theorem of_signed (m : Model Y o) (n : Model Z p) (q : SignedEquivalent Y Z) :
    Equivalent Y Z := by
  obtain ⟨r,s,ar,bs,e⟩ := rigid m n q
  exact ⟨Equiv.subtypeEquiv r ar,Equiv.subtypeEquiv s bs,fun i j => e i j⟩

theorem signed_invariant (m : Model Y o) (n : Model Z p) (q : SignedEquivalent Y Z) :
    code Y = code Z := (of_signed m n q).code_eq

#print axioms rigid
#print axioms equivalent_iff
#print axioms signed_invariant

end Archive27.Contrast.Corner
