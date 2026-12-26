import Cover.Schedule
import Global29.Local

/-!
# Restore relative placements of two individually sorted profiles

First minimize the index weight of the first extension, then that of
the second among placements with this first column fixed. Re-sort the
second profile independently using permutations confined to equal old
columns. The permutation relating the two tables is retained explicitly.
-/
namespace Upper29.Cover.Ends
open Exact Matrix Global29 Sprint

abbrev J := Fin 27

variable {s : Sheet} {g : Raw} {G X : Sq 29} {R : FSet} {i j : I}
    {w : J → I} {x y : Input} {d n : ℕ} {layer : Layer}

def Desc (g : Raw) (b : Input) := ∀ i k : J, i < k → g.col i=g.col k → b k ≤ b i

def Align (g : Raw) (x y : Input) (π : Equiv.Perm J) :=
  (∀ k, g.col (π k) = g.col k) ∧
    ∀ i k : J, i < k → g.col i=g.col k → x i=x k → y (π k) ≤ y (π i)

def Diminish (G : Sq 29) (g : Raw) (w : J → I) (j : I) :=
  ∀ a b : J, a < b → g.col a = g.col b → G (w b) j ≤ G (w a) j

theorem in_order (place : Place G R (g.mat 27) w) (c : Candidate G d)
    (new : j ∉ R) (order : Diminish G g w j) :
    ∃ x : Input, Page.Cap g x 27 ∧ Desc g x ∧ row G w j = values x 27 := by
  let b : Input := fun i => if hi : i < 27 then letter (G (w ⟨i,hi⟩) j) else 0
  have at_i (i : J) : b i = letter (G (w i) j) := by simp [b,i.isLt]
  have limit (i : J) := encode c (w i) j (fun e => new (e ▸ place.mem i))
  have down : Desc g b := by
    intro i k lt same
    rw [at_i,at_i]
    have u := order i k lt same
    unfold letter
    omega
  refine ⟨b,?_,down,?_⟩
  · intro i hi
    let k : J := ⟨i,hi⟩
    have bound : -7 ≤ b i ∧ b i ≤ 6 := by
      rw [show b i = _ from at_i k]
      exact ⟨(limit k).1,(limit k).2.1⟩
    exact ⟨bound.1,bound.2,fun pos same =>
      down ⟨i-1,by omega⟩ k (show i-1 < i by omega) same⟩
  funext i
  rw [values,at_i]
  exact (limit i).2.2.symm

set_option maxRecDepth 2500 in
theorem first_order (place : Place G R (g.mat 27) w) (c : Candidate G d) (i j : I) :
    ∃ u : J → I, Place G R (g.mat 27) u ∧ Diminish G g u i ∧
      ∀ a b : J, a < b → g.col a=g.col b → G (u a) i=G (u b) i →
        G (u b) j ≤ G (u a) j := by
  classical
  obtain ⟨v,old,ord⟩ := place.sorted c i
  let pool := Finset.univ.filter (fun u : J → I =>
    Place G R (g.mat 27) u ∧ ∀ a, G (u a) i=G (v a) i)
  obtain ⟨u,mem,least⟩ := Finset.exists_min_image pool (Upper29.weight G j)
    ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,old,fun _ => rfl⟩⟩
  obtain ⟨q,eq⟩ := (Finset.mem_filter.mp mem).2
  refine ⟨u,q,fun a b lt same => by rw [eq,eq];exact ord a b lt same,?_⟩
  intro a b lt same fixed
  have test := q.rename (Equiv.swap a b) (g.swap (q.sym c) a b same)
  have in_pool : u ∘ Equiv.swap a b ∈ pool := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,test,fun k => ?_⟩
    rw [Function.comp_apply,← eq k]
    by_cases x : k=a
    · simpa [x] using fixed.symm
    by_cases y : k=b
    · simpa [y] using fixed
    rw [Equiv.swap_apply_of_ne_of_ne x y]
  have le := least _ in_pool
  rw [weight_swap G j u a b lt.ne] at le
  by_contra! bad
  have p := mul_pos (sub_pos.mpr (show (a.val:ℤ)<b.val by exact_mod_cast lt))
    (sub_pos.mpr bad)
  linarith

theorem second_order (place : Place G R (g.mat 27) w) (c : Candidate G d) (j : I) :
    ∃ π : Equiv.Perm J, (∀ k, g.col (π k) = g.col k) ∧
      Place G R (g.mat 27) (w ∘ π) ∧ Diminish G g (w ∘ π) j := by
  classical
  let pool := Finset.univ.filter (fun π : Equiv.Perm J =>
    (∀ k, g.col (π k)=g.col k) ∧ Place G R (g.mat 27) (w ∘ π))
  obtain ⟨π,mem,least⟩ := Finset.exists_min_image pool
    (fun τ => Upper29.weight G j (w ∘ τ))
    ⟨Equiv.refl _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(fun _ => rfl),place⟩⟩
  obtain ⟨kept,q⟩ := (Finset.mem_filter.mp mem).2
  refine ⟨π,kept,q,?_⟩
  intro a b lt same
  have swap : ∀ i : J, g.col (Equiv.swap a b i) = g.col i := by
    intro i
    by_cases x : i=a
    · simpa [x] using same.symm
    by_cases y : i=b
    · simpa [y] using same
    rw [Equiv.swap_apply_of_ne_of_ne x y]
  have test := q.rename (Equiv.swap a b) (g.swap (q.sym c) a b same)
  have le := least ((Equiv.swap a b).trans π)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun i =>
      (kept (Equiv.swap a b i)).trans (swap i),test⟩)
  change Upper29.weight G j (w ∘ π) ≤
    Upper29.weight G j ((w ∘ π) ∘ Equiv.swap a b) at le
  rw [weight_swap G j (w ∘ π) a b lt.ne] at le
  by_contra! bad
  have p := mul_pos (sub_pos.mpr (show (a.val:ℤ)<b.val by exact_mod_cast lt))
    (sub_pos.mpr bad)
  linarith

theorem certified (ok : s.ok layer n = true) (c : Candidate (gram X) d)
    (place : Presented (gram X) R (layer.get n) w) :
    Certified s ∧ Place (gram X) R (s.g.mat 27) w := by
  simp only [Sheet.ok,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨small,key⟩,alg⟩,shape⟩,localOK⟩,run⟩ := ok
  exact ⟨⟨Page.verified alg,shape,Screen.safe localOK (Page.verified alg),run⟩,
    place.place c small key⟩

end Upper29.Cover.Ends
