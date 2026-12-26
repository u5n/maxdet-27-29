import Order27.DuoDepth
import Order27.DuoSize
import Order27.DuoTable

/-! # Certificates for the two-point labels

Seventeen labels have a concrete vertex deletion and a coloring of
the remaining points. Two labels are the same extremizer, with the
two new vertices in opposite orders.
-/
namespace Order27.Duo
open Matrix
open Extensions (Ordinary Orbit)
open Four (OneDeletion readColumn)

def shape := [5,5,5,4,3,3]

def west (i : Fin shape.sum) : ℚ := if i.val = 19 ∨ i.val = 20 then 3 else -1
def east (i : Fin shape.sum) : ℚ := if i.val = 22 ∨ i.val = 23 then 3 else -1

/-- Two distinct four-cliques, each missing one edge, along with
three complete five-cliques and one complete four-clique. -/
def defect2 := pair (model 6 shape) west east 27 (-1)

def Good (k : Key) :=
  ∀ x y : Fin k.1.sum → ℚ, Ordinary x → Ordinary y →
    Four.digits k.1 (code x y) = k.2.1 →
    OneDeletion (pair (model 6 k.1) x y 27 (edge k.2.2)) ∨
    Orbit (pair (model 6 k.1) x y 27 (edge k.2.2)) defect2

variable {ι : Type}

theorem colored {G : Mat ι} (v : ι) (group : ι → ℕ)
    (h : ∀ i j, i ≠ v → j ≠ v → i ≠ j →
      G i j = if group i = group j then 3 else -1) : OneDeletion G := by
  refine ⟨v,?_,?_⟩
  · intro i j ne
    change G i j = -1 ∨ G i j = 3
    rw [h i j i.property j.property (Subtype.val_injective.ne ne)]
    split
    · exact .inr rfl
    · exact .inl rfl
  · intro i j ne e k ki kj
    change G i j = 3 at e
    rw [h i j i.property j.property (Subtype.val_injective.ne ne)] at e
    have same : group i = group j := by
      by_contra bad
      rw [ite_eq_right bad] at e
      norm_num at e
    change G k i = G k j
    rw [h k i k.property i.property (Subtype.val_injective.ne ki),
      h k j k.property j.property (Subtype.val_injective.ne kj),same]

def vertex (L : List ℕ) (drop : ℕ) : Fin L.sum ⊕ Fin 2 :=
  if h : drop < L.sum then .inl ⟨drop,h⟩ else .inr 0

def coloring (L : List ℕ) (g : List ℕ) : Fin L.sum ⊕ Fin 2 → ℕ
  | .inl i => g[i.val]?.getD 0
  | .inr i => g[L.sum+i.val]?.getD 0

theorem verify (k : Key) (w v : List ℤ) (drop : ℕ) (colors : List ℕ)
    (a : Ordinary (readColumn k.1 w)) (b : Ordinary (readColumn k.1 v))
    (eq : Four.digits k.1 (code (readColumn k.1 w) (readColumn k.1 v)) = k.2.1)
    (g : ∀ i j : Fin (k.1.sum+2),
      let u := (@finSumFinEquiv k.1.sum 2).symm i
      let t := (@finSumFinEquiv k.1.sum 2).symm j
      u ≠ vertex k.1 drop → t ≠ vertex k.1 drop → u ≠ t →
      pair (model 6 k.1) (readColumn k.1 w) (readColumn k.1 v) 27 (edge k.2.2) u t =
        if coloring k.1 colors u = coloring k.1 colors t then 3 else -1) : Good k := by
  intro x y hx hy d
  have o := same_code hx hy a b (edge k.2.2) (d.trans eq.symm)
  left
  apply transport o.symm
  apply colored (vertex k.1 drop) (coloring k.1 colors)
  intro i j
  obtain ⟨i,rfl⟩ := (@finSumFinEquiv k.1.sum 2).symm.surjective i
  obtain ⟨j,rfl⟩ := (@finSumFinEquiv k.1.sum 2).symm.surjective j
  exact g i j

set_option maxHeartbeats 10000000
set_option maxRecDepth 20000

theorem west_ok : Ordinary west := by unfold Ordinary;decide +kernel
theorem east_ok : Ordinary east := by unfold Ordinary;decide +kernel

theorem direct : Good duo05 := by
  intro x y a b e
  right
  exact same_code (L:=shape) a b west_ok east_ok (-1)
    (e.trans (by decide +kernel))

theorem swapped : Good duo04 := by
  intro x y a b e
  right
  exact (same_code (L:=shape) a b east_ok west_ok (-1)
    (e.trans (by decide +kernel))).trans (pair_swap _ _ _ _)

end Order27.Duo
