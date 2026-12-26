import Order27.PairTest
import Order27.DuoSize
import Order27.DuoCode
import Order27.Bindings
import Archive27.Matrix

/-! # Binding a two-point label directly to a sign-Gram exclusion -/
namespace Order27.PairBound
open Matrix
open Extensions (Orbit Ordinary)
open Tri (Label)
open Four (readColumn)

def Excluded (k : Label) :=
  ∀ x y : Fin k.1.sum → ℚ, Ordinary x → Ordinary y →
    Four.digits k.1 (Duo.code x y) = k.2.1 →
    ∀ {X : Exact.Sq 27}, Exact.Signs X →
      ¬ Orbit (liftQ (Exact.gram X)) (pair (model 6 k.1) x y 27 (Duo.edge k.2.2))

def flatten {L : List ℕ} (size : L.sum = 25) : Fin 27 ≃ Fin L.sum ⊕ Fin 2 :=
  (finCongr (show 27 = L.sum + 2 by omega)).trans finSumFinEquiv.symm

theorem bind (k : Label) (row : Archive27.Row) (a b : List ℤ)
    (size : k.1.sum = 25) (ok : row.ok = true)
    (ax : Ordinary (readColumn k.1 a)) (by' : Ordinary (readColumn k.1 b))
    (counts : Four.digits k.1 (Duo.code (readColumn k.1 a) (readColumn k.1 b)) = k.2.1)
    (equal : ∀ t : Fin 27 × Fin 27,
      pair (model 6 k.1) (readColumn k.1 a) (readColumn k.1 b) 27 (Duo.edge k.2.2)
        (flatten size t.1) (flatten size t.2) = liftQ row.G t.1 t.2) :
    Excluded k := by
  intro x y hx hy e X s o
  have v := o.trans (Duo.same_code hx hy ax by' _ (e.trans counts.symm))
  have u : Orbit (liftQ (Exact.gram X)) (liftQ row.G) := by
    apply v.trans
    refine ⟨flatten size,?_⟩
    ext i j
    exact equal (i,j)
  obtain ⟨Y,hy,eq⟩ := Four.exact_sign_orbit s u
  exact row.exclude ok hy eq

end Order27.PairBound
