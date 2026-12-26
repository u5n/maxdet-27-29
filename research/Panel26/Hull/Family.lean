import Panel26.Basic
import Panel26.Hull.Profiles

namespace Panel26.Hull

/-- The multisets of triples agree up to independent column reversals. -/
def Profile (P Q R : Row) (L : List Cell) : Prop :=
  ∀ f : ℤ → ℤ → ℤ → ℤ, (∀ a b c, f (-a) (-b) (-c) = f a b c) →
    (∑ i, f (P i) (Q i) (R i)) = total f L

end Panel26.Hull
