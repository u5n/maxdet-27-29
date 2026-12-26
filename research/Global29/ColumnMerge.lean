import Global29.ColumnKernel

/-! Subdivide an ordered cut sequence without reordering or skipping cuts. -/
namespace Global29.Column.Core

theorem combine {a : Core} {live : List Nat} {xs ys : List (Nat × Weight)}
    (p : a.prune live xs=true) (q : a.prune (dropList live xs) ys=true) :
    a.prune live (xs++ys)=true := by
  induction xs generalizing live with
  | nil => exact q
  | cons z xs ih =>
    obtain ⟨v,w⟩ := z
    rw [List.cons_append,prune,Bool.and_eq_true]
    rw [prune,Bool.and_eq_true] at p
    exact ⟨p.1,ih p.2 q⟩

end Global29.Column.Core
