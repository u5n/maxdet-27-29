import Six29.Partitions

/-!
Large partitions are split along a single edge. The alternate order
is used only for those partitions and requires the same input ranges.
-/
namespace Six29.Scalar

def tile (s : Shape) (z : Int) : Bool :=
  (rangeFor s s.a s.b s.c s.d s.e s.f).all fun x =>
  (rangeFor s s.a s.c s.b s.d s.e s.f).all fun y =>
  decide (s.b = s.c ∧ y < x) ||
  decide (D2 s x * D2_2 s y * diag s.d * diag s.e * diag s.f < diag s.a * target s) ||
    level3 s x y z

theorem tiles (s : Shape)
    (h : (rangeFor s s.b s.c s.a s.d s.e s.f).all (tile s) = true) :
    [s].all level1 = true := by
  rw [List.all_cons,List.all_nil,Bool.and_true,level1,Bool.or_eq_true]
  right
  apply List.all_eq_true.mpr
  intro x hx
  rw [level2,Bool.or_eq_true]
  right
  apply List.all_eq_true.mpr
  intro y hy
  rw [Bool.or_eq_true]
  by_cases bad : s.b = s.c ∧ y < x
  · left; rw [Bool.or_eq_true]; exact .inl (decide_eq_true bad)
  by_cases low : D2 s x * D2_2 s y * diag s.d * diag s.e * diag s.f < diag s.a * target s
  · left; rw [Bool.or_eq_true]; exact .inr (decide_eq_true low)
  right
  apply List.all_eq_true.mpr
  intro z hz
  have k := List.all_eq_true.mp h z hz
  unfold tile at k
  have t := List.all_eq_true.mp (List.all_eq_true.mp k x hx) y hy
  simp only [decide_eq_false bad,decide_eq_false low,Bool.false_or] at t
  exact t

end Six29.Scalar
