import Exact.Search

/-! Fraction-free principal determinants. The accumulator retains the mixed
minors, so the same transition verifies off-diagonal entries as well.
A singular pivot returns zero. A positive final result always equals the
requested determinant, with no nonsingularity assumption on the input. -/
namespace Exact.Tree
open Matrix
variable {n : ℕ} {G : Sq n} {s : SetN n} {p i j : Fin n}

theorem empty_mixed (G : Sq n) (i j) : mixed G ∅ i j = G i j := by
  let e : Unit ≃ (↥(∅ : SetN n) ⊕ Unit) :=
    (Equiv.emptySum (↥(∅ : SetN n)) Unit).symm
  unfold mixed fringe
  rw [← Matrix.det_submatrix_equiv_self e,Matrix.det_eq_elem_of_subsingleton _ ()]
  rfl

def shift (s : SetN n) (p : Fin n) : (s ⊕ Fin 2) → (↥(insert p s) ⊕ Unit)
  | .inl x => .inl ⟨x.val, Finset.mem_insert_of_mem x.property⟩
  | .inr k => if k = 0 then .inl ⟨p, Finset.mem_insert_self p s⟩ else .inr ()

theorem shift_bij (hp : p ∉ s) : Function.Bijective (shift s p) := by
  constructor
  · rintro (a|a) (b|b) eq
    · have h := Sum.inl.inj eq
      have h' : a.val = b.val := congrArg (fun x : ↥(insert p s) => x.val) h
      exact congrArg Sum.inl (Subtype.ext h')
    · fin_cases b
      · have h : a.val = p := congrArg (fun x : ↥(insert p s) => x.val) (Sum.inl.inj eq)
        exact (hp (h ▸ a.property)).elim
      · contradiction
    · fin_cases a
      · have h : b.val = p := congrArg (fun x : ↥(insert p s) => x.val) (Sum.inl.inj eq).symm
        exact (hp (h ▸ b.property)).elim
      · contradiction
    · fin_cases a <;> fin_cases b <;> first | rfl | contradiction
  · rintro (⟨x,h⟩|⟨⟩)
    · rcases Finset.mem_insert.mp h with e|m
      · subst x; exact ⟨.inr 0,rfl⟩
      · exact ⟨.inl ⟨x,m⟩,rfl⟩
    · exact ⟨.inr 1,rfl⟩

theorem fringe_push (G : Sq n) (hp : p ∉ s) (i j : Fin n) :
    fringe G s (duo p i) (duo p j) = mixed G (insert p s) i j := by
  let e := Equiv.ofBijective (shift s p) (shift_bij hp)
  unfold mixed fringe
  conv_rhs => rw [← Matrix.det_submatrix_equiv_self e]
  congr 1
  ext a b
  rcases a with a|a <;> rcases b with b|b <;>
    first | rfl | (fin_cases a <;> first | rfl | (fin_cases b <;> rfl)) | (fin_cases b <;> rfl)

theorem pivot_identity (hp : p ∉ s) (hd : 0 < vol G s) (i j : Fin n) :
    vol G s * mixed G (insert p s) i j =
      mixed G s p p * mixed G s i j - mixed G s i p * mixed G s p j := by
  rw [← fringe_push G hp]
  apply (Int.cast_injective (α := ℚ))
  simp only [Int.cast_mul, Int.cast_sub, one_border G s hd, border G s hd, det_fin_two,
    of_apply, duo, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Box the result to avoid eta expansion that rebuilds the table on every lookup. -/
structure Stored (n : ℕ) where
  value : Sq n
  width : ℕ

@[noinline] def keep (G : Sq n) : Stored n :=
  let rows := Array.ofFn fun i => Array.ofFn fun j => G i j
  ⟨Matrix.of fun i j => (rows[i.val]!)[j.val]!, n⟩

theorem keep_eq (G : Sq n) : (keep G).value = G := by
  ext i j
  simp [keep, getElem!_pos]

structure Acc (n : ℕ) where
  d : ℤ
  entries : Sq n

def advance (a : Acc n) (p : Fin n) : Acc n :=
  let z := a.entries
  ⟨z p p,(keep (Matrix.of fun i j => (z p p * z i j - z i p * z p j) / a.d)).value⟩

def Represents (G : Sq n) (s : SetN n) (a : Acc n) : Prop :=
  a.d = vol G s ∧ ∀ i j, a.entries i j = mixed G s i j

theorem start_acc (G : Sq n) : Represents G ∅ ⟨1,G⟩ :=
  ⟨(vol_empty G).symm, fun i j => (empty_mixed G i j).symm⟩

theorem advance_correct {a : Acc n} (ha : Represents G s a) (hp : p ∉ s)
    (pos : 0 < a.d) : Represents G (insert p s) (advance a p) := by
  rw [ha.1] at pos
  refine ⟨(ha.2 p p).trans (single_eq G s hp),fun i j => ?_⟩
  simp only [advance,keep_eq, of_apply,ha.1,ha.2,← pivot_identity hp pos]
  rw [mul_comm,Int.mul_ediv_cancel _ pos.ne']


def pivots (G : Sq n) : List (Fin n) → Acc n
  | [] => ⟨1,G⟩
  | p :: ps =>
    let a := pivots G ps
    if a.d ≤ 0 then ⟨0,G⟩ else advance a p

theorem pivots_safe {l : List (Fin n)} (h : l.Nodup) (pos : 0 < (pivots G l).d) :
    Represents G l.toFinset (pivots G l) := by
  induction l with
  | nil => exact start_acc G
  | cons p l ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp h
    simp only [pivots] at pos ⊢
    by_cases bad : (pivots G l).d ≤ 0
    · simp [bad] at pos
    · rw [ite_eq_right bad, List.toFinset_cons]
      exact advance_correct (ih nd (lt_of_not_ge bad)) (by simpa using fresh) (lt_of_not_ge bad)

def Regular (G : Sq n) (s : SetN n) := ∀ t ⊆ s, 0 < vol G t

theorem pivots_ok {l : List (Fin n)} (h : l.Nodup) (pos : Regular G l.toFinset) :
    Represents G l.toFinset (pivots G l) := by
  induction l with
  | nil => exact start_acc G
  | cons p l ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp h
    rw [List.toFinset_cons] at pos ⊢
    have sub := Finset.subset_insert p l.toFinset
    have h0 := ih nd (fun t ht => pos t (ht.trans sub))
    have d : 0 < (pivots G l).d := by rw [h0.1]; exact pos _ sub
    simp only [pivots,ite_eq_right (not_le_of_gt d)]
    exact advance_correct h0 (by simpa using fresh) d

def order (s : SetN n) := (List.finRange n).filter (fun i => decide (i ∈ s))

theorem order_nodup (s : SetN n) : (order s).Nodup :=
  (List.nodup_finRange n).filter _

@[simp] theorem order_set (s : SetN n) : (order s).toFinset = s := by
  ext i
  simp [order]

def principal (G : Sq n) (s : SetN n) := (pivots G (order s)).d

theorem principal_safe (h : 0 < principal G s) : principal G s = vol G s := by
  have h0 := (pivots_safe (G:=G) (order_nodup s) h).1
  rwa [order_set] at h0

theorem principal_ok (h : Regular G s) : principal G s = vol G s := by
  have h0 := (pivots_ok (G:=G) (order_nodup s) (by rwa [order_set])).1
  rwa [order_set] at h0

theorem principal_pd (h : G.PosDef) (s : SetN n) : principal G s = vol G s :=
  principal_ok (fun _ _ => vol_pos h _)
end Exact.Tree
