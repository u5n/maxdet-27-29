import Order27.Orbit

/-! # Simultaneous alignment of three columns on disjoint blocks -/
namespace Order27.Tri
open Matrix
open Extensions (Ordinary count count_empty block_equiv head tail digits)
variable {r : ℕ} {L : List ℕ}

def Sparse : List ℕ → (Fin 3 → List ℕ) → Prop
  | [],_ => True
  | _::R,f => (∃ i, ∀ j, j ≠ i → (f j).head? = some 0) ∧
      Sparse R (fun i => (f i).tail)

theorem sparse_block {x y : Fin 3 → Fin r → ℚ}
    (hx : ∀ i, Ordinary (x i)) (hy : ∀ i, Ordinary (y i))
    (eq : ∀ i, count (x i) = count (y i))
    (sp : ∃ i, ∀ j, j ≠ i → count (y j) = 0) :
    ∃ e : Equiv.Perm (Fin r), ∀ i, (x i) ∘ e = y i := by
  obtain ⟨i,z⟩ := sp
  obtain ⟨a,ea⟩ := block_equiv (hx i) (hy i) (eq i)
  refine ⟨a,fun j => ?_⟩
  by_cases h : j = i
  · exact h.symm ▸ ea
  funext k
  exact (count_empty (hx j) ((eq j).trans (z j h)) (a k)).trans
    (count_empty (hy j) (z j h) k).symm

theorem sparse_equiv {x y : Fin 3 → Fin L.sum → ℚ}
    (hx : ∀ i, Ordinary (x i)) (hy : ∀ i, Ordinary (y i))
    (eq : ∀ i, digits L (x i) = digits L (y i))
    (sp : Sparse L (fun i => digits L (y i))) :
    ∃ e : Equiv.Perm (Fin L.sum), (packed 6 L).submatrix e e = packed 6 L ∧
      ∀ i, (x i) ∘ e = y i := by
  induction L with
  | nil => exact ⟨Equiv.refl _,rfl,fun _ => funext (fun i => Fin.elim0 i)⟩
  | cons r L ih =>
    simp only [digits,List.cons.injEq] at eq
    rw [Sparse] at sp
    simp only [digits,List.head?_cons,Option.some.injEq,List.tail_cons] at sp
    obtain ⟨a,ea⟩ := sparse_block (fun i => (hx i).head)
      (fun i => (hy i).head) (fun i => (eq i).1) sp.1
    obtain ⟨b,hb,eb⟩ := ih (fun i => (hx i).tail)
      (fun i => (hy i).tail) (fun i => (eq i).2) sp.2
    let d := divide r L
    let s := Equiv.sumCongr a b
    let e := d.trans (s.trans d.symm)
    have main : (join (dense 6 (Fin r)) (packed 6 L)).submatrix s s =
        join (dense 6 (Fin r)) (packed 6 L) := by
      change (fromBlocks (dense 6 _) 0 0 (packed 6 L)).submatrix (Sum.map a b) (Sum.map a b) = _
      rw [fromBlocks_submatrix_sumMap,dense_reindex,hb]
      rfl
    refine ⟨e,?_,?_⟩
    · ext i j
      have eq := congrArg (fun M => M (d i) (d j)) main
      simp only [packed,submatrix_apply,e,Equiv.trans_apply,d,Equiv.apply_symm_apply]
      exact eq
    · intro j
      funext i
      obtain ⟨i,rfl⟩ := d.symm.surjective i
      simp only [Function.comp_apply,e,Equiv.trans_apply,Equiv.apply_symm_apply]
      rcases i with i|i
      · exact congrFun (ea j) i
      · exact congrFun (eb j) i

end Order27.Tri
