import Cover.Relative
import Cover.Change

/-!
# Assemble an exact full matrix from the two final rows

Truncate extraneous sparse coordinates before appending. This allows
arbitrary representatives of a placed matrix, including ones with
nonzero data beyond its displayed principal minor.
-/
namespace Upper29.Cover.Ends
open Exact Matrix Sprint
variable {g : Raw} {G : Sq 29} {R : Set29} {s : Sheet}
    {i j : I} {r d : ℕ} {f : Fin r → I} {b : Input}

private theorem end_value (v : Sparse) (i r : ℕ) (t : ℤ) :
    value (joinEnd v r t) i = value v i + if i=r then t else 0 := by
  by_cases ht : t=0
  · simp [joinEnd,ht]
  simp only [joinEnd,beq_iff_eq,ht,ite_false,value]
  induction v with
  | nil =>
    by_cases h : i=r <;> simp [applySparse,h]
  | cons a v ih =>
    rw [List.cons_append,applySparse,ih,applySparse,add_assoc]

private theorem vec_value (b : Input) (r i : ℕ) :
    value (vector b r) i = if i<r then b i else 0 := by
  induction r with
  | zero => simp [vector,value,applySparse]
  | succ r ih =>
    rw [vector,end_value,ih]
    by_cases h : i=r
    · subst i;simp
    split_ifs <;> omega

private theorem trunc_value (v : Sparse) (r i : ℕ) :
    value (v.filter fun p => decide (p.1 < r)) i = if i<r then value v i else 0 := by
  unfold value
  induction v with
  | nil => simp [applySparse]
  | cons a v ih =>
    obtain ⟨k,t⟩ := a
    by_cases e : i=k
    · subst k
      by_cases h : i<r <;> simp [h,applySparse,ih]
    by_cases h : k<r <;> simp [h,e,applySparse,ih]

private theorem first_col (g : Raw) (b : Input) (a : Fin r) :
    (addPoint g b r).col a = joinEnd
      ((g.col a).filter (fun p => decide (p.1 < r))) r (b a) := by
  simp [Raw.col,addPoint,a.isLt]

private theorem final_col (g : Raw) (b : Input) (r : ℕ) :
    (addPoint g b r).col r = vector b r := by
  simp [Raw.col,addPoint]

theorem add_placed (h : Place G R (g.mat r) f) (c : Candidate G d)
    (fresh : j ∉ R) (right : row G f j = values b r) :
    Place G (insert j R) ((addPoint g b r).mat (r+1)) (append f j) := by
  refine ⟨append_inj h fresh,append_range h j,?_⟩
  intro a u
  induction a using Fin.lastCases <;> induction u using Fin.lastCases <;>
    simp only [append_old,append_last,Raw.mat,Matrix.of_apply,Raw.cell,Fin.val_castSucc,
      Fin.val_last]
  · rw [final_col,vec_value,c.diag];simp
  · rename_i k
    have sym : G j (f k) = G (f k) j := congrArg (fun M : Sq 29 => M (f k) j) c.sym
    rw [sym,show G (f k) j=1+4*b k from congrFun right k,first_col,end_value,trunc_value]
    simp [k.isLt.ne']
  · rename_i a
    rw [show G (f a) j=1+4*b a from congrFun right a,final_col,vec_value]
    simp [a.isLt,a.isLt.ne]
  rename_i a u
  rw [h.cell,first_col,end_value,trunc_value]
  simp [a.isLt,a.isLt.ne,Raw.mat,Raw.cell]

theorem Chart.joined (ch : Chart s G R i j) (c : Candidate G d)
    (w : Window s G R i j) :
    Place G Finset.univ
      ((Ends.joined s.g (s.reg.word ch.k) (tag (placed ch.π ch.y) 27) (letter (G i j))).mat 29)
      (append (append ch.w i) j) := by
  rw [ch.wordX,Ends.joined,← w.2.2.2.1,Finset.insert_comm]
  have px : row G ch.w i = values (dev (tag ch.x 27)) 27 := by
    rw [ch.rowX]
    funext k
    rw [values,values,decode_entry ch.first k.isLt]
  refine add_placed (add_placed ch.place c w.2.1 px) c
    (by simp [w.1.symm,w.2.2.1]) ?_
  funext k
  induction k using Fin.lastCases
  · simp only [row,append_last,values,Fin.val_last,secondRow,ite_true]
    exact (encode c i j w.1).2.2.symm
  rename_i k
  simp only [row,append_old,values,Fin.val_castSucc,secondRow,ite_eq_right k.isLt.ne]
  rw [decode_entry (placed_cap ch.second ch.π) k.isLt,placed_eq]
  exact congrFun ch.rowY k

end Upper29.Cover.Ends
