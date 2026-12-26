import Cover.Restore
import Cover.Chart
import Mathlib.Data.List.FinRange

/-! Completeness of the relative-order enumeration. -/
namespace Upper29.Cover.Ends
open Sprint

variable {g : Raw} {x y : Input} {π : Equiv.Perm J} {halt : ℕ → Bool}
  {n i : ℕ}

theorem decode_digit (h : Page.Cap g y 27) (hi : i<27) :
    atDigit (tag y 27) i = Sprint.digit y i := by
  rw [atDigit,read h (by omega) le_rfl,show 27-1-(26-i)=i by omega]

theorem decode_entry (h : Page.Cap g y 27) (hi : i<27) :
    dev (tag y 27) i = y i := by
  rw [dev,decode_digit h hi,(digit_spec h hi).1,add_sub_cancel_right]

def placed (π : Equiv.Perm J) (y : Input) (k : ℕ) :=
  if h : k<27 then y (π ⟨k,h⟩) else 0

theorem placed_eq (y : Input) (π : Equiv.Perm J) (k : J) :
    placed π y k = y (π k) := by simp [placed,k.isLt]

def distinct : Raw := ⟨(List.range 27).map fun i => [(i,1)]⟩

theorem distinct_col (hi : i<27) : distinct.col i = [(i,1)] := by
  simp [Raw.col,distinct,hi]

theorem placed_cap (cy : Page.Cap g y 27) (π : Equiv.Perm J) :
    Page.Cap distinct (placed π y) 27 := by
  intro i hi
  have ⟨lo,up,_⟩ := cy _ (π ⟨i,hi⟩).isLt
  rw [placed,dite_eq_left hi]
  refine ⟨lo,up,?_⟩
  intro pos eq
  rw [distinct_col (by omega),distinct_col hi] at eq
  simp only [List.cons.injEq,Prod.mk.injEq] at eq
  omega

theorem token_perm (cy : Page.Cap g y 27) (a : Align g x y π) :
    ((List.range' 0 27).map (tile g (tag (placed π y) 27))).Perm
      ((List.range 27).map (tile g (tag y 27))) := by
  have first : List.range' 0 27=(List.finRange 27).map Fin.val := by decide +kernel
  have second : List.range 27=(List.finRange 27).map Fin.val := by decide +kernel
  let f (i : J) := tile g (tag y 27) i
  have e : tile g (tag (placed π y) 27) ∘ (Fin.val : J → ℕ) = f ∘ π := by
    funext i
    simp only [Function.comp_apply,f,tile,decode_digit (placed_cap cy π) i.isLt,
      decode_digit cy (π i).isLt,Sprint.digit,placed_eq,a.1]
  rw [first,second,List.map_map,List.map_map,e]
  simpa only [List.ofFn_eq_map,f,Function.comp_def] using π.ofFn_comp_perm f

theorem no_violation (cx : Page.Cap g x 27) (cy : Page.Cap g y 27)
    (a : Align g x y π) (hi : i<27) :
    violation g (tag x 27) i (tag (placed π y) i) (Sprint.digit (placed π y) i) ≠ true := by
  intro bad
  simp only [violation,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at bad
  obtain ⟨⟨⟨pos,eq⟩,same⟩,lt⟩ := bad
  have p : i-1<27 := by omega
  rw [decode_digit cx p,decode_digit cx hi] at same
  have ta := (digit_spec cx p).1
  have tb := (digit_spec cx hi).1
  have cmp : x (i-1) = x i := by omega
  have sy := a.2 ⟨i-1,p⟩ ⟨i,hi⟩ (by simp;omega) eq cmp
  have h := placed_cap cy π
  rw [read h pos hi.le,Nat.sub_zero] at lt
  have u := (digit_spec h p).1
  have v := (digit_spec h hi).1
  have low : placed π y i ≤ placed π y (i-1) := by
    rw [show placed π y i=_ from placed_eq y π ⟨i,hi⟩,
      show placed π y (i-1)=_ from placed_eq y π ⟨i-1,p⟩]
    exact sy
  omega

theorem placeBoth_ok (cx : Page.Cap g x 27) (cy : Page.Cap g y 27)
    (a : Align g x y π)
    (ok : placeBoth g (tag x 27) (tag y 27) halt = true) :
    halt (tag (placed π y) 27) = true := by
  let z := placed π y
  have recurs (n i : ℕ) (pool : List Tile) (size : i+n=27)
      (rem : ((List.range' i n).map (tile g (tag z 27))).Perm pool)
      (h : restore g (tag x 27) halt pool i (tag z i) n = true) : halt (tag z 27) = true := by
    induction n generalizing i pool with
    | zero =>
      rw [Nat.add_zero] at size
      rwa [restore,size] at h
    | succ n ih =>
      have small : i<27 := by omega
      have next : i+1+n=27 := by omega
      rw [List.range'_succ,List.map_cons,tile,decode_digit (placed_cap cy π) small] at rem
      obtain ⟨mem,tail⟩ := List.cons_perm_iff_perm_erase.mp rem
      have pick : Sprint.digit z i ∈ options pool (g.col i) := by
        apply List.mem_eraseDups.mpr
        exact List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨mem,by simp⟩,rfl⟩
      have spin := List.all_eq_true.mp (show (options pool (g.col i)).all _ = true from h) _ pick
      exact ih (i+1) _ next tail ((Bool.or_eq_true_iff.mp spin).resolve_left
        (no_violation cx cy a small))
  exact recurs 27 0 _ rfl (token_perm cy a) ok

end Upper29.Cover.Ends

