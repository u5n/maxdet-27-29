import Cover.Chain
import Panel26.Result

/-!
# Large terminal families with a common exceptional vertex

Deleting the centre leaves 26 rows pairwise at inner product one.
Use the pre-existing determinant theorem on the full sign matrix.
-/
namespace Upper29.Cover.Ends
open Exact

def star (g : Raw) (k : Fin 27) : Bool :=
  every 27 fun j => (j==k.val) || (g.col j).all fun a => a.1==k.val

private theorem zero {v : Sparse} {i k : ℕ} (diff : i≠k)
    (ok : v.all (fun a => a.1==k) = true) : value v i = 0 := by
  unfold value
  induction v with
  | nil => rfl
  | cons a t ih =>
    obtain ⟨e,h⟩ := Bool.and_eq_true_iff.mp ok
    have u : a.1=k := beq_iff_eq.mp e
    rw [applySparse,ih h,u,ite_eq_right diff,mul_zero,add_zero]

theorem star.closed {s : Sheet} {l : ℕ} (k : Fin 27)
    (ok : star s.g k = true) : Closed (l,s) := by
  rintro X p ⟨_,R,i,j,_,win⟩
  obtain ⟨ch⟩ := win.2.2.2.2.2.2.2
  let T := R.erase (ch.w k)
  have size : T.card = 26 := by
    rw [show T=R.erase (ch.w k) from rfl,Finset.card_erase_of_mem (ch.place.mem k),
      ch.place.card,Fintype.card_fin]
  have panel : DoublePanel.Panel X T := by
    intro a ha b hb hne
    obtain ⟨na,ha'⟩ := Finset.mem_erase.mp ha
    obtain ⟨nb,hb'⟩ := Finset.mem_erase.mp hb
    obtain ⟨x,rfl⟩ := (ch.place.range a).mp ha'
    obtain ⟨y,rfl⟩ := (ch.place.range b).mp hb'
    have dx : x.val≠k.val := fun h => na (congrArg ch.w (Fin.ext h))
    have dy : y.val≠k.val := fun h => nb (congrArg ch.w (Fin.ext h))
    have ne : x.val≠y.val := fun h => hne (congrArg ch.w (Fin.ext h))
    have done := (Bool.or_eq_true_iff.mp (every_iff.mp ok y.val y.isLt)).resolve_left
      (fun h => dy (beq_iff_eq.mp h))
    change |gram X (ch.w x) (ch.w y)| = 1
    rw [ch.place.cell]
    simp only [Raw.mat,Matrix.of_apply,Raw.cell,zero dx done,ite_eq_right ne,mul_zero,add_zero,abs_one]
  have u := Panel26.at_most p.signs p.strict.le (Or.inl panel)
  omega

end Upper29.Cover.Ends
