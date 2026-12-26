import Cover.Census
import Cover.Warrant

/-!
# The remaining tasks have explicit finite address sets

Membership of a proposed address in one of these sets still leaves the
relative ordering and last matrix entry to be verified. The Boolean tail
includes all these checks, not just the square test on the two rays.
-/
namespace Upper29.Cover.Ends.Fast
open Exact Matrix

variable {p : Packet} {s : Sheet} {k n h m : ℕ} {r : Register} {D : ℕ}
    {X : Sq 29} {R : Set29} {i j : I} {list : List Block} {a : Block}

noncomputable def addresses (k : ℕ) : List Block → List (ℕ × ℕ)
  | [] => []
  | z::xs => ((List.range (width z)).map fun t => (k,lower z+t)) ++ addresses (k+1) xs

theorem addresses_length (k : ℕ) (list : List Block) :
    (addresses k list).length = area list := by
  induction list generalizing k with
  | nil => rfl
  | cons z xs ih => simp only [addresses,List.length_append,List.length_map,List.length_range,area,ih]

theorem prepared_at (ok : prepared r D k list = true) (q : list[n]? = some a) :
    bounded r D (k+n) a = true := by
  induction list generalizing n k with
  | nil => simp at q
  | cons z xs ih =>
    obtain ⟨hz,more⟩ := Bool.and_eq_true_iff.mp ok
    cases n with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at q
      rwa [← q,Nat.add_zero]
    | succ n =>
      rw [show k+(n+1)=k+1+n by omega]
      exact ih more (by simpa using q)

theorem addresses_mem (k : ℕ) (q : list[n]? = some a)
    (lo : lower a ≤ m) (hi : m < lower a+width a) :
    (k+n,m) ∈ addresses k list := by
  induction list generalizing n k with
  | nil => simp at q
  | cons z xs ih =>
    rw [addresses,List.mem_append]
    cases n with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at q
      subst z
      exact Or.inl (List.mem_map.mpr ⟨m-lower a,List.mem_range.mpr (by omega),
        Prod.ext (by simp) (Nat.add_sub_of_le lo)⟩)
    | succ n =>
      rw [show k+(n+1)=k+1+n by omega]
      exact Or.inr (ih (k+1) (by simpa using q))

theorem Packet.head_of_census (ok : p.census s n h m = true) : p.head s = true := by
  simp only [Packet.census,Bool.and_eq_true] at ok
  exact ok.1.1.1.1

theorem Packet.close (auth : Cleared pool) (pre : p.head s = true) (endp : p.tail s = true) :
    Closed (k,s) := by
  apply warrant_correct (a:=p.trim) (list:=p.rows) auth
  simp only [warrant,Packet.rows,List.length_map,Bool.and_eq_true]
  exact ⟨Bool.and_eq_true_iff.mp pre,endp⟩

theorem Packet.locate (ok : p.census s n h m = true)
    (win : Window (p.trim.next s) (gram X) R i j)
    (e : (s.page.D.toNat:ℤ) = vol (gram X) R)
    (ch : Chart (p.trim.next s) (gram X) R i j) :
    (ch.k,ch.l) ∈ addresses 0 p.blocks := by
  simp only [Packet.census,Packet.head,bounds,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨_,ord,en⟩,all⟩,_⟩,_⟩,_⟩ := ok
  obtain ⟨le,lt⟩ := ch.order win e
  have rank := enough_bound ord en ch.leftBound (lt.trans_le (Nat.mul_le_mul_left _ le))
  let z := p.blocks[ch.k]
  have pos : p.blocks[ch.k]? = some z := List.getElem?_eq_getElem rank
  have check := prepared_at all pos
  rw [zero_add] at check
  simp only [bounded,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at check
  obtain ⟨⟨start,before⟩,after⟩ := check
  have left : ch.k < p.trim.reg.size := ch.leftBound
  have right : ch.l < p.trim.reg.size := ch.rightBound
  change p.trim.reg.val ch.l ≤ p.trim.reg.val ch.k at le
  change goal.toNat*s.page.D.toNat < p.trim.reg.val ch.k*p.trim.reg.val ch.l at lt
  change sorted p.trim.reg = true at ord
  have lo : lower z ≤ ch.l := by
    by_contra! no
    exact (before.resolve_left (by omega)).not_ge
      ((sorted_mono ord (show ch.l ≤ lower z-1 by omega) (by omega)).trans le)
  have hi : ch.l < lower z+width z := by
    by_contra! no
    exact lt.not_ge ((Nat.mul_le_mul_left _ (sorted_mono ord no right)).trans
      (after.resolve_left (by omega)))
  simpa only [zero_add] using addresses_mem 0 pos lo hi

end Upper29.Cover.Ends.Fast
