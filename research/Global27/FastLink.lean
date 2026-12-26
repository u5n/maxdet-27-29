import Global27.Stream

/-! # Direct comparison of six-bit cells in a permuted extension -/
namespace Global27.Packed
open Archive27 (lane)

def Box.added (p : Box) (a i j : ℕ) :=
  if i=p.r then (if j=p.r then 59 else lane 6 a j)
  else if j=p.r then lane 6 a i else lane 6 p.small (i*p.r+j)

def Link.fast (p : Box) (u : Link) :=
  (ordered u.order (fun a b => decide (a ≤ b)) == List.range (p.r+1)) &&
  all (p.r+1) fun i => all (p.r+1) fun j =>
    p.added u.code (u.order[i]?.getD 0) (u.order[j]?.getD 0) ==
      lane 6 u.target (i*(p.r+1)+j)

def Page.fast (r : ℕ) (q : Page) :=
  q.box.r == r && q.box.ready && q.box.lowOK q.lo &&
    q.links.all (Link.fast q.box) &&
    (q.box.call q.lo.toNat).all (fun x => (q.links.map Link.code).contains x)

def fastCheck (r : ℕ) (V : List Page) (A B : List ℕ) :=
  V.map Page.source == A && V.flatMap Page.out == B && V.all (Page.fast r)

variable {r i j : ℕ} {a : ℕ} {p : Box} {u : Link} {q : Page}
    {A B : List ℕ} {V : List Page}

theorem firstCell (hi : i < p.r+1) (hj : j < p.r+1) :
    (p.added a i j : ℤ)-32 = cell (new p.g p.r (Box.v a)) i j := by
  rw [new,cell_block _ hi hj,Box.added,attach]
  split
  · split
    · norm_num
    rfl
  · split
    · rfl
    rw [p.get (by omega : i < p.r) (by omega : j < p.r),
      Box.col,Box.v,Box.row,Archive27.lane_nested (by omega : j < p.r)]

theorem keyBound {o : List ℕ} (h : o.Perm (List.range r)) (hi : i < r) :
    o[i]?.getD 0 < r := by
  have len : o.length=r := h.length_eq.trans List.length_range
  rw [List.getElem?_eq_getElem (by omega : i < o.length)]
  exact List.mem_range.mp (h.mem_iff.mp (List.getElem_mem _))

theorem blockEq {m n : ℕ → Vec} (h : ∀ i < r, ∀ j < r, m i j=n i j) :
    block r m=block r n := by
  apply List.map_congr_left
  intro i hi
  exact List.map_congr_left (fun j hj => h i (List.mem_range.mp hi) j (List.mem_range.mp hj))

theorem fastLink (h : Link.fast p u=true) : Link.check p u=true := by
  simp only [Link.fast,Bool.and_eq_true,beq_iff_eq,all_true] at h
  rw [Link.check,Bool.and_eq_true,beq_iff_eq,beq_iff_eq]
  refine ⟨h.1,?_⟩
  have perm : u.order.Perm (List.range (p.r+1)) := by
    rw [←h.1]
    exact (ordered_perm _ _).symm
  rw [permute,unpack]
  apply blockEq
  intro i hi j hj
  rw [←firstCell (keyBound perm hi) (keyBound perm hj),h.2 i hi j hj,Box.v,
    Archive27.lane_nested hj]

theorem fastPage (h : Page.fast r q=true) : Page.stream r q=true := by
  simp only [Page.fast,Bool.and_eq_true,List.all_eq_true] at h
  simp only [Page.stream,Bool.and_eq_true,List.all_eq_true]
  exact ⟨⟨h.1.1,fun l m => fastLink (h.1.2 l m)⟩,h.2⟩

theorem fastPass (h : fastCheck r V A B=true) : Transfer r A B := by
  apply stream (V:=V)
  simp only [fastCheck,Bool.and_eq_true,List.all_eq_true] at h
  simp only [streamCheck,Bool.and_eq_true,List.all_eq_true]
  exact ⟨h.1,fun q m => fastPage (h.2 q m)⟩

end Global27.Packed
