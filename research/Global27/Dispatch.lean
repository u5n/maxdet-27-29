import Global27.Explore
import Global27.Path

/-! # Checking the permutation supplied for each outgoing label -/
namespace Global27.Packed
open Exact Matrix

def unpack (r x : ℕ) : Block :=
  block r fun i => Box.v (Archive27.lane (6*r) x i)

structure Link where
  code : ℕ
  target : ℕ
  order : List ℕ

def Link.check (p : Box) (u : Link) :=
  (ordered u.order (fun a b => decide (a ≤ b)) == List.range (p.r+1)) &&
    (permute (new p.g p.r (Box.v u.code)) (p.r+1) u.order == unpack (p.r+1) u.target)

structure Page where
  box : Box
  lo : ℤ
  links : List Link

def Page.source (q : Page) := q.box.small
def Page.out (q : Page) := q.links.map Link.target
def Page.check (r : ℕ) (q : Page) :=
  q.box.r == r && q.box.ready && q.box.lowOK q.lo &&
    q.links.all (Link.check q.box) &&
    (q.box.visit q.lo).all (fun x => (q.links.map Link.code).contains x)

variable {r d : ℕ} {q : Page} {p : Box} {u : Link} {G : Sq 27}
    {s : Set27} {j : I}

theorem linked (h : Link.check p u = true)
    {f : Fin (p.r+1) → I}
    (pos : Place G s (mat (new p.g p.r (Box.v u.code)) (p.r+1)) f) :
    ∃ w, Place G s (mat (unpack (p.r+1) u.target) (p.r+1)) w := by
  simp only [Link.check,Bool.and_eq_true,beq_iff_eq] at h
  have perm : u.order.Perm (List.range (p.r+1)) := by
    rw [←h.1]
    exact (ordered_perm _ _).symm
  rw [←h.2]
  obtain ⟨a,e⟩ := reordered perm (new p.g p.r (Box.v u.code))
  exact ⟨_,pos.rename a (fun i j => congrArg (fun A : Sq (p.r+1) => A i j) e)⟩

def Held (G : Sq 27) (s : Set27) (r : ℕ) (L : List ℕ) :=
  ∃ b ∈ L, ∃ f, Place G s (mat (unpack r b) r) f

theorem send (h : Page.check r q = true) (c : Candidate G d) (a : Sparse G)
    (gr : Greedy G s j)
    (test : cut * vol G s ^ (26-r) < vol G (insert j s) ^ (27-r))
    (rep : ∃ f, Place G s (mat (unpack r q.source) r) f) :
    Held G (insert j s) (r+1) q.out := by
  simp only [Page.check,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨rfl,ok⟩,low⟩,map⟩,every⟩ := h
  obtain ⟨f,pos⟩ := rep
  change Place G s (mat q.box.g q.box.r) f at pos
  obtain ⟨w,b,sort,_⟩ := pos.sorted c j j
  have good := b.good c
  let x := column G w j
  have band := b.band a gr.1
  have hit : Box.encode x q.box.r ∈ q.box.visit q.lo := by
    refine Box.hit ok good band sort (b.top c gr) low ?_ ?_ (b.free a gr.1)
    · rw [←b.det,b.value_col c gr.1]
      exact test
    rw [b.value_col c gr.1]
    exact vol_pos c.pd _
  have mem := List.all_eq_true.mp every _ hit
  obtain ⟨link,hl,code⟩ := List.mem_map.mp (List.contains_iff_mem.mp mem)
  refine ⟨_,List.mem_map.mpr ⟨link,hl,rfl⟩,?_⟩
  apply linked (List.all_eq_true.mp map _ hl)
  rw [code]
  refine b.extend c gr.1 ?_
  rw [←proj_col]
  exact funext fun k => Box.encoded band le_rfl k.isLt

end Global27.Packed
