import Cover.Protocol

/-!
# An indexed list of remaining questions

A manifest contains completed jobs and open ones. Every remaining job
has had its trimming rules and outside-interval bounds checked. The
final Boolean reduction asks for the evaluation of the listed tails.
-/
namespace Upper29.Cover.Ends.Fast
open Exact Matrix

structure Task where
  index : ℕ
  sheet : Sheet
  packet : Packet

namespace Task

noncomputable def test (t : Task) : Bool := t.packet.tail t.sheet

noncomputable def pairs (t : Task) := addresses 0 t.packet.blocks

def work (t : Task) : Work := (t.index,t.sheet)

def possible (t : Task) (X : Sq 29) (uv : ℕ × ℕ) : Prop :=
  ∃ R i j, Maximum (gram X) R ∧
    (t.sheet.page.D.toNat:ℤ) = vol (gram X) R ∧
    Window (t.packet.trim.next t.sheet) (gram X) R i j ∧
    ∃ ch : Chart (t.packet.trim.next t.sheet) (gram X) R i j, (ch.k,ch.l) = uv

def failed (t : Task) (X : Sq 29) : Prop :=
  Inspect X t.work ∧ t.test ≠ true ∧ ∃ uv ∈ t.pairs, t.possible X uv

variable {p : Packet} {s : Sheet} {k n h m : ℕ} {X : Sq 29}

theorem forced (auth : Cleared pool) (ok : p.census s n h m = true)
    (pot : Potential X) (ins : Inspect X (k,s)) : failed ⟨k,s,p⟩ X := by
  have head := Packet.head_of_census ok
  have no : p.tail s ≠ true := fun endp => Packet.close auth head endp pot ins
  obtain ⟨cert,R,i,j,mx,win⟩ := ins
  obtain ⟨e,change⟩ := Trim.window (Bool.and_eq_true_iff.mp head).1 pot cert win
  obtain ⟨ch⟩ := change.2.2.2.2.2.2.2
  exact ⟨⟨cert,R,i,j,mx,win⟩,no,(ch.k,ch.l),Packet.locate ok change e ch,
    R,i,j,mx,e,change,ch,rfl⟩

end Task

noncomputable def checks (tasks : List Task) : Bool := tasks.all Task.test

noncomputable def assigned (tasks : List Task) : ℕ := (tasks.map fun t => t.pairs.length).sum

structure Report {l h : ℕ} (d : Deck l h) where
  tasks : List Task
  count : ℕ
  pairs : ℕ
  length : tasks.length = count
  size : assigned tasks = pairs
  search : Cleared pool → ∀ {X : Sq 29} {a : Work},
    Potential X → a ∈ d.rows → Inspect X a →
      ∃ t ∈ tasks, t.work = a ∧ t.failed X

namespace Report

variable {l m h k n w b : ℕ} {s : Sheet} {p : Packet}
    {a : Deck l m} {d : Deck m h}

noncomputable def merge (x : Report a) (y : Report d) : Report (Deck.merge a d) where
  tasks := x.tasks ++ y.tasks
  count := x.count+y.count
  pairs := x.pairs+y.pairs
  length := by rw [List.length_append,x.length,y.length]
  size := by
    rw [assigned,List.map_append,List.sum_append]
    exact congrArg₂ (·+·) x.size y.size
  search := by
    intro auth X u pot mem occ
    rcases List.mem_append.mp mem with left|right
    · obtain ⟨t,has,q⟩ := x.search auth pot left occ
      exact ⟨t,List.mem_append_left _ has,q⟩
    obtain ⟨t,has,q⟩ := y.search auth pot right occ
    exact ⟨t,List.mem_append_right _ has,q⟩

noncomputable def skip (a : Deck l m) (nil : a.rows=[]) : Report a where
  tasks := []
  count := 0
  pairs := 0
  length := rfl
  size := rfl
  search := by
    intro auth X u pot mem
    rw [nil] at mem
    exact (List.not_mem_nil mem).elim

noncomputable def done (a : Deck l m) (eq : a.rows=[(k,s)])
    (closed : Cleared pool → Closed (k,s)) : Report a where
  tasks := []
  count := 0
  pairs := 0
  length := rfl
  size := rfl
  search := by
    intro auth X u pot mem occ
    rw [eq,List.mem_singleton] at mem
    cases mem
    exact (closed auth pot occ).elim

noncomputable def complete (a : Deck l m) (eq : a.rows=[(k,s)])
    (pre : p.census s n w b = true) (yes : p.tail s = true) : Report a :=
  done a eq (fun auth => Packet.close auth (Packet.head_of_census pre) yes)

noncomputable def pending (a : Deck l m) (eq : a.rows=[(k,s)])
    (pre : p.census s n w b = true) : Report a where
  tasks := [⟨k,s,p⟩]
  count := 1
  pairs := b
  length := rfl
  size := by
    simp only [Packet.census,Bool.and_eq_true,beq_iff_eq] at pre
    simp only [assigned,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
      Task.pairs,addresses_length,pre.2]
  search := by
    intro auth X u pot mem occ
    rw [eq,List.mem_singleton] at mem
    cases mem
    exact ⟨_,List.mem_singleton_self _,rfl,Task.forced auth pre pot occ⟩

variable {dir : Deck 0 fit27.size} (r : Report dir)

theorem failure (pass : Pass) (auth : Cleared pool) {X : Sq 29} (p : Potential X) :
    ∃ t ∈ r.tasks, t.failed X := by
  obtain ⟨a,mem,ins⟩ := pass.inspection dir p
  obtain ⟨t,has,_,bad⟩ := r.search auth p mem ins
  exact ⟨t,has,bad⟩

theorem counterexample (pass : Pass) (auth : Cleared pool)
    {X : Sq 29} (s : Signs X) (high : cut < X.det.natAbs) :
    ∃ Y : Sq 29, Y.det.natAbs = X.det.natAbs ∧ Potential Y ∧
      ∃ t ∈ r.tasks, t.failed Y := by
  obtain ⟨Y,eq,p⟩ := orientation s high
  exact ⟨Y,eq,p,r.failure pass auth p⟩

theorem optimal (pass : Pass) (auth : Cleared pool) (yes : checks r.tasks = true) :
    Optimal 29 1188957517256767569920 := by
  refine ⟨attained29,?_⟩
  intro X s
  by_contra! hi
  obtain ⟨Y,_,_,t,mem,_,fail,_⟩ := r.counterexample pass auth s hi
  exact fail (List.all_eq_true.mp yes _ mem)

end Report
end Upper29.Cover.Ends.Fast
