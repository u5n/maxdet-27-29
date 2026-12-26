import Global27.Branches
import Cover.Maximum

/-!
# Discarding checked branches with no admissible continuation

Dead labels can be removed from obligations for active paths, without
claiming they were unreachable. A one-step dead end is also impossible
at any largest principal minor of its size.
-/
namespace Global27.Packed
open Exact Matrix
open Upper29.Cover (Maximum largest_grow)
variable {G X : Sq 27} {s : Set27} {r d k : ℕ} {A B C D : List ℕ}

def Dead (r : ℕ) (A : List ℕ) : Prop :=
  ∀ {d} {G : Sq 27} {s : Set27}, Candidate G d → Sparse G → cut < G.det →
    Active G s → s.card=r → Held G s r A → False

theorem Dead.empty (r : ℕ) : Dead r [] := by
  rintro _ _ _ _ _ _ _ _ ⟨_,m,_⟩
  contradiction

theorem Dead.solved (dead : Dead r A) : Solved r A :=
  fun c p h a z w => (dead c p h a z w).elim

theorem Dead.jump (lo : r < 25) (edge : Transfer r A B) (dead : Dead (r+1) B) :
    Dead r A := by
  intro d G s c p h m eq held
  cases m with
  | last t => have := t.size;omega
  | prev gr test tail =>
    have card := Finset.card_insert_of_notMem gr.1
    refine dead c p h tail (card.trans (congrArg Nat.succ eq)) (edge c p gr ?_ held)
    rw [card,eq,show 27-(r+1)=26-r by omega,show 26-r+1=27-r by omega] at test
    exact test

theorem Dead.select (dead : Dead r B) (sub : included A B=true) : Dead r A := by
  rintro _ _ _ c p h m eq ⟨x,mx,z⟩
  exact dead c p h m eq ⟨x,incl sub mx,z⟩

theorem Dead.append (l : Dead r A) (u : Dead r B) : Dead r (A++B) := by
  rintro _ _ _ c p h m eq ⟨x,mx,z⟩
  rcases List.mem_append.mp mx with e|e
  · exact l c p h m eq ⟨x,e,z⟩
  exact u c p h m eq ⟨x,e,z⟩

def prune (A B : List ℕ) :=
  let gone := Std.TreeSet.ofList B
  A.filter fun x => !gone.contains x

theorem mem_prune {x : ℕ} (m : x ∈ A) (n : x ∉ B) : x ∈ prune A B := by
  refine List.mem_filter.mpr ⟨m,?_⟩
  have h : x ∉ Std.TreeSet.ofList B := by
    rwa [Std.TreeSet.mem_ofList,List.contains_iff_mem]
  simpa using h

theorem retained (c : Candidate G d) (p : Sparse G) (h : cut < G.det)
    (a : Active G s) (sz : s.card=r) (rep : Held G s r A) (dead : Dead r B) :
    Held G s r (prune A B) := by
  obtain ⟨x,m,l⟩ := rep
  exact ⟨x,mem_prune m (fun y => dead c p h a sz ⟨x,y,l⟩),l⟩

theorem solve_prune (dead : Dead r B) (jobs : Solved r (prune A B)) : Solved r A :=
  fun c p h m z x => jobs c p h m z (retained c p h m z x dead)

theorem every_prune (lo : r ≤ 25) (f : Frontier r A) (dead : Dead r B)
    (c : Candidate G (2^26*k)) (hk : 198087192576 ≤ k) :
    ∃ t, Active G t ∧ Reach G cut t ∧ t.card=r ∧ Held G t r (prune A B) := by
  have p := rare c hk
  have h := over c hk
  obtain ⟨t,m,path,e⟩ := (active c h).atLevel .start (by simp) lo
  exact ⟨t,m,path,e,retained c p h m e (f c p path e) dead⟩

theorem maximum_prune (lo : r ≤ 26) (f : Frontier r A) (edge : Transfer r B [])
    (c : Candidate G (2^26*k)) (hk : 198087192576 ≤ k)
    (z : s.card=r) (m : Maximum G s) : Held G s r (prune A B) := by
  have p := rare c hk
  have h := over c hk
  obtain ⟨x,hx,rep⟩ := f c p (m.reach c h) z
  refine ⟨x,mem_prune hx (fun l => ?_),rep⟩
  have non : (Finset.univ \ s).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ s),Finset.card_univ,Fintype.card_fin,z]
    omega
  obtain ⟨j,jm,mx⟩ := Finset.exists_max_image _ (fun i => vol G (insert i s)) non
  have fresh := (Finset.mem_sdiff.mp jm).2
  have t := largest_grow c h fresh (fun i hi => mx i
    (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i,hi⟩))
  rw [Finset.card_insert_of_notMem fresh,z,show 27-(r+1)=26-r by omega,
    show 26-r+1=27-r by omega] at t
  obtain ⟨_,bad,_⟩ := edge c p (m.greedy fresh) t ⟨x,l,rep⟩
  contradiction

end Global27.Packed
