import Global27.Dispatch

/-! # Sharding and joining checked one-level transitions -/
namespace Global27.Packed
open Exact Matrix
variable {r : ℕ} {L M A B C D : List ℕ} {V : List Page}

def Transfer (r : ℕ) (A B : List ℕ) : Prop :=
  ∀ {d} {G : Sq 27} {s : Set27} {j : I},
    Candidate G d → Sparse G → Greedy G s j →
    cut * vol G s ^ (26-r) < vol G (insert j s) ^ (27-r) →
    Held G s r A → Held G (insert j s) (r+1) B

def Frontier (r : ℕ) (L : List ℕ) : Prop :=
  ∀ {d} {G : Sq 27} {s : Set27}, Candidate G d → Sparse G →
    Reach G cut s → s.card = r → Held G s r L

def proof (r : ℕ) (V : List Page) (A B : List ℕ) :=
  V.map Page.source == A && V.flatMap Page.out == B && V.all (Page.check r)

theorem pass (h : proof r V A B = true) : Transfer r A B := by
  simp only [proof,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨rfl,rfl⟩,h⟩ := h
  rintro d G s j c p gr t ⟨b,m,f,pos⟩
  obtain ⟨q,n,rfl⟩ := List.mem_map.mp m
  obtain ⟨b,hb,w,pw⟩ := send (List.all_eq_true.mp h q n) c p gr t ⟨f,pos⟩
  exact ⟨b,List.mem_flatMap.mpr ⟨q,n,hb⟩,w,pw⟩

theorem combine (a : Transfer r A B) (b : Transfer r C D) : Transfer r (A++C) (B++D) := by
  rintro d G s j c p gr t ⟨x,h,m⟩
  rcases List.mem_append.mp h with l|l
  · obtain ⟨z,hz,u⟩ := a c p gr t ⟨x,l,m⟩
    exact ⟨z,List.mem_append_left _ hz,u⟩
  obtain ⟨z,hz,u⟩ := b c p gr t ⟨x,l,m⟩
  exact ⟨z,List.mem_append_right _ hz,u⟩

def included (A B : List ℕ) :=
  let seen := Std.TreeSet.ofList B
  A.all seen.contains

theorem incl (h : included A B = true) {x : ℕ} (m : x ∈ A) : x ∈ B := by
  have k : (Std.TreeSet.ofList B).contains x = true := List.all_eq_true.mp h x m
  have h' : x ∈ Std.TreeSet.ofList B := by simpa using k
  rwa [Std.TreeSet.mem_ofList,List.contains_iff_mem] at h'

theorem move (a : Frontier r A) (h : included A B = true) : Frontier r B := by
  intro d G s c p path eq
  obtain ⟨x,hx,u⟩ := a c p path eq
  exact ⟨x,incl h hx,u⟩

theorem seed : Frontier 0 [0] := by
  intro d G s _ _ _ size
  have eq := Finset.card_eq_zero.mp size
  subst s
  exact ⟨0,List.mem_singleton_self _,Fin.elim0,fun i => Fin.elim0 i,by simp,
    fun i => Fin.elim0 i⟩

theorem extend (a : Frontier r A) (h : Transfer r A B) : Frontier (r+1) B := by
  intro d G s c p path eq
  cases path with
  | start => simp at eq
  | grow s j prev gr test =>
    rw [Finset.card_insert_of_notMem gr.1] at eq test
    have card := Nat.succ.inj eq
    have le := Finset.card_le_univ (insert j s)
    rw [Finset.card_insert_of_notMem gr.1,Fintype.card_fin,card] at le
    rw [card,show 27-(r+1)=26-r by omega,show 26-r+1=27-r by omega] at test
    exact h c p gr test (a c p prev card)

end Global27.Packed
