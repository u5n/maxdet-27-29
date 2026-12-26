import Cover.Walk
import Cover.Bank22
import Upper29.Route

/-!
# Initial layers of the sharp-cut search

A path ending at a prescribed 22-point set splits into a prefix
already placed and a suffix that is still to be taken. We use the
ordinary explicit edge representation only for these shallow layers.
-/
namespace Upper29.Cover
open Exact Matrix
variable {r d i : ℕ} {s t : Set29} {G : Sq 29} {g : Raw}
    {p : Page} {es : List Edge} {f : Fin r → I} {j : I}

inductive Tail (G : Sq 29) (t : Set29) : Set29 → Prop
| done : Tail G t t
| add (s : Set29) (j : I) (greedy : Greedy G s j)
    (big : goal * vol G s ^ (29 - (insert j s).card) <
      vol G (insert j s) ^ (29 - (insert j s).card+1))
    (rest : Tail G t (insert j s)) : Tail G t s

theorem Tail.subset (h : Tail G t s) : s ⊆ t := by
  induction h with
  | done => exact Finset.Subset.refl _
  | add s j _ _ _ ih => exact Finset.Subset.trans (Finset.subset_insert j s) ih

theorem from_path (chain : Reach G goal t) : Tail G t ∅ := by
  have backwards (s : Set29) (h : Reach G goal s) : Tail G t s → Tail G t ∅ := by
    induction h with
    | start => exact id
    | grow s j _ gr big ih => exact fun tail => ih (.add s j gr big tail)
  exact backwards _ chain .done

theorem next_step (c : Candidate G d) (h : Place G s (g.mat r) f)
    (checked : p.checked es g r goal = true)
    (gr : Greedy G s j)
    (big : goal * vol G s ^ (29 - (insert j s).card) <
      vol G (insert j s) ^ (29 - (insert j s).card+1)) :
    ∃ e ∈ es, ∃ w, Place G (insert j s) (e.target.mat (r+1)) w := by
  obtain ⟨w,old,b,cap,roweq⟩ := h.capped c gr.1
  have grown := old.grow c gr.1
  have top := old.top c gr
  rw [roweq] at grown top
  have size : s.card = r := by simpa using h.card
  have count := Finset.card_insert_of_notMem gr.1
  have sub : 29-(insert j s).card = 28-r := by omega
  have pos := vol_pos c.pd (insert j s)
  have pd := vol_pos c.pd s
  rw [old.det] at pd
  rw [grown.det] at pos
  rw [old.det,grown.det,sub] at big
  have sq : SquareEnd r (border (g.mat r) (values b r)).det := by
    intro atEnd
    have all : insert j s = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [count,size,atEnd,Fintype.card_fin])
    refine ⟨d,?_⟩
    rw [← grown.det,all,vol_all,c.square]
  obtain ⟨e,mem,ok,eq⟩ := Page.certified checked (h.sym c) pd cap top sq pos big
  exact ⟨e,mem,Edge.transport ok eq c grown⟩

def Success (r : ℕ) (g : Raw) : Prop :=
  ∀ {G : Sq 29} {d : ℕ} {s t : Set29} {w : Fin r → I}, Candidate G d →
    Place G s (g.mat r) w → Tail G t s → t.card = 22 → In bank22 22 G t

theorem finish22 (idx : i < bank22.size) (code : key 22 g = bank22.get i) :
    Success 22 g := by
  intro G d s t w c placed tail size
  have eq : s = t := Finset.eq_of_subset_of_card_le tail.subset
    (by simpa [size] using (show 22 ≤ s.card by simp [placed.card]))
  subst t
  exact ⟨i,idx,w,by rw [← code];exact presented placed c⟩

def Children (r : ℕ) (es : List Edge) : Prop :=
  ∀ e ∈ es, Success (r+1) e.target

theorem Children.nil (r : ℕ) : Children r [] := by simp [Children]

theorem Children.cons {e : Edge} (hd : Success (r+1) e.target) (tl : Children r es) :
    Children r (e::es) := by
  intro a mem
  rcases List.mem_cons.mp mem with rfl|q
  · exact hd
  exact tl _ q

theorem Children.append {a b : List Edge} (x : Children r a) (y : Children r b) :
    Children r (a++b) := by
  intro e mem
  rcases List.mem_append.mp mem with a|b
  · exact x e a
  exact y e b

theorem continue_at (lt : r < 22) (checked : p.checked es g r goal = true)
    (children : Children r es) : Success r g := by
  intro G d s t w c place up size
  cases up with
  | done =>
    have h := place.card
    rw [Fintype.card_fin] at h
    omega
  | add _ j gr test rest =>
    obtain ⟨e,mem,f',place'⟩ := next_step c place checked gr test
    exact children e mem c place' rest size

theorem init22 (root : Success 1 first) : Covers 22 bank22 := by
  intro G d t c chain size
  have up := from_path chain
  generalize hx : (∅ : Set29) = s at up
  cases up with
  | done =>
    have hc := congrArg Finset.card hx
    simp [size] at hc
  | add s j _ _ rest =>
    subst s
    exact root c (single c j) rest size

end Upper29.Cover
