import Cover.Impact
import Cover.Fit27

/-!
# A certified list of the remaining two-row tasks

The class below records two independent sizes. One counts nonempty
registries and the other counts all their single-border addresses.
No search order or choice of parent is assumed for an arbitrary design.
-/
namespace Upper29.Cover.Ends
open Global29 Exact Matrix

abbrev Work := ℕ × Sheet

def Weight (L : List Work) : ℕ := (L.map fun t => t.2.reg.size).sum

def Route (L : List Work) (k : ℕ) : Prop :=
  ∀ {X : Sq 29} {R : FSet} {w : J → I} {i j : I},
    Signs X → Fits X → Candidate (gram X) X.det.natAbs → goal < (gram X).det →
      Maximum (gram X) R → Presented (gram X) R (fit27.get k) w →
      Joined (gram X) goal R i j →
      ∃ s, (k,s) ∈ L ∧ Certified s ∧
        (Window s (gram X) R i j ∨ Window s (gram X) R j i)

structure Deck (l h : ℕ) where
  rows : List Work
  count : ℕ
  words : ℕ
  length : rows.length = count
  size : Weight rows = words
  step : ∀ k, l ≤ k → k < h → Route rows k

variable {l m h k n : ℕ} {s : Sheet} {z : List Bar} {A B : List Work}

theorem Route.transfer (route : Route A k) (sub : ∀ t ∈ A, t ∈ B) : Route B k := by
  intro X R w i j sx fit c big mx place pair
  obtain ⟨s,mem,cert,win⟩ := route sx fit c big mx place pair
  exact ⟨s,sub _ mem,cert,win⟩

def Deck.merge (a : Deck l m) (b : Deck m h) : Deck l h where
  rows := a.rows ++ b.rows
  count := a.count + b.count
  words := a.words + b.words
  length := by rw [List.length_append,a.length,b.length]
  size := by rw [Weight,List.map_append,List.sum_append];exact congrArg₂ (·+·) a.size b.size
  step := by
    intro k lo hi
    rcases lt_or_ge k m with h|h
    · exact Route.transfer (a.step k lo h) (fun _ p => List.mem_append_left _ p)
    exact Route.transfer (b.step k h hi) (fun _ p => List.mem_append_right _ p)

def Deck.reject (bad : Route [] k) : Deck k (k+1) where
  rows := []
  count := 0
  words := 0
  length := rfl
  size := rfl
  step := by
    intro j lo hi
    rw [show j=k by omega]
    exact bad

def Deck.entry (ok : s.ok fit27 k = true) (n : ℕ) (num : s.reg.size=n) : Deck k (k+1) where
  rows := [(k,s)]
  count := 1
  words := n
  length := rfl
  size := by simp only [Weight,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,num]
  step := by
    intro j lo hi
    rw [show j=k by omega]
    intro X R w i j sx fit c big mx place pair
    obtain ⟨cert,p⟩ := certified ok c place
    exact ⟨s,List.mem_singleton_self _,cert,cert.either c fit p pair⟩

def Deck.noWord (ok : s.ok fit27 k = true) (null : s.reg.size=0) : Deck k (k+1) :=
  Deck.reject (by
    intro X R w i j sx fit c big mx place pair
    obtain ⟨cert,p⟩ := certified ok c place
    obtain ⟨⟨_,_,_,_,_,a,lt,_⟩,_⟩ := cert.both c fit p pair
    exact False.elim (by omega))

def Deck.noPair (ok : s.ok fit27 k = true) (pass : dry s z=true)
    (zero : z.all (fun b => b.keep==0) = true) : Deck k (k+1) :=
  Deck.reject (by
    intro X R w i j sx fit c big mx place pair
    obtain ⟨cert,p⟩ := certified ok c place
    have no {x y : I} (win : Window s (gram X) R x y) : False := by
      obtain ⟨ch⟩ := win.2.2.2.2.2.2.2
      exact (ch.hit c win big (sign_factor sx) cert pass).not_zero zero
    exact False.elim ((cert.either c fit p pair).elim no no))

def Inspect (X : Sq 29) (t : Work) : Prop :=
  Certified t.2 ∧ ∃ R i j, Maximum (gram X) R ∧ Window t.2 (gram X) R i j

theorem Deck.inspect (dir : Deck 0 fit27.size) {X : Sq 29} {R : FSet} {i j : I}
    (sx : Signs X) (fit : Fits X) (c : Candidate (gram X) X.det.natAbs) (big : goal < (gram X).det)
    (mx : Maximum (gram X) R) (in27 : In fit27 27 (gram X) R)
    (pair : Joined (gram X) goal R i j) :
    ∃ t ∈ dir.rows, Inspect X t := by
  obtain ⟨k,lt,w,place⟩ := in27
  obtain ⟨s,m,cert,win⟩ := dir.step k (Nat.zero_le _) lt sx fit c big mx place pair
  refine ⟨(k,s),m,cert,?_⟩
  exact win.elim (fun a => ⟨R,i,j,mx,a⟩) (fun a => ⟨R,j,i,mx,a⟩)

end Upper29.Cover.Ends

