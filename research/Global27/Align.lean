import Global27.Order

/-! # Matching a leaf to a checked representative

The fast path is membership of the exact labelled block. A second
path handles different orderings of the last two borders and arbitrary
ties in the colour sort. Failed guesses may slow or stop the checker.
A successful guess must match all entries under an actual permutation.
-/
namespace Global27
open Matrix Exact

def MapsTo (g h : Block) : Prop :=
  ∃ p : Equiv.Perm I, (mat g 27).submatrix p p = mat h 27

def tryMap (g h : Block) (o : List Nat) :=
  (ordered o (fun a b => decide (a ≤ b)) == List.range 27) &&
    (permute g 27 o == h)

def agree (g h : Block) (cx cy : Array ℕ) (o : List Nat) (i k : Nat) :=
  !o.contains k && cx[k]? == cy[i]? &&
    (List.range i).all (fun j => cell g k (o[j]?.getD 0) == cell h i j)

def matchRows (g h : Block) (cx cy : Array ℕ) :
    Nat → List Nat → Bool
  | 0,o => tryMap g h o
  | m+1,o =>
    (List.range 27).any (fun k =>
      agree g h cx cy o o.length k && matchRows g h cx cy m (o ++ [k]))

def iso (g h : Block) :=
  let x := colours g 27 4
  let y := colours h 27 4
  (x.toList.sum == y.toList.sum) && matchRows g h x y 27 []

def accepts (pool : Std.TreeSet Block) (g : Block) :=
  pool.contains g || pool.toList.any (iso g)

def subset (L A : List Block) :=
  let pool := Std.TreeSet.ofList A
  L.all (accepts pool)

variable {g h : Block} {L A : List Block} {cx cy : Array ℕ} {o : List ℕ} {n : ℕ}

theorem tryMap_sound (a : tryMap g h o = true) : MapsTo g h := by
  simp only [tryMap,Bool.and_eq_true,beq_iff_eq] at a
  have p : o.Perm (List.range 27) := by
    rw [←a.1]
    exact (ordered_perm _ _).symm
  rw [←a.2]
  exact reordered p g

theorem matchRows_sound (a : matchRows g h cx cy n o = true) : MapsTo g h := by
  induction n generalizing o with
  | zero => exact tryMap_sound a
  | succ n ih =>
    rw [matchRows,List.any_eq_true] at a
    obtain ⟨k,_,hit⟩ := a
    exact ih (Bool.and_eq_true_iff.mp hit).2

theorem iso_sound (a : iso g h = true) : MapsTo g h := by
  simp only [iso,Bool.and_eq_true] at a
  exact matchRows_sound (n:=27) (o:=[]) (cx:=colours g 27 4) (cy:=colours h 27 4) a.2

theorem accepts_sound (a : accepts (Std.TreeSet.ofList A) g = true) :
    ∃ h ∈ A, MapsTo g h := by
  rcases Bool.or_eq_true_iff.mp a with hit|hit
  · have mem : g ∈ Std.TreeSet.ofList A := by simpa using hit
    rw [Std.TreeSet.mem_ofList,List.contains_iff_mem] at mem
    exact ⟨g,mem,Equiv.refl _,rfl⟩
  obtain ⟨b,hb,eq⟩ := List.any_eq_true.mp hit
  rw [Std.TreeSet.mem_toList,Std.TreeSet.mem_ofList,List.contains_iff_mem] at hb
  exact ⟨b,hb,iso_sound eq⟩

theorem subset_sound (a : subset L A = true) (m : g ∈ L) : ∃ h ∈ A, MapsTo g h :=
  accepts_sound (List.all_eq_true.mp a g m)

end Global27
