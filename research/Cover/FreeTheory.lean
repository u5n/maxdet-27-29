import Cover.Receipt
import Cover.Odd.All

/-!
# Import the determinant-independent terminal records

Recheck every coordinate of each sparse data proposal against an
entry of the previously verified unlabelled list. Alignment in this
test is only an optimization. One valid occurrence is sufficient.
-/
namespace Upper29.Cover.Ends
open OddLift Exact

noncomputable def sourceFree := freeList modular OddLift.previous

def ix29 (j : ℕ) : I := ⟨j%29,Nat.mod_lt _ (by decide)⟩

def agrees (h : Raw) (A : Sq 29) : Bool :=
  every 29 fun j => every 29 fun i => h.cell i j == A (ix29 i) (ix29 j)

def verifiedFree : List (ℕ × Sq 29) → List Raw → Bool
  | _,[] => true
  | [],_::_ => false
  | a::s,h::u => agrees h a.2 && verifiedFree s u

variable {x : Raw} {s : List (ℕ × Sq 29)} {A B : List Raw}

theorem verified_mem (yes : verifiedFree s A = true) (mem : x ∈ A) :
    ∃ i, (i,x.mat 29) ∈ s := by
  induction A generalizing s with
  | nil => simp at mem
  | cons h u ih =>
    cases s with
    | nil => simp [verifiedFree] at yes
    | cons a s =>
      obtain ⟨eq,tail⟩ := Bool.and_eq_true_iff.mp yes
      rcases List.mem_cons.mp mem with rfl|rest
      · have same : x.mat 29 = a.2 := by
          ext i j
          have v := every_iff.mp (every_iff.mp eq _ j.isLt) _ i.isLt
          simpa only [Raw.mat,Matrix.of_apply,ix29,Nat.mod_eq_of_lt i.isLt,
            Nat.mod_eq_of_lt j.isLt,Fin.eta,beq_iff_eq] using v
        exact ⟨a.1,by rw [same];exact List.mem_cons_self⟩
      obtain ⟨i,p⟩ := ih tail rest
      exact ⟨i,List.mem_cons_of_mem _ p⟩

theorem verified_clear (n : ℕ) (yes : verifiedFree (sourceFree.drop n) A = true) :
    Cleared A := by
  intro X e h mem p eq
  obtain ⟨i,found⟩ := verified_mem yes mem
  rw [← eq] at found
  have orig := List.mem_of_mem_drop found
  exact free_bad p.signs p.normal p.fit p.strict orig

theorem Cleared.merge (u : Cleared A) (v : Cleared B) : Cleared (A++B) := by
  intro X e h mem p eq
  rcases List.mem_append.mp mem with t|t
  · exact u t p eq
  exact v t p eq

end Upper29.Cover.Ends
