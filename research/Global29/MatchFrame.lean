import Global29.MatchPairs
import Global29.MatchTotals
import Global29.MatchTable

/-!
# Passing to the matching frame from the selected rows of a sign matrix
-/
namespace Global29.Matching
open Matrix Exact

abbrev R := Fin 27

def left (i : Fin 12) : R := ⟨3+2*i.val,by omega⟩
def right (i : Fin 12) : R := ⟨4+2*i.val,by omega⟩
def single (i : Fin 3) : R := ⟨i.val,by omega⟩

def p : Row → R := Sum.elim left (Sum.elim single left)
def q : Row → R := Sum.elim right (Sum.elim single right)
def eps : Row → ℤ := Sum.elim (fun _ => 1) (Sum.elim (fun _ => 1) (fun _ => -1))

def relation (B : Sq 27) (i k : Row) :=
  B (p i) (p k) + eps k * B (p i) (q k) +
  eps i * B (q i) (p k) + eps i * eps k * B (q i) (q k)

def Compatible (B : Sq 27) := ∀ i k, relation B i k = 4 * model i k

def flip (X : Sq 29) (w : R → Index) (j : Index) :=
  ∑ i, X (w (single i)) j

def rows (X : Sq 29) (w : R → Index) : Matrix R Index ℤ :=
  Matrix.of (fun i j => if flip X w j < 0 then -X (w i) j else X (w i) j)

def make (X : Sq 29) (w : R → Index) : Array29 :=
  Matrix.of (fun i j => (rows X w (p i) j + eps i * rows X w (q i) j) / 2)

variable {X : Sq 29} {w : R → Index} {B : Sq 27}

theorem pm (sx : Signs X) (w : R → Index) (i j) : PM (rows X w i j) := by
  rw [rows,Matrix.of_apply]
  split
  · rcases sx (w i) j with a|a <;> norm_num [a,PM]
  exact sx _ _

private theorem paired (sx : Signs X) (w : R → Index) (i j) :
    (PM (make X w (u i) j) ∧ make X w (v i) j=0) ∨
    (make X w (u i) j=0 ∧ PM (make X w (v i) j)) := by
  simp only [make,u,v,p,q,eps,Matrix.of_apply,Sum.elim_inl,Sum.elim_inr]
  rcases pm sx w (left i) j with h|h <;> rcases pm sx w (right i) j with g|g <;>
    rw [h,g] <;> unfold PM <;> decide

theorem single_eq (X : Sq 29) (w : R → Index) (i j) :
    make X w (s i) j = rows X w (single i) j := by
  simp [make,Matching.s,p,q,eps]
  omega

theorem positive (sx : Signs X) (w : R → Index) (j) :
    (point (make X w) j).h=1 ∨ (point (make X w) j).h=3 := by
  simp only [point,single_eq,rows,Matrix.of_apply,flip,Fin.sum_univ_three]
  rcases sx (w (single 0)) j with h|h <;> rcases sx (w (single 1)) j with g|g <;>
    rcases sx (w (single 2)) j with t|t <;> rw [h,g,t] <;> decide

private theorem twice (sx : Signs X) (w : R → Index) (i j) :
    2*make X w i j = rows X w (p i) j + eps i * rows X w (q i) j := by
  rw [make,Matrix.of_apply]
  have sign : eps i=1 ∨ eps i= -1 := by rcases i with i|i|i <;> simp [eps]
  rcases pm sx w (p i) j with h|h <;> rcases pm sx w (q i) j with g|g <;>
    rcases sign with t|t <;> rw [h,g,t] <;> decide

theorem same_dot (X : Sq 29) (w : R → Index) (i k) :
    (∑ j, rows X w i j * rows X w k j) = gram X (w i) (w k) := by
  rw [gram,Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro j _
  simp only [rows,Matrix.of_apply,Matrix.transpose_apply]
  split <;> ring

theorem equation (sx : Signs X) (g : ∀ i k, gram X (w i) (w k) = B i k)
    (ok : Compatible B) : make X w * (make X w)ᵀ = model := by
  ext i k
  apply mul_left_cancel₀ (by decide : (4:ℤ) ≠ 0)
  rw [← ok i k,relation,← g,← g,← g,← g,← same_dot,← same_dot,← same_dot,← same_dot,
    Matrix.mul_apply]
  simp only [Finset.mul_sum,← Finset.sum_add_distrib,Matrix.transpose_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [show 4 * (make X w i j * make X w k j) =
    (2*make X w i j)*(2*make X w k j) by ring, twice sx,twice sx]
  ring

theorem excluded (sx : Signs X) (g : ∀ i k, gram X (w i) (w k) = B i k)
    (ok : Compatible B) : False := by
  have a : Frame (make X w) :=
    ⟨equation sx g ok,paired sx w,fun i j => by rw [single_eq];exact pm sx _ _ _,
      positive sx w⟩
  exact reject (f:=point (make X w)) ⟨fun _ _ n => a.compatible n,score_sum a.gram⟩ a.mem

#check excluded
#print axioms excluded
end Global29.Matching
