import Global27.Validate
import Global27.Walk

/-! # Border and deletion values obtained from the packed word -/
namespace Global27.Packed.Box
open Matrix Exact
open Archive27 (spread lane_spread)

def add (p : Box) (w t : ℤ) (i : ℕ) := w + t*(1 <<< (p.w*i) : ℕ)

def step (p : Box) (i : ℕ) (w e : ℤ) :=
  (p.d (i+1)*e - (p.atRow (p.prod w) i)^2) / p.d i

def top (p : Box) (w e : ℤ) :=
  let y := p.prod w
  all p.r fun i => decide (p.a i i * e + (p.atRow y (p.r+i))^2 ≤ p.det^2)

def encode (x : Vec) (i : ℕ) := spread 6 (fun k => (x k + 32).toNat) i
def letter (a : ℕ) (t : ℤ) (i : ℕ) := a + ((t+32).toNat <<< (6*i))

variable {p : Box} {x : Vec} {i j r : ℕ}

theorem encoded (b : Band r x) (hi : i ≤ r) (hj : j < i) :
    v (encode x i) j = x j := by
  have low (k) (hk : k < i) : -5 ≤ x k ∧ x k ≤ 7 := by
    have := b.letters k (hk.trans_le hi)
    omega
  have valid (k) (hk : k < i) : (x k + 32).toNat < 2^6 := by have := low k hk;omega
  rw [v,encode,lane_spread valid hj]
  have := low j hj
  omega

theorem light (b : Band r x) (i : ℕ) (hi : i < r) : |x i| ≤ 32 := by
  have := b.letters i hi
  rw [abs_le]
  omega

theorem next_letter (x : Vec) (i : ℕ) :
    letter (encode x i) (x i) i = encode x (i+1) := by rfl

theorem next_add (p : Box) (x : Vec) (i : ℕ) :
    p.add (poly p.w i x) (x i) i = poly p.w (i+1) x := by
  rw [add,poly,poly,Finset.sum_range_succ,Nat.shiftLeft_eq,one_mul]
  push_cast
  rfl

def restrict (n : ℕ) (x : Vec) : Vec := fun i => if i<n then x i else 0

theorem limited (w : ℕ) (hi : i ≤ r) (x : Vec) :
    poly w i x = poly w r (restrict i x) := by
  rw [poly,poly]
  calc
    _ = ∑ j ∈ Finset.range i, restrict i x j * (2:ℤ)^(w*j) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [restrict,ite_eq_left (Finset.mem_range.mp hj)]
    _ = _ := by
      apply Finset.sum_subset (Finset.range_mono hi)
      intro j _ hn
      rw [Finset.mem_range] at hn
      rw [restrict,ite_eq_right hn,zero_mul]

theorem project (h : p.ready=true) (g : Good p.g p.r) (b : Band p.r x) (hi : i < p.r) :
    p.atRow (p.prod (poly p.w (i+1) x)) i =
      (mat p.g i).det*x i - ((mat p.g i).adjugate *ᵥ proj (chart p.g i) i) ⬝ᵥ proj x i := by
  have cap (j) (hj : j < p.r) : |restrict (i+1) x j| ≤ 32 := by
    unfold restrict
    split
    · exact light b j hj
    norm_num
  have hrow : i < p.count := by unfold count;omega
  rw [dot (rules h).1.1 (by omega) hrow (limited p.w hi x) cap,truncate h hi,
    restrict,ite_eq_left (by omega : i < i+1),determinant h g hi.le]
  have eq : (∑ k : Fin i, p.readAt i k * (if k.val < i+1 then x k else 0)) =
      p.lead i ⬝ᵥ proj x i := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ite_eq_left (by omega : k.val < i+1)]
    rfl
  change (∑ k : Fin i, p.readAt i k * (if k.val < i+1 then x k else 0)) + _ = _
  rw [eq,vector h g hi (determinant h g hi.le),neg_dotProduct]
  ring

theorem advance (h : p.ready=true) (g : Good p.g p.r) (b : Band p.r x) (hi : i < p.r) :
    p.step i (poly p.w (i+1) x) (value p.g i x) = value p.g (i+1) x := by
  rw [step,project h g b hi,determinant h g hi,determinant h g hi.le]
  exact Int.ediv_eq_of_eq_mul_right (g.down hi.le).pos.ne' (value_succ (g.down hi) x).symm

theorem diagonal (h : p.ready=true) (g : Good p.g p.r) (b : Band p.r x) (t : Top p.g p.r x) :
    p.top (poly p.w p.r x) (value p.g p.r x) = true := by
  simp only [top,all_true,decide_eq_true_eq]
  intro i hi
  let j : Fin p.r := ⟨i,hi⟩
  have z : p.atRow (p.prod (poly p.w p.r x)) (p.r+i) =
      ((mat p.g p.r).adjugate *ᵥ proj x p.r) j := by
    rw [dot (i:=p.r+i) (rules h).1.1 (by omega) (by unfold count;omega) rfl (light b)]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact congrArg (· * x k) (adjugate h g j k)
  rw [z,show p.a i i = _ from adjugate h g j j,final_det h g,
    show value p.g p.r x = _ from (eval_border g.pos.ne' (proj x p.r)).symm,
    ←update_diag g.pos.ne' g.sym,sq]
  exact mul_le_mul_of_nonneg_left (t j) g.pos.le

end Global27.Packed.Box
