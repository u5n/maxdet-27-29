import Tetra.Matrix

/-!
# A third moment fixes the row sums at the two surviving Gram pairs

In the orientation with shifted column Gram of type 24, the sums
over the three column classes are uniquely determined on every row.
-/
namespace Tetra
variable {ι : Type} (I : List ι)
variable {g h : Input} {p q : ι → Slot} {X A B : Array2 ι}

def left3 (A : Array2 ι) (v : ι → Int) :=
  let z := applyTo I A v
  product I (applyTo I A z) z + 28 * product I z z

def right3 (B : Array2 ι) (j : ι) :=
  let u (i : ι) := applyTo I B (B j) i + 28 * B j i
  product I u u

theorem cubic [DecidableEq ι] (l : Complete I) (a : Gram I X A)
    (b : Gram I (trans X) B) (j : ι) :
    left3 I A (trans X j) = right3 I B j := by
  let z := applyTo I A (trans X j)
  have e : applyTo I X (applyTo I (trans X) z) =
      fun i => applyTo I A z i + 28 * z i := funext (square_action I l a z)
  have f : applyTo I (trans X) z =
      fun i => applyTo I B (B j) i + 28 * B j i := by
    unfold z
    rw [intertwine I l a b]
    exact funext (square_action I l b (B j))
  have t := adjoint I X (applyTo I (trans X) z) z
  rw [e] at t
  simp only [product,Int.add_mul,plus,Int.mul_assoc,factor] at t
  rw [f] at t
  exact t

def add28 (x y : Vec) : Vec :=
  vector fun s => read x s + 28 * read y s

def wanted (g : Input) (s : Slot) : Key × Int :=
  let y := row g s
  (need g y, norm g (add28 (mul g (weight g y)) y))

def observed (g : Input) (x : Vec) : Key × Int :=
  let z := weight g (mul g x)
  (signature g x, dot (mul g z) z + 28 * norm g (mul g x))

theorem left_reduce (c : Counts I g p) (v : ι → Int) :
    left3 I (expanded g p) v = (observed g (collect I p v)).2 := by
  simp only [left3,compressed_action,product,weighted I c]
  rw [sum_norm I c,contraction,weighted I c]
  rfl

theorem right_reduce (c : Counts I h q) (j : ι) :
    right3 I (expanded h q) j = (wanted h (q j)).2 := by
  have eq : expanded h q j = fun k => read (row h (q j)) (q k) := rfl
  simp only [right3,compressed_action,eq,weighted I c,product,wanted]
  have w := sum_norm I c (add28 (mul h (weight h (row h (q j)))) (row h (q j)))
  simpa only [add28,read_vector] using w

theorem third [DecidableEq ι] (l : Complete I)
    (a : Matches I g p X) (b : Matches I h q (trans X)) (j : ι) :
    observed g (collect I p (trans X j)) = wanted h (q j) := by
  apply Prod.ext
  · exact column_moments I l a b j
  rw [← left_reduce I a.sizes,← right_reduce I b.sizes]
  exact cubic I l a.gram b.gram j

deriving instance DecidableEq for Vec

def fixed (g : Input) : Slot → Vec
  | .a => ⟨-4,-2,-1,0,0,0⟩
  | .b => ⟨2,-2,-3,0,0,0⟩
  | .c => if g.label = 10 then ⟨-10,-2,1,0,0,0⟩ else ⟨22,-4,3,0,0,0⟩
  | .d => if g.label = 10 then ⟨22,-4,3,0,0,0⟩ else ⟨-16,-2,3,0,0,0⟩
  | _ => ⟨0,0,0,0,0,0⟩

def slots : List Slot := [.a,.b,.c,.d,.e,.f]

def testRow (x : Vec) : Bool :=
  decide ((x.a+x.b+x.c+x.d+x.e+x.f)%4 ≠ 1) ||
  [g10,g21].all fun y => slots.all fun s =>
    decide (observed g24 x = wanted y s → x = fixed y s)

set_option maxHeartbeats 10000000
set_option maxRecDepth 4000
theorem test_rows :
    ((values g24.w.a).all fun x₁ => (values g24.w.b).all fun x₂ =>
     (values g24.w.c).all fun x₃ => (values g24.w.d).all fun x₄ =>
     (values g24.w.e).all fun x₅ => (values g24.w.f).all fun x₆ =>
     testRow ⟨x₁,x₂,x₃,x₄,x₅,x₆⟩) = true := by decide +kernel

theorem unique_sums (s : Slot) (hg : g = g10 ∨ g = g21)
    {x : Vec} (c : Valid g24 x) (m : observed g24 x = wanted g s) :
    x = fixed g s := by
  have t := test_rows
  simp only [List.all_eq_true] at t
  obtain ⟨u,v,w,k,l,n,z⟩ := c
  have a := t x.a u x.b v x.c w x.d k x.e l x.f n
  change testRow x = true at a
  have r : ([g10,g21].all fun y => slots.all fun s =>
      decide (observed g24 x = wanted y s → x = fixed y s)) = true := by
    simpa only [testRow,z,ne_eq,not_true_eq_false,decide_false,Bool.false_or] using a
  have ys : g ∈ [g10,g21] := by simpa using hg
  have ss : s ∈ slots := by cases s <;> decide
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp r g ys) s ss) m

theorem equality_sums {X : Array2 Order} {p q : Order → Slot}
    (sign : ∀ i j, X i j = 1 ∨ X i j = -1)
    (hg : g = g10 ∨ g = g21)
    (a : Matches indices g p X) (b : Matches indices g24 q (trans X)) (i : Order) :
    collect indices q (X i) = fixed g (p i) := by
  apply unique_sums _ hg
  · exact valid_of_signs indices b.sizes _ (sign i) (a.sums i)
  exact third indices ⟨List.mem_finRange,List.nodup_finRange 29⟩ b a i

#check equality_sums
#print axioms equality_sums
end Tetra
