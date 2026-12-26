import Tetra.Finite

/-!
# The two surviving pairs

Here the row sums range over the full integer boxes. A fitted column
may use any sum vector realizing the required two moments. Different
columns do not need to choose compatible vectors.
-/
namespace Tetra

def Valid (g : Input) (x : Vec) : Prop :=
  x.a ∈ values g.w.a ∧ x.b ∈ values g.w.b ∧ x.c ∈ values g.w.c ∧
  x.d ∈ values g.w.d ∧ x.e ∈ values g.w.e ∧ x.f ∈ values g.w.f ∧
  (x.a+x.b+x.c+x.d+x.e+x.f)%4 = 1

def signature (g : Input) (v : Vec) : Key :=
  (dot (mul g v) v, norm g (mul g v))

def Fits (g h : Input) : Prop :=
  ∀ t ∈ (summarize h).need, ∃ x : Vec, Valid g x ∧ signature g x = t

theorem permitted {g : Input} (hg : g ∈ inputs) {x : Vec} (hx : Valid g x) :
    signature g x ∉ g.absent := by
  have a := List.all_eq_true.mp all_checked g hg
  unfold checked at a
  simp only [List.all_eq_true] at a
  obtain ⟨u,v,w,p,q,r,s⟩ := hx
  have h := a x.a u x.b v x.c w x.d p x.e q x.f r
  change inspect g x = true at h
  simpa [inspect,s,signature] using h

theorem compatible {g h : Input} (hg : g ∈ inputs) (fit : Fits g h) :
    (summarize g).absent.any (fun t => (summarize h).need.contains t) = false := by
  apply List.any_eq_false.mpr
  intro t ht a
  obtain ⟨x,v,rfl⟩ := fit t (List.contains_iff_mem.mp a)
  exact permitted hg v ht

theorem labels {g h : Input} (hg : g ∈ inputs) (hh : h ∈ inputs)
    (tr : (summarize g).trace2 = (summarize h).trace2) (f : Fits g h) (r : Fits h g) :
    ((g.label = 10 ∨ g.label = 21) ∧ h.label = 24) ∨
    ((h.label = 10 ∨ h.label = 21) ∧ g.label = 24) := by
  have u := List.all_eq_true.mp finite_shell.2.2 (summarize g) (List.mem_map_of_mem hg)
  have v := List.all_eq_true.mp u (summarize h) (List.mem_map_of_mem hh)
  have t : possible (summarize g) (summarize h) = true := by
    simp only [possible, tr, beq_self_eq_true, compatible hg f, compatible hh r]
    rfl
  have w : expected g.label h.label = true := (eq_of_beq v).symm.trans t
  simpa [expected] using w

set_option maxRecDepth 8000
theorem named {g : Input} (hg : g ∈ inputs) {k : Nat} (hk : g.label = k)
    {b : Input} (unique : inputs.filter (fun u => u.label == k) = [b]) : g = b := by
  have a : g ∈ inputs.filter (fun u => u.label == k) := List.mem_filter.mpr
    ⟨hg,by simp [hk]⟩
  rw [unique] at a
  simpa using a

theorem forced {g h : Input} (hg : g ∈ inputs) (hh : h ∈ inputs)
    (tr : (summarize g).trace2 = (summarize h).trace2) (f : Fits g h) (r : Fits h g) :
    ((g = g10 ∨ g = g21) ∧ h = g24) ∨ ((h = g10 ∨ h = g21) ∧ g = g24) := by
  rcases labels hg hh tr f r with ⟨a|a,b⟩ | ⟨a|a,b⟩
  · exact .inl ⟨.inl (named hg a rfl), named hh b rfl⟩
  · exact .inl ⟨.inr (named hg a rfl), named hh b rfl⟩
  · exact .inr ⟨.inl (named hh a rfl), named hg b rfl⟩
  · exact .inr ⟨.inr (named hh a rfl), named hg b rfl⟩

#check forced
#print axioms forced
end Tetra

/-!
# Finite sum and six-class compression lemmas

All sums and matrix products here are taken in the integers.
-/
namespace Tetra
variable {ι : Type} (I : List ι)

def total (f : ι → Int) : Int := (I.map f).sum

theorem replace {f g : ι → Int} (h : ∀ i, f i = g i) : total I f = total I g :=
  congrArg (total I) (funext h)

theorem plus (f g : ι → Int) :
    total I (fun i => f i + g i) = total I f + total I g := by
  unfold total
  induction I with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    omega

theorem zero : total I (fun _ => 0) = 0 := by
  unfold total
  induction I with
  | nil => rfl
  | cons i l ih => simp [ih]

theorem factor (c : Int) (f : ι → Int) :
    total I (fun i => c * f i) = c * total I f := by
  unfold total
  induction I with
  | nil => simp
  | cons i l ih => simp only [List.map_cons,List.sum_cons,ih,Int.mul_add]

theorem factor' (f : ι → Int) (c : Int) :
    total I (fun i => f i * c) = total I f * c := by
  rw [Int.mul_comm,← factor]
  apply replace
  intro i
  exact Int.mul_comm _ _

theorem swap (f : ι → ι → Int) :
    total I (fun i => total I (f i)) = total I (fun j => total I (fun i => f i j)) := by
  suffices ∀ L, total L (fun i => total I (f i)) =
      total I (fun j => total L (fun i => f i j)) from this I
  intro L
  induction L with
  | nil =>
    change 0 = total I (fun _ => 0)
    exact (zero I).symm
  | cons i l ih =>
    change total I (f i) + total l (fun k => total I (f k)) =
      total I (fun j => f i j + total l (fun k => f k j))
    exact (congrArg (total I (f i) + ·) ih).trans (plus I _ _).symm

inductive Slot where
  | a | b | c | d | e | f
  deriving DecidableEq

def read (x : Vec) : Slot → Int
  | .a => x.a | .b => x.b | .c => x.c | .d => x.d | .e => x.e | .f => x.f

def vector (v : Slot → Int) : Vec := ⟨v .a,v .b,v .c,v .d,v .e,v .f⟩

theorem read_vector (v : Slot → Int) (z : Slot) : read (vector v) z = v z := by
  cases z <;> rfl

def row (g : Input) : Slot → Vec
  | .a => g.a | .b => g.b | .c => g.c | .d => g.d | .e => g.e | .f => g.f

def collect (p : ι → Slot) (v : ι → Int) : Vec :=
  vector fun z => total I (fun i => if p i = z then v i else 0)

def Counts (g : Input) (p : ι → Slot) : Prop := collect I p (fun _ => 1) = g.w

def expanded (g : Input) (p : ι → Slot) (i j : ι) : Int := read (row g (p i)) (p j)

theorem dot_comm (x y : Vec) : dot x y = dot y x := by
  simp only [dot, Int.mul_comm]

theorem contraction (p : ι → Slot) (v : ι → Int) (x : Vec) :
    total I (fun i => read x (p i) * v i) = dot x (collect I p v) := by
  simp only [dot,collect,vector,← factor,← plus]
  apply replace
  intro i
  cases p i <;> simp [read]

theorem weighted {g : Input} {p : ι → Slot} (h : Counts I g p) (x : Vec) :
    collect I p (fun i => read x (p i)) = weight g x := by
  have a (s : Slot) :
      total I (fun i => if p i = s then read x (p i) else 0) = read g.w s * read x s := by
    unfold Counts at h
    rw [← h,collect,read_vector,← factor']
    apply replace
    intro i
    by_cases e : p i = s
    · simp [e]
    simp [e]
  unfold collect
  simp only [vector,a]
  rfl

theorem sum_norm {g : Input} {p : ι → Slot} (h : Counts I g p) (x : Vec) :
    total I (fun i => read x (p i) * read x (p i)) = norm g x := by
  rw [contraction,weighted I h,dot_comm]
  rfl

theorem sum_any {g : Input} {p : ι → Slot} (h : Counts I g p) (x : Vec) :
    total I (fun i => read x (p i)) = dot g.w x := by
  have z := contraction I p (fun _ => 1) x
  unfold Counts at h
  simpa only [Int.mul_one,h,dot_comm x] using z

theorem present {g : Input} {p : ι → Slot} (h : Counts I g p)
    {s : Slot} (hs : read g.w s ≠ 0) : ∃ i, p i = s := by
  apply Classical.byContradiction
  intro bad
  apply hs
  unfold Counts at h
  rw [← h,collect,read_vector]
  have absent (i : ι) : p i ≠ s := fun e => bad ⟨i,e⟩
  simpa only [absent, ite_false] using zero I

theorem cell_sum (v : ι → Int) (sign : ∀ i, v i = 1 ∨ v i = -1)
    (p : ι → Slot) (s : Slot) :
    read (collect I p v) s ∈ values (read (collect I p (fun _ => 1)) s) := by
  unfold collect
  rw [read_vector,read_vector]
  let count (l : List ι) := total l (fun i => if p i = s then 1 else 0)
  let y (l : List ι) := total l (fun i => if p i = s then v i else 0)
  have a (l : List ι) : ∃ k : Nat, (k : Int) ≤ count l ∧ 2*(k:Int)-count l = y l := by
    induction l with
    | nil => exact ⟨0,by simp [count,total],by simp [count,total,y]⟩
    | cons i l ih =>
      obtain ⟨k,b,e⟩ := ih
      change ∃ t : Nat, (t : Int) ≤ (if p i = s then 1 else 0) + count l ∧
        2*(t:Int)-((if p i = s then 1 else 0)+count l) =
          (if p i = s then v i else 0)+y l
      by_cases c : p i = s
      · rw [ite_eq_left c, ite_eq_left c]
        rcases sign i with d|d
        · exact ⟨k+1,by omega,by omega⟩
        exact ⟨k,by omega,by omega⟩
      rw [ite_eq_right c, ite_eq_right c]
      exact ⟨k,by omega,by omega⟩
  obtain ⟨k,b,e⟩ := a I
  exact List.mem_map.mpr ⟨k,List.mem_range.mpr (show k < (count I).toNat+1 by omega), e⟩

theorem valid_of_signs {g : Input} {p : ι → Slot} (h : Counts I g p)
    (v : ι → Int) (sign : ∀ i, v i = 1 ∨ v i = -1) (s : total I v % 4 = 1) :
    Valid g (collect I p v) := by
  have c := cell_sum I v sign p
  unfold Counts at h
  rw [h] at c
  refine ⟨c .a,c .b,c .c,c .d,c .e,c .f,?_⟩
  have z := contraction I p v ⟨1,1,1,1,1,1⟩
  have a (t : Slot) : read ⟨1,1,1,1,1,1⟩ t = 1 := by cases t <;> rfl
  simp only [a,Int.one_mul,dot] at z
  exact z ▸ s

end Tetra

/-!
# The necessary trace and moment identities from the two integer Grams

The shift by 28 is on both sides. Diagonal entries of the shifted
Gram matrices are one, an explicit part of the hypotheses.
-/
namespace Tetra
variable {ι : Type} (I : List ι)
abbrev Array2 (ι : Type) := ι → ι → Int

def trans (X : Array2 ι) (i j : ι) : Int := X j i

def product (v w : ι → Int) : Int := total I (fun i => v i * w i)

def applyTo (X : Array2 ι) (v : ι → Int) (i : ι) : Int := product I (X i) v

theorem comm (v w : ι → Int) : product I v w = product I w v := by
  apply replace
  intro i
  exact Int.mul_comm _ _

theorem compose (X Y : Array2 ι) (v : ι → Int) (i : ι) :
    applyTo I X (applyTo I Y v) i =
    total I (fun j => product I (X i) (trans Y j) * v j) := by
  simp only [applyTo,product,trans,←factor,←factor',Int.mul_assoc]
  exact swap I (fun k j => X i k * (Y k j * v j))

theorem adjoint (X : Array2 ι) (v w : ι → Int) :
    product I (applyTo I X v) w = product I (applyTo I (trans X) w) v := by
  simp only [applyTo,product,trans,←factor']
  rw [swap I (fun i j => X i j * v j * w i)]
  apply replace
  intro j
  apply replace
  intro i
  simp only [Int.mul_assoc,Int.mul_comm (v j) (w i)]

variable [DecidableEq ι]

def shift (i j : ι) : Int := if i = j then 28 else 0

theorem shift_symm (i j : ι) : shift i j = shift j i := by simp [shift,eq_comm]

structure Gram (X A : Array2 ι) : Prop where
  entries : ∀ i j, product I (X i) (X j) = A i j + shift i j
  diagonal : ∀ i, A i i = 1

theorem Gram.symm {X A : Array2 ι} (u : Gram I X A) (i j : ι) : A i j = A j i := by
  have r := comm I (X i) (X j)
  rw [u.entries,u.entries,shift_symm i j] at r
  omega

structure Complete : Prop where
  all : ∀ i, i ∈ I
  once : I.Nodup

theorem pluck (h : Complete I) (f : ι → Int) (i : ι) :
    total I (fun j => shift i j * f j) = 28*f i := by
  suffices ∀ L : List ι, L.Nodup →
      total L (fun j => shift i j * f j) = if i ∈ L then 28*f i else 0 from
    (this I h.once).trans (ite_eq_left (h.all i))
  intro L
  induction L with
  | nil => intro; simp [total]
  | cons a l ih =>
    intro u
    obtain ⟨aout,nd⟩ := List.nodup_cons.mp u
    change shift i a * f a + total l (fun j => shift i j * f j) = _
    rw [ih nd]
    by_cases e : i = a
    · subst i
      simp [shift,aout]
    simp [shift,e]

variable {X A B : Array2 ι}

theorem square_action (h : Complete I) (u : Gram I X A) (v : ι → Int) (i : ι) :
    applyTo I X (applyTo I (trans X) v) i = applyTo I A v i + 28*v i := by
  rw [compose]
  change total I (fun j => product I (X i) (X j) * v j) = _
  simp only [u.entries,Int.add_mul,plus,pluck I h]
  rfl

theorem intertwine (h : Complete I) (u : Gram I X A) (v : Gram I (trans X) B) (j : ι) :
    applyTo I A (trans X j) = applyTo I X (B j) := by
  funext i
  have a := square_action I h u (trans X j) i
  have b (k : ι) : applyTo I (trans X) (trans X j) k = B j k + shift j k :=
    (comm I _ _).trans (v.entries j k)
  change total I (fun k => X i k * applyTo I (trans X) (trans X j) k) =
    applyTo I A (trans X j) i + 28 * X i j at a
  have c (k : ι) : X i k * shift j k = shift j k * X i k := Int.mul_comm _ _
  simp only [b,Int.mul_add,c,plus,pluck I h] at a
  change total I (fun k => X i k * B j k) + 28*X i j =
    applyTo I A (trans X j) i + 28*X i j at a
  change applyTo I A (trans X j) i = total I (fun k => X i k * B j k)
  omega

def observables (A : Array2 ι) (x : ι → Int) : Key :=
  (product I (applyTo I A x) x,product I (applyTo I A x) (applyTo I A x))

def prescribed (B : Array2 ι) (j : ι) : Key :=
  (28 + product I (B j) (B j),
    28 * product I (B j) (B j) + product I (applyTo I B (B j)) (B j))

theorem moments (h : Complete I) (u : Gram I X A) (v : Gram I (trans X) B) (j : ι) :
    observables I A (trans X j) = prescribed I B j := by
  unfold observables prescribed
  rw [intertwine I h u v j,adjoint,adjoint I X (B j) (applyTo I X (B j))]
  apply Prod.ext
  · change product I (applyTo I (trans X) (trans X j)) (B j) = 28 + product I (B j) (B j)
    have b (k : ι) : applyTo I (trans X) (trans X j) k = B j k + shift j k :=
      (comm I _ _).trans (v.entries j k)
    simp only [product,b,Int.add_mul,plus,pluck I h,v.diagonal,Int.mul_one]
    exact Int.add_comm _ _
  · change product I (applyTo I (trans X) (applyTo I X (B j))) (B j) = _
    have a (i : ι) : applyTo I (trans X) (applyTo I X (B j)) i =
        applyTo I B (B j) i + 28*B j i := square_action I h v (B j) i
    simp only [product,a,Int.add_mul,plus,Int.mul_assoc,factor]
    exact Int.add_comm _ _

def traceSquare (B : Array2 ι) := total I (fun i => product I (B i) (B i))

theorem traces (h : Complete I) (u : Gram I X A) (v : Gram I (trans X) B) :
    traceSquare I A = traceSquare I B := by
  have r (j : ι) : total I (fun i => applyTo I A (trans X j) i * X i j) =
      28 + product I (B j) (B j) := congrArg Prod.fst (moments I h u v j)
  have s (i : ι) : total I (fun j => applyTo I B (X i) j * X i j) =
      28 + product I (A i) (A i) := congrArg Prod.fst (moments I h v u i)
  have e (j i : ι) : applyTo I A (trans X j) i = applyTo I B (X i) j :=
    (congrFun (intertwine I h u v j) i).trans (comm I (X i) (B j))
  have t := swap I (fun j i => applyTo I A (trans X j) i * X i j)
  simp only [r] at t
  simp only [e,s,plus] at t
  exact (Int.add_left_cancel t).symm

end Tetra

/-!
# Application to actual sign matrices with both Grams in the table

No compatibility assumptions about moments are needed. The two shifted
Grams must be among the explicit 67 inputs. The derivation of that list
under a rank and determinant hypothesis is separate.
-/
namespace Tetra
variable {ι : Type} (I : List ι)
variable {g h : Input} {p q : ι → Slot} {X : Array2 ι}

theorem compressed_action (p : ι → Slot) (v : ι → Int) (g : Input) :
    applyTo I (expanded g p) v = (fun i => read (mul g (collect I p v)) (p i)) := by
  funext i
  change total I (fun j => read (row g (p i)) (p j) * v j) = _
  rw [contraction]
  cases p i <;> rfl

theorem compressed_obs (c : Counts I g p) (v : ι → Int) :
    observables I (expanded g p) v = signature g (collect I p v) := by
  simp only [observables,compressed_action,product,signature]
  rw [sum_norm I c,contraction]

theorem compressed_need (c : Counts I h q) (j : ι) :
    prescribed I (expanded h q) j = need h (row h (q j)) := by
  have eq : expanded h q j = fun k => read (row h (q j)) (q k) := rfl
  unfold prescribed
  rw [compressed_action,eq]
  simp only [product,weighted I c]
  rw [sum_norm I c,contraction,weighted I c]
  rfl

theorem compressed_trace (c : Counts I g p) :
    traceSquare I (expanded g p) = (summarize g).trace2 := by
  let z := vector (fun t => norm g (row g t))
  have a (i : ι) : product I (expanded g p i) (expanded g p i) = read z (p i) := by
    unfold z
    rw [read_vector]
    exact sum_norm I c (row g (p i))
  simp only [traceSquare,a,sum_any I c]
  rfl

theorem needed {t : Key} (v : t ∈ (summarize h).need) :
    ∃ s, read h.w s ≠ 0 ∧ need h (row h s) = t := by
  have a (s : Slot) (u : t ∈ required h (read h.w s) (row h s)) :
      ∃ k, read h.w k ≠ 0 ∧ need h (row h k) = t := by
    by_cases e : read h.w s = 0
    · simp [required,e] at u
    exact ⟨s,e,(by simpa [required,e] using u : t = need h (row h s)).symm⟩
  simp only [summarize,List.mem_append] at v
  rcases v with (((((v|v)|v)|v)|v)|v)
  · exact a .a v
  · exact a .b v
  · exact a .c v
  · exact a .d v
  · exact a .e v
  exact a .f v

variable [DecidableEq ι]

structure Matches (g : Input) (p : ι → Slot) (X : Array2 ι) : Prop where
  sizes : Counts I g p
  gram : Gram I X (expanded g p)
  sums : ∀ i, total I (X i) % 4 = 1

theorem column_moments (l : Complete I)
    (a : Matches I g p X) (b : Matches I h q (trans X)) (j : ι) :
    signature g (collect I p (trans X j)) = need h (row h (q j)) := by
  rw [← compressed_obs I a.sizes,← compressed_need I b.sizes]
  exact moments I l a.gram b.gram j

theorem fits_of_matches (l : Complete I)
    (sign : ∀ i j, X i j = 1 ∨ X i j = -1)
    (a : Matches I g p X) (b : Matches I h q (trans X)) : Fits g h := by
  intro t v
  obtain ⟨s,z,eq⟩ := needed v
  obtain ⟨j,rfl⟩ := present I b.sizes z
  refine ⟨collect I p (trans X j),?_,(column_moments I l a b j).trans eq⟩
  exact valid_of_signs I a.sizes _ (fun i => sign i j) (b.sums j)

theorem classify (l : Complete I) (hg : g ∈ inputs) (hh : h ∈ inputs)
    (sign : ∀ i j, X i j = 1 ∨ X i j = -1)
    (a : Matches I g p X) (b : Matches I h q (trans X)) :
    ((g = g10 ∨ g = g21) ∧ h = g24) ∨ ((h = g10 ∨ h = g21) ∧ g = g24) := by
  apply forced hg hh
  · rw [← compressed_trace I a.sizes,← compressed_trace I b.sizes]
    exact traces I l a.gram b.gram
  · exact fits_of_matches I l sign a b
  exact fits_of_matches I l (fun i j => sign j i) b a

abbrev Order := Fin 29
abbrev indices := List.finRange 29

theorem order29 {X : Array2 Order} {p q : Order → Slot}
    (hg : g ∈ inputs) (hh : h ∈ inputs)
    (sign : ∀ i j, X i j = 1 ∨ X i j = -1)
    (a : Matches indices g p X) (b : Matches indices h q (trans X)) :
    ((g = g10 ∨ g = g21) ∧ h = g24) ∨ ((h = g10 ∨ h = g21) ∧ g = g24) :=
  classify indices ⟨List.mem_finRange,List.nodup_finRange 29⟩ hg hh sign a b

#check order29
#print axioms order29
end Tetra
