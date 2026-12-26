import Tetra.Witness

/-!
# Recover an order-28 Hadamard matrix

The input is any realization of either of the two Gram pairs, oriented
so that the shifted column Gram has type 24. Each surviving row keeps
its 25 entries outside the class of size four. The other three entries
are determined by the position of the unique plus in that class.
-/
namespace Tetra
namespace Inverse
variable {ι : Type}

def part (l : List ι) (p : ι → Slot) (s : Slot) := l.filter fun i => p i == s
def rest (l : List ι) (p : ι → Slot) (s : Slot) := l.filter fun i => !(p i == s)

theorem selected (l : List ι) (p : ι → Slot) (s : Slot) (v : ι → Int) :
    total (part l p s) v = read (collect l p v) s := by
  rw [collect,read_vector]
  unfold total part
  induction l with
  | nil => rfl
  | cons i l ih =>
    by_cases u : p i = s <;> simp [u,ih]

theorem total_one (l : List ι) : total l (fun _ => 1) = (l.length : Int) := by
  unfold total
  induction l with
  | nil => rfl
  | cons _ _ ih => simp [ih,Int.add_comm]

theorem cardinality {l : List ι} {g : Input} {p : ι → Slot}
    (c : Counts l g p) (s : Slot) : ((part l p s).length : Int) = read g.w s := by
  rw [← total_one, selected, show collect l p (fun _ => 1) = g.w from c]

theorem genuine {g : Input} {p : Order → Slot}
    (c : Counts indices g p) (i : Order) : read g.w (p i) ≠ 0 := by
  have a : i ∈ part indices p (p i) :=
    List.mem_filter.mpr ⟨List.mem_finRange i,by simp⟩
  have b := List.length_pos_of_mem a
  rw [← cardinality c]
  omega

theorem split_total (l : List ι) (p : ι → Slot) (s : Slot) (v : ι → Int) :
    total (rest l p s) v + total (part l p s) v = total l v := by
  unfold total part rest
  induction l with
  | nil => rfl
  | cons i l ih =>
    by_cases u : p i = s <;> simp only [List.filter_cons,u,beq_self_eq_true,
      Bool.not_true,List.map_cons,List.sum_cons,ite_true,Bool.false_eq_true,ite_false]
    · omega
    have r : (p i == s) = false := by simp [u]
    simp only [r,Bool.not_false,ite_true,Bool.false_eq_true,ite_false,List.map_cons,List.sum_cons]
    omega

theorem partition (l : List ι) (p : ι → Slot) (s : Slot) :
    ((rest l p s).length : Int) + (part l p s).length = l.length := by
  simpa only [total_one] using split_total l p s (fun _ => 1)

def bin (l : List Int) : Prop := ∀ n ∈ l, n = 1 ∨ n = -1

def words : List (List Int) :=
  [[1,-1,-1,-1],[-1,1,-1,-1],[-1,-1,1,-1],[-1,-1,-1,1]]

def tags : List (List Int) :=
  [[1,1,1],[1,-1,-1],[-1,1,-1],[-1,-1,1]]

def extra (x : List Int) : List Int :=
  if x = [1,-1,-1,-1] then [1,1,1] else
  if x = [-1,1,-1,-1] then [1,-1,-1] else
  if x = [-1,-1,1,-1] then [-1,1,-1] else [-1,-1,1]

def inner (x y : List Int) := (List.zipWith (· * ·) x y).sum

theorem word {x : List Int} (s : bin x) (l : x.length = 4) (a : x.sum = -2) :
    x ∈ words := by
  match x with
  | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_::_ => simp at l
  | [v,w,y,z] =>
    have u := s v (by simp)
    have k := s w (by simp)
    have t := s y (by simp)
    have r := s z (by simp)
    simp only [List.sum_cons,List.sum_nil] at a
    rcases u with rfl|rfl <;> rcases k with rfl|rfl <;>
      rcases t with rfl|rfl <;> rcases r with rfl|rfl <;> first | omega | decide

theorem word_facts {x : List Int} (u : x ∈ words) :
    (extra x).length = 3 ∧ extra x ∈ tags ∧ bin (extra x) := by
  simp only [words,List.mem_cons,List.not_mem_nil,or_false] at u
  rcases u with rfl|rfl|rfl|rfl <;> simp [extra,tags,bin]

theorem change_inner {x y : List Int} (u : x ∈ words) (v : y ∈ words) :
    inner (extra x) (extra y) = inner x y - 1 := by
  simp only [words,List.mem_cons,List.not_mem_nil,or_false] at u v
  rcases u with rfl|rfl|rfl|rfl <;> rcases v with rfl|rfl|rfl|rfl <;> decide

theorem inner_append {x y : List Int} (e : x.length = y.length) (u v : List Int) :
    inner (x ++ u) (y ++ v) = inner x y + inner u v := by
  unfold inner
  induction x generalizing y with
  | nil => cases y <;> simp_all
  | cons a x ih =>
    cases y with
    | nil => simp at e
    | cons b y =>
      simp only [List.length_cons,Nat.add_right_cancel_iff] at e
      simp only [List.cons_append,List.zipWith_cons_cons,List.sum_cons,ih e,Int.add_assoc]

theorem inner_map (l : List ι) (v w : ι → Int) :
    inner (l.map v) (l.map w) = product l v w := by
  unfold inner product total
  induction l with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons,List.zipWith_cons_cons,List.sum_cons,ih]

def distinguished (g : Input) : Slot := if g.label = 10 then .d else .c

def keptRows (g : Input) (p : Order → Slot) := rest indices p (distinguished g)

def letters (X : Array2 Order) (q : Order → Slot) (i : Order) :=
  (part indices q .b).map (X i)

def recover (X : Array2 Order) (q : Order → Slot) (i : Order) :=
  (rest indices q .b).map (X i) ++ extra (letters X q i)

structure Hadamard28 (R : List Order) (H : Order → List Int) : Prop where
  size : R.length = 28
  distinct : R.Nodup
  width : ∀ i ∈ R, (H i).length = 28
  signs : ∀ i ∈ R, bin (H i)
  gram : ∀ i ∈ R, ∀ j ∈ R, inner (H i) (H j) = if i = j then 28 else 0

variable {X : Array2 Order} {p q : Order → Slot} {g : Input}

structure Oriented (g : Input) (X : Array2 Order) (p q : Order → Slot) : Prop where
  signs : ∀ i j, X i j = 1 ∨ X i j = -1
  which : g = g10 ∨ g = g21
  rows : Matches indices g p X
  cols : Matches indices g24 q (trans X)

theorem not_dist {i} (e : i ∈ keptRows g p) : p i ≠ distinguished g := by
  exact fun d => by simp [keptRows,rest,d] at e

theorem sizes (c : Oriented g X p q) :
    (part indices p (distinguished g)).length = 1 ∧ (keptRows g p).length = 28 ∧
    (part indices q .b).length = 4 ∧ (rest indices q .b).length = 25 := by
  have u := cardinality c.rows.sizes (distinguished g)
  have v := cardinality c.cols.sizes .b
  have w := partition indices p (distinguished g)
  have z := partition indices q .b
  have len : indices.length = 29 := List.length_finRange
  have d : read g.w (distinguished g) = 1 := by
    rcases c.which with rfl|rfl <;> rfl
  change ((part indices q .b).length : Int) = 4 at v
  unfold keptRows
  omega

theorem panel (c : Oriented g X p q) {i j} (u : i ∈ keptRows g p) (v : j ∈ keptRows g p) :
    expanded g p i j = 1 := by
  have f := genuine c.rows.sizes i
  have h := genuine c.rows.sizes j
  have w := not_dist u
  have z := not_dist v
  unfold expanded
  generalize p i = s at f w ⊢
  generalize p j = t at h z ⊢
  rcases c.which with rfl|rfl <;> cases s <;> cases t <;> first
    | rfl
    | exact absurd rfl f
    | exact absurd rfl h
    | exact absurd rfl w
    | exact absurd rfl z

theorem correct (c : Oriented g X p q) {i} (u : i ∈ keptRows g p) :
    letters X q i ∈ words := by
  apply word
  · intro n e
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp e
    exact c.signs i j
  · rw [letters,List.length_map,(sizes c).2.2.1]
  change total (part indices q .b) (X i) = -2
  rw [selected,equality_sums c.signs c.which c.rows c.cols]
  have w := not_dist u
  have f := genuine c.rows.sizes i
  generalize p i = s at w f ⊢
  rcases c.which with rfl|rfl <;> cases s <;> first
    | rfl
    | exact absurd rfl f
    | exact absurd rfl w

theorem hadamard (c : Oriented g X p q) :
    Hadamard28 (keptRows g p) (recover X q) := by
  refine ⟨(sizes c).2.1,(List.nodup_finRange 29).filter (fun i => !(p i == distinguished g)),?_,?_,?_⟩
  · intro i hi
    rw [recover,List.length_append,List.length_map,(sizes c).2.2.2,
        (word_facts (correct c hi)).1]
  · intro i hi n hn
    rcases List.mem_append.mp hn with u|u
    · obtain ⟨j,_,rfl⟩ := List.mem_map.mp u
      exact c.signs i j
    exact (word_facts (correct c hi)).2.2 n u
  intro i hi j hj
  rw [recover,recover,inner_append (by simp),inner_map,
      change_inner (correct c hi) (correct c hj),letters,letters,inner_map]
  have z := split_total indices q .b (fun k => X i k * X j k)
  change product (rest indices q .b) (X i) (X j) + product (part indices q .b) (X i) (X j) =
    product indices (X i) (X j) at z
  rw [c.rows.gram.entries,panel c hi hj,shift] at z
  omega

theorem congr_mem {l : List ι} {f h : ι → Int} (a : ∀ i ∈ l, f i = h i) :
    total l f = total l h := by
  unfold total
  exact congrArg List.sum (List.map_congr_left a)

theorem constant (l : List ι) (z : Int) : total l (fun _ => z) = z * l.length := by
  have u := factor l z (fun _ => 1)
  simpa only [Int.mul_one,total_one] using u

theorem exchange (l k : List ι) (f : ι → ι → Int) :
    total l (fun i => total k (f i)) = total k (fun j => total l (fun i => f i j)) := by
  induction l with
  | nil =>
    change 0 = total k (fun _ => 0)
    exact (zero k).symm
  | cons i l ih =>
    change total k (f i) + total l (fun r => total k (f r)) =
      total k (fun j => f i j + total l (fun r => f r j))
    exact (congrArg (total k (f i) + ·) ih).trans (plus k _ _).symm

theorem all_plus (l : List ι) (v : ι → Int) (s : ∀ i, v i = 1 ∨ v i = -1)
    (z : total l v = (l.length : Int)) : ∀ j ∈ l, v j = 1 := by
  have upper (u : List ι) : total u v ≤ (u.length : Int) := by
    induction u with
    | nil => exact Int.le_refl _
    | cons i r ih =>
      change v i + total r v ≤ (((r.length+1 : Nat)) : Int)
      have := s i
      omega
  induction l with
  | nil => simp
  | cons i l ih =>
    change v i + total l v = ((l.length+1 : Nat) : Int) at z
    have z₁ := upper l
    have z₂ := s i
    intro j hj
    rcases List.mem_cons.mp hj with rfl|e
    · omega
    exact ih (by omega) j e

theorem top_row (c : Oriented g X p q) {i} (u : p i = distinguished g)
    {j} (v : q j ≠ .b) : X i j = 1 := by
  have z : total (part indices q (q j)) (X i) = ((part indices q (q j)).length : Int) := by
    rw [selected,cardinality c.cols.sizes,equality_sums c.signs c.which c.rows c.cols,u]
    generalize q j = s at v ⊢
    rcases c.which with rfl|rfl <;> cases s <;> first | rfl | exact absurd rfl v
  exact all_plus _ _ (c.signs i) z j (List.mem_filter.mpr ⟨List.mem_finRange j,by simp⟩)

theorem four_sum (c : Oriented g X p q) (i : Order) :
    total (part indices q .b) (X i) = if p i = distinguished g then -4 else -2 := by
  rw [selected,equality_sums c.signs c.which c.rows c.cols]
  have f := genuine c.rows.sizes i
  generalize p i = s at f ⊢
  rcases c.which with rfl|rfl <;> cases s <;> first | rfl | exact absurd rfl f

theorem marked (c : Oriented g X p q) {j : Order} (v : q j ≠ .b) :
    total (keptRows g p) (trans X j) = if q j = .a then -4 else -12 := by
  let u (i : Order) := X i j * total (part indices q .b) (X i)
  have a : total (rest indices p (distinguished g)) u =
      total (keptRows g p) (trans X j) * -2 := by
    rw [← factor']
    apply congr_mem
    intro i hi
    unfold u
    rw [four_sum c,ite_eq_right (not_dist hi)]
    rfl
  have b : total (part indices p (distinguished g)) u = -4 := by
    have e : total (part indices p (distinguished g)) u =
        total (part indices p (distinguished g)) (fun _ => -4) := by
      apply congr_mem
      intro i hi
      have t : p i = distinguished g := eq_of_beq (List.mem_filter.mp hi).2
      unfold u
      rw [four_sum c,ite_eq_left t,top_row c t v,Int.one_mul]
    rw [e,constant,(sizes c).1]
    rfl
  have d (k : Order) (hk : k ∈ part indices q .b) :
      product indices (trans X j) (trans X k) = if q j = .a then 1 else 5 := by
    have t : q k = .b := eq_of_beq (List.mem_filter.mp hk).2
    have e : j ≠ k := fun eq => v (eq.symm ▸ t)
    rw [c.cols.gram.entries,shift,ite_eq_right e,Int.add_zero,expanded,t]
    have z := genuine c.cols.sizes j
    generalize q j = s at z v ⊢
    cases s <;> first | rfl | exact absurd rfl v | exact absurd rfl z
  have f : total indices u = (if q j = .a then 1 else 5) * 4 := by
    have z := exchange indices (part indices q .b) (fun i k => X i j * X i k)
    simp only [factor] at z
    have e := congr_mem d
    rw [constant,(sizes c).2.2.1] at e
    exact z.trans e
  have z := split_total indices p (distinguished g) u
  rw [a,b,f] at z
  by_cases h : q j = .a <;> simp only [h,ite_true,ite_false] at z ⊢ <;> omega

theorem inverse (c : Oriented g X p q) :
    Hadamard28 (keptRows g p) (recover X q) ∧
    (∀ i ∈ keptRows g p, extra (letters X q i) ∈ tags) ∧
    (∀ j, q j ≠ .b →
      total (keptRows g p) (trans X j) = if q j = .a then -4 else -12) :=
  ⟨hadamard c,fun _ hi => (word_facts (correct c hi)).2.1,fun _ => marked c⟩

#print Hadamard28
#check inverse
#print axioms inverse
end Inverse
end Tetra
