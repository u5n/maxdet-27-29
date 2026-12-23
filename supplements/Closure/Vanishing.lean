import Closure.Final

/-! Evaluate only the entries demanded by the recurrence. No intermediate
matrix is materialized as an array when reducing these checks in the kernel. -/
namespace Exact.Light
open Matrix Exact.Tree
variable {n : ℕ}
def steps (G : Sq n) : List (Fin n) → Acc n
  | [] => ⟨1,G⟩
  | p::ps =>
    let a := steps G ps
    if a.d ≤ 0 then ⟨0,G⟩ else
      let z := a.entries
      ⟨z p p,Matrix.of fun i j => (z p p * z i j - z i p * z p j) / a.d⟩

theorem steps_eq (G : Sq n) (ps : List (Fin n)) : steps G ps = pivots G ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp only [steps,pivots,ih,advance,keep_eq]

def det (G : Sq n) (s : SetN n) := (steps G (order s)).d
theorem det_eq (G : Sq n) (s : SetN n) : det G s = principal G s := by
  rw [det,steps_eq];rfl

def partialOK (A : Sq n) (p : Fin n) (T : ℤ) (m : ℕ) : Bool :=
  let s := front n p.val
  let t := front n m
  let x := det A (insert p t)
  let r := n-(p.val+1)+1
  decide (0 < x ∧ T * det A t ^ r < det A s * x ^ r)
theorem partial_eq (A : Sq n) (p : Fin n) (T : ℤ) (m : ℕ) :
    partialOK A p T m = partOK A p T m := by
  simp only [partialOK,partOK,det_eq]

def extend (T : ℤ) (A : Sq n) (p : Fin n) : ℕ → List (Sq n)
  | 0 => [put A p p n]
  | m+1 =>
    if h : m < p.val then
      (extend T A p m).flatMap fun B =>
        ((alphabet n).map (put B p ⟨m,lt_trans h p.isLt⟩)).filter
          (fun C => partialOK C p T (m+1))
    else []

theorem extend_eq (T : ℤ) (A : Sq n) (p : Fin n) (m : ℕ) :
    extend T A p m = rows T A p m := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [extend,ih,partial_eq,rows]

def offer (B : Sq n) (p : Fin n) : Bool :=
  let s := front n p.val
  let x := det B s
  (order s).all fun i => decide (det B (insert p (s.erase i)) ≤ x)

def grow (T : ℤ) (p : Fin n) (A : Sq n) :=
  (extend T A p p.val).filter (fun B => offer B p)

theorem grow_eq (T : ℤ) (p : Fin n) : grow T p = Tree.next T p := by
  funext A
  simp only [grow,extend_eq,offer,det_eq,Tree.next,topOK,List.map_map,
    Function.comp_def,keep_eq]
  exact (List.map_id _).symm

def stage (n : ℕ) (T : ℤ) : ℕ → List (Sq n)
  | 0 => [0]
  | m+1 => if h : m<n then (stage n T m).flatMap (grow T ⟨m,h⟩) else []

theorem stage_eq (n : ℕ) (T : ℤ) (m : ℕ) : stage n T m = levels n T m := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [stage,ih,grow_eq,levels]

def sub (n : ℕ) (T : ℤ) (depth : ℕ) (A : Sq n) : ℕ → List (Sq n)
  | 0 => [A]
  | l+1 =>
    if h : depth+l < n then
      (sub n T depth A l).flatMap (grow T ⟨depth+l,h⟩)
    else []

theorem sub_eq (n : ℕ) (T : ℤ) (depth : ℕ) (A : Sq n) (l : ℕ) :
    sub n T depth A l = Blocks.descend n T depth A l := by
  induction l with
  | zero => rfl
  | succ l ih => simp only [sub,ih,grow_eq,Blocks.descend]

def check (n r i : ℕ) :=
  sub n (cut n r) 3 (((stage n (cut n r) 3)[i]?).getD 0) 2
end Exact.Light

namespace Exact.Blocks
open Exact.Tree
set_option maxHeartbeats 8000000
set_option maxRecDepth 26000

def prefixLeaves (n r i : ℕ) :=
  descend n (cut n r) 3 (((levels n (cut n r) 3)[i]?).getD 0) 2

theorem stop27 : (prefixLeaves 27 198087192576 0).isEmpty = true := by
  have h : (Light.check 27 198087192576 0).isEmpty = true := by decide +kernel
  simpa only [prefixLeaves,Light.check,Light.stage_eq,Light.sub_eq] using h

theorem stop29 : (prefixLeaves 29 4429211904320 3).isEmpty = true := by
  have h : (Light.check 29 4429211904320 3).isEmpty = true := by decide +kernel
  simpa only [prefixLeaves,Light.check,Light.stage_eq,Light.sub_eq] using h

theorem persists {n r i : ℕ} (e : (prefixLeaves n r i).isEmpty = true) (j : ℕ) :
    descend n (cut n r) 3 (((levels n (cut n r) 3)[i]?).getD 0) (2+j) = [] := by
  induction j with
  | zero => exact List.isEmpty_iff.mp e
  | succ j ih =>
    rw [Nat.add_succ,descend,ih]
    split <;> rfl

theorem empty27 : b27 0 = [] := by
  unfold b27 branch
  have e := persists stop27 22
  simp only [show 27-3 = 2+22 by decide,Fin.val_zero,e,List.flatMap_nil,List.filter_nil]

theorem empty29 : b29 3 = [] := by
  unfold b29 branch
  have e := persists stop29 24
  simp only [show 29-3 = 2+24 by decide,show (3 : Fin 4).val = 3 by decide,e,
    List.flatMap_nil,List.filter_nil]

theorem replay27_first : Replay 27 (b27 0) := by rw [empty27];simp [Replay]
theorem replay29_last : Replay 29 (b29 3) := by rw [empty29];simp [Replay]

def small27 (i : Fin 4) := b27 i.succ
def small29 (i : Fin 3) := b29 i.castSucc

theorem left27 (e : b27 0 = []) : Partition Final.need27 small27 := by
  intro x
  rw [partition27 x]
  constructor
  · rintro ⟨i,hi⟩
    by_cases z : i = 0
    · rw [z,e] at hi;exact (List.not_mem_nil hi).elim
    let l : Fin 4 := ⟨i.val-1,by omega⟩
    refine ⟨l,?_⟩
    unfold small27
    rw [show l.succ = i by apply Fin.ext; simp [l];omega]
    exact hi
  rintro ⟨i,hi⟩
  exact ⟨i.succ,hi⟩

theorem left29 (e : b29 3 = []) : Partition Final.need29 small29 := by
  intro x
  rw [partition29 x]
  constructor
  · rintro ⟨i,hi⟩
    by_cases z : i = 3
    · rw [z,e] at hi;exact (List.not_mem_nil hi).elim
    let l : Fin 3 := ⟨i.val,by omega⟩
    exact ⟨l,hi⟩
  rintro ⟨i,hi⟩
  exact ⟨i.castSucc,hi⟩

theorem remainder27 : Replay 27 Final.need27 ↔ Checked small27 :=
  exact_blocks (L:=Final.need27) (C:=small27)
    (fun _ _ m => Final.valid27 _ _ (List.mem_filter.mp m).1) (left27 empty27)

theorem remainder29 : Replay 29 Final.need29 ↔ Checked small29 :=
  exact_blocks (L:=Final.need29) (C:=small29)
    (fun _ _ m => Final.valid29 _ _ (List.mem_filter.mp m).1) (left29 empty29)

theorem finish27 (h : Checked small27) : Optimal 27 13293406466724593664 :=
  by_blocks27 (eq27.mp (remainder27.mpr h))

theorem finish29 (h : Checked small29) : Optimal 29 1188957517256767569920 :=
  by_blocks29 (eq29.mp (remainder29.mpr h))
end Exact.Blocks
#print axioms Exact.Blocks.replay27_first
#print axioms Exact.Blocks.replay29_last
#check Exact.Blocks.remainder27
#check Exact.Blocks.remainder29
#check Exact.Blocks.finish27
#check Exact.Blocks.finish29
#print axioms Exact.Blocks.finish27
#print axioms Exact.Blocks.finish29

namespace Exact.Light
open Exact.Tree
variable {n r u : ℕ}

def emit (r u : ℕ) (bad : List Item) (G : Sq n) : Catalogue n :=
  let z := det G Finset.univ
  let a := readK n z
  if r < a ∧ a ≤ u ∧ z = cut n a ∧ residueOK G = true ∧ known a G bad = false then
    [(a,G)]
  else []

theorem emit_eq (r u : ℕ) (bad : List Item) : @emit n r u bad = Tree.emit r u bad := by
  funext G
  simp only [emit,det_eq,Tree.emit]

def work (n r u i : ℕ) (bad : List Item) (p f : ℕ × Sq n → Bool) :=
  let root := ((stage n (cut n r) 3)[i]?).getD 0
  let leaves := sub n (cut n r) 3 root (n-3)
  ((leaves.flatMap (emit r u bad)).filter p).filter f

def jobs27 (i : Fin 4) : Catalogue 27 :=
  work 27 198087192576 252500463604 i.succ.val removed27 Final.good27 Final.real27
def jobs29 (i : Fin 3) : Catalogue 29 :=
  work 29 4429211904320 5046634155845 i.castSucc.val removed29 Final.good29 Final.real29

theorem match27 : jobs27 = Blocks.small27 := by
  funext i
  simp only [jobs27,work,sub_eq,stage_eq,emit_eq,Blocks.small27,Blocks.b27,Blocks.branch]

theorem match29 : jobs29 = Blocks.small29 := by
  funext i
  simp only [jobs29,work,sub_eq,stage_eq,emit_eq,Blocks.small29,Blocks.b29,Blocks.branch]

theorem exact27 : Replay 27 Final.need27 ↔ Blocks.Checked jobs27 := by
  rw [match27];exact Blocks.remainder27
theorem exact29 : Replay 29 Final.need29 ↔ Blocks.Checked jobs29 := by
  rw [match29];exact Blocks.remainder29

theorem from_jobs27 (h : Blocks.Checked jobs27) : Optimal 27 13293406466724593664 :=
  Final.if_checked27 (Final.need27_iff.mp (exact27.mpr h))
theorem from_jobs29 (h : Blocks.Checked jobs29) : Optimal 29 1188957517256767569920 :=
  Final.if_checked29 (Final.need29_iff.mp (exact29.mpr h))
end Exact.Light
#check Exact.Light.from_jobs27
#check Exact.Light.from_jobs29
#print axioms Exact.Light.from_jobs27
#print axioms Exact.Light.from_jobs29

namespace Exact.Light
open Exact.Tree Exact.Blocks

def rest27 (i : Fin 3) := jobs27 i.succ

theorem remove_first (e0 : jobs27 0 = []) : Partition Final.need27 rest27 := by
  have pr : Partition Final.need27 jobs27 := by rw [match27];exact Blocks.left27 Blocks.empty27
  intro x
  rw [pr x]
  constructor
  · rintro ⟨i,hi⟩
    by_cases z : i = 0
    · rw [z,e0] at hi;exact (List.not_mem_nil hi).elim
    let l : Fin 3 := ⟨i.val-1,by omega⟩
    refine ⟨l,?_⟩
    unfold rest27
    rw [show l.succ = i by apply Fin.ext; simp [l];omega]
    exact hi
  rintro ⟨i,hi⟩
  exact ⟨i.succ,hi⟩

theorem remove_two (e1 : jobs29 1 = []) (e2 : jobs29 2 = []) :
    ∀ x, x ∈ Final.need29 ↔ x ∈ jobs29 0 := by
  have pr : Partition Final.need29 jobs29 := by rw [match29];exact Blocks.left29 Blocks.empty29
  intro x
  rw [pr x]
  constructor
  · rintro ⟨i,hi⟩
    rcases show i=0 ∨ i=1 ∨ i=2 by omega with e|e|e
    · rw [← e];exact hi
    · rw [e,e1] at hi;exact (List.not_mem_nil hi).elim
    · rw [e,e2] at hi;exact (List.not_mem_nil hi).elim
  exact fun h => ⟨0,h⟩

theorem replay_congr {n : ℕ} {L M : Catalogue n} (h : ∀ x, x ∈ L ↔ x ∈ M) :
    Replay n L ↔ Replay n M := by
  unfold Replay
  simp only [h]

theorem smaller27 (e0 : jobs27 0 = []) : Replay 27 Final.need27 ↔ Checked rest27 :=
  exact_blocks (L:=Final.need27) (C:=rest27)
    (fun _ _ m => Final.valid27 _ _ (List.mem_filter.mp m).1) (remove_first e0)

theorem smaller29 (e1 : jobs29 1 = []) (e2 : jobs29 2 = []) :
    Replay 29 Final.need29 ↔ testPairs (jobs29 0) = true := by
  have h := remove_two e1 e2
  have p : VerifiedInput (jobs29 0) := fun k G m =>
    Final.valid29 _ _ (List.mem_filter.mp ((h (k,G)).mpr m)).1
  exact (replay_congr h).trans (pair_iff p).symm
end Exact.Light

/-! The next certificates run on entire subtrees, using the entrywise
recurrences proved equal to the array implementation above. -/
namespace Exact.Light
open Exact.Tree Exact.Blocks
set_option maxHeartbeats 7000000
set_option maxRecDepth 25000

theorem stop27zero : jobs27 0 = [] :=
  List.isEmpty_iff.mp (by decide +kernel)
theorem stop29one : jobs29 1 = [] :=
  List.isEmpty_iff.mp (by decide +kernel)
theorem stop29two : jobs29 2 = [] :=
  List.isEmpty_iff.mp (by decide +kernel)

theorem remaining27 : Replay 27 Final.need27 ↔ Checked rest27 :=
  smaller27 stop27zero
theorem remaining29 : Replay 29 Final.need29 ↔ testPairs (jobs29 0) = true :=
  smaller29 stop29one stop29two

theorem reduce27 (h : Checked rest27) : Optimal 27 13293406466724593664 :=
  Final.if_checked27 (Final.need27_iff.mp (remaining27.mpr h))
theorem reduce29 (h : testPairs (jobs29 0) = true) : Optimal 29 1188957517256767569920 :=
  Final.if_checked29 (Final.need29_iff.mp (remaining29.mpr h))
end Exact.Light

#check Exact.Light.remaining27
#check Exact.Light.remaining29
#check Exact.Light.reduce27
#check Exact.Light.reduce29
#print axioms Exact.Light.reduce27
#print axioms Exact.Light.reduce29

/-! An alternative, covered catalogue. Every prefix is relabelled,
then complete equality of all entries is required for merging.
This need not find every isomorphism. -/
namespace Exact.Direct
open Exact.Tree
variable {n : ℕ}
theorem lookup (f : Word n → ℤ) (l : List (Word n)) (t : ℤ) :
    (index f l).getD t [] = l.filter (fun x => decide (f x = t)) := by
  induction l with
  | nil => simp [index]
  | cons x xs ih =>
    rw [index,Std.HashMap.getD_insert,List.filter_cons]
    split
    · next h =>
      have eq : f x = t := beq_iff_eq.mp h
      simp only [eq,ih,decide_true,ite_true]
    · next h =>
      have ne : f x ≠ t := fun eq => h (beq_iff_eq.mpr eq)
      simp [ne,ih]

def matched (G : Sq n) (k : ℕ) (c : Word n) (s : SetN n) : List (Word n) :=
  let modl := 2*(k:ℤ)
  let left := pieces G (order s)
  let target := ∑ i, c i
  (pieces G (order sᶜ)).flatMap fun y =>
    (left.filter fun x =>
      decide (keySum c s x % modl = (target - keySum c sᶜ y) % modl)).map fun x => splice s x y

theorem meet_eq (G : Sq n) (k : ℕ) (c : Word n) (s : SetN n) :
    meet G k c s = matched G k c s := by
  simp only [meet,matched,lookup]

def signals (G : Sq n) (k : ℕ) : List Triple :=
  let K := (solve G k).value
  let p := powers G
  ((matched G k (coeff K (weights n)) (front n (n/2))).filter (strength G k K)).map fun v =>
    (form G v,form p.1.value v,form p.2.1.value v)

theorem signals_eq (G : Sq n) (k : ℕ) : collection G k = signals G k := by
  simp only [collection,flags,signals,meet_eq]

/-- Avoid the composite-key hash in kernel reductions. -/
def pairs (L : Catalogue n) : Bool :=
  L.all fun p => L.all fun z =>
    if z.1 = p.1 ∧ moments z.2 = moments p.2 then !fits (signals p.2 p.1) z.2 else true

theorem equivalent (L : Catalogue n) : testPairs L = pairs L := by
  apply Bool.eq_iff_iff.mpr
  simp only [pairs,testPairs,signals_eq,List.all_eq_true]
  constructor
  · rintro h ⟨k,G⟩ hG ⟨l,H⟩ hH
    dsimp only
    split
    · next ht =>
      obtain ⟨rfl,he⟩ := ht
      exact h _ hG H (in_group.mpr ⟨hH,he⟩)
    · rfl
  · rintro h ⟨k,G⟩ hG H mem
    obtain ⟨hH,he⟩ := in_group.mp mem
    simpa only [he, and_self,ite_true] using h _ hG _ hH
end Exact.Direct

namespace Exact.Quotient
open Matrix Exact.Tree
variable {n d : ℕ} {G A : Sq n} {s : SetN n} {T : ℤ}

def choose (w : Fin n → ℕ) (i : Fin n) : List (Fin n) → Fin n
  | [] => i
  | j::l =>
    let y := choose w i l
    if w j < w y then j else y

theorem choice (w : Fin n → ℕ) (i : Fin n) (l : List (Fin n)) :
    choose w i l ∈ i::l := by
  induction l with
  | nil => simp [choose]
  | cons j l ih =>
    rw [choose];split
    · simp
    · simp only [List.mem_cons] at ih ⊢;tauto

/-- The base-(n+1) sum records the multiplicity of each incident label.
Colour ties affect efficiency, but no decision relies on uniqueness. -/
def paint (A : Sq n) (s : SetN n) (i : Fin n) : ℕ :=
  ∑ j ∈ s, (n+1)^(A i j + n).toNat

def improve (A : Sq n) (s : SetN n) (h : Fin n → ℕ) (i : Fin n) :=
  h i * ((n+1)^(4*n+2)) + ∑ j ∈ s, h j*(n+1)^(A i j + n).toNat

def colour (A : Sq n) (s : SetN n) : Fin n → ℕ :=
  let h := Array.ofFn (paint A s)
  let v := Array.ofFn (improve A s (fun i => h[i.val]!))
  fun i => v[i.val]!

def sorted (A : Sq n) : List (Fin n) → (Fin n → ℕ) → Equiv.Perm (Fin n) → Equiv.Perm (Fin n)
  | [], _, e => e
  | i::l, w, e =>
    let y := choose w i l
    let f := (Equiv.swap i y).trans e
    let new := Array.ofFn (fun j : Fin n =>
      w (Equiv.swap i y j) * (2*n+1) + (A (f i) (f j) + n).toNat)
    sorted A l (fun j => new[j.val]!) f

theorem stable (A : Sq n) (l : List (Fin n)) (w : Fin n → ℕ)
    (e : Equiv.Perm (Fin n)) (x : Fin n) (h : x ∉ l) : sorted A l w e x = e x := by
  induction l generalizing w e with
  | nil => rfl
  | cons i l ih =>
    have ne : x ≠ choose w i l := fun eq => h (eq.symm ▸ choice w i l)
    simp only [List.mem_cons,not_or] at h
    rw [sorted,ih _ _ h.2,Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne h.1 ne]

def orient (A : Sq n) (s : SetN n) :=
  sorted A (order s) (colour A s) (Equiv.refl _)

theorem stays (A : Sq n) (s : SetN n) {x} (hx : x ∈ s) : orient A s x ∈ s := by
  by_contra miss
  have z : orient A s x ∉ order s := by simpa [order] using miss
  have e : orient A s (orient A s x) = orient A s x :=
    stable A (order s) (colour A s) (Equiv.refl _) _ z
  apply miss
  rw [(orient A s).injective e];exact hx

def norm (A : Sq n) (s : SetN n) : Sq n := A.submatrix (orient A s) (orient A s)
def pack (A : Sq n) : Coeff := List.ofFn (fun i => List.ofFn (fun j => A i j))

theorem unpack (A : Sq n) : table n (pack A) = A := by
  ext i j
  simp [table,pack,get]

def mergeSpec (s : SetN n) (l : List (Sq n)) : List (Sq n) :=
  (l.map fun A => pack (norm A s)).eraseDups.map
    (fun v => (keep (table n v)).value)

/-- Cache the permutation once per matrix. -/
@[noinline] def mapped (A : Sq n) (s : SetN n) : Coeff :=
  let f := Array.ofFn (orient A s)
  let p := fun i : Fin n => f[i.val]?.getD i
  pack (A.submatrix p p)

theorem mapped_eq (A : Sq n) (s : SetN n) : mapped A s = pack (norm A s) := by
  have h : (fun i : Fin n => (Array.ofFn (orient A s))[i.val]?.getD i) = orient A s := by
    funext i
    simp
  unfold mapped
  dsimp only
  rw [h]
  rfl

def merge (s : SetN n) (l : List (Sq n)) : List (Sq n) :=
  (l.map fun A => mapped A s).eraseDups.map
    (fun v => keep (table n v)) |>.map Stored.value

theorem merge_eq (s : SetN n) (l : List (Sq n)) : merge s l = mergeSpec s l := by
  simp [merge,mapped_eq,mergeSpec,Function.comp_def]

theorem merged {l : List (Sq n)} (mem : A ∈ l) (s : SetN n) :
    norm A s ∈ merge s l := by
  rw [merge_eq]
  apply List.mem_map.mpr
  refine ⟨pack (norm A s),?_,by rw [keep_eq,unpack]⟩
  rw [List.mem_eraseDups]
  exact List.mem_map.mpr ⟨A,mem,rfl⟩

theorem relabel {e : Equiv.Perm (Fin n)} (a : Agrees A G e s) :
    Agrees (norm A s) G ((orient A s).trans e) s :=
  fun _ hi _ hj => a _ (stays _ _ hi) _ (stays _ _ hj)

theorem stable_map (A : Sq n) (s : SetN n) (e : Equiv.Perm (Fin n)) :
    s.map ((orient A s).trans e).toEmbedding = s.map e.toEmbedding := by
  apply Finset.eq_of_subset_of_card_le
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hz
    exact Finset.mem_map.mpr ⟨_,stays A s hx,rfl⟩
  simp

def levels (n : ℕ) (T : ℤ) : ℕ → List (Sq n)
  | 0 => [0]
  | m+1 =>
    if h : m < n then merge (front n (m+1)) ((levels n T m).flatMap (Tree.next T ⟨m,h⟩))
    else []
theorem route_complete (c : Candidate G d) {s : SetN n} (path : Reach G T s) :
    ∃ A ∈ levels n T s.card, ∃ e : Equiv.Perm (Fin n),
      (front n s.card).map e.toEmbedding = s ∧ Agrees A G e (front n s.card) := by
  induction path with
  | start =>
    refine ⟨0,by simp [levels],Equiv.refl _,by simp,?_⟩
    simp [Agrees]
  | grow s j _ greedy cutTest ih =>
    obtain ⟨A,mem,f,fmap,agr⟩ := ih
    have card := Finset.card_insert_of_notMem greedy.1
    have big : (insert j s).card ≤ n := by simpa using Finset.card_le_univ (insert j s)
    have lt : s.card < n := by omega
    let p : Fin n := ⟨s.card,lt⟩
    have hp : p ∉ front n s.card := by simp [p]
    obtain ⟨e,fresh,stable,img⟩ := align (e:=f) (j:=j) hp (by rw [fmap];exact greedy.1)
    have image := img.trans fmap
    have a : Agrees A G e (front n p.val) := agr.replace stable
    have b : Bound G e p T := by
      unfold Bound
      change T * vol G ((front n s.card).map e.toEmbedding) ^ (n-(s.card+1)) < _
      rw [image,fresh]; rw [card] at cutTest
      exact cutTest
    obtain ⟨B,bmem,_,ok⟩ := rows_full c a b (le_refl _)
    have g : Greedy G ((front n p.val).map e.toEmbedding) (e p) := by
      rw [fresh]
      rw [show (front n p.val).map e.toEmbedding = s from image]; exact greedy
    rw [card]
    let t := front n (s.card+1)
    refine ⟨norm B t,?_,(orient B t).trans e,?_,?_⟩
    · rw [levels,dite_eq_left lt]
      apply merged
      apply List.mem_flatMap.mpr
      exact ⟨A,mem,List.mem_map.mpr ⟨keep B,List.mem_map.mpr
        ⟨B,List.mem_filter.mpr ⟨bmem,top_full c ok g⟩,rfl⟩,keep_eq _⟩⟩
    · rw [stable_map]
      change (front n (p.val+1)).map e.toEmbedding = _
      rw [front_step,Finset.map_insert,Equiv.toEmbedding_apply,fresh]
      exact congrArg (insert j) image
    · apply relabel
      change Agrees B G e (front n (p.val+1))
      rwa [front_step]

theorem reaches_end (c : Candidate G d) (big : T < G.det) :
    ∃ e : Equiv.Perm (Fin n), G.submatrix e e ∈ levels n T n := by
  have h : Admissible G T Finset.univ := by
    intro i _
    simpa [vol_all] using big
  obtain ⟨A,ha,e,_,eq⟩ := route_complete c (path c.pd c.sym h)
  simp only [Finset.card_univ,Fintype.card_fin,front_end] at eq ha
  have he : A = G.submatrix e e := by
    ext i j
    exact eq i (Finset.mem_univ i) j (Finset.mem_univ j)
  exact ⟨e,he ▸ ha⟩


def generate (n r u : ℕ) (bad : List Item) : Catalogue n :=
  (levels n (cut n r) n).flatMap (emit r u bad)

theorem split_all (n r u : ℕ) (bad : List Item) :
    Split n r u bad (generate n r u bad) := by
  intro k above small G c _ _ _ _
  obtain ⟨e,mem⟩ := reaches_end c (gt_cut c above)
  refine ⟨e,?_⟩
  by_cases old : known k (G.submatrix e e) bad = true
  · exact .inr (known_iff.mp old)
  have pos := c.pd.submatrix e.injective
  have det : principal (G.submatrix e e) Finset.univ = cut n k := by
    rw [principal_pd pos,vol_all,Matrix.det_submatrix_equiv_self,c.square]
    rfl
  have hres : residueOK (G.submatrix e e) = true :=
    (residue_iff _).mpr (fun _ _ => c.residue _ _)
  left
  apply List.mem_flatMap.mpr
  refine ⟨_,mem,?_⟩
  simp [emit,det,readK_cut,above,small,hres,old]


variable {k r u : ℕ} {bad : List Item}
theorem metadata (h : (k,G) ∈ generate n r u bad) :
    r < k ∧ k ≤ u ∧ G.det = cut n k ∧ (∀ i j, 4 ∣ G i j - n) ∧ known k G bad = false := by
  obtain ⟨A,_,mem⟩ := List.mem_flatMap.mp h
  simp only [emit] at mem
  split at mem
  · rename_i tests
    obtain ⟨gt,le,eq,same,diff⟩ := tests
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj (List.mem_singleton.mp mem)
    subst A
    rw [← h₁] at gt le eq diff
    have pos : 0 < principal G Finset.univ := by
      rw [eq]
      have : 0 < k := by omega
      unfold cut
      positivity
    have det := principal_safe pos
    rw [vol_all] at det
    exact ⟨gt,le,det.symm.trans eq,(residue_iff _).mp same,diff⟩
  · contradiction


theorem valid {z : ℕ} : VerifiedInput (generate (z+2) r u bad) := by
  intro k A h
  obtain ⟨gt,_,det,res,_⟩ := metadata h
  exact ⟨by omega,det,scale_product res det⟩

def base27 := generate 27 198087192576 252500463604 removed27
def base29 := generate 29 4429211904320 5046634155845 removed29

theorem split27 : Split 27 198087192576 308234319090 removed27 base27 :=
  fun k above _ G c => split_all _ _ _ _ k above (Flat.final27 c) G c

theorem split29 : Split 29 4429211904320 5870798230210 removed29 base29 :=
  fun k above _ G c => split_all _ _ _ _ k above (Flat.final29 c) G c

def filter27 (p : ℕ × Sq 27) := Final.good27 p && Final.real27 p
def list27 := base27.filter filter27
def list29 := base29.filter Final.real29

theorem filter_ok27 : Final.Sufficient base27 filter27 := by
  rintro k A mem c X s _ rfl
  have above := (metadata (n:=27) (r:=198087192576) (u:=252500463604) (bad:=removed27) mem).1
  have no := (Flat.layout27 c above).2
  have a : Final.good27 (k,gram X) = true := by
    simp only [Final.good27,Bool.not_eq_true']
    by_contra! h
    have e := no _ (Final.plain_iff.mp (by simpa using h : Final.plain (gram X) (front 27 19) (-1) = true))
    exact (by decide +kernel : ¬(front 27 19).card ≤ 18) e
  by_cases m : Final.mark Quadratic.batch27 k (gram X) = true
  · exact (Quadratic.impossible27 (Final.marked m) s rfl).elim
  rw [filter27,a]
  simp [Final.real27,m]

theorem filter_ok29 : Final.Sufficient base29 Final.real29 := by
  rintro k A mem c X s nz rfl
  by_cases m : Final.mark Quadratic.batch29 k (gram X) = true
  · exact (Quadratic.impossible29 (Final.marked m) s rfl).elim
  by_cases h : Final.has28 (gram X) = true
  · obtain ⟨t,sz,pl⟩ := Final.block28 h
    have hi := (metadata (n:=29) (r:=4429211904320) (u:=5046634155845) (bad:=removed29) mem).1
    exact (Panel.excludes s nz c hi sz pl).elim
  simp [Final.real29,h,m]

theorem exact27 : Replay 27 list27 ↔ testPairs list27 = true :=
  (pair_iff (L:=list27) (fun _ _ h =>
    valid (z:=25) (r:=198087192576) (u:=252500463604) (bad:=removed27)
      _ _ (List.mem_filter.mp h).1)).symm
theorem exact29 : Replay 29 list29 ↔ testPairs list29 = true :=
  (pair_iff (L:=list29) (fun _ _ h =>
    valid (z:=27) (r:=4429211904320) (u:=5046634155845) (bad:=removed29)
      _ _ (List.mem_filter.mp h).1)).symm

theorem if_checked27 (h : testPairs list27 = true) : Optimal 27 13293406466724593664 :=
  ⟨attained27,Final.complete (N:=25) ⟨13,rfl⟩ Exact.interval27.2 refuted27
    split27 filter_ok27 (exact27.mpr h)⟩
theorem if_checked29 (h : testPairs list29 = true) : Optimal 29 1188957517256767569920 :=
  ⟨attained29,Final.complete (N:=27) ⟨14,rfl⟩ Exact.interval29.2 refuted29
    split29 filter_ok29 (exact29.mpr h)⟩

#check split27
#check split29
#check if_checked27
#check if_checked29
#print axioms Exact.Quotient.split27
#print axioms Exact.Quotient.split29
#print axioms Exact.Quotient.if_checked27
#print axioms Exact.Quotient.if_checked29
section
set_option maxRecDepth 26000
set_option maxHeartbeats 4000000

/-- Nonempty controls exercise construction, merging, both list scans and the final column test. -/
theorem positive3 : testPairs (generate 3 0 10000 []) = false := by
  rw [Direct.equivalent]
  decide +kernel

theorem positive5 : testPairs (generate 5 2 10000 []) = false := by
  rw [Direct.equivalent]
  decide +kernel

theorem empty5 : testPairs (generate 5 3 10000 []) = true := by
  rw [Direct.equivalent]
  decide +kernel
end
#print axioms Exact.Direct.equivalent
#print axioms Exact.Quotient.positive3
#print axioms Exact.Quotient.positive5
#print axioms Exact.Quotient.empty5
end Exact.Quotient

open Exact
def Exact.Quotient.benchmark : IO Unit := do
  for (n,r) in [(3,0),(5,2),(7,8),(9,56),(27,198087192576),(29,4429211904320)] do
    let mut gs : List (Sq n) := [0]
    for i in (List.finRange n).take (if n > 10 then 4 else n) do
      let a := gs.flatMap (Tree.next (cut n r) i)
      let x := Quotient.merge (Tree.front n (i.val+1)) a
      IO.println s!"order={n} level={i.val+1} before={a.length} after={x.length}"
      gs := x
    if n < 10 then
      let leaves := gs.flatMap (Tree.emit r 10000 [])
      IO.println s!"order={n} count={leaves.length} result={Tree.testPairs leaves}"
