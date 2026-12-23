import Closure.Transport

/-! Enumerate symmetric extensions in canonical coordinate order.
Only a prefix of the new row is assigned at the time of a prefix test. -/
namespace Exact.Tree
open Matrix
variable {n : ℕ} {G A B : Sq n} {s t : SetN n} {p i j : Fin n}
  {e : Equiv.Perm (Fin n)} {d : ℕ} {T : ℤ}

def alphabet (n : ℕ) : List ℤ :=
  (List.range ((n-1)/2)).map (fun u => (n:ℤ) - 4*(u+1 : ℕ))

theorem allowed (c : Candidate G d) (ne : i ≠ j) : G i j ∈ alphabet n := by
  have h := c.strict _ _ ne
  obtain ⟨z,hz⟩ := c.residue i j
  exact List.mem_map.mpr ⟨(-z-1).toNat,List.mem_range.mpr (by omega),by omega⟩

def put (A : Sq n) (p i : Fin n) (z : ℤ) : Sq n :=
  Matrix.of (fun a b => if (a=p ∧ b=i) ∨ (a=i ∧ b=p) then z else A a b)

def Partial (A G : Sq n) (e : Equiv.Perm (Fin n)) (p : Fin n) (m : ℕ) :=
  Agrees A G e (front n p.val) ∧ Agrees A G e (insert p (front n m))

theorem partial0 (c : Candidate G d) (h : Agrees A G e (front n p.val)) :
    Partial (put A p p n) G e p 0 := by
  constructor
  · intro i hi j hj
    have ni : i ≠ p := by have := mem_front.mp hi; omega
    simp [put,ni,h i hi j hj]
  · rw [front_zero]
    intro i hi j hj
    simp only [Finset.mem_insert, Finset.notMem_empty,or_false] at hi hj
    subst i; subst j
    simp [put,c.diag]

theorem partial_next (c : Candidate G d) (h : Partial A G e p i.val)
    (lt : i.val < p.val) :
    Partial (put A p i (G (e p) (e i))) G e p (i.val+1) := by
  have base : Agrees (put A p i (G (e p) (e i))) G e (front n p.val) := by
    intro a ha b hb
    have na : a ≠ p := by have := mem_front.mp ha;omega
    have nb : b ≠ p := by have := mem_front.mp hb;omega
    simp [put,na,nb,h.1 a ha b hb]
  have sub : front n (i.val+1) ⊆ front n p.val := by
    intro a ha;rw [mem_front] at ha ⊢;omega
  refine ⟨base,?_⟩
  intro a ha b hb
  have eq : G (e p) (e i) = G (e i) (e p) := congrArg (fun M : Sq n => M (e i) (e p)) c.sym
  by_cases hit : (a=p ∧ b=i) ∨ (a=i ∧ b=p)
  · rw [put,of_apply,ite_eq_left hit]
    rcases hit with (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · rfl
    · exact eq
  rcases Finset.mem_insert.mp ha with h₁|ha
  · rw [put,of_apply,ite_eq_right hit]
    apply h.2 _ (Finset.mem_insert.mpr (.inl h₁))
    rw [front_step] at hb
    grind
  rcases Finset.mem_insert.mp hb with h₂|hb
  · rw [put,of_apply,ite_eq_right hit]
    apply h.2 _ _ _ (Finset.mem_insert.mpr (.inl h₂))
    rw [front_step] at ha
    grind
  exact base _ (sub ha) _ (sub hb)

def Bound (G : Sq n) (e : Equiv.Perm (Fin n)) (p : Fin n) (T : ℤ) :=
  let s := (front n p.val).map e.toEmbedding
  T * vol G s ^ (n-(p.val+1)) < vol G (insert (e p) s) ^ (n-(p.val+1)+1)

def partOK (A : Sq n) (p : Fin n) (T : ℤ) (m : ℕ) : Bool :=
  let s := front n p.val
  let t := front n m
  let x := principal A (insert p t)
  let r := n-(p.val+1)+1
  decide (0 < x ∧ T * principal A t ^ r < principal A s * x ^ r)

theorem partOK_full (c : Candidate G d) (h : Partial A G e p m)
    (u : Bound G e p T) (le : m ≤ p.val) : partOK A p T m = true := by
  have sub : front n m ⊆ front n p.val := by
    intro a ha;rw [mem_front] at ha ⊢;omega
  have fresh : e p ∉ (front n p.val).map e.toEmbedding := by
    simp
  have b := prefix_power c.pd c.sym (Finset.map_subset_map.mpr sub) fresh u
  simp only [partOK, decide_eq_true_eq, h.2.calc_eq c.pd, h.1.calc_eq c.pd,
    (h.1.sub sub).calc_eq c.pd, Finset.map_insert, Equiv.toEmbedding_apply]
  exact ⟨vol_pos c.pd _,b⟩

def rows (T : ℤ) (A : Sq n) (p : Fin n) : ℕ → List (Sq n)
  | 0 => [put A p p n]
  | m+1 =>
    if h : m < p.val then
      (rows T A p m).flatMap fun B =>
        ((alphabet n).map (put B p ⟨m,lt_trans h p.isLt⟩)).filter
          (fun C => partOK C p T (m+1))
    else []

theorem rows_full (c : Candidate G d) (h : Agrees A G e (front n p.val))
    (u : Bound G e p T) {m : ℕ} (hm : m ≤ p.val) :
    ∃ B ∈ rows T A p m, Partial B G e p m := by
  induction m with
  | zero => exact ⟨_,List.mem_cons_self,partial0 c h⟩
  | succ m ih =>
    obtain ⟨B,mem,par⟩ := ih (by omega)
    let i : Fin n := ⟨m,by omega⟩
    have lt : i.val < p.val := hm
    have hn := partial_next (i:=i) c par lt
    refine ⟨_,?_,hn⟩
    rw [rows,dite_eq_left (show m < p.val from hm)]
    refine List.mem_flatMap.mpr ⟨B,mem,List.mem_filter.mpr ⟨?_,partOK_full c hn u hm⟩⟩
    exact List.mem_map.mpr ⟨_,allowed c (e.injective.ne (show p ≠ i by omega)),rfl⟩

end Exact.Tree
