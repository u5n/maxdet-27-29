import Closure.Scale
import Std.Data.HashMap.Lemmas

namespace Exact.Tree
open Matrix
variable {n k : ℕ} {G H K : Sq n} {j : Fin n}

abbrev Word (n : ℕ) := Fin n → ℤ

def interchange (G : Sq n) (i j : Fin n) : Bool :=
  let e := Equiv.swap i j
  (List.finRange n).all fun a => (List.finRange n).all fun b => decide (G (e a) (e b) = G a b)

theorem interchange_ok {i : Fin n} (h : interchange G i j = true) :
    G.submatrix (Equiv.swap i j) (Equiv.swap i j) = G := by
  simp only [interchange,List.all_eq_true,List.mem_finRange,forall_const,decide_eq_true_eq] at h
  exact Matrix.ext h

def forced (G : Sq n) (i : Fin n) (xs : List (Fin n)) (v : Word n) : Bool :=
  decide (i.val = 0) || xs.any (fun j => decide (i < j) && decide (v j = 1) && interchange G i j)

/-- Ignore comparisons between the halves. Each half contains the restriction
of every global leader, and the final exact test tolerates extra entries. -/
def pieces (G : Sq n) : List (Fin n) → List (Word n)
  | [] => [fun _ => -1]
  | i::xs => (pieces G xs).flatMap fun v =>
      Function.update v i 1 :: (if forced G i xs v then [] else [Function.update v i (-1)])

theorem pieces_ok {v : Word n} (sg : ∀ i, PM (v i)) (lead : Leader G v) (xs : List (Fin n)) :
    ∃ w ∈ pieces G xs, ∀ i ∈ xs, w i = v i := by
  induction xs with
  | nil => exact ⟨_,List.mem_cons_self,by simp⟩
  | cons i xs ih =>
    obtain ⟨w,mem,ok⟩ := ih
    refine ⟨Function.update w i (v i),List.mem_flatMap.mpr ⟨w,mem,?_⟩,?_⟩
    · rcases sg i with one|neg
      · rw [one]; exact List.mem_cons_self
      · have no : forced G i xs w ≠ true := by
          intro yes
          simp only [forced, Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at yes
          rcases yes with a|⟨b,mb,⟨lt,pos⟩,swap⟩
          · have := lead.1 _ a; omega
          · have := lead.2 _ _ lt (interchange_ok swap) ((ok b mb).symm.trans pos)
            omega
        rw [neg,ite_eq_right no]; simp
    · intro j hj
      by_cases eq : j = i
      · subst j; simp
      rw [Function.update_of_ne eq]
      exact ok _ ((List.mem_cons.mp hj).resolve_left eq)

abbrev Index (n : ℕ) := Std.HashMap ℤ (List (Word n))

def index (f : Word n → ℤ) : List (Word n) → Index n
  | [] => ∅
  | x::xs =>
    let m := index f xs
    let key := f x
    m.insert key (x :: m.getD key [])

theorem hit {v : Word n} (f : Word n → ℤ) {xs : List (Word n)} (h : v ∈ xs) :
    v ∈ (index f xs).getD (f v) [] := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rw [index,Std.HashMap.getD_insert]
    rcases List.mem_cons.mp h with eq|h
    · subst x; simp
    · split
      · rename_i same
        rw [beq_iff_eq.mp same]
        exact List.mem_cons_of_mem _ (ih h)
      · exact ih h

def keySum (c : Word n) (s : SetN n) (v : Word n) :=
  ∑ i ∈ s, 2*c i * plus v i

def splice (s : SetN n) (x y : Word n) : Word n := fun i => if i ∈ s then x i else y i

def meet (G : Sq n) (k : ℕ) (c : Word n) (s : SetN n) : List (Word n) :=
  let modl := 2*(k:ℤ)
  let left := index (fun x => keySum c s x % modl) (pieces G (order s))
  let target := ∑ i, c i
  (pieces G (order sᶜ)).flatMap fun y =>
    (left.getD ((target - keySum c sᶜ y) % modl) []).map (fun x => splice s x y)

theorem halves {v : Word n} (sg : ∀ i, PM (v i)) (lead : Leader G v) (s : SetN n) :
    ∃ x ∈ pieces G (order s), ∀ i ∈ s, x i = v i := by
  obtain ⟨x,mem,h⟩ := pieces_ok sg lead (order s)
  exact ⟨x,mem,fun i hi => h i (by simpa [order] using hi)⟩

theorem key_eq {v x c : Word n} {s : SetN n} (h : ∀ i ∈ s, x i = v i) :
    keySum c s x = keySum c s v :=
  Finset.sum_congr rfl (fun i hi => by simp only [plus,h i hi])

theorem meet_ok {v : Word n} (h : Test G H K k j v)
    (lead : Leader G v) (a : Word n) (s : SetN n) :
    v ∈ meet G k (coeff K a) s := by
  let c : Word n := coeff K a
  obtain ⟨x,hx,ex⟩ := halves h.1 lead s
  obtain ⟨y,hy,ey⟩ := halves h.1 lead sᶜ
  have eq : (∑ i, c i) - keySum c sᶜ y ≡ keySum c s x [ZMOD 2*(k:ℤ)] := by
    rw [Int.modEq_iff_dvd, key_eq ex,key_eq ey,show keySum c s v - ((∑ i, c i) - keySum c sᶜ v) =
      keySum c s v + keySum c sᶜ v - ∑ i, c i by ring]
    exact projection h a s
  apply List.mem_flatMap.mpr
  refine ⟨y,hy,List.mem_map.mpr ⟨x,?_,?_⟩⟩
  · change x ∈ (index (fun w => keySum c s w % (2*(k:ℤ))) _).getD
      (((∑ i, c i) - keySum c sᶜ y) % (2*(k:ℤ))) []
    unfold Int.ModEq at eq
    rw [eq]
    exact hit (fun w => keySum c s w % (2*(k:ℤ))) hx
  · funext i
    by_cases hi : i ∈ s
    · exact (ite_eq_left hi).trans (ex i hi)
    · exact (ite_eq_right hi).trans (ey i (Finset.mem_compl.mpr hi))

end Exact.Tree
