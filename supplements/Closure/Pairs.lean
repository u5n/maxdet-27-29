import Closure.Support
namespace Exact.Tree
open Matrix
variable {n k r u : ℕ} {G K H : Sq n} {bad : List Item}

abbrev Groups (n : ℕ) := Std.HashMap (ℕ × Triple) (List (Sq n))
def record (m : Groups n) (p : ℕ × Sq n) : Groups n :=
  let g := (p.1,moments p.2)
  m.insert g (p.2 :: m.getD g [])

theorem record_spec (m : Groups n) (p : ℕ × Sq n) (q : Triple) :
    H ∈ (record m p).getD (k,q) [] ↔ p = (k,H) ∧ moments H = q ∨ H ∈ m.getD (k,q) [] := by
  rcases p with ⟨l,B⟩
  rw [record,Std.HashMap.getD_insert]
  simp only [beq_iff_eq,Prod.mk.injEq]
  split
  · rw [List.mem_cons]; grind
  · grind

theorem group_spec (L : Catalogue n) (m : Groups n) (q : Triple) :
    H ∈ (L.foldl record m).getD (k,q) [] ↔
    (k,H) ∈ L ∧ moments H = q ∨ H ∈ m.getD (k,q) [] := by
  induction L generalizing m with
  | nil => simp
  | cons p l ih =>
    rw [List.foldl_cons,ih,record_spec,List.mem_cons]
    grind

def group (L : Catalogue n) := L.foldl record (∅ : Groups n)

theorem in_group {L : Catalogue n} {q : Triple} :
    H ∈ (group L).getD (k,q) [] ↔ (k,H) ∈ L ∧ moments H = q := by
  rw [group,group_spec,Std.HashMap.getD_empty]
  simp

def weights (n : ℕ) : Word n := fun i => 65537^(i.val+1) % 1000000007
def collection (G : Sq n) (k : ℕ) :=
  flags G (solve G k).value k (weights n) (front n (n/2))

/-- Compute one supply per row representative, including self-pairings. -/
def testPairs (L : Catalogue n) : Bool :=
  let m := group L
  L.all fun p =>
    let supply := collection p.2 p.1
    (m.getD (p.1,moments p.2) []).all fun B => !(fits supply B)

def VerifiedInput (L : Catalogue n) :=
  ∀ k G, (k,G) ∈ L → 0 < k ∧ G.det = cut n k ∧ Product G (invScale G) k

theorem pair_iff {L : Catalogue n} (verify : VerifiedInput L) :
    testPairs L = true ↔ Replay n L := by
  simp only [testPairs,List.all_eq_true]
  constructor
  · intro done k G hg
    obtain ⟨pos,eq,prod⟩ := verify k G hg
    have nz : G.det ≠ 0 := by rw [eq,cut]; positivity
    have key := solve_ok prod
    refine ⟨pos,eq,_,key,fun H hh passed => ?_⟩
    obtain ⟨trace,yes⟩ := (passed_iff key nz (weights n) (front n (n/2))).mp passed
    have no : (!fits (collection G k) H) = true :=
      done (k,G) hg H (in_group.mpr ⟨hh,trace⟩)
    change fits (collection G k) H = true at yes
    simp [yes] at no
  · rintro rep ⟨k,G⟩ hg H hh
    obtain ⟨mh,mt⟩ := in_group.mp hh
    obtain ⟨pos,eq,p⟩ := verify k G hg
    obtain ⟨_,_,B,key,no⟩ := rep k G hg
    have nz : G.det ≠ 0 := by rw [eq,cut]; positivity
    have un := product_unique nz key (solve_ok p)
    subst B
    change (!fits (collection G k) H) = true
    suffices ne : fits (collection G k) H ≠ true by simp [ne]
    exact fun yes => no _ mh ((passed_iff key nz (weights n) (front n (n/2))).mpr ⟨mt,yes⟩)

theorem replay27_iff : Replay 27 live27 ↔ testPairs live27 = true :=
  (pair_iff (L:=live27) (fun _ _ m => generated_product27 m)).symm

theorem replay29_iff : Replay 29 live29 ↔ testPairs live29 = true :=
  (pair_iff (L:=live29) (fun _ _ m => generated_product29 m)).symm

theorem reduce27 (check : testPairs live27 = true) :
    Optimal 27 13293406466724593664 :=
  via_replay27 live27 split27 (replay27_iff.mpr check)

theorem reduce29 (check : testPairs live29 = true) :
    Optimal 29 1188957517256767569920 :=
  via_replay29 live29 split29 (replay29_iff.mpr check)
end Exact.Tree
