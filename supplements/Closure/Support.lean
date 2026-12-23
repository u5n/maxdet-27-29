import Closure.Meet
namespace Exact.Tree
open Matrix
variable {n k r u : ℕ} {G K : Sq n} {bad : List Item}

/-- This fast branch proposes the scaled inverse from [G I; I 0].
Its proposal is accepted only after a complete integer product check. -/
def propose (G : Sq n) : Stored n :=
  let e : Fin n ⊕ Fin n ≃ Fin (n+n) := finSumFinEquiv
  let B := (Matrix.fromBlocks G 1 1 (0 : Sq n)).submatrix e.symm e.symm
  let piv := (List.finRange n).map (fun i => e (.inl i))
  let m := (pivots B piv).entries
  keep (Matrix.of fun i j => -m (e (.inr i)) (e (.inr j)) / (2:ℤ)^(2*(n-2)))

def confirm (G K : Sq n) (k : ℕ) : Bool :=
  (List.finRange n).all fun i =>
    (List.finRange n).all fun j =>
      decide ((G*K) i j = ((4*(k:ℤ)^2) • (1 : Sq n)) i j)

theorem confirm_iff : confirm G K k = true ↔ Product G K k := by
  simp only [confirm,List.all_eq_true,List.mem_finRange,forall_const,decide_eq_true_eq,Product]
  exact ⟨Matrix.ext, fun eq => by rw [eq];simp⟩

@[noinline] def solve (G : Sq n) (k : ℕ) : Stored n :=
  let q := propose G
  if confirm G q.value k then q else keep (invScale G)

theorem solve_ok (h : Product G (invScale G) k) : Product G (solve G k).value k := by
  unfold solve
  dsimp only
  split
  · rename_i yes; exact confirm_iff.mp yes
  · rw [keep_eq]; exact h

def strength (_G : Sq n) (k : ℕ) (K : Sq n) (v : Word n) : Bool :=
  (List.finRange n).all (fun i => decide (v i = 1 ∨ v i = -1)) &&
  (List.finRange n).all (fun i => decide (2*(k:ℤ) ∣ ∑ j, K i j * v j)) &&
  decide (form K v = 4*(k:ℤ)^2)

abbrev Triple := ℤ × ℤ × ℤ

def need (H : Sq n) (j : Fin n) : Triple :=
  ((H^2) j j, (H^3) j j, (H^4) j j)
def gives (G : Sq n) (v : Word n) : Triple :=
  (form G v, form (G^2) v, form (G^3) v)

theorem exact_test {H : Sq n} {v : Word n} {j : Fin n} :
    Test G H K k j v ↔ strength G k K v = true ∧ gives G v = need H j := by
  simp only [Test,PM,strength,Bool.and_eq_true,List.all_eq_true,List.mem_finRange,
    forall_const,decide_eq_true_eq,gives,need,Prod.mk.injEq]
  tauto

def powers (A : Sq n) : Stored n × Stored n × Stored n :=
  let B := keep (A*A)
  let C := keep (B.value*A)
  (B,C,keep (C.value*A))

theorem powers_eq (A : Sq n) :
    (powers A).1.value = A^2 ∧ (powers A).2.1.value = A^3 ∧ (powers A).2.2.value = A^4 := by
  simp only [powers,keep_eq,pow_succ,pow_zero,one_mul,and_self]

def demands (H : Sq n) : List Triple :=
  let p := powers H
  (List.finRange n).map fun j =>
    (p.1.value j j,p.2.1.value j j,p.2.2.value j j)

theorem demands_eq (H : Sq n) :
    demands H = (List.finRange n).map (need H) := by
  obtain ⟨a,b,c⟩ := powers_eq H
  simp only [demands,a,b,c]
  rfl

def flags (G K : Sq n) (k : ℕ) (a : Word n) (s : SetN n) : List Triple :=
  let p := powers G
  ((meet G k (coeff K a) s).filter (strength G k K)).map fun v =>
    (form G v,form p.1.value v,form p.2.1.value v)

theorem flags_eq (G K : Sq n) (k : ℕ) (a : Word n) (s : SetN n) :
    flags G K k a s = ((meet G k (coeff K a) s).filter (strength G k K)).map (gives G) := by
  obtain ⟨b,c,_⟩ := powers_eq G
  simp only [flags,b,c]
  rfl

theorem supports {H : Sq n} (j : Fin n) (key : Product G K k) (nz : G.det ≠ 0)
    (a : Word n) (s : SetN n) :
    need H j ∈ flags G K k a s ↔ ∃ v, Test G H K k j v := by
  rw [flags_eq]
  constructor
  · intro h
    obtain ⟨v,hv,eq⟩ := List.mem_map.mp h
    exact ⟨v,exact_test.mpr ⟨(List.mem_filter.mp hv).2,eq⟩⟩
  · rintro ⟨v,t⟩
    obtain ⟨w,tw,lead⟩ := leader t key nz
    obtain ⟨pass,eq⟩ := exact_test.mp tw
    exact List.mem_map.mpr ⟨w,List.mem_filter.mpr ⟨meet_ok tw lead a s,pass⟩,eq⟩

def moments (A : Sq n) : Triple :=
  let p := powers A
  (p.1.value.trace, p.2.1.value.trace, p.2.2.value.trace)

theorem moments_eq (A : Sq n) :
    moments A = ((A^2).trace,(A^3).trace,(A^4).trace) := by
  obtain ⟨a,b,c⟩ := powers_eq A
  simp only [moments,a,b,c]

def fits (supply : List Triple) (H : Sq n) :=
  (demands H).all fun q => supply.contains q

theorem fits_iff {H : Sq n} (key : Product G K k) (nz : G.det ≠ 0)
    (a : Word n) (s : SetN n) :
    fits (flags G K k a s) H = true ↔ ∀ j, ∃ v, Test G H K k j v := by
  simp only [fits,demands_eq,List.all_map,List.all_eq_true,List.mem_finRange,forall_const,
    Function.comp_apply,List.contains_iff_mem,supports _ key nz]

theorem passed_iff {H : Sq n} (key : Product G K k) (nz : G.det ≠ 0)
    (a : Word n) (s : SetN n) :
    Passed G H K k ↔ moments H = moments G ∧ fits (flags G K k a s) H = true := by
  rw [fits_iff key nz,moments_eq,moments_eq]
  simp only [Passed,Prod.mk.injEq,and_assoc]

end Exact.Tree
