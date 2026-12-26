import Cover.Ticket
import Cover.Finish
import Cover.OddCheck

/-!
# A successful receipt really excludes the placed sign matrix

Only the candidate's digits and the stored record's digits need to
fit the alphabet. Equalities are checked on the full signed code.
-/
namespace Upper29.Cover.Ends
open Matrix Exact OddLift

variable {p d i : ℕ} {g h : Raw} {w : I → I}
    {G X : Sq 29} {pool : List Raw} {a : Answer}

theorem thin_value {seen : ℕ} {v : Sparse} (good : thin seen v = true) (i : ℕ) :
    (value v i).natAbs ≤ 7 ∧ (seen.testBit i = true → value v i = 0) := by
  induction v generalizing seen with
  | nil => simp [value,applySparse]
  | cons e xs ih =>
    obtain ⟨j,t⟩ := e
    simp only [thin,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at good
    obtain ⟨⟨fresh,small⟩,rest⟩ := good
    obtain ⟨bound,nil⟩ := ih rest
    rw [show value ((j,t)::xs) i = t*(if i=j then 1 else 0)+value xs i from rfl]
    by_cases eq : i=j
    · have z : value xs i = 0 := nil (by
        rw [Nat.testBit_or,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow];simp [eq])
      subst i
      simp [z,fresh,small]
    simp only [ite_eq_right eq,mul_zero,zero_add]
    exact ⟨bound,fun yes => nil (by rw [Nat.testBit_or,yes];rfl)⟩

theorem identify_eq (test : identify g h p = true) (c : Candidate G d)
    (place : Place G Finset.univ (g.mat 29) w) :
    ∃ e : Equiv.Perm I, G.submatrix e e = h.mat 29 := by
  simp only [identify,Bool.and_eq_true,beq_iff_eq] at test
  obtain ⟨⟨bij,small⟩,keyed⟩ := test
  obtain ⟨π,code⟩ := perm_exact (r:=28) bij
  have thinFields (i j : I) : (field h 29 i j).natAbs ≤ 7 :=
    (thin_value (every_iff.mp small _ j.isLt) i).1
  let f := w ∘ π.symm
  have sumEq : pack (digit G f) = pack (field h 29) := by
    rw [← key_eq,← keyed,drawing_eq,pack_permuted,digit_eq place c]
    simp only [code]
  have inj : Function.Injective f := place.inj.comp π.symm.injective
  have digits := pack_inj (digit_small c inj) thinFields sumEq
  let e := Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj)
  refine ⟨e,?_⟩
  ext i j
  change G (f i) (f j) = h.mat 29 i j
  have k := congrFun (congrFun digits i) j
  simp only [digit,field] at k
  simp only [Raw.mat,Matrix.of_apply,Raw.cell,Fin.val_inj]
  by_cases same : i=j
  · subst j
    rw [ite_eq_left rfl] at k
    rw [ite_eq_left rfl,← k,c.diag]
    norm_num
  rw [ite_eq_right same] at k
  rw [ite_eq_right same,← k,add_zero]
  exact (encode c _ _ (inj.ne same)).2.2.symm

def Cleared (pool : List Raw) : Prop :=
  ∀ {X : Sq 29} {e : Equiv.Perm I} {h : Raw}, h ∈ pool → Potential X →
    (gram X).submatrix e e ≠ h.mat 29

theorem Answer.exclude (auth : Cleared pool) (s : Potential X)
    (place : Place (gram X) Finset.univ (g.mat 29) w) :
    a.valid pool g (gram X).det.toNat ≠ true := by
  intro test
  cases a with
  | rank m => exact Global29.Mark.impossible test s.fit place
  | trial b i p =>
    rw [Answer.valid] at test
    cases pick : b.rows[i]? with
    | none => simp [pick] at test
    | some t =>
      simp only [pick,Bool.and_eq_true,beq_iff_eq] at test
      obtain ⟨eq,found⟩ := test
      obtain ⟨e,matchG⟩ := identify_eq found s.cand place
      have ok := List.all_eq_true.mp b.ok t (List.mem_of_getElem? pick)
      let Y := X.submatrix e (Equiv.refl I)
      have sy : Signs Y := fun _ _ => s.signs _ _
      have pos : 0 < t.k := by
        simp only [Trial.test,Bool.and_eq_true,decide_eq_true_eq] at ok
        exact ok.1.1.1
      have eqD : X.det.natAbs = 2^28*t.k.toNat := by
        rw [s.cand.square,← Nat.cast_pow,Int.toNat_natCast] at eq
        rcases lt_trichotomy X.det.natAbs (2^28*t.k.toNat) with h|h|h
        · exact ((pow_lt_pow_left₀ h (Nat.zero_le _) (by decide : (2:ℕ)≠0)).ne eq).elim
        · exact h
        exact ((pow_lt_pow_left₀ h (Nat.zero_le _) (by decide : (2:ℕ)≠0)).ne eq.symm).elim
      have label : |Y.det| = 2^28*t.k := by
        rw [← Int.natCast_natAbs,show Y.det.natAbs=X.det.natAbs from
          (reorder X e (Equiv.refl I)).2.2,eqD,Nat.cast_mul,Int.toNat_of_nonneg pos.le]
        norm_num
      exact Trial.reject ok sy label ((reorder X e (Equiv.refl I)).1.trans matchG)
  | free i p =>
    rw [Answer.valid] at test
    cases pick : pool[i]? with
    | none => simp [pick] at test
    | some h =>
      simp only [pick] at test
      obtain ⟨e,matchG⟩ := identify_eq test s.cand place
      exact auth (List.mem_of_getElem? pick) s matchG

theorem tickets_valid (auth : Cleared pool) (list : List Ticket) :
    Accepts (tickets pool list) := by
  intro Y w g y t p place yes
  obtain ⟨a,_,found⟩ := List.any_eq_true.mp yes
  exact Answer.exclude auth p place (Bool.and_eq_true_iff.mp found).2

end Upper29.Cover.Ends
