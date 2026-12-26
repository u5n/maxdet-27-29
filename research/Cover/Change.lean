import Cover.Encoding

/-!
# Transport of ordered extension profiles

A bit union verifies the image of a proposed relabeling. Applying that
permutation to both coordinates places the old matrix and the two
halves of the new profile in the prescribed signed code. The tag of
the child is computed by exact addition, with no digest assumption.
-/
namespace Upper29.Cover
open Exact Matrix
variable {r d k : ℕ} {g : Raw} {G : Sq 29} {s : Set29}
    {f : Fin r → I} {p : ℕ → ℕ} {b : Input} {j : I} {dst : Layer}

theorem union_mem (p : ℕ → ℕ) (r j : ℕ) :
    (union p r).testBit j = true ↔ ∃ i < r, p i = j := by
  induction r with
  | zero =>
    simp [union]
  | succ r ih =>
    rw [union,Nat.testBit_or,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow,
      Bool.or_eq_true,decide_eq_true_eq,ih]
    constructor
    · rintro (⟨i,b,e⟩|e)
      · exact ⟨i,by omega,e⟩
      exact ⟨r,by omega,e⟩
    rintro ⟨i,l,h⟩
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp l) with u|rfl
    · exact Or.inl ⟨i,u,h⟩
    exact Or.inr h

theorem perm_exact (ok : permutes (perm r k) (r+1) = true) :
    ∃ e : Equiv.Perm (Fin (r+1)), ∀ i, (e i).val = perm r k i.val := by
  let q := fun i : Fin (r+1) =>
    (⟨perm r k i, Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin (r+1))
  have surj : Function.Surjective q := by
    intro h
    have a : (union (perm r k) (r+1)).testBit h = true := by
      rw [permutes,beq_iff_eq] at ok
      rw [ok,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one]
      exact decide_eq_true h.isLt
    obtain ⟨i,l,w⟩ := (union_mem _ _ _).mp a
    exact ⟨⟨i,l⟩,Fin.ext w⟩
  exact ⟨Equiv.ofBijective q ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨surj,rfl⟩),
    fun _ => rfl⟩

def append (f : Fin r → I) (j : I) : Fin (r+1) → I :=
  Fin.snoc (α:=fun _ => I) f j

@[simp] theorem append_old (f : Fin r → I) (j : I) (i : Fin r) :
    append f j i.castSucc = f i := Fin.snoc_castSucc _ _ _

@[simp] theorem append_last (f : Fin r → I) (j : I) :
    append f j (Fin.last r) = j := Fin.snoc_last _ _

theorem append_inj (h : Place G s (g.mat r) f) (fresh : j ∉ s) :
    Function.Injective (append f j) := by
  have diff (i : Fin r) : f i ≠ j := fun e => fresh (e ▸ h.mem i)
  intro u v eq
  induction u using Fin.lastCases <;> induction v using Fin.lastCases <;>
    simp only [append_old,append_last] at eq
  · rfl
  · exact (diff _ eq.symm).elim
  · exact (diff _ eq).elim
  exact congrArg Fin.castSucc (h.inj eq)

theorem append_range (h : Place G s (g.mat r) f) (j : I) (u : I) :
    u ∈ insert j s ↔ ∃ i, append f j i = u := by
  rw [Finset.mem_insert,h.range]
  constructor
  · rintro (rfl|⟨i,rfl⟩)
    · exact ⟨Fin.last _,append_last _ _⟩
    exact ⟨i.castSucc,append_old _ _ _⟩
  rintro ⟨i,rfl⟩
  induction i using Fin.lastCases
  · exact Or.inl (append_last _ _)
  exact Or.inr ⟨_,(append_old _ _ _).symm⟩

theorem pack_permuted (G : Sq 29) (u : Fin r → I)
    (e : Equiv.Perm (Fin r)) :
    pack (digit G (u ∘ e.symm)) =
    ∑ j : Fin r, ∑ i : Fin r, weight r (e i) (e j) * digit G u i j := by
  symm
  refine Fintype.sum_equiv e _ _ fun j => ?_
  refine Fintype.sum_equiv e _ _ fun i => ?_
  simp [digit]

theorem digit_border (h : Place G s (g.mat r) f) (c : Candidate G d)
    (profile : row G f j = values b r) (i u : Fin r) :
    digit G (append f j) i.castSucc u.castSucc = field g r i u ∧
    digit G (append f j) i.castSucc (Fin.last r) = b i ∧
    digit G (append f j) (Fin.last r) i.castSucc = b i := by
  have a : G (f i) j = 1+4*b i := congrFun profile i
  have z : G j (f i) = 1+4*b i :=
    (congrArg (fun M : Sq 29 => M (f i) j) c.sym).trans a
  have b1 : i.castSucc ≠ Fin.last r := by
    intro e
    have := congrArg Fin.val e
    simp only [Fin.val_castSucc,Fin.val_last] at this
    omega
  refine ⟨?_,?_,?_⟩
  · rw [← digit_eq h c]
    simp [digit]
  · rw [digit,ite_eq_right b1,append_old,append_last,a,letter]
    omega
  rw [digit,ite_eq_right (Ne.symm b1),append_old,append_last,z,letter]
  omega

theorem sparse_both (w : ℕ → ℕ → ℤ) (b : Input) (r : ℕ) :
    applySparse (fun i => w i r+w r i) (sparse b r) =
      (∑ i : Fin r, w i r * b i) + ∑ i : Fin r, w r i * b i := by
  simp only [sparse_total,total_fin,add_mul,Finset.sum_add_distrib]

theorem changed_eq (h : Place G s (g.mat r) f) (c : Candidate G d)
    (profile : row G f j = values b r) (e : Equiv.Perm (Fin (r+1)))
    (rep : ∀ i : Fin (r+1), (e i).val = p i.val) :
    pack (digit G (append f j ∘ e.symm)) = changed r g (sparse b r) p := by
  have eq := digit_border h c profile
  have diagonal : digit G (append f j) (Fin.last r) (Fin.last r) = 0 :=
    ite_eq_left rfl
  rw [pack_permuted,Fin.sum_univ_castSucc]
  simp only [Fin.sum_univ_castSucc,Finset.sum_add_distrib,diagonal,mul_zero,
    add_zero,fun i j => (eq i j).1,fun i => (eq i i).2.1,fun i => (eq i i).2.2,rep,
    Fin.val_castSucc,Fin.val_last]
  simp only [changed,drawing_eq]
  rw [sparse_both (fun i j => weight (r+1) (p i) (p j))]
  ring

def In (a : Layer) (r : ℕ) (G : Sq 29) (s : Set29) : Prop :=
  ∃ i < a.size, ∃ f : Fin r → I, Presented G s (a.get i) f

theorem move (h : Place G s (g.mat r) f) (c : Candidate G d) (fresh : j ∉ s)
    (profile : row G f j = values b r)
    (ok : validate dst r g (sparse b r) k = true) :
    In dst (r+1) G (insert j s) := by
  simp only [validate,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
  obtain ⟨⟨idx,all⟩,code⟩ := ok
  obtain ⟨e,permEq⟩ := perm_exact all
  refine ⟨target k,idx,append f j ∘ e.symm,(append_inj h fresh).comp e.symm.injective,
    ?_,(changed_eq h c profile e permEq).trans code⟩
  intro u
  rw [append_range h]
  exact ⟨fun ⟨i,w⟩ => ⟨e i,by simpa using w⟩,fun ⟨i,w⟩ => ⟨e.symm i,w⟩⟩

end Upper29.Cover
