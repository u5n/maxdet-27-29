import Closure.Batches
import Closure.Panel

/-! A maximum constant block of size m requires at most m additional
representatives. All remaining rows have either a large entry or two
large inner products against a pair with mutual product at most 3 in
absolute value. Use both bounds when this improves the cutoff. -/
namespace Exact.Flat
open Matrix
variable {n k r d : ℕ} {G : Sq n} {s t : SetN n} {a : ℤ}

def Maximum (G : Sq n) (s : SetN n) (a : ℤ) :=
  Plain G s a ∧ ∀ z, Plain G z a → z.card ≤ s.card

theorem Maximum.different (mx : Maximum G s a) (c : Candidate G d)
    (j) (hj : j ∉ s) : ∃ i ∈ s, G j i ≠ a := by
  by_contra! h
  have le := mx.2 _ (add c mx.1 j h)
  rw [Finset.card_insert_of_notMem hj] at le
  omega

def UniqueAt (G : Sq n) (s : SetN n) (a : ℤ) (x j : Fin n) :=
  j ∉ s ∧ |G j x| ≤ 3 ∧ ∀ z ∈ s.erase x, G j z = a

theorem collision (mx : Maximum G s a) (c : Candidate G d)
    {x i j} (hx : x ∈ s) (hi : UniqueAt G s a x i) (hj : UniqueAt G s a x j)
    (ne : i ≠ j) : G i j ≠ a := by
  intro ij
  have no : j ∉ s.erase x := fun h => hj.1 (Finset.mem_of_mem_erase h)
  have ni : i ∉ insert j (s.erase x) := by
    intro h
    exact hi.1 (Finset.mem_of_mem_erase ((Finset.mem_insert.mp h).resolve_left ne))
  have pl : Plain G (s.erase x) a :=
    fun l hl u hu => mx.1 l (Finset.mem_of_mem_erase hl) u (Finset.mem_of_mem_erase hu)
  have t := add c pl j hj.2.2
  have u := add c t i (fun z hz => (Finset.mem_insert.mp hz).elim
    (fun e => e.symm ▸ ij) (hi.2.2 z))
  have le := mx.2 _ u
  rw [Finset.card_insert_of_notMem ni,Finset.card_insert_of_notMem no] at le
  have := Finset.card_erase_add_one hx
  omega

theorem representatives (mx : Maximum G s a) (c : Candidate G d)
    (ha : a = -1 ∨ a = 1) (odd : Odd n) :
    ∃ t : SetN n, s ⊆ t ∧ t.card ≤ 2*s.card ∧
      ∀ i ∉ t, (∃ x ∈ t, 5 ≤ |G i x|) ∨
        ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ |G x y| ≤ 3 ∧ G i x ≠ a ∧ G i y ≠ a := by
  classical
  have chooseOne (x : Fin n) : ∃ j, (∃ u, UniqueAt G s a x u) → UniqueAt G s a x j := by
    by_cases h : ∃ u, UniqueAt G s a x u
    · exact ⟨h.choose,fun _ => h.choose_spec⟩
    exact ⟨x,fun e => (h e).elim⟩
  choose f good using chooseOne
  let t := s ∪ s.image f
  have sub : s ⊆ t := Finset.subset_union_left
  refine ⟨t,sub,?_,?_⟩
  · have e := Finset.card_union_le s (s.image f)
    have h := Finset.card_image_le (f:=f) (s:=s)
    unfold t
    omega
  intro i hi
  have miss : i ∉ s := fun h => hi (sub h)
  obtain ⟨x,hx,ne⟩ := mx.different c i miss
  by_cases large : 5 ≤ |G i x|
  · exact .inl ⟨x,sub hx,large⟩
  right
  by_cases u : ∀ z ∈ s.erase x, G i z = a
  · have sm : |G i x| ≤ 3 := by
      have h := c.residue i x
      obtain ⟨b,hb⟩ := odd
      rw [abs_le]
      rw [not_le,abs_lt] at large
      omega
    have w : UniqueAt G s a x i := ⟨miss,sm,u⟩
    have v := good x ⟨i,w⟩
    have mem : f x ∈ t := Finset.mem_union_right _ (Finset.mem_image_of_mem f hx)
    refine ⟨x,sub hx,f x,mem,fun e => v.1 (e ▸ hx),?_,ne,collision mx c hx w v (fun e => hi (e ▸ mem))⟩
    rw [sym c]
    exact v.2.1
  push Not at u
  obtain ⟨y,hy,diff⟩ := u
  obtain ⟨yx,mem⟩ := Finset.mem_erase.mp hy
  refine ⟨x,sub hx,y,sub mem,yx.symm,?_,ne,diff⟩
  rw [mx.1 _ hx _ mem yx.symm]
  rcases ha with h|h <;> norm_num [h]

theorem from_pair (c : Candidate G d) (hn : 4 ≤ n)
    {i x y : Fin n} (miss : i ∉ t) (hx : x ∈ t) (hy : y ∈ t)
    (ne : x ≠ y) (close : |G x y| ≤ 3) (vx : 9 ≤ G i x ^ 2) (vy : 9 ≤ G i y ^ 2) :
    ((n:ℤ)+3)*vol G (insert i t) ≤ vol G t * (((n:ℤ)+3)*n-18) := by
  let a := G x y
  let s := ({x,y} : SetN n)
  have sub : s ⊆ t := Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy)
  have no : i ∉ s := fun h => miss (sub h)
  let m := min (P n a) (B n a s.card)
  have sz : s.card = 2 := Finset.card_pair ne
  obtain ⟨lo,hi⟩ := abs_le.mp close
  have mp : 0 < m := by unfold m B P a;rw [sz];push_cast;omega
  have eff : P n a * B n a s.card ≤ m*((n:ℤ)+3) := by
    have pl : 0 < P n a := lt_of_lt_of_le mp (min_le_left _ _)
    have bl : 0 < B n a s.card := lt_of_lt_of_le mp (min_le_right _ _)
    unfold m
    rcases le_total (P n a) (B n a s.card) with l|l
    · rw [min_eq_left l]
      apply mul_le_mul_of_nonneg_left _ pl.le
      rw [B,P,sz];push_cast;unfold a;omega
    · rw [min_eq_right l,mul_comm (P n a)]
      exact mul_le_mul_of_nonneg_left (by unfold P a;omega) bl.le
  have en : 18 ≤ energy G s i := by simp [energy,s,ne];omega
  have pen := (mul_le_mul_of_nonneg_left en mp.le).trans (penalty G s i a)
  have h := step c (a:=a) (s:=s) (two c x y ne) i no
  have b₁ : 0 ≤ (n:ℤ)*vol G s - vol G (insert i s) := by
    have z := ratio_mono c.pd c.sym (Finset.empty_subset s) no
    rw [vol_empty,one_mul,show insert i (∅ : SetN n) = {i} by rfl,vol_one,c.diag] at z
    linarith
  have est : ((n:ℤ)+3)*vol G (insert i s) ≤ vol G s * (((n:ℤ)+3)*n-18) := by
    apply le_of_mul_le_mul_left _ mp
    have a₁ := mul_le_mul_of_nonneg_right eff b₁
    have a₂ := mul_le_mul_of_nonneg_left pen (vol_pos c.pd s).le
    unfold m at *
    linarith only [a₁,a₂,h]
  apply le_of_mul_le_mul_left _ (vol_pos c.pd s)
  have l := mul_le_mul_of_nonneg_left (ratio_mono c.pd c.sym sub miss)
    (by positivity : 0 ≤ (n:ℤ)+3)
  have q := mul_le_mul_of_nonneg_left est (vol_pos c.pd t).le
  linarith only [l,q]

theorem one_edge (c : Candidate G d) {i x} (hi : i ∉ t) (hx : x ∈ t)
    (m : ℤ) (h : m ≤ G i x^2) :
    (n:ℤ)*vol G (insert i t) ≤ vol G t * ((n:ℤ)^2-m) := by
  have ne : i ≠ x := fun e => hi (e ▸ hx)
  have z := ratio_mono c.pd c.sym (Finset.singleton_subset_iff.mpr hx) hi
  rw [vol_one,vol_pair _ ne,c.diag,c.diag,sym c i x,← sq,← sq] at z
  exact z.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left h _) (vol_pos c.pd t).le)

theorem early (c : Candidate G d) (hn : 4 ≤ n)
    (ha : a = -1 ∨ a = 1) (mod : 4 ∣ (n:ℤ)-a) (mx : Maximum G s a)
    (sub : s ⊆ t) :
    (n:ℤ)^(t.card-s.card)*vol G t ≤
      vol G s * ((n:ℤ)^2-9)^(t.card-s.card) := by
  have pos : 0 < (n:ℤ) := by omega
  have u : (0:ℤ) ≤ (n:ℤ)^2-9 := by nlinarith
  induction t using Finset.strongInductionOn with
  | _ t ih =>
    by_cases eq : s = t
    · subst t; simp
    obtain ⟨i,hi,hs⟩ := Finset.exists_of_ssubset (show s ⊂ t from
      ⟨sub,fun e => eq (Finset.Subset.antisymm sub e)⟩)
    have le : s ⊆ t.erase i := Finset.subset_erase.mpr ⟨sub,hs⟩
    have prev := ih _ (Finset.erase_ssubset hi) le
    obtain ⟨x,hx,ne⟩ := mx.different c i hs
    have jump := one_edge c (Finset.notMem_erase i t) (le hx) 9 ((digits c ha mod i x).2 ne)
    rw [Finset.insert_erase hi] at jump
    let m := (t.erase i).card - s.card
    have len : t.card - s.card = m + 1 := by
      have := Finset.card_le_card le
      have := Finset.card_erase_add_one hi
      unfold m
      omega
    rw [len,pow_succ,pow_succ,mul_assoc,← mul_assoc (vol G s)]
    exact (mul_le_mul_of_nonneg_left jump (pow_pos pos m).le).trans
      (by rw [← mul_assoc];exact mul_le_mul_of_nonneg_right prev u)

theorem late (c : Candidate G d) (hn : 4 ≤ n) (odd : Odd n)
    (ha : a = -1 ∨ a = 1) (mod : 4 ∣ (n:ℤ)-a) (mx : Maximum G s a) :
    ∃ t : SetN n, s ⊆ t ∧ t.card ≤ 2*s.card ∧
     ((n:ℤ)+3)^(n-t.card)*G.det ≤ vol G t * (((n:ℤ)+3)*n-18)^(n-t.card) := by
  obtain ⟨t,sub,le,e⟩ := representatives mx c ha odd
  have pos : (0:ℤ) < n := by omega
  have u : (0:ℤ) ≤ ((n:ℤ)+3)*n-18 := by nlinarith
  refine ⟨t,sub,le,extend_all c (by positivity) u (fun i miss => ?_)⟩
  rcases e _ miss with ⟨x,hx,h⟩|⟨x,hx,y,hy,ne,sm,bad₁,bad₂⟩
  · have hv : 25 ≤ G i x^2 := by nlinarith [sq_abs (G i x)]
    have z := one_edge c miss hx 25 hv
    apply le_of_mul_le_mul_left _ pos
    have u₁ := mul_le_mul_of_nonneg_left z (show (0:ℤ) ≤ n+3 by positivity)
    have u₂ := mul_nonneg (show 0 ≤ 7*(n:ℤ)+75 by positivity) (vol_pos c.pd t).le
    linarith only [u₁,u₂]
  exact from_pair c hn miss hx hy ne sm ((digits c ha mod i x).2 bad₁) ((digits c ha mod i y).2 bad₂)

def combined (n r m z : ℕ) (a : ℤ) : Bool :=
  let p := P n a
  let b := B n a m
  let q := ((n:ℤ)+3)*n-18
  decide (0 < p ∧
    b*p^m*((n:ℤ)^2-9)^(z-m) * q^(n-z) <
    p*(n:ℤ)^(z-m)*((n:ℤ)+3)^(n-z)*cut n (r+1))

def passes (n r m : ℕ) (a : ℤ) : Bool :=
  (List.range (m+1)).all (fun i => combined n r m (m+i) a)

theorem together (c : Candidate G (2^(n-1)*k)) (hn : 4 ≤ n) (odd : Odd n)
    (ha : a = -1 ∨ a = 1) (mod : 4 ∣ (n:ℤ)-a) (mx : Maximum G s a)
    (test : passes n r s.card a = true) : k ≤ r := by
  obtain ⟨t,sub,le,b⟩ := late c hn odd ha mod mx
  have l := Finset.card_le_card sub
  have ok := List.all_eq_true.mp test (t.card-s.card) (List.mem_range.mpr (by omega))
  rw [Nat.add_sub_of_le l,combined] at ok
  simp only [decide_eq_true_eq] at ok
  obtain ⟨hp,cmp⟩ := ok
  have p := early c hn ha mod mx sub
  have pos : (0:ℤ) < n := by omega
  have pu : (0:ℤ) ≤ ((n:ℤ)+3)*n-18 := by nlinarith
  have ht := mul_le_mul_of_nonneg_left p hp.le
  rw [← mul_assoc (P n a) (vol G s),exact_volume c mx.1 hp] at ht
  have left := mul_le_mul_of_nonneg_left b (by positivity :
    0 ≤ P n a * (n:ℤ)^(t.card-s.card))
  have right := mul_le_mul_of_nonneg_right ht (pow_nonneg pu (n-t.card))
  rw [← mul_assoc (P n a) _ (vol G t)] at right
  rw [← mul_assoc,← mul_assoc] at left
  have h := (left.trans right).trans_lt cmp
  by_contra! big
  rw [c.square] at h
  have p' : cut n (r+1) ≤ ((↑(2^(n-1)*k : ℕ)):ℤ)^2 :=
    pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.mul_le_mul_left (2^(n-1)) big) 2
  exact h.not_ge (mul_le_mul_of_nonneg_left p' (by positivity))

theorem obtainMax (c : Candidate G d) (hit : ∃ i j : Fin n, i ≠ j ∧ G i j = a) :
    ∃ s, 2 ≤ Finset.card s ∧ Maximum G s a := by
  classical
  obtain ⟨i,j,ne,e⟩ := hit
  let family := Finset.univ.filter (fun s : SetN n => Plain G s a)
  have mem : {i,j} ∈ family := Finset.mem_filter.mpr ⟨Finset.mem_univ _,e ▸ two c i j ne⟩
  obtain ⟨s,m,h⟩ := family.exists_max_image Finset.card ⟨_,mem⟩
  exact ⟨s,by simpa [ne] using h _ mem,(Finset.mem_filter.mp m).2,
    fun z pl => h _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,pl⟩)⟩

theorem final27 {A : Sq 27} (c : Candidate A (2^26*k)) : k ≤ 252500463604 := by
  by_cases hit : ∃ i j : Fin 27, i ≠ j ∧ A i j = -1
  · obtain ⟨s,sz,mx⟩ := obtainMax c hit
    have le : s.card ≤ 27 := by simpa using Finset.card_le_univ s
    have check : (List.range 28).all (fun m => decide (m<2) ||
        sharp 27 252500463604 m (-1) (cost27 m) ||
        passes 27 252500463604 m (-1)) = true := by decide +kernel
    have ok := List.all_eq_true.mp check s.card (List.mem_range.mpr (by omega))
    simp only [Bool.or_eq_true,decide_eq_true_eq] at ok
    rcases ok with (h|h)|h
    · omega
    · exact sharp_bound c mx.1 (fun i hi => save27 c i (mx.different c i hi)) h
    exact together c (by decide) ⟨13,rfl⟩ (.inl rfl) (by decide) mx h
  exact missing c (by decide) (a:=-1) (.inl rfl) (by decide) hit (by decide +kernel)

theorem final29 {A : Sq 29} (c : Candidate A (2^28*k)) : k ≤ 5046634155845 := by
  by_cases hit : ∃ i j : Fin 29, i ≠ j ∧ A i j = 1
  · obtain ⟨s,sz,mx⟩ := obtainMax c hit
    have le : s.card ≤ 29 := by simpa using Finset.card_le_univ s
    by_cases top : s.card = 29
    · have v := exact_volume c mx.1 (by decide)
      rw [top,show s = Finset.univ from (Finset.card_eq_iff_eq_univ s).mp (by simpa using top),
        vol_all,c.square] at v
      exact (full29 (k:=k) v).elim
    by_cases last : s.card = 28
    · exact (border28 c last mx.1).2.trans (by decide)
    have check : (List.range 28).all (fun m => decide (m<2) ||
        sharp 29 5046634155845 m 1 (cost29 m) ||
        passes 29 5046634155845 m 1) = true := by decide +kernel
    have ok := List.all_eq_true.mp check s.card (List.mem_range.mpr (by omega))
    simp only [Bool.or_eq_true,decide_eq_true_eq] at ok
    rcases ok with (h|h)|h
    · omega
    · exact sharp_bound c mx.1 (fun i hi => save29 c i (mx.different c i hi)) h
    exact together c (by decide) ⟨14,rfl⟩ (.inr rfl) (by decide) mx h
  exact missing c (by decide) (a:=1) (.inr rfl) (by decide) hit (by decide +kernel)

theorem global27 : Attained 27 13293406466724593664 ∧ Upper 27 (2^26*252500463604) :=
  ⟨attained27,unconditional ⟨13,rfl⟩ final27⟩
theorem global29 : Attained 29 1188957517256767569920 ∧ Upper 29 (2^28*5046634155845) :=
  ⟨attained29,unconditional ⟨14,rfl⟩ final29⟩
end Exact.Flat

/-! The two unconditional Split results refer to the same predicates as
Exact.Residual. The direct checks for sign matrices are applied only
after the catalogue cover has been used. -/
namespace Exact.Final
open Matrix Exact.Tree
variable {n k r u w : ℕ} {G : Sq n} {s : SetN n} {a : ℤ} {bad : List Item}

theorem permute (c : Candidate G k) (e : Equiv.Perm (Fin n)) :
    Candidate (G.submatrix e e) k := by
  refine ⟨c.pd.submatrix e.injective,by rw [transpose_submatrix,c.sym],
    fun i => c.diag (e i),fun _ _ ne => c.strict _ _ (e.injective.ne ne),
    fun _ _ => c.residue _ _,by rw [det_submatrix_equiv_self,c.square],?_⟩
  obtain ⟨A,h⟩ := c.integral
  exact ⟨A.submatrix e (Equiv.refl _),by rw [h];exact (reorder A e (Equiv.refl _)).1.symm⟩

def plain (G : Sq n) (s : SetN n) (a : ℤ) : Bool :=
  (order s).all fun i => (order s).all fun j => decide (i=j ∨ G i j = a)

theorem plain_iff : plain G s a = true ↔ Flat.Plain G s a := by
  simp only [plain,order,List.all_eq_true,List.mem_filter,List.mem_finRange,
    true_and,decide_eq_true_eq,Flat.Plain]
  exact ⟨fun h i hi j hj ne => (h i hi j hj).resolve_left ne,
    fun h i hi j hj => or_iff_not_imp_left.mpr (h i hi j hj)⟩

def has28 (A : Sq 29) : Bool :=
  (List.finRange 29).any fun i => plain A (Finset.univ.erase i) 1

theorem block28 {A : Sq 29} (h : has28 A = true) :
    ∃ t : SetN 29, t.card = 28 ∧ Flat.Plain A t 1 := by
  obtain ⟨i,_,p⟩ := List.any_eq_true.mp h
  exact ⟨Finset.univ.erase i,by simp,plain_iff.mp p⟩

def good27 (p : ℕ × Sq 27) : Bool := !plain p.2 (front 27 19) (-1)
def good29 (p : ℕ × Sq 29) : Bool :=
  !has28 p.2 || (decide (7^13 ∣ p.1) && decide (p.1 ≤ 4941339530757))

def list27 := (generate 27 198087192576 252500463604 removed27).filter good27
def list29 := (generate 29 4429211904320 5046634155845 removed29).filter good29

theorem tighten {p : ℕ × Sq n → Bool}
    (cap : ∀ k, r < k → ∀ G : Sq n, Candidate G (2^(n-1)*k) → k ≤ w ∧ p (k,G) = true) :
    Split n r u bad ((generate n r w bad).filter p) := by
  intro l above _ A c s i j g
  obtain ⟨e,h⟩ := split_all n r w bad l above (cap l above A c).1 A c s i j g
  exact ⟨e,h.imp_left fun mem => List.mem_filter.mpr ⟨mem,(cap l above _ (permute c e)).2⟩⟩

theorem split27 : Split 27 198087192576 308234319090 removed27 list27 := by
  refine tighten (n:=27) (r:=198087192576) (u:=308234319090) (bad:=removed27)
    (w:=252500463604) (p:=good27) ?_
  intro k above A c
  have b := (Flat.layout27 c above).2
  refine ⟨Flat.final27 c,?_⟩
  simp only [good27,Bool.not_eq_true']
  by_contra! h
  have e := b _ (plain_iff.mp (by simpa using h : plain A (front 27 19) (-1) = true))
  exact (by decide +kernel : ¬(front 27 19).card ≤ 18) e

theorem split29 : Split 29 4429211904320 5870798230210 removed29 list29 := by
  refine tighten (n:=29) (r:=4429211904320) (u:=5870798230210) (bad:=removed29)
    (w:=5046634155845) (p:=good29) ?_
  intro k _ A c
  refine ⟨Flat.final29 c,?_⟩
  by_cases h : has28 A = true
  · obtain ⟨s,sz,pl⟩ := block28 h
    simpa [good29,h] using Flat.border28 c sz pl
  simp [good29,h]

theorem valid27 : VerifiedInput list27 :=
  fun _ _ h => generated_product (n:=25) (List.mem_filter.mp h).1
theorem valid29 : VerifiedInput list29 :=
  fun _ _ h => generated_product (n:=27) (List.mem_filter.mp h).1

theorem replay27_iff : Replay 27 list27 ↔ testPairs list27 = true := (pair_iff valid27).symm
theorem replay29_iff : Replay 29 list29 ↔ testPairs list29 = true := (pair_iff valid29).symm

theorem rest27 : Replay 27 list27 ↔ Quadratic.Rest Quadratic.batch27 list27 :=
  Quadratic.residual_iff Quadratic.checked27 valid27
theorem rest29 : Replay 29 list29 ↔ Quadratic.Rest Quadratic.batch29 list29 :=
  Quadratic.residual_iff Quadratic.checked29 valid29


open Exact.Quadratic

def mark (C : Batch) (k : ℕ) (G : Sq n) : Bool :=
  C.any fun b => decide (k=b.1) &&
    (List.finRange n).all fun i =>
      (List.finRange n).all fun j => decide (G i j = b.2.t.A n i j)

theorem marked {C : Batch} (h : mark C k G = true) : covers C k G := by
  simp only [mark,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    List.mem_finRange,forall_const] at h
  obtain ⟨⟨l,q⟩,mem,eq,v⟩ := h
  exact ⟨q,eq.symm ▸ mem,Equiv.refl _,Matrix.ext v⟩

def real27 (p : ℕ × Sq 27) : Bool := !mark batch27 p.1 p.2
def real29 (p : ℕ × Sq 29) : Bool := !has28 p.2 && !mark batch29 p.1 p.2
def need27 := list27.filter real27
def need29 := list29.filter real29

def Sufficient (L : Catalogue n) (f : ℕ × Sq n → Bool) : Prop :=
  ∀ k G, (k,G) ∈ L → Candidate G (2^(n-1)*k) →
    ∀ X : Sq n, Signs X → X.det ≠ 0 → gram X = G → f (k,G) = true

theorem sufficient27 : Sufficient list27 real27 := by
  rintro k G _ _ X s _ rfl
  by_cases m : mark batch27 k (gram X) = true
  · exact (Quadratic.impossible27 (marked m) s rfl).elim
  simp [real27,m]

theorem sufficient29 : Sufficient list29 real29 := by
  rintro k G mem c X s nz rfl
  by_cases m : mark batch29 k (gram X) = true
  · exact (Quadratic.impossible29 (marked m) s rfl).elim
  by_cases h : has28 (gram X) = true
  · obtain ⟨t,sz,pl⟩ := block28 h
    have hi := (metadata (n:=29) (r:=4429211904320) (u:=5046634155845) (bad:=removed29)
      (List.mem_filter.mp mem).1).1
    exact (Panel.excludes s nz c hi sz pl).elim
  simp [real29,h,m]

variable {L : Catalogue n} {f : ℕ × Sq n → Bool}

theorem locate (hn : 2 ≤ n) (done : Refuted n bad) (full : Split n r u bad L)
    (ok : Sufficient L f) (above : r < k) (small : k ≤ u) {Y : Sq n} (s : Signs Y)
    (nm : Normal Y) (d : Y.det.natAbs = 2^(n-1)*k) (nz : Y.det ≠ 0) :
    ∃ e : Equiv.Perm (Fin n), (k,(gram Y).submatrix e e) ∈ L.filter f := by
  obtain ⟨e,he⟩ := findLive hn done full above small s nm d nz
  have c := candidate s nm nz
  rw [d] at c
  have h := reorder Y e (Equiv.refl _)
  have n' : (Y.submatrix e (Equiv.refl _)).det ≠ 0 := by
    intro zero
    have x := h.2.2
    rw [zero] at x
    omega
  exact ⟨e,List.mem_filter.mpr ⟨he,ok k _ he (permute c e) _
    (fun i j => s (e i) j) n' h.1⟩⟩

theorem complete {N : ℕ} {T : Catalogue (N+2)} {p : ℕ × Sq (N+2) → Bool}
    (hn : Odd (N+2)) (coarse : Upper (N+2) (2^(N+1)*u))
    (done : Refuted (N+2) bad) (full : Split (N+2) r u bad T)
    (ok : Sufficient T p) (checked : Replay (N+2) (T.filter p)) :
    Upper (N+2) (2^(N+1)*r) := by
  intro X s
  by_contra! big
  obtain ⟨Y,hY,de,normal⟩ := normalise hn X s
  rw [← de] at big
  obtain ⟨k,better,eq⟩ := step_above hY r big
  have small : k ≤ u := le_of_mul_le_mul_left
    (eq ▸ coarse Y hY : 2^(N+1)*k ≤ 2^(N+1)*u) (by positivity)
  have nz : Y.det ≠ 0 := by intro e;rw [e] at big;omega
  have nt : Yᵀ.det ≠ 0 := by rwa [det_transpose]
  obtain ⟨e,he⟩ := locate (by omega) done full ok better small hY normal eq nz
  obtain ⟨g,hg⟩ := locate (by omega) done full ok better small (trans_sign hY)
    (trans_normal normal) (by rw [det_transpose];exact eq) nt
  have a := reorder Y e g
  have match' := match_actual (X:=Y.submatrix e g) (fun i j => hY _ _)
  rw [a.1,a.2.1,a.2.2,eq] at match'
  obtain ⟨positive,det,K,key,no⟩ := checked k _ he
  exact no _ hg (passes_replay positive det key match')

theorem need27_iff : Replay 27 need27 ↔ testPairs need27 = true :=
  (pair_iff (L:=need27) (fun _ _ h => valid27 _ _ (List.mem_filter.mp h).1)).symm
theorem need29_iff : Replay 29 need29 ↔ testPairs need29 = true :=
  (pair_iff (L:=need29) (fun _ _ h => valid29 _ _ (List.mem_filter.mp h).1)).symm

/-- One explicit Boolean equality remains in each of the next two theorems. -/
theorem if_checked27 (check : testPairs need27 = true) : Optimal 27 13293406466724593664 :=
  ⟨attained27,complete (N:=25) ⟨13,rfl⟩ Exact.interval27.2 refuted27 split27
    sufficient27 (need27_iff.mpr check)⟩
theorem if_checked29 (check : testPairs need29 = true) : Optimal 29 1188957517256767569920 :=
  ⟨attained29,complete (N:=27) ⟨14,rfl⟩ Exact.interval29.2 refuted29 split29
    sufficient29 (need29_iff.mpr check)⟩
end Exact.Final

namespace Exact.Blocks
open Exact.Tree
variable {n r u a b q : ℕ} {T : ℤ}

def descend (n : ℕ) (T : ℤ) (depth : ℕ) (A : Sq n) : ℕ → List (Sq n)
  | 0 => [A]
  | l+1 =>
    if h : depth+l < n then
      (descend n T depth A l).flatMap (Tree.next T ⟨depth+l,h⟩)
    else []

theorem cut_levels (n depth steps : ℕ) (T : ℤ) :
    levels n T (depth+steps) =
    (levels n T depth).flatMap (fun A => descend n T depth A steps) := by
  induction steps with
  | zero => simp [descend]
  | succ l ih =>
    rw [Nat.add_succ,levels,ih]
    by_cases h : depth+l < n
    · simp only [descend,h,↓reduceDIte,List.flatMap_assoc]
    simp [descend,h]

def branch (n r u depth : ℕ) (bad : List Item) (p f : ℕ × Sq n → Bool)
    (i : Fin q) : Catalogue n :=
  let root := ((levels n (cut n r) depth)[i.val]?).getD 0
  let leaves := descend n (cut n r) depth root (n-depth)
  ((leaves.flatMap (emit r u bad)).filter p).filter f

def Partition (L : Catalogue n) (C : Fin q → Catalogue n) : Prop :=
  ∀ x, x ∈ L ↔ ∃ i, x ∈ C i

theorem covers (bad : List Item) (p f : ℕ × Sq n → Bool) (h : a ≤ n)
    (size : (levels n (cut n r) a).length = q) :
    Partition (((generate n r u bad).filter p).filter f) (q:=q) (branch n r u a bad p f) := by
  let roots := levels n (cut n r) a
  have jump : levels n (cut n r) n =
      roots.flatMap (fun A => descend n (cut n r) a A (n-a)) := by
    simpa only [Nat.add_sub_of_le h] using cut_levels n a (n-a) (cut n r)
  intro x
  simp only [generate,jump,List.mem_filter,List.mem_flatMap]
  constructor
  · rintro ⟨⟨⟨M,⟨A,hA,hM⟩,hx⟩,hp⟩,hf⟩
    obtain ⟨l,hl,eq⟩ := List.getElem_of_mem hA
    let i : Fin q := ⟨l,size ▸ hl⟩
    have g : (roots[i.val]?).getD 0 = A := by
      change (roots[l]?).getD 0 = A
      rw [List.getElem?_eq_getElem hl,eq];rfl
    refine ⟨i,?_⟩
    simp only [branch,List.mem_filter,List.mem_flatMap]
    refine ⟨⟨⟨M,?_,hx⟩,hp⟩,hf⟩
    rw [show ((levels n (cut n r) a)[i.val]?).getD 0 = A from g]
    exact hM
  · rintro ⟨i,mem⟩
    simp only [branch,List.mem_filter,List.mem_flatMap] at mem
    obtain ⟨⟨⟨M,hM,hx⟩,hp⟩,hf⟩ := mem
    refine ⟨⟨⟨M,⟨_,?_,hM⟩,hx⟩,hp⟩,hf⟩
    have le : i.val < roots.length := by rw [show roots.length = q from size]; exact i.isLt
    change (roots[i.val]?).getD 0 ∈ roots
    rw [List.getElem?_eq_getElem le]
    exact List.getElem_mem le

def Checked (C : Fin q → Catalogue n) : Prop :=
  ∀ i j, i ≤ j → testPairs (C i ++ C j) = true

theorem exact_blocks {L : Catalogue n} {C : Fin q → Catalogue n}
    (valid : VerifiedInput L) (part : Partition L C) :
    Replay n L ↔ Checked C := by
  have sub (i j) {x} (h : x ∈ C i ++ C j) : x ∈ L := by
    apply (part x).mpr
    rcases List.mem_append.mp h with m|m
    · exact ⟨i,m⟩
    exact ⟨j,m⟩
  have inp (i j) : VerifiedInput (C i ++ C j) :=
    fun _ _ m => valid _ _ (sub i j m)
  constructor
  · intro full i j _
    apply (pair_iff (inp i j)).mpr
    intro k G mem
    obtain ⟨pos,det,K,prod,no⟩ := full k G (sub i j mem)
    exact ⟨pos,det,K,prod,fun H hm => no H (sub i j hm)⟩
  · intro done k G mg
    obtain ⟨pos,det,p⟩ := valid k G mg
    have nz : G.det ≠ 0 := by rw [det,cut];positivity
    refine ⟨pos,det,_,p,fun H mh => ?_⟩
    have deny (i j) (le : i ≤ j) (x : (k,G) ∈ C i ++ C j) (y : (k,H) ∈ C i ++ C j) :
        ¬ Passed G H (invScale G) k := by
      have v := (pair_iff (inp i j)).mp (done i j le)
      obtain ⟨_,_,K,hk,no⟩ := v _ _ x
      rw [product_unique nz p hk]
      exact no H y
    obtain ⟨i,gi⟩ := (part _).mp mg
    obtain ⟨j,hj⟩ := (part _).mp mh
    rcases le_total i j with le|le
    · exact deny i j le (List.mem_append.mpr (.inl gi)) (List.mem_append.mpr (.inr hj))
    exact deny j i le (List.mem_append.mpr (.inr gi)) (List.mem_append.mpr (.inl hj))

set_option maxHeartbeats 2000000 in
theorem roots27 : (levels 27 (cut 27 198087192576) 3).length = 5 := by
  decide +kernel

set_option maxHeartbeats 2000000 in
theorem roots29 : (levels 29 (cut 29 4429211904320) 3).length = 4 := by
  decide +kernel

def b27 : Fin 5 → Catalogue 27 :=
  branch 27 198087192576 252500463604 3 removed27 Final.good27 Final.real27
def b29 : Fin 4 → Catalogue 29 :=
  branch 29 4429211904320 5046634155845 3 removed29 Final.good29 Final.real29

theorem partition27 : Partition Final.need27 b27 :=
  covers (u:=252500463604) removed27 Final.good27 Final.real27 (by decide : 3 ≤ 27) roots27

theorem partition29 : Partition Final.need29 b29 :=
  covers (u:=5046634155845) removed29 Final.good29 Final.real29 (by decide : 3 ≤ 29) roots29

theorem eq27 : Replay 27 Final.need27 ↔ Checked b27 :=
  exact_blocks (L:=Final.need27) (C:=b27)
    (fun _ _ m => Final.valid27 _ _ (List.mem_filter.mp m).1) partition27

theorem eq29 : Replay 29 Final.need29 ↔ Checked b29 :=
  exact_blocks (L:=Final.need29) (C:=b29)
    (fun _ _ m => Final.valid29 _ _ (List.mem_filter.mp m).1) partition29

theorem by_blocks27 (done : Checked b27) : Optimal 27 13293406466724593664 :=
  Final.if_checked27 (Final.need27_iff.mp (eq27.mpr done))

theorem by_blocks29 (done : Checked b29) : Optimal 29 1188957517256767569920 :=
  Final.if_checked29 (Final.need29_iff.mp (eq29.mpr done))

end Exact.Blocks
#check Exact.Blocks.eq27
#check Exact.Blocks.eq29
#print axioms Exact.Blocks.by_blocks27
#print axioms Exact.Blocks.by_blocks29

open Exact Exact.Tree
#check Exact.Final.split27
#check Exact.Final.split29
#check Exact.Final.need27_iff
#check Exact.Final.need29_iff
#check Exact.Final.if_checked27
#check Exact.Final.if_checked29
#check Exact.Flat.global27
#check Exact.Flat.global29
#check Exact.Panel.Data.limit
#print axioms Exact.Final.split27
#print axioms Exact.Final.split29
#print axioms Exact.Quadratic.batchReplay27
#print axioms Exact.Quadratic.batchReplay29
#print axioms Exact.Quadratic.impossible27
#print axioms Exact.Quadratic.impossible29
#print axioms Exact.Flat.layout27
#print axioms Exact.Flat.global27
#print axioms Exact.Flat.global29
#print axioms Exact.Panel.excludes
#print axioms Exact.Final.rest27
#print axioms Exact.Final.rest29
#print axioms Exact.Final.need27_iff
#print axioms Exact.Final.need29_iff
#print axioms Exact.Final.if_checked27
#print axioms Exact.Final.if_checked29

/-- Smoke tests only. No IO result is used in a proof. -/
def main : IO Unit := do
  for (n,r,e) in [(3,0,false),(3,1,true),(5,2,false),(5,3,true),(7,9,true),(9,56,true)] do
    let l := generate n r 1000 []
    let b := testPairs l
    unless b == e do throw (IO.userError s!"unexpected result at {n}, {r}")
    IO.println s!"order={n} cut={r} count={l.length} rejectedAll={b}"
  for (n,r,w) in [(27,198087192576,rows27),(29,4429211904320,rows29)] do
    let X := matrix n w
    let G := (keep (gram X)).value
    let H := (keep (gram (Matrix.transpose X))).value
    let q := propose G
    let f := flags G q.value r (weights n) (front n (n/2))
    unless confirm G q.value r && moments H == moments G && fits f H do
      throw (IO.userError s!"record rejected at {n}")
    IO.println s!"order={n} witnessPassed=true columns={f.length}"
  for (n,ts) in [(27,Quadratic.batch27),(29,Quadratic.batch29)] do
    let rejected := testPairs (Quadratic.entriesOf n ts)
    unless rejected do throw (IO.userError s!"test batch failed at {n}")
    IO.println s!"order={n} batch={ts.length} rejectedAll={rejected}"
