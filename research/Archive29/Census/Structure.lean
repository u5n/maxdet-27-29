import Types29.Equality
import Archive29.Census.Mates


/-!
# The 18 by 18 core and its outside labels

Every core row is a seven-subset. Its label has two entries on B and
one on each of C,D. The incidence of a core row with the matched special
rows recovers the label. The same pairwise constraints hold on both sides.
-/

namespace Types29.Census
open Exact Matrix Finset

def core (X : Sq 29) (g : I → J) (i : I) : Sub := pos X i ∩ members g 0

def tag (X : Sq 29) (g : I → J) (i : I) : Sub := pos X i \ members g 0

def margin (a b : J) : ℕ := if a = 1 ∨ b = 1 then 3 else if a = b then 0 else 2

def base (a : J) : ℕ := if a = 1 then 3 else 2

variable {X : Sq 29} {f g : I → J} {i j k l : I}

theorem mem_core (X : Sq 29) (g : I → J) (i j : I) :
    j ∈ core X g i ↔ X i j = 1 ∧ g j = 0 := by
  simp only [core,Finset.mem_inter,mem_pos,members_iff]

theorem mem_tag (X : Sq 29) (g : I → J) (i j : I) :
    j ∈ tag X g i ↔ X i j = 1 ∧ g j ≠ 0 := by
  simp only [tag,Finset.mem_sdiff,mem_pos,members_iff]

theorem card_core (h : SolomonFrame X f g) (i : I) :
    (core X g i).card = hits (f i) 0 := incidence h i 0

theorem seven (h : SolomonFrame X f g) (hi : f i = 0) :
    (core X g i).card = 7 := by rw [card_core h,hi];rfl

theorem label (h : SolomonFrame X f g) (hi : f i = 0) (b : J) (hb : b ≠ 0) :
    (tag X g i ∩ members g b).card = hits 0 b := by
  have eq : tag X g i ∩ members g b = pos X i ∩ members g b := by
    ext j
    simp only [mem_inter,mem_tag,members_iff,mem_pos]
    exact ⟨fun v => ⟨v.1.1,v.2⟩,fun v => ⟨⟨v.1,by rw [v.2];exact hb⟩,v.2⟩⟩
  rw [eq,incidence h,hi]

theorem separate (X : Sq 29) (g : I → J) (i k : I) :
    (core X g i ∩ core X g k).card + (tag X g i ∩ tag X g k).card =
        (pos X i ∩ pos X k).card := by
  have one : core X g i ∩ core X g k = pos X i ∩ pos X k ∩ members g 0 := by
    ext j
    simp only [core,Finset.mem_inter]
    tauto
  have two : tag X g i ∩ tag X g k = (pos X i ∩ pos X k) \ members g 0 := by
    ext j
    simp only [tag,Finset.mem_inter,Finset.mem_sdiff]
    tauto
  rw [one,two,Finset.card_inter_add_card_sdiff]

theorem compatible (h : SolomonFrame X f g) (hi : f i = 0) (hk : f k = 0) (ne : i ≠ k) :
    (core X g i ∩ core X g k).card + (tag X g i ∩ tag X g k).card = 4 := by
  rw [separate,intersection h _ _ ne,hi,hk]
  rfl

theorem Mate.tag (m : Mate X f g i j) (h : SolomonFrame X f g) (l : I) :
    l ∈ Census.tag X g i ↔ g l = 4 ∨ (g l = f i ∧ l ≠ j) := by
  rw [mem_tag]
  constructor
  · exact fun w => (m.boundary h w.2).mp w.1
  intro w
  have n : g l ≠ 0 := by
    rcases w with v|v
    · rw [v];decide
    · rw [v.1];exact m.1.1
  exact ⟨(m.boundary h n).mpr w,n⟩

theorem margins (h : SolomonFrame X f g) (hi : Special (f i)) (hk : Special (f k))
    (ne : i ≠ k) : (core X g i ∩ core X g k).card = margin (f i) (f k) := by
  obtain ⟨j,u,_⟩ := mate h hi
  obtain ⟨l,v,_⟩ := mate h hk
  have e := separate X g i k
  rw [intersection h _ _ ne] at e
  have ce : (members g 4).card = 1 := (card_members (frame_transpose h) 4)
  by_cases eq : f i = f k
  · let U := ((members g (f i)).erase j).erase l
    have us : U.card = (s320 (f i)).toNat - 1 - 1 := by
      have hj : j ∈ members g (f i) := (members_iff _ _ _).mpr u.2.1
      have hl : l ∈ (members g (f i)).erase j :=
        mem_erase.mpr ⟨(u.other h v ne).symm,
          (members_iff _ _ _).mpr (v.2.1.trans eq.symm)⟩
      unfold U
      rw [card_erase_of_mem hl,card_erase_of_mem hj,card_members (frame_transpose h)]
    have bd : tag X g i ∩ tag X g k = members g 4 ∪ U := by
      ext b
      simp only [mem_inter,u.tag h,v.tag h,mem_union,U,mem_erase,members_iff,eq]
      tauto
    have sep : Disjoint (members g 4) U := by
      refine disjoint_left.mpr fun b hb hu => hi.2 ?_
      have y : b ∈ members g (f i) := (mem_erase.mp (mem_erase.mp hu).2).2
      exact ((members_iff _ _ _).mp y).symm.trans ((members_iff _ _ _).mp hb)
    have rule : ∀ a : J, Special a →
        margin a a + (1 + ((s320 a).toNat - 1 - 1)) = count a a := by decide +kernel
    rw [bd,card_union_of_disjoint sep,ce,us,← eq] at e
    rw [← eq]
    exact Nat.add_right_cancel (e.trans (rule _ hi).symm)
  have bd : tag X g i ∩ tag X g k = members g 4 := by
    ext b
    rw [mem_inter,u.tag h,v.tag h,members_iff]
    refine ⟨?_,fun w => ⟨Or.inl w,Or.inl w⟩⟩
    rintro ⟨w|w,z|z⟩
    · exact w
    · exact w
    · exact z
    · exact (eq (w.1.symm.trans z.1)).elim
  have rule : ∀ x : J × J, Special x.1 → Special x.2 → x.1 ≠ x.2 →
      margin x.1 x.2 + 1 = count x.1 x.2 := by decide +kernel
  rw [bd,ce] at e
  exact Nat.add_right_cancel (e.trans (rule (f i,f k) hi hk eq).symm)

theorem induced (h : SolomonFrame X f g) (hi : f i = 0) (m : Mate X f g k l) :
    (core X g i ∩ core X g k).card = base (f k) + if l ∈ tag X g i then 1 else 0 := by
  have bd : tag X g i ∩ tag X g k = (tag X g i ∩ members g (f k)).erase l := by
    ext j
    rw [mem_inter,m.tag h,mem_erase,mem_inter,members_iff]
    constructor
    · rintro ⟨w,t|t⟩
      · have no := (positive_E h t).mp ((mem_tag _ _ _ _).mp w).1
        exact (no hi).elim
      exact ⟨t.2,w,t.1⟩
    rintro ⟨t,w,v⟩
    exact ⟨w,Or.inr ⟨v,t⟩⟩
  have ne : i ≠ k := by
    rintro rfl
    exact m.1.1 hi
  have e := separate X g i k
  simp only [intersection h _ _ ne,hi,bd,card_erase_eq_ite,mem_inter,members_iff,
    m.2.1,and_true,label h hi _ m.1.1] at e
  have rule : ∀ a : J, Special a → base a + hits 0 a = count 0 a ∧ 0 < hits 0 a :=
    by decide +kernel
  obtain ⟨s,t⟩ := rule _ m.1
  by_cases b : l ∈ tag X g i <;> simp only [b,↓reduceIte] at e ⊢ <;> omega

theorem recover (h : SolomonFrame X f g) (hi : f i = 0) (m : Mate X f g k l) :
    l ∈ tag X g i ↔ (core X g i ∩ core X g k).card = base (f k) + 1 := by
  rw [induced h hi m]
  by_cases t : l ∈ tag X g i <;> simp [t]

theorem distinct_rows (h : SolomonFrame X f g) (hi : f i = 0) (hk : f k = 0)
    (ne : i ≠ k) : core X g i ≠ core X g k := by
  intro eq
  have e := compatible h hi hk ne
  rw [eq,Finset.inter_self,seven h hk] at e
  omega

#print axioms margins
#print axioms induced
#print axioms compatible

end Types29.Census



/-!
# Exact core test after the boundary rows are fixed

A row is specified by its support in the core and outside that core.
An edge of the search graph means that these two intersections add to
four. The remaining scalar products involve at least one boundary row.
-/
namespace Types29.Census
open Exact Matrix Finset

abbrev Vertex := Sub × Sub

def vertex (X : Sq 29) (g : I → J) (i : I) : Vertex := (core X g i,tag X g i)

def Edge (u v : Vertex) : Prop := (u.1 ∩ v.1).card + (u.2 ∩ v.2).card = 4

def rows (X : Sq 29) (f g : I → J) : Finset Vertex :=
  (members f 0).image (vertex X g)

variable {X : Sq 29} {f g : I → J}

theorem clique (h : SolomonFrame X f g) :
    (rows X f g).card = 18 ∧
      ∀ u ∈ rows X f g, u.1.card = 7 ∧
        ∀ v ∈ rows X f g, u ≠ v → Edge u v := by
  constructor
  · have inj : Set.InjOn (vertex X g) ↑(members f 0) := by
      intro i hi j hj eq
      by_contra ne
      exact distinct_rows h ((members_iff _ _ _).mp hi) ((members_iff _ _ _).mp hj)
        ne (congrArg Prod.fst eq)
    rw [rows,Finset.card_image_of_injOn inj,card_members h]
    rfl
  intro u hu
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
  have a := (members_iff _ _ _).mp hi
  refine ⟨seven h a,?_⟩
  intro v hv ne
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
  exact compatible h a ((members_iff _ _ _).mp hj) (fun eq => ne (congrArg _ eq))

structure Test (X : Sq 29) (f g : I → J) : Prop where
  signs : Signs X
  counts : sizes f = s320
  weights : ∀ i, f i = 0 → (pos X i).card = 11
  fixed : ∀ i k, i ≠ k → (f i ≠ 0 ∨ f k ≠ 0) → gram X i k = C320 (f i) (f k)
  edges : ∀ i k, f i = 0 → f k = 0 → i ≠ k → Edge (vertex X g i) (vertex X g k)

theorem test (h : SolomonFrame X f g) : Test X f g := by
  refine ⟨h.rows.signs,h.rows.counts,?_,?_,?_⟩
  · intro i hi
    rw [size h,hi]
    rfl
  · intro i k ne _
    rw [h.rows.gram_eq,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
      Matrix.one_apply_ne ne,mul_zero,zero_add,Types29.entry]
  exact fun _ _ hi hk ne => compatible h hi hk ne

theorem Test.dot (h : Test X f g) (i k : I) (a : f i = 0) (b : f k = 0) (ne : i ≠ k) :
    gram X i k = 1 := by
  have e := separate X g i k
  have s : (pos X i ∩ pos X k).card = 4 := e.symm.trans (h.edges i k a b ne)
  have u : 4*((pos X i ∩ pos X k).card : ℤ) =
      29 + (∑ j, X i j) + (∑ j, X k j) + gram X i k := by
    have q : pos X i ∩ pos X k = univ.filter
        (fun j => X i j = 1 ∧ X k j = 1) := by
      ext j
      simp [mem_pos]
    rw [q,Finset.card_filter,Nat.cast_sum,Finset.mul_sum,Exact.gram_entry,
      show (29:ℤ) = ∑ _j : I,(1:ℤ) by simp,← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rcases h.signs i j with z|z <;> rcases h.signs k j with y|y <;> simp [z,y]
  have si := signed_size h.signs i univ
  have sk := signed_size h.signs k univ
  simp only [Finset.inter_univ,Finset.card_univ,Fintype.card_fin,h.weights i a,
    h.weights k b] at si sk
  omega

theorem Test.model (h : Test X f g) : Model X f s320 C320 := by
  have gram_eq : gram X = (28:ℤ) • (1 : Sq 29) + inc f * C320 * (inc f)ᵀ := by
    ext i k
    rw [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Types29.entry]
    by_cases ne : i = k
    · subst k
      rw [gram_diag h.signs,Matrix.one_apply_eq]
      exact (by decide +kernel : ∀ i : J, (29:ℤ) = 28 * 1 + C320 i i) (f i)
    rw [Matrix.one_apply_ne ne,mul_zero,zero_add]
    by_cases a : f i = 0
    · by_cases b : f k = 0
      · rw [h.dot _ _ a b ne,a,b]
        rfl
      exact h.fixed _ _ ne (Or.inr b)
    exact h.fixed _ _ ne (Or.inl a)
  refine ⟨h.signs,?_,h.counts,gram_eq⟩
  have z : X.det^2 = 28^24 * (compressed s320 C320).det := by
    rw [← gram_det,gram_eq,Matrix.mul_assoc,
      sylvester (inc f) (C320*(inc f)ᵀ),Matrix.mul_assoc,inc_gram,h.counts]
    rfl
  rw [terminal_value] at z
  intro n
  rw [n] at z
  norm_num at z

theorem characterize (prod : ∀ j, ∏ i, X i j = 1) :
    Model X f s320 C320 ↔ ∃ g, Test X f g := by
  constructor
  · intro m
    obtain ⟨g,h⟩ := frame320 m prod
    exact ⟨g,test h⟩
  rintro ⟨g,h⟩
  exact h.model

#print axioms clique
#print axioms characterize

end Types29.Census


/-!
# Distinct labels

Two identical labels would leave at least two disjoint pairs of rows
for the complementary B-pair. Every B-pair occurs on only three rows.
-/
namespace Types29.Census
open Exact Matrix Finset

def carrying (X : Sq 29) (f : I → J) (j : I) : Sub := core Xᵀ f j

variable {X : Sq 29} {f g : I → J} {i k a b c d u v : I}

theorem across (hi : f i = 0) (ha : g a ≠ 0) :
    i ∈ carrying X f a ↔ a ∈ tag X g i := by
  simp only [carrying,mem_core,Matrix.transpose_apply,mem_tag,hi,ha,
    and_true,ne_eq,not_false_eq_true]

private theorem large (A B C : Sub) (sizeC : C.card = 6)
    (ac : (C ∩ A).card = 3) (bc : (C ∩ B).card = 3) (ne : i ≠ k)
    (ii : i ∈ A ∧ i ∈ B ∧ i ∈ C) (kk : k ∈ A ∧ k ∈ B ∧ k ∈ C) :
    2 ≤ (C \ (A ∪ B)).card := by
  have part : ({i,k} : Sub) ⊆ (C ∩ A) ∩ (C ∩ B) := by
    intro j hj
    simp only [mem_insert,mem_singleton] at hj
    rcases hj with rfl|rfl <;> simp only [mem_inter] <;> tauto
  have e := Finset.card_union_add_card_inter (C ∩ A) (C ∩ B)
  have t := card_le_card part
  have eq : (A ∪ B) ∩ C = (C ∩ A) ∪ (C ∩ B) := by
    ext i
    simp only [mem_inter,mem_union]
    tauto
  rw [card_pair ne] at t
  rw [card_sdiff,eq]
  omega

private theorem bound (h : SolomonFrame X f g)
    (ha : g a = 1) (hb : g b = 1) (hc : g c = 2 ∨ g c = 3)
    (ne : i ≠ k) (ii : i ∈ carrying X f a ∧ i ∈ carrying X f b ∧ i ∈ carrying X f c)
    (kk : k ∈ carrying X f a ∧ k ∈ carrying X f b ∧ k ∈ carrying X f c) :
    2 ≤ (carrying X f c \ (carrying X f a ∪ carrying X f b)).card := by
  have s : Special (g c) := by rcases hc with q|q <;> rw [q] <;> decide
  have t (x : I) (hx : g x = 1) :
      (carrying X f c ∩ carrying X f x).card = 3 := by
    have nx : c ≠ x := by
      rintro rfl
      rw [hx] at hc
      revert hc
      decide
    rw [carrying,carrying,margins (frame_transpose h) s (by rw [hx];decide) nx,hx]
    simp [margin]
  have z : (carrying X f c).card = 6 := by
    rw [carrying,card_core (frame_transpose h)]
    rcases hc with q|q <;> rw [q] <;> rfl
  exact large _ _ _ z (t a ha) (t b hb) ne ii kk

private theorem complement (h : SolomonFrame X f g)
    (ha : g a = 1) (hb : g b = 1) (huv : u ≠ v) (eq : members g 1 \ {a,b} = {u,v}) :
    carrying X f c \ (carrying X f a ∪ carrying X f b) ⊆ carrying X f u ∩ carrying X f v := by
  intro i hi
  obtain ⟨ci,no⟩ := mem_sdiff.mp hi
  have ord : f i = 0 := ((mem_core _ _ _ _).mp ci).2
  have sub : tag X g i ∩ members g 1 ⊆ members g 1 \ {a,b} := by
    intro j hj
    obtain ⟨t,m⟩ := mem_inter.mp hj
    refine mem_sdiff.mpr ⟨m,?_⟩
    simp only [mem_insert,mem_singleton]
    rintro (rfl|rfl)
    · exact no (mem_union.mpr (Or.inl ((across ord (by rw [ha];decide)).mpr t)))
    · exact no (mem_union.mpr (Or.inr ((across ord (by rw [hb];decide)).mpr t)))
  rw [eq] at sub
  have e := Finset.eq_of_subset_of_card_le sub (by rw [card_pair huv,label h ord _ (by decide)];decide)
  have yes (j : I) (hj : j ∈ ({u,v} : Sub)) : i ∈ carrying X f j := by
    rw [← e] at hj
    obtain ⟨p,q⟩ := mem_inter.mp hj
    have posj : g j = 1 := (members_iff _ _ _).mp q
    exact (across ord (by rw [posj];decide)).mpr p
  exact mem_inter.mpr ⟨yes u (by simp),yes v (by simp)⟩

private theorem collision (h : SolomonFrame X f g)
    (ha : g a = 1) (hb : g b = 1) (hc : g c = 2) (hd : g d = 3)
    (uv : u ≠ v) (eq : members g 1 \ {a,b} = {u,v}) (ne : i ≠ k)
    (ii : i ∈ carrying X f a ∧ i ∈ carrying X f b ∧ i ∈ carrying X f c ∧ i ∈ carrying X f d)
    (kk : k ∈ carrying X f a ∧ k ∈ carrying X f b ∧ k ∈ carrying X f c ∧ k ∈ carrying X f d) :
    False := by
  let U := carrying X f a ∪ carrying X f b
  let C := carrying X f c
  let D := carrying X f d
  have largeC : 2 ≤ (C \ U).card := bound h ha hb (Or.inl hc) ne
    ⟨ii.1,ii.2.1,ii.2.2.1⟩ ⟨kk.1,kk.2.1,kk.2.2.1⟩
  have largeD : 2 ≤ (D \ U).card := bound h ha hb (Or.inr hd) ne
    ⟨ii.1,ii.2.1,ii.2.2.2⟩ ⟨kk.1,kk.2.1,kk.2.2.2⟩
  have cd : c ≠ d := by
    rintro rfl
    rw [hc] at hd
    contradiction
  have e : C ∩ D = ({i,k} : Sub) := by
    have sub : ({i,k} : Sub) ⊆ C ∩ D := by
      intro j hj
      simp only [mem_insert,mem_singleton] at hj
      rcases hj with rfl|rfl
      · exact mem_inter.mpr ii.2.2
      · exact mem_inter.mpr kk.2.2
    symm
    apply eq_of_subset_of_card_le sub
    unfold C D carrying
    rw [margins (frame_transpose h) (by rw [hc];decide) (by rw [hd];decide) cd,hc,hd,
      card_pair ne]
    decide
  have dis : Disjoint (C \ U) (D \ U) := by
    refine disjoint_left.mpr ?_
    intro j p q
    have both : j ∈ C ∩ D := mem_inter.mpr ⟨(mem_sdiff.mp p).1,(mem_sdiff.mp q).1⟩
    rw [e,mem_insert,mem_singleton] at both
    apply (mem_sdiff.mp p).2
    rcases both with rfl|rfl
    · exact mem_union.mpr (Or.inl ii.1)
    · exact mem_union.mpr (Or.inl kk.1)
  have one : (C \ U) ∪ (D \ U) ⊆ carrying X f u ∩ carrying X f v :=
    union_subset (complement h ha hb uv eq) (complement h ha hb uv eq)
  have side (b : I) (w : b ∈ ({u,v} : Sub)) : g b = 1 := by
    rw [← eq] at w
    exact (members_iff _ _ _).mp (mem_sdiff.mp w).1
  have gu := side u (by simp)
  have gv := side v (by simp)
  have small : (carrying X f u ∩ carrying X f v).card = 3 := by
    rw [carrying,carrying,margins (frame_transpose h) (by rw [gu];decide)
      (by rw [gv];decide) uv,gu,gv]
    rfl
  have low := card_le_card one
  rw [card_union_of_disjoint dis,small] at low
  omega

theorem distinct_labels (h : SolomonFrame X f g) (hi : f i = 0) (hk : f k = 0)
    (ne : i ≠ k) : tag X g i ≠ tag X g k := by
  intro labels
  let S := tag X g i
  have sizeB : (S ∩ members g 1).card = 2 := label h hi 1 (by decide)
  obtain ⟨a,b,ab,p⟩ := card_eq_two.mp sizeB
  have memB (x : I) (w : x ∈ ({a,b} : Sub)) : x ∈ S ∧ g x = 1 := by
    rw [← p,mem_inter,members_iff] at w
    exact w
  obtain ⟨ta,ha⟩ := memB a (by simp)
  obtain ⟨tb,hb⟩ := memB b (by simp)
  have one (r : J) (hr : r = 2 ∨ r = 3) : ∃ j, j ∈ S ∧ g j = r := by
    have z : (S ∩ members g r).card = 1 := by
      unfold S
      rcases hr with rfl|rfl <;> rw [label h hi _ (by decide)] <;> rfl
    obtain ⟨j,w⟩ := card_pos.mp (show 0 < (S ∩ members g r).card by omega)
    exact ⟨j,(mem_inter.mp w).1,(members_iff _ _ _).mp (mem_inter.mp w).2⟩
  obtain ⟨c,tc,hc⟩ := one 2 (Or.inl rfl)
  obtain ⟨d,td,hd⟩ := one 3 (Or.inr rfl)
  have others : (members g 1 \ {a,b}).card = 2 := by
    have sub : ({a,b} : Sub) ⊆ members g 1 := by
      rw [← p]
      exact inter_subset_right
    rw [card_sdiff_of_subset sub,card_pair ab,card_members (frame_transpose h)]
    rfl
  obtain ⟨u,v,uv,eq⟩ := card_eq_two.mp others
  have four (j : I) (hj : f j = 0) (te : tag X g j = S) :
      j ∈ carrying X f a ∧ j ∈ carrying X f b ∧ j ∈ carrying X f c ∧ j ∈ carrying X f d := by
    rw [across (g:=g) (a:=a) hj (by rw [ha];decide),across (g:=g) (a:=b) hj (by rw [hb];decide),
      across (g:=g) (a:=c) hj (by rw [hc];decide),across (g:=g) (a:=d) hj (by rw [hd];decide),te]
    exact ⟨ta,tb,tc,td⟩
  exact collision h ha hb hc hd uv eq ne (four i hi rfl) (four k hk labels.symm)

#print axioms distinct_labels

end Types29.Census


/-!
# Complementing the two incidences on the class of four

Reverse the signs on A by B and B by A. This is the simultaneous
orthogonal reflection J/2 - I on the four rows and the four columns
of B. We verify the sign rule directly over the integers.
-/

namespace Types29.Census
open Exact Matrix Finset Five

def scale (a b : J) : ℤ := if (a=0 ∧ b=1) ∨ (a=1 ∧ b=0) then -1 else 1

def reflect (X : Sq 29) (f g : I → J) : Sq 29 :=
  Matrix.of fun i j => scale (f i) (g j) * X i j

variable {X : Sq 29} {f g : I → J}

theorem scale_symm (a b : J) : scale a b = scale b a :=
  (by decide +kernel : ∀ z : J × J, scale z.1 z.2 = scale z.2 z.1) (a,b)

theorem scale_pm (a b : J) : PM (scale a b) := by
  unfold scale PM
  split <;> decide

theorem reflect_twice (X : Sq 29) (f g : I → J) : reflect (reflect X f g) f g = X := by
  ext i j
  simp only [reflect,Matrix.of_apply,← mul_assoc,pm_sq (scale_pm _ _),one_mul]

theorem reflect_transpose (X : Sq 29) (f g : I → J) :
    (reflect X f g)ᵀ = reflect Xᵀ g f := by
  ext i j
  simp only [reflect,Matrix.of_apply,Matrix.transpose_apply]
  rw [scale_symm]

theorem reflect_signs (h : Signs X) (f g : I → J) : Signs (reflect X f g) :=
  fun i j => pm_mul (scale_pm _ _) (h i j)

theorem reflect_signature (u : Signature X f g) : Signature (reflect X f g) f g := by
  intro j
  funext a
  rw [class_sum]
  have e (i : I) (hi : i ∈ members f a) :
      reflect X f g i j = scale a (g j) * X i j := by
    simp only [reflect,Matrix.of_apply,(members_iff _ _ _).mp hi]
  rw [Finset.sum_congr rfl e,← Finset.mul_sum,← class_sum,u j]
  have eq : ∀ z : J × J, scale z.1 z.2 * sig z.2 z.1 = sig z.2 z.1 := by decide +kernel
  exact eq (a,g j)

namespace Adjustment

def pinned (a z : J) : ℤ :=
  if hits a z = 0 then -1 else if hits a z = (s320 z).toNat then 1 else 0

def baseline (a b : J) := scale a 0 * scale b 0
def adjustment (a b z : J) := scale a z * scale b z - baseline a b

def L (a b z : J) := adjustment a b z * (if pinned a z = 0 then pinned b z else 0)
def R (a b z : J) := adjustment a b z * pinned a z

theorem entry_fixed (h : SolomonFrame X f g) (i j : I) (p : pinned (f i) (g j) ≠ 0) :
    pinned (f i) (g j) = X i j := by
  unfold pinned at p ⊢
  by_cases no : hits (f i) (g j) = 0
  · rw [ite_eq_left no]
    exact ((h.rows.signs i j).resolve_left (no_positive h i j no)).symm
  rw [ite_eq_right no] at p ⊢
  split_ifs at p ⊢ with eq
  · exact (all_positive h i j eq).symm
  contradiction

theorem fixed (a b z : J) :
    adjustment a b z = 0 ∨ pinned a z ≠ 0 ∨ pinned b z ≠ 0 := by
  have e : ∀ x : J × J × J, adjustment x.1 x.2.1 x.2.2 = 0 ∨
      pinned x.1 x.2.2 ≠ 0 ∨ pinned x.2.1 x.2.2 ≠ 0 := by decide +kernel
  exact e (a,b,z)

theorem local_identity (h : SolomonFrame X f g) (i k j : I) :
    adjustment (f i) (f k) (g j) * (X i j * X k j) =
    L (f i) (f k) (g j) * X i j + R (f i) (f k) (g j) * X k j := by
  unfold L R
  by_cases p : pinned (f i) (g j) = 0
  · rw [ite_eq_left p,p]
    rcases (fixed (f i) (f k) (g j)) with zero|no|q
    · simp only [zero,zero_mul,add_zero]
    · exact (no p).elim
    rw [entry_fixed h k j q]
    ring
  rw [ite_eq_right p,entry_fixed h i j p]
  ring

theorem correction (a b : J) :
    baseline a b * C320 a b + ∑ z, (L a b z * V z a + R a b z * V z b) = C320 a b := by
  have e : ∀ x : J × J, baseline x.1 x.2 * C320 x.1 x.2 +
      ∑ z, (L x.1 x.2 z * V z x.1 + R x.1 x.2 z * V z x.2) = C320 x.1 x.2 :=
    by decide +kernel
  exact e (a,b)

theorem weighted (h : SolomonFrame X f g) (i : I) (u : J → ℤ) :
    ∑ j, u (g j) * X i j = ∑ z, u z * V z (f i) := by
  have sum_eq (z : J) : V z (f i) = ∑ j ∈ members g z, X i j :=
    ((congrFun (h.backward i) z).symm.trans (class_sum Xᵀ g i z))
  simp only [sum_eq,members,Finset.sum_filter,Finset.mul_sum,mul_ite,mul_zero]
  rw [Finset.sum_comm (f := fun z j => if g j = z then u z * X i j else 0)]
  simp

end Adjustment

open Adjustment

theorem reflect_gram (h : SolomonFrame X f g) : gram (reflect X f g) = gram X := by
  ext i k
  by_cases eq : i = k
  · subst k
    rw [gram_diag (reflect_signs h.rows.signs _ _),gram_diag h.rows.signs]
  have point (j : I) :
      reflect X f g i j * reflect X f g k j =
      baseline (f i) (f k) * (X i j * X k j) +
        (L (f i) (f k) (g j) * X i j + R (f i) (f k) (g j) * X k j) := by
    rw [← local_identity h i k j]
    simp only [reflect,Matrix.of_apply,adjustment]
    ring
  have off : gram X i k = C320 (f i) (f k) := by
    rw [h.rows.gram_eq,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
      Matrix.one_apply_ne eq,mul_zero,zero_add,entry]
  rw [gram_entry,Finset.sum_congr rfl (fun j _ => point j),Finset.sum_add_distrib,
    Finset.sum_add_distrib,← Finset.mul_sum,← gram_entry,
    weighted h i (L (f i) (f k)),weighted h k (R (f i) (f k)),← Finset.sum_add_distrib,off]
  exact correction _ _

theorem reflect_frame (h : SolomonFrame X f g) : SolomonFrame (reflect X f g) f g := by
  have m : Model (reflect X f g) f s320 C320 := by
    refine ⟨reflect_signs h.rows.signs _ _,?_,h.rows.counts,(reflect_gram h).trans h.rows.gram_eq⟩
    have d := congrArg Matrix.det (reflect_gram h)
    rw [gram_det,gram_det] at d
    intro z
    rw [z,zero_pow (by decide : 2 ≠ 0)] at d
    exact (pow_ne_zero 2 h.rows.nz) d.symm
  have u := reflect_signature h.forward
  exact ⟨m,u.dual m,u,u.reverse m⟩

#print axioms reflect_frame

end Types29.Census


/-!
# Signed equivalence of Solomon frames reduces to permutations

All row and column products are positive. An equivalence then preserves
the entries up to permutation and carries each prescribed weight to itself.
-/

namespace Types29.Census
open Exact Matrix Finset

def SignedEquivalent (X Y : Sq 29) : Prop :=
  ∃ (r s : Equiv.Perm I) (a b : I → ℤ), (∀ i, PM (a i)) ∧ (∀ j, PM (b j)) ∧
    ∀ i j, X i j = a i * b j * Y (r i) (s j)

def HTEquivalent (X Y : Sq 29) : Prop := SignedEquivalent X Y ∨ SignedEquivalent X Yᵀ

variable {X Y : Sq 29} {f g p q : I → J}

theorem row_total (h : SolomonFrame X f g) (i : I) :
    2*(weight (f i) : ℤ) = 29 + ∑ j, X i j := by
  have e := signed_size h.rows.signs i univ
  rw [Finset.inter_univ,Finset.card_univ,Fintype.card_fin,size h] at e
  exact e

theorem row_product (h : SolomonFrame X f g) (i : I) :
    ∏ j, X i j = 1 := by
  have s := row_total h i
  have p := pm_mod (X i) Finset.univ (h.rows.signs i)
  rw [Finset.card_univ,Fintype.card_fin] at p
  have o : ∀ a, (weight a : ℤ)%2 = 1 := by decide +kernel
  have t := o (f i)
  rcases pm_prod (X i) Finset.univ (h.rows.signs i) with z|z <;> omega

theorem normalized (h : SolomonFrame X f g) : Normal X :=
  ⟨row_product h,row_product (frame_transpose h)⟩

theorem remove_signs (h : Normal X) (w : Normal Y) (u : SignedEquivalent X Y) :
    ∃ r s : Equiv.Perm I, ∀ i j, X i j = Y (r i) (s j) := by
  obtain ⟨r,s,a,b,ha,hb,e⟩ := u
  have constant (i : I) : a i = ∏ j, b j := by
    have t := h.1 i
    simp only [e,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,
      Fintype.card_fin,pm_odd (ha i) (by decide : Odd 29)] at t
    rw [Equiv.prod_comp s (Y (r i)),w.1,mul_one] at t
    calc
      _ = a i * (a i * ∏ j, b j) := by rw [t,mul_one]
      _ = _ := by rw [← mul_assoc,pm_sq (ha i),one_mul]
  have pair (i j : I) : a i * b j = 1 := by
    have t := h.2 j
    simp only [e,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,
      Fintype.card_fin,pm_odd (hb j) (by decide : Odd 29)] at t
    rw [Equiv.prod_comp r (fun k => Y k (s j)),w.2,mul_one] at t
    have ea : (∏ k, a k) = a i := by
      rw [Finset.prod_congr rfl (fun k _ => (constant k).trans (constant i).symm),
        Finset.prod_const,Finset.card_univ,Fintype.card_fin,pm_odd (ha i) (by decide)]
    rw [ea] at t
    exact t
  exact ⟨r,s,fun i j => by rw [e,pair,one_mul]⟩

theorem weights_eq (h : SolomonFrame X f g) (w : SolomonFrame Y p q)
    {r s : Equiv.Perm I} (e : ∀ i j, X i j = Y (r i) (s j)) (i : I) :
    weight (f i) = weight (p (r i)) := by
  have l := row_total h i
  have t := row_total w (r i)
  have m : ∑ j, X i j = ∑ j, Y (r i) j :=
    (Finset.sum_congr rfl (fun j _ => e i j)).trans (Equiv.sum_comp s (Y (r i)))
  omega

theorem rigid (h : SolomonFrame X f g) (w : SolomonFrame Y p q)
    (u : SignedEquivalent X Y) :
    ∃ r s : Equiv.Perm I, (∀ i, weight (f i) = weight (p (r i))) ∧
      (∀ j, weight (g j) = weight (q (s j))) ∧ ∀ i j, X i j = Y (r i) (s j) := by
  obtain ⟨r,s,e⟩ := remove_signs (normalized h) (normalized w) u
  exact ⟨r,s,weights_eq h w e,
    weights_eq (frame_transpose h) (frame_transpose w) (r:=s) (s:=r) (fun i j => e j i),e⟩

#print axioms rigid

end Types29.Census


/-!
# A signed-equivalence invariant visible on the class of four

Use the negative matching of the B by B square to identify its row
and column indices. Mark a weight-11 row if it has a positive entry on
every weight-11 column that agrees with its B pattern. Ask if one B
column is positive on every marked row.
-/

namespace Types29.Census
open Exact Matrix

def differs (X : Sq 29) (g : I → J) (i j k : I) : Prop :=
  ∃ l : I, weight (g l) = 13 ∧ X k l = -1 ∧ X k j ≠ X i l

instance (X : Sq 29) (g : I → J) (i j k : I) : Decidable (differs X g i j k) := by
  unfold differs
  infer_instance

def mismatch (X : Sq 29) (f g : I → J) (i j : I) : Prop :=
  ∃ k : I, weight (f k) = 13 ∧ differs X g i j k

instance (X : Sq 29) (f g : I → J) (i j : I) : Decidable (mismatch X f g i j) := by
  unfold mismatch
  infer_instance

def marked (X : Sq 29) (f g : I → J) (i : I) : Prop :=
  weight (f i) = 11 ∧ ∀ j, weight (g j) = 11 → X i j = -1 → mismatch X f g i j

instance (X : Sq 29) (f g : I → J) (i : I) : Decidable (marked X f g i) := by
  unfold marked
  infer_instance

def signal (X : Sq 29) (f g : I → J) : Prop :=
  ∃ l : I, weight (g l) = 13 ∧ ∀ i, marked X f g i → X i l = 1

instance (X : Sq 29) (f g : I → J) : Decidable (signal X f g) := by
  unfold signal
  infer_instance

variable {X Y : Sq 29} {f g p q : I → J}

theorem transfer_signal (h : SolomonFrame X f g) (w : SolomonFrame Y p q)
    (u : SignedEquivalent X Y) (t : signal X f g) : signal Y p q := by
  obtain ⟨r,s,a,b,e⟩ := rigid h w u
  have marked_back (i : I) (hy : marked Y p q (r i)) : marked X f g i := by
    refine ⟨(a i).trans hy.1,?_⟩
    intro j hj ij
    obtain ⟨k,hk,l,hl,kl,bad⟩ := hy.2 (s j) ((b j).symm.trans hj) ((e i j).symm.trans ij)
    obtain ⟨k,rfl⟩ := r.surjective k
    obtain ⟨l,rfl⟩ := s.surjective l
    exact ⟨k,(a k).trans hk,l,(b l).trans hl,(e k l).trans kl,
      fun z => bad ((e k j).symm.trans (z.trans (e i l)))⟩
  obtain ⟨l,big,pos⟩ := t
  refine ⟨s l,(b l).symm.trans big,?_⟩
  intro k hk
  obtain ⟨i,rfl⟩ := r.surjective k
  exact (e i l).symm.trans (pos i (marked_back i hk))

#print axioms transfer_signal

end Types29.Census



/-!
# A two-sided reflection changing HT-class

The input is representative 508 of the external census, expanded here
as 29 positive-entry masks. None of the external enumeration is needed
to verify the two matrices or to distinguish their classes.
-/
namespace Types29.Census.Example
open Exact Matrix Five

def bits : Bits :=
  [40915378,72116501,78685985,52739078,144231506,143463844,141633644,77941386,
   51995785,38634083,86610264,73012750,43391305,44704468,153770529,140936345,
   85377252,152511250,272337287,271930965,271476074,270318264,293601343,289411008,
   281276416,469774531,436257548,369298480,536608768]

def X : Sq 29 := -Exact.matrix 29 bits

def side (i : I) : J :=
  if i < 18 then 0 else if i < 22 then 1 else if i < 25 then 2 else if i < 28 then 3 else 4

def Y := reflect X side side

set_option maxHeartbeats 40000000
set_option maxRecDepth 20000

theorem shape : sizes side = s320 := by
  funext i
  exact (by decide +kernel : ∀ k, sizes side k = s320 k) i

theorem gram_eq : gram X = (28:ℤ) • (1 : Sq 29) + inc side * C320 * (inc side)ᵀ := by
  ext i j
  rw [Matrix.add_apply,Types29.entry]
  have e : ∀ z : I × I, gram X z.1 z.2 =
      ((28:ℤ) • (1 : Sq 29)) z.1 z.2 + C320 (side z.1) (side z.2) := by decide +kernel
  exact e (i,j)

theorem model : Model X side s320 C320 := by
  refine ⟨?_,?_,shape,gram_eq⟩
  · intro i j
    change PM (-Exact.matrix 29 bits i j)
    rcases Exact.isSign 29 bits i j with p|p <;> simp [PM,p]
  have z : X.det^2 = 28^24 * (compressed s320 C320).det := by
    rw [← gram_det,gram_eq,Matrix.mul_assoc,
      sylvester (inc side) (C320*(inc side)ᵀ),Matrix.mul_assoc,inc_gram,shape]
    rfl
  rw [terminal_value] at z
  intro n
  rw [n] at z
  norm_num at z

theorem frame : SolomonFrame X side side := by
  have u : Signature X side side := by
    intro j
    funext a
    have e : ∀ z : I × J, values X side z.1 z.2 = V z.2 (side z.1) :=
      by decide +kernel
    exact e (j,a)
  exact ⟨model,u.dual model,u,u.reverse model⟩

theorem other : SolomonFrame Y side side := reflect_frame frame

theorem class_change : ¬ HTEquivalent X Y := by
  have yes : signal X side side := by decide +kernel
  have one : ¬ signal Y side side := by decide +kernel
  have two : ¬ signal Yᵀ side side := by decide +kernel
  rintro (u|u)
  · exact one (transfer_signal frame other u yes)
  · exact two (transfer_signal frame (frame_transpose other) u yes)

theorem pair :
    X.det.natAbs = 2^28*320*7^12 ∧ Y.det.natAbs = 2^28*320*7^12 ∧
    Signs X ∧ Signs Y ∧ Normal X ∧ Normal Y ∧
    gram X = gram Y ∧ gram Xᵀ = gram Yᵀ ∧ ¬ HTEquivalent X Y := by
  refine ⟨model.value,other.rows.value,model.signs,other.rows.signs,
    normalized frame,normalized other,?_,?_,class_change⟩
  · exact model.gram_eq.trans other.rows.gram_eq.symm
  exact frame.cols.gram_eq.trans other.cols.gram_eq.symm

#print axioms class_change
#print axioms pair

end Types29.Census.Example
