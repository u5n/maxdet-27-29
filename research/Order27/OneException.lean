import Order27.FixedCorners
import Order27.Disjoint
import Order27.Shared
import Order27.Exceptions

/-! # At most one exceptional unordered pair at the order-27 record

This is a statement about the entire rational relaxation with integral
off-diagonal entries in one residue class. No square determinant or
sign-matrix decomposition is assumed.
-/
namespace Order27.Forced
open Matrix
variable {ι : Type} {G : Mat ι} {i j k l : ι}

def Unusual (G : Mat ι) (i j : ι) := G i j = -5 ∨ G i j = 7

def Edge (i j k l : ι) := (i=k ∧ j=l) ∨ (i=l ∧ j=k)

def Confined (G : Mat ι) (i j k l : ι) := ∀ a b, Unusual G a b →
    Edge a b i j ∨ Edge a b k l

theorem Edge.flip (h : Edge i j k l) : Edge i j l k := Or.symm h

theorem Confined.flip_left (h : Confined G i j k l) : Confined G j i k l :=
  fun a b e => (h a b e).imp Edge.flip id

theorem Confined.flip_right (h : Confined G i j k l) : Confined G i j l k :=
  fun a b e => (h a b e).imp id Edge.flip

variable [Fintype ι] [LinearOrder ι]

theorem Confined.clean {κ : Type} {e : κ ↪ ι} (h : Confined G i j k l) (p : High G)
    (none : ∀ a : Outside e, a.val ≠ i ∧ a.val ≠ j ∧ a.val ≠ k ∧ a.val ≠ l) :
    Clean e G := by
  intro a b ne
  obtain ⟨ai,aj,ak,al⟩ := none a
  have bad : ¬ Unusual G a b := by
    intro u
    rcases h _ _ u with (⟨f,_⟩|⟨f,_⟩)|(⟨f,_⟩|⟨f,_⟩)
    · exact ai f
    · exact aj f
    · exact ak f
    · exact al f
  rcases p.entries ne with r|r|r|r
  · exact (bad (.inl r)).elim
  · exact .inl r
  · exact .inr r
  · exact (bad (.inr r)).elim

theorem confined_of_list (p : High G) (h : exceptional G ⊆ {(i,j),(k,l)}) :
    Confined G i j k l := by
  intro a b u
  rcases lt_trichotomy a b with ab|rfl|ba
  · have e := h (show (a,b) ∈ exceptional G from exceptional_iff.mpr ⟨ab,u⟩)
    simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at e
    exact e.imp Or.inl Or.inl
  · unfold Unusual at u
    norm_num [p.diag] at u
  · have u' : Unusual G b a := by unfold Unusual; rw [mirror p.pd]; exact u
    have e := h (show (b,a) ∈ exceptional G from exceptional_iff.mpr ⟨ba,u'⟩)
    simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at e
    exact e.imp (fun a => .inr a.symm) (fun a => .inr a.symm)

theorem ordinary_of (p : High G) (ij : i ≠ j) (h : ¬ Unusual G i j) :
    G i j = -1 ∨ G i j = 3 := by
  rcases p.entries ij with e|e|e|e
  · exact (h (.inl e)).elim
  · exact .inl e
  · exact .inr e
  · exact (h (.inr e)).elim

theorem shared_excess (p : High G) (h : Confined G i j i k)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (a : G i j = -5) (b : G i k = -5) : False := by
  let e : ThreePts ↪ ι := ⟨Sum.elim (fun _ => i) ![j,k], by
    rintro (⟨⟩|u) (⟨⟩|v) eq
    · rfl
    · fin_cases v
      · exact (ij eq).elim
      · exact (ik eq).elim
    · fin_cases u
      · exact (ij eq.symm).elim
      · exact (ik eq.symm).elim
    · fin_cases u <;> fin_cases v
      · rfl
      · exact (jk eq).elim
      · exact (jk eq.symm).elim
      · rfl⟩
  have clean : Clean e G := h.clean p (fun x =>
    ⟨x.property (.inl ()), x.property (.inr 0), x.property (.inl ()), x.property (.inr 1)⟩)
  obtain ⟨L,X,c,size,ordinary,high,_⟩ := canonical_corner p clean
  simp only [ThreePts,Fintype.card_sum,Fintype.card_unit,Fintype.card_fin] at size
  apply two_shared c (by omega) ordinary high a b
  apply ordinary_of p jk
  intro u
  rcases h _ _ u with (⟨f,_⟩|⟨_,f⟩)|(⟨f,_⟩|⟨_,f⟩)
  · exact ij f.symm
  · exact ik f.symm
  · exact ij f.symm
  · exact ik f.symm

theorem disjoint_excess (p : High G) (h : Confined G i j k l)
    (ij : i ≠ j) (kl : k ≠ l) (ik : i ≠ k) (il : i ≠ l) (jk : j ≠ k) (jl : j ≠ l)
    (a : G i j = -5) (b : G k l = -5) : False := by
  let e : FourPts ↪ ι := ⟨Sum.elim ![i,j] ![k,l], by
    rintro (u|u) (v|v) eq <;> fin_cases u <;> fin_cases v
    · rfl
    · exact (ij eq).elim
    · exact (ij eq.symm).elim
    · rfl
    · exact (ik eq).elim
    · exact (il eq).elim
    · exact (jk eq).elim
    · exact (jl eq).elim
    · exact (ik eq.symm).elim
    · exact (jk eq.symm).elim
    · exact (il eq.symm).elim
    · exact (jl eq.symm).elim
    · rfl
    · exact (kl eq).elim
    · exact (kl eq.symm).elim
    · rfl⟩
  have clean : Clean e G := h.clean p (fun x =>
    ⟨x.property (.inl 0), x.property (.inl 1), x.property (.inr 0), x.property (.inr 1)⟩)
  obtain ⟨L,X,c,size,ordinary,high,_⟩ := canonical_corner p clean
  simp only [FourPts,Fintype.card_sum,Fintype.card_fin] at size
  apply two_disjoint c (by omega) ordinary high a b
  apply ordinary_of p ik
  intro u
  rcases h _ _ u with (⟨_,f⟩|⟨f,_⟩)|(⟨f,_⟩|⟨f,_⟩)
  · exact jk f.symm
  · exact ij f
  · exact ik f
  · exact il f

theorem two_excess (p : High G) (h : Confined G i j k l)
    (ij : i < j) (kl : k < l) (ne : (i,j) ≠ (k,l))
    (a : G i j = -5) (b : G k l = -5) : False := by
  have a' := (mirror p.pd j i).trans a
  have b' := (mirror p.pd l k).trans b
  by_cases ik : i = k
  · subst k
    exact shared_excess p h ij.ne kl.ne (fun e => ne (Prod.ext rfl e)) a b
  by_cases il : i = l
  · subst l
    exact shared_excess p h.flip_right ij.ne kl.ne' (kl.trans ij).ne' a b'
  by_cases jk : j = k
  · subst k
    exact shared_excess p h.flip_left ij.ne' kl.ne (ij.trans kl).ne a' b
  by_cases jl : j = l
  · subst l
    exact shared_excess p h.flip_left.flip_right ij.ne' kl.ne' ik a' b'
  exact disjoint_excess p h ij.ne kl.ne ik il jk jl a b

end Order27.Forced

namespace Order27
open Forced
variable {ι : Type} [Fintype ι] [LinearOrder ι] {G : Mat ι}

theorem High.at_most_one (p : High G) : (exceptional G).card ≤ 1 := by
  by_contra! many
  obtain ⟨⟨i,j⟩,hi,⟨k,l⟩,hk,ne⟩ := Finset.one_lt_card.mp many
  have sub : {(i,j),(k,l)} ⊆ exceptional G :=
    Finset.insert_subset hi (Finset.singleton_subset_iff.mpr hk)
  have eq := Finset.eq_of_subset_of_card_le sub (by simpa only [Finset.card_pair ne] using p.few)
  have h := confined_of_list p eq.ge
  obtain ⟨ij,a|a⟩ := exceptional_iff.mp hi
  · obtain ⟨kl,b|b⟩ := exceptional_iff.mp hk
    · exact two_excess p h ij kl ne a b
    · rw [p.seven_alone kl b,Finset.card_singleton] at many
      exact lt_irrefl _ many
  · rw [p.seven_alone ij a,Finset.card_singleton] at many
    exact lt_irrefl _ many

end Order27
