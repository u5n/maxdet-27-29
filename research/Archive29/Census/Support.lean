import Archive29.Solomon

/-!
# Positive supports for the Solomon frame

Use A for the class of 18, B for the class of four, C and D for the
two classes of three, and E for the singleton. A column has a prescribed
number of positive entries on each of these row classes. The transpose
gives the same incidence pattern.
-/

namespace Types29.Census
open Exact Matrix Finset Five

abbrev Sub := SetN 29

def pos (X : Sq 29) (i : I) : Sub := univ.filter fun j => X i j = 1

def weight (a : J) : ℕ := ![11,13,9,9,11] a

def hits : Matrix J J ℕ :=
  !![7,2,1,1,0;
     9,3,0,0,1;
     6,0,2,0,1;
     6,0,0,2,1;
     0,4,3,3,1]

def count : Matrix J J ℕ :=
  !![4,5,3,3,4;
     5,6,4,4,4;
     3,4,2,3,3;
     3,4,3,2,3;
     4,4,3,3,4]

variable {X : Sq 29} {f g : I → J}

theorem frame_transpose (h : SolomonFrame X f g) : SolomonFrame Xᵀ g f :=
  ⟨h.cols,by rw [Matrix.transpose_transpose];exact h.rows,
    h.backward,by rw [Matrix.transpose_transpose];exact h.forward⟩

theorem members_iff (f : I → J) (i : I) (a : J) :
    i ∈ members f a ↔ f i = a := by simp [members]

theorem mem_pos (X : Sq 29) (i j : I) : j ∈ pos X i ↔ X i j = 1 := by simp [pos]

theorem card_members (h : SolomonFrame X f g) (a : J) :
    (members f a).card = (s320 a).toNat := by
  have e := congrFun h.rows.counts a
  simp only [sizes] at e
  omega

theorem signed_size (s : Signs X) (i : I) (S : Sub) :
    2*((pos X i ∩ S).card : ℤ) = (S.card:ℤ) + ∑ j ∈ S, X i j := by
  have e : pos X i ∩ S = S.filter (fun j => X i j = 1) := by
    ext j
    simp [mem_pos,and_comm]
  rw [e,Finset.card_filter,Nat.cast_sum,Finset.mul_sum]
  rw [show (S.card:ℤ) = ∑ _j ∈ S,(1:ℤ) by simp,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rcases s i j with t|t <;> simp [t]

theorem incidence (h : SolomonFrame X f g) (i : I) (a : J) :
    (pos X i ∩ members g a).card = hits (f i) a := by
  have s := signed_size h.rows.signs i (members g a)
  have t := congrFun (h.backward i) a
  rw [class_sum] at t
  simp only [Matrix.transpose_apply,sig] at t
  have eq : ∀ z : J × J,
      2 * (hits z.1 z.2 : ℤ) = s320 z.2 + V z.2 z.1 := by decide +kernel
  have v : ((members g a).card : ℤ) = s320 a := congrFun h.cols.counts a
  rw [v,t,← eq (f i,a)] at s
  dsimp only at s
  omega

theorem size (h : SolomonFrame X f g) (i : I) : (pos X i).card = weight (f i) := by
  have s := signed_size h.rows.signs i univ
  rw [Finset.inter_univ,Finset.card_univ,Fintype.card_fin] at s
  have t := sum_values Xᵀ g i
  rw [h.backward i] at t
  simp only [Matrix.transpose_apply] at t
  have eq : ∀ k : J,
      2 * (weight k : ℤ) = 29 + ∑ a, sig k a := by decide +kernel
  rw [← t,Nat.cast_ofNat,← eq] at s
  omega

theorem intersection (h : SolomonFrame X f g) (i k : I) (ne : i ≠ k) :
    (pos X i ∩ pos X k).card = count (f i) (f k) := by
  have e : 4*((pos X i ∩ pos X k).card : ℤ) =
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
    rcases h.rows.signs i j with a|a <;> rcases h.rows.signs k j with b|b <;>
      simp [a,b]
  have si := signed_size h.rows.signs i univ
  have sk := signed_size h.rows.signs k univ
  simp only [Finset.inter_univ,Finset.card_univ,Fintype.card_fin,size h] at si sk
  rw [h.rows.gram_eq,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply_ne ne,
    mul_zero,zero_add,entry] at e
  have eq : ∀ z : J × J, 4*(count z.1 z.2:ℤ) =
      2*(weight z.1:ℤ)+2*(weight z.2:ℤ)-29+C320 z.1 z.2 := by decide +kernel
  have u := eq (f i,f k)
  dsimp only at u
  omega

#print axioms incidence
#print axioms intersection

end Types29.Census
