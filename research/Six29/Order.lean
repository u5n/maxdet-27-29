import Six29.Panels

/-!
# Lexicographic normalization of equal-sized classes

Among all representatives with the same ordered list of sizes we
minimize the radix-64 encoding of the upper triangle in row order.
At the first difference between adjacent equal-size columns, the
older column must be smaller. This is an exact symmetry reduction.
-/
namespace Six29
open Exact Matrix

def score (C : Sq 6) : ℤ :=
  C 0 1 * 19342813113834066795298816 +
    C 0 2 * 302231454903657293676544 +
    C 0 3 * 4722366482869645213696 +
    C 0 4 * 73786976294838206464 +
    C 0 5 * 1152921504606846976 +
    C 1 2 * 18014398509481984 +
    C 1 3 * 281474976710656 +
    C 1 4 * 4398046511104 +
    C 1 5 * 68719476736 +
    C 2 3 * 1073741824 +
    C 2 4 * 16777216 +
    C 2 5 * 262144 +
    C 3 4 * 4096 +
    C 3 5 * 64 +
    C 4 5 * 1


def Ordered (f : I → J) (C : Sq 6) : Prop :=
  ∀ i j : J, sizes f i = sizes f j →
    score C ≤ score (C.submatrix (Equiv.swap i j) (Equiv.swap i j))

variable {X : Sq 29} {f : I → J} {C : Sq 6}

theorem Frame.minimize (t : Frame X f C) :
    ∃ g D, Frame X g D ∧ Ordered g D := by
  classical
  let perms := Finset.univ.filter fun p : Equiv.Perm J => ∀ i, sizes f (p i) = sizes f i
  have some : perms.Nonempty :=
    ⟨Equiv.refl J,Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun _ => rfl⟩⟩
  obtain ⟨p,hp,best⟩ := Finset.exists_min_image perms (fun e => score (C.submatrix e e)) some
  have same := (Finset.mem_filter.mp hp).2
  let g (i : I) := p.symm (f i)
  let D := C.submatrix p p
  have cnt : sizes g = sizes f := by
    funext a
    have v : members g a = members f (p a) := by
      ext i
      simp [members,g,p.symm_apply_eq]
    rw [← same a,sizes,sizes,v]
  have model : Model X g (sizes g) D := by
    refine ⟨t.signs,t.nz,rfl,?_⟩
    rw [t.gram_eq]
    congr 1
    ext i j
    simp [entry,D,g]
  refine ⟨g,D,⟨model,?_,?_,?_,?_,?_⟩,?_⟩
  · exact p.symm.surjective.comp t.sur
  · rw [cnt]; exact t.sorted
  · unfold D; rw [transpose_submatrix,t.symm]
  · exact fun a => t.self (p a)
  · exact fun a b ne => t.off _ _ (p.injective.ne ne)
  intro i j eq
  rw [cnt] at eq
  let q := (Equiv.swap i j).trans p
  have fresh : q ∈ perms := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,fun a => ?_⟩
    change sizes f (p (Equiv.swap i j a)) = sizes f a
    rw [same]
    by_cases hi : a = i
    · rw [hi,Equiv.swap_apply_left,eq]
    by_cases hj : a = j
    · rw [hj,Equiv.swap_apply_right,eq]
    rw [Equiv.swap_apply_of_ne_of_ne hi hj]
  exact best q fresh

namespace Frame
variable (t : Frame X f C)
include t
set_option maxHeartbeats 4000000
theorem lex20 (ord : Ordered f C) : ¬ (sizes f 1 = sizes f 2 ∧ C 0 2 < C 0 1) := by
  rintro ⟨eq,lt⟩
  have cmp := ord 1 2 eq
  change score C ≤ C 0 2 * 19342813113834066795298816 +
    C 0 1 * 302231454903657293676544 +
    C 0 3 * 4722366482869645213696 +
    C 0 4 * 73786976294838206464 +
    C 0 5 * 1152921504606846976 +
    C 2 1 * 18014398509481984 +
    C 2 3 * 281474976710656 +
    C 2 4 * 4398046511104 +
    C 2 5 * 68719476736 +
    C 1 3 * 1073741824 +
    C 1 4 * 16777216 +
    C 1 5 * 262144 +
    C 3 4 * 4096 +
    C 3 5 * 64 +
    C 4 5 * 1 at cmp
  unfold score at cmp
  rw [t.reversed 1 2] at cmp
  have h13 := t.off 1 3 (by decide)
  have h23 := t.off 2 3 (by decide)
  have h14 := t.off 1 4 (by decide)
  have h24 := t.off 2 4 (by decide)
  have h15 := t.off 1 5 (by decide)
  have h25 := t.off 2 5 (by decide)
  omega

theorem lex30 (ord : Ordered f C) : ¬ (sizes f 2 = sizes f 3 ∧ C 0 3 < C 0 2) := by
  rintro ⟨eq,lt⟩
  have cmp := ord 2 3 eq
  change score C ≤ C 0 1 * 19342813113834066795298816 +
    C 0 3 * 302231454903657293676544 +
    C 0 2 * 4722366482869645213696 +
    C 0 4 * 73786976294838206464 +
    C 0 5 * 1152921504606846976 +
    C 1 3 * 18014398509481984 +
    C 1 2 * 281474976710656 +
    C 1 4 * 4398046511104 +
    C 1 5 * 68719476736 +
    C 3 2 * 1073741824 +
    C 3 4 * 16777216 +
    C 3 5 * 262144 +
    C 2 4 * 4096 +
    C 2 5 * 64 +
    C 4 5 * 1 at cmp
  unfold score at cmp
  rw [t.reversed 2 3] at cmp
  have h12 := t.off 1 2 (by decide)
  have h13 := t.off 1 3 (by decide)
  have h24 := t.off 2 4 (by decide)
  have h34 := t.off 3 4 (by decide)
  have h25 := t.off 2 5 (by decide)
  have h35 := t.off 3 5 (by decide)
  omega

theorem lex31 (ord : Ordered f C) : ¬ (sizes f 2 = sizes f 3 ∧ (C 0 2) = (C 0 3) ∧ C 1 3 < C 1 2) := by
  rintro ⟨eq,same0,lt⟩
  have cmp := ord 2 3 eq
  change score C ≤ C 0 1 * 19342813113834066795298816 +
    C 0 3 * 302231454903657293676544 +
    C 0 2 * 4722366482869645213696 +
    C 0 4 * 73786976294838206464 +
    C 0 5 * 1152921504606846976 +
    C 1 3 * 18014398509481984 +
    C 1 2 * 281474976710656 +
    C 1 4 * 4398046511104 +
    C 1 5 * 68719476736 +
    C 3 2 * 1073741824 +
    C 3 4 * 16777216 +
    C 3 5 * 262144 +
    C 2 4 * 4096 +
    C 2 5 * 64 +
    C 4 5 * 1 at cmp
  unfold score at cmp
  rw [t.reversed 2 3] at cmp
  have h24 := t.off 2 4 (by decide)
  have h34 := t.off 3 4 (by decide)
  have h25 := t.off 2 5 (by decide)
  have h35 := t.off 3 5 (by decide)
  omega

theorem lex40 (ord : Ordered f C) : ¬ (sizes f 3 = sizes f 4 ∧ C 0 4 < C 0 3) := by
  rintro ⟨eq,lt⟩
  have cmp := ord 3 4 eq
  change score C ≤ C 0 1 * 19342813113834066795298816 +
    C 0 2 * 302231454903657293676544 +
    C 0 4 * 4722366482869645213696 +
    C 0 3 * 73786976294838206464 +
    C 0 5 * 1152921504606846976 +
    C 1 2 * 18014398509481984 +
    C 1 4 * 281474976710656 +
    C 1 3 * 4398046511104 +
    C 1 5 * 68719476736 +
    C 2 4 * 1073741824 +
    C 2 3 * 16777216 +
    C 2 5 * 262144 +
    C 4 3 * 4096 +
    C 4 5 * 64 +
    C 3 5 * 1 at cmp
  unfold score at cmp
  rw [t.reversed 3 4] at cmp
  have h13 := t.off 1 3 (by decide)
  have h14 := t.off 1 4 (by decide)
  have h23 := t.off 2 3 (by decide)
  have h24 := t.off 2 4 (by decide)
  have h35 := t.off 3 5 (by decide)
  have h45 := t.off 4 5 (by decide)
  omega

theorem lex41 (ord : Ordered f C) : ¬ (sizes f 3 = sizes f 4 ∧ (C 0 3) = (C 0 4) ∧ C 1 4 < C 1 3) := by
  rintro ⟨eq,same0,lt⟩
  have cmp := ord 3 4 eq
  change score C ≤ C 0 1 * 19342813113834066795298816 +
    C 0 2 * 302231454903657293676544 +
    C 0 4 * 4722366482869645213696 +
    C 0 3 * 73786976294838206464 +
    C 0 5 * 1152921504606846976 +
    C 1 2 * 18014398509481984 +
    C 1 4 * 281474976710656 +
    C 1 3 * 4398046511104 +
    C 1 5 * 68719476736 +
    C 2 4 * 1073741824 +
    C 2 3 * 16777216 +
    C 2 5 * 262144 +
    C 4 3 * 4096 +
    C 4 5 * 64 +
    C 3 5 * 1 at cmp
  unfold score at cmp
  rw [t.reversed 3 4] at cmp
  have h23 := t.off 2 3 (by decide)
  have h24 := t.off 2 4 (by decide)
  have h35 := t.off 3 5 (by decide)
  have h45 := t.off 4 5 (by decide)
  omega

theorem lex42 (ord : Ordered f C) : ¬ (sizes f 3 = sizes f 4 ∧ (C 0 3) = (C 0 4) ∧ (C 1 3) = (C 1 4) ∧ C 2 4 < C 2 3) := by
  rintro ⟨eq,same0,same1,lt⟩
  have cmp := ord 3 4 eq
  change score C ≤ C 0 1 * 19342813113834066795298816 +
    C 0 2 * 302231454903657293676544 +
    C 0 4 * 4722366482869645213696 +
    C 0 3 * 73786976294838206464 +
    C 0 5 * 1152921504606846976 +
    C 1 2 * 18014398509481984 +
    C 1 4 * 281474976710656 +
    C 1 3 * 4398046511104 +
    C 1 5 * 68719476736 +
    C 2 4 * 1073741824 +
    C 2 3 * 16777216 +
    C 2 5 * 262144 +
    C 4 3 * 4096 +
    C 4 5 * 64 +
    C 3 5 * 1 at cmp
  unfold score at cmp
  rw [t.reversed 3 4] at cmp
  have h35 := t.off 3 5 (by decide)
  have h45 := t.off 4 5 (by decide)
  omega

theorem lex50 (ord : Ordered f C) : ¬ (sizes f 4 = sizes f 5 ∧ C 0 5 < C 0 4) := by
  rintro ⟨eq,lt⟩
  have cmp := ord 4 5 eq
  change score C ≤ C 0 1 * 19342813113834066795298816 +
    C 0 2 * 302231454903657293676544 +
    C 0 3 * 4722366482869645213696 +
    C 0 5 * 73786976294838206464 +
    C 0 4 * 1152921504606846976 +
    C 1 2 * 18014398509481984 +
    C 1 3 * 281474976710656 +
    C 1 5 * 4398046511104 +
    C 1 4 * 68719476736 +
    C 2 3 * 1073741824 +
    C 2 5 * 16777216 +
    C 2 4 * 262144 +
    C 3 5 * 4096 +
    C 3 4 * 64 +
    C 5 4 * 1 at cmp
  unfold score at cmp
  rw [t.reversed 4 5] at cmp
  have h14 := t.off 1 4 (by decide)
  have h15 := t.off 1 5 (by decide)
  have h24 := t.off 2 4 (by decide)
  have h25 := t.off 2 5 (by decide)
  have h34 := t.off 3 4 (by decide)
  have h35 := t.off 3 5 (by decide)
  omega

theorem lex51 (ord : Ordered f C) : ¬ (sizes f 4 = sizes f 5 ∧ (C 0 4) = (C 0 5) ∧ C 1 5 < C 1 4) := by
  rintro ⟨eq,same0,lt⟩
  have cmp := ord 4 5 eq
  change score C ≤ C 0 1 * 19342813113834066795298816 +
    C 0 2 * 302231454903657293676544 +
    C 0 3 * 4722366482869645213696 +
    C 0 5 * 73786976294838206464 +
    C 0 4 * 1152921504606846976 +
    C 1 2 * 18014398509481984 +
    C 1 3 * 281474976710656 +
    C 1 5 * 4398046511104 +
    C 1 4 * 68719476736 +
    C 2 3 * 1073741824 +
    C 2 5 * 16777216 +
    C 2 4 * 262144 +
    C 3 5 * 4096 +
    C 3 4 * 64 +
    C 5 4 * 1 at cmp
  unfold score at cmp
  rw [t.reversed 4 5] at cmp
  have h24 := t.off 2 4 (by decide)
  have h25 := t.off 2 5 (by decide)
  have h34 := t.off 3 4 (by decide)
  have h35 := t.off 3 5 (by decide)
  omega

theorem lex52 (ord : Ordered f C) : ¬ (sizes f 4 = sizes f 5 ∧ (C 0 4) = (C 0 5) ∧ (C 1 4) = (C 1 5) ∧ C 2 5 < C 2 4) := by
  rintro ⟨eq,same0,same1,lt⟩
  have cmp := ord 4 5 eq
  change score C ≤ C 0 1 * 19342813113834066795298816 +
    C 0 2 * 302231454903657293676544 +
    C 0 3 * 4722366482869645213696 +
    C 0 5 * 73786976294838206464 +
    C 0 4 * 1152921504606846976 +
    C 1 2 * 18014398509481984 +
    C 1 3 * 281474976710656 +
    C 1 5 * 4398046511104 +
    C 1 4 * 68719476736 +
    C 2 3 * 1073741824 +
    C 2 5 * 16777216 +
    C 2 4 * 262144 +
    C 3 5 * 4096 +
    C 3 4 * 64 +
    C 5 4 * 1 at cmp
  unfold score at cmp
  rw [t.reversed 4 5] at cmp
  have h34 := t.off 3 4 (by decide)
  have h35 := t.off 3 5 (by decide)
  omega

theorem lex53 (ord : Ordered f C) : ¬ (sizes f 4 = sizes f 5 ∧ (C 0 4) = (C 0 5) ∧ (C 1 4) = (C 1 5) ∧ (C 2 4) = (C 2 5) ∧ C 3 5 < C 3 4) := by
  rintro ⟨eq,same0,same1,same2,lt⟩
  have cmp := ord 4 5 eq
  change score C ≤ C 0 1 * 19342813113834066795298816 +
    C 0 2 * 302231454903657293676544 +
    C 0 3 * 4722366482869645213696 +
    C 0 5 * 73786976294838206464 +
    C 0 4 * 1152921504606846976 +
    C 1 2 * 18014398509481984 +
    C 1 3 * 281474976710656 +
    C 1 5 * 4398046511104 +
    C 1 4 * 68719476736 +
    C 2 3 * 1073741824 +
    C 2 5 * 16777216 +
    C 2 4 * 262144 +
    C 3 5 * 4096 +
    C 3 4 * 64 +
    C 5 4 * 1 at cmp
  unfold score at cmp
  rw [t.reversed 4 5] at cmp
  omega

end Frame
end Six29
