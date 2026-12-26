import Panel26.Anchors
import Panel26.Scaled

/-!
# Two small orthogonal anchors and a complementary binary form

Orient only the two selected rows of B. Keep the actual coordinates
of all other columns unchanged. The anchor coefficients a,c are
nonnegative, a is even and c is odd.
-/
namespace Panel26.Anchor
open Exact Matrix Finset
variable {X : Sq 29} {T : SetN 29} {i j : I}

structure Frame (X : Sq 29) (T : SetN 29) extends Data X T where
  i : I
  j : I
  A : ℤ
  C : ℤ
  a : ℤ
  c : ℤ
  m : ℤ
  ac : B X T i j = 0
  sa : PM A
  sc : PM C
  va : A*b X T i = a
  vc : C*b X T j = c
  small : a=0 ∨ a=2 ∨ a=4
  odd : c=1 ∨ c=3
  scale : 4*m = 27+a^2+c^2

theorem orient (x : ℤ) : ∃ e : ℤ, PM e ∧ e*x = |x| := by
  rcases le_total 0 x with h|h
  · exact ⟨1,.inl rfl,by rw [one_mul,abs_of_nonneg h]⟩
  exact ⟨-1,.inr rfl,by rw [neg_one_mul,abs_of_nonpos h]⟩

theorem Data.frame (h : Data X T) : Nonempty (Frame X T) := by
  obtain ⟨i,j,e,f,g⟩ := h.anchors
  obtain ⟨a,sa,va⟩ := orient (b X T i)
  obtain ⟨c,sc,vc⟩ := orient (b X T j)
  let m := (27+|b X T i|^2+|b X T j|^2)/4
  refine ⟨⟨h,i,j,a,c,_,_,m,e,sa,sc,va,vc,f,g,?_⟩⟩
  unfold m
  rcases f with x|x|x <;> rcases g with y|y <;> rw [x,y] <;> decide

namespace Frame
variable (F : Frame X T)

def p : Row := F.A • B X T F.i
def q : Row := F.C • B X T F.j
def d : Row := fun l => (b X T l - F.a*F.p l - F.c*F.q l)/2

def S (k l : I) : ℤ :=
  F.m*(B X T k l - F.p k*F.p l - F.q k*F.q l) + F.d k*F.d l

theorem range : F.m=7 ∨ F.m=8 ∨ F.m=9 ∨ F.m=10 ∨ F.m=11 ∨ F.m=13 := by
  have h := F.scale
  rcases F.small with a|a|a <;> rcases F.odd with c|c <;> rw [a,c] at h <;> omega

theorem pos : 0 < F.m := by have := F.range; omega

theorem pe (l : I) : F.p l = F.A * B X T F.i l := rfl
theorem qe (l : I) : F.q l = F.C * B X T F.j l := rfl

theorem pp : F.p ⬝ᵥ F.p = 14+F.a^2 := by
  have e : B X T F.i ⬝ᵥ B X T F.i = 14+(b X T F.i)^2 := by
    simp only [dotProduct,← sq,F.toData.norm]
  rw [p,smul_dotProduct,dotProduct_smul,e,smul_eq_mul,smul_eq_mul,← mul_assoc,
    pm_sq F.sa,one_mul,← F.va,mul_pow,sq F.A,pm_sq F.sa,one_mul]

theorem qq : F.q ⬝ᵥ F.q = 14+F.c^2 := by
  have e : B X T F.j ⬝ᵥ B X T F.j = 14+(b X T F.j)^2 := by
    simp only [dotProduct,← sq,F.toData.norm]
  rw [q,smul_dotProduct,dotProduct_smul,e,smul_eq_mul,smul_eq_mul,← mul_assoc,
    pm_sq F.sc,one_mul,← F.vc,mul_pow,sq F.C,pm_sq F.sc,one_mul]

theorem pq : F.p ⬝ᵥ F.q = F.a*F.c := by
  have e : B X T F.i ⬝ᵥ B X T F.j = b X T F.i*b X T F.j := by
    rw [dotProduct,sum_congr rfl (fun k _ => congrArg (B X T F.i k * ·) (symmetric X T F.j k)),
      F.toData.square,F.ac,mul_zero,zero_add]
  rw [p,q,smul_dotProduct,dotProduct_smul,e,smul_eq_mul,smul_eq_mul,← F.va,← F.vc]
  ring

theorem pb : F.p ⬝ᵥ b X T = -13*F.a := by
  rw [p,smul_dotProduct,smul_eq_mul,dotProduct,F.toData.eigen,← F.va]
  ring

theorem qb : F.q ⬝ᵥ b X T = -13*F.c := by
  rw [q,smul_dotProduct,smul_eq_mul,dotProduct,F.toData.eigen,← F.vc]
  ring

theorem xp (hi : i ∈ T) : X i ⬝ᵥ F.p = -F.a := by
  rw [p,dotProduct_smul,smul_eq_mul,F.toData.atB _ hi,mul_neg,F.va]

theorem xq (hi : i ∈ T) : X i ⬝ᵥ F.q = -F.c := by
  rw [q,dotProduct_smul,smul_eq_mul,F.toData.atB _ hi,mul_neg,F.vc]

theorem pp_mod (l : I) : 2 ∣ F.p l - (1+b X T l) := by
  have e := F.toData.parity F.i l
  have z := F.va
  rw [F.pe]
  rcases F.sa with a|a <;> rw [a] at z ⊢ <;> have := F.small <;> omega

theorem qq_mod (l : I) : 2 ∣ F.q l - b X T l := by
  have e := F.toData.parity F.j l
  have z := F.vc
  rw [F.qe]
  rcases F.sc with a|a <;> rw [a] at z ⊢ <;> have := F.odd <;> omega

theorem two_d (l : I) : 2*F.d l = b X T l - F.a*F.p l - F.c*F.q l := by
  have e := F.qq_mod l
  unfold d
  rcases F.small with a|a|a <;> rcases F.odd with c|c <;> rw [a,c] <;> omega

theorem mod (k l : I) : 2 ∣ B X T k l - F.p k*F.p l - F.q k*F.q l := by
  obtain ⟨u,hu⟩ := F.pp_mod k
  obtain ⟨v,hv⟩ := F.pp_mod l
  obtain ⟨x,hx⟩ := F.qq_mod k
  obtain ⟨y,hy⟩ := F.qq_mod l
  obtain ⟨w,hw⟩ := F.toData.parity k l
  rw [sub_eq_iff_eq_add.mp hu,sub_eq_iff_eq_add.mp hv,sub_eq_iff_eq_add.mp hx,
    sub_eq_iff_eq_add.mp hy,sub_eq_iff_eq_add.mp hw]
  refine ⟨w-2*u*v-u*(1+b X T l)-v*(1+b X T k)-2*x*y-x*b X T l-y*b X T k-b X T k*b X T l,?_⟩
  ring

theorem mod4 (l : I) : 4 ∣ F.p l^2 + F.q l^2 - 1 := by
  obtain ⟨u,hu⟩ := F.pp_mod l
  obtain ⟨v,hv⟩ := F.qq_mod l
  rw [sub_eq_iff_eq_add.mp hu,sub_eq_iff_eq_add.mp hv]
  have t : 2 ∣ b X T l*(b X T l + 1) := by
    rcases Int.even_or_odd (b X T l) with ⟨a,h⟩|⟨a,h⟩
    · exact dvd_mul_of_dvd_left ⟨a,by omega⟩ _
    exact dvd_mul_of_dvd_right ⟨a+1,by omega⟩ _
  obtain ⟨z,hz⟩ := t
  refine ⟨u^2+v^2+u*(1+b X T l)+v*b X T l+z,?_⟩
  linear_combination 2*hz

end Frame
end Panel26.Anchor
