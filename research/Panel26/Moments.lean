import Panel26.Frame

/-!
# Moment identities for the four integral directions
-/
namespace Panel26.Anchor.Frame
open Exact Matrix Finset
variable {X : Sq 29} {T : SetN 29} {i j : I}
variable (F : Frame X T)

theorem basic (x : Row) :
    2*(F.d ⬝ᵥ x) = b X T ⬝ᵥ x - F.a*(F.p ⬝ᵥ x) - F.c*(F.q ⬝ᵥ x) := by
  have h : (2:ℤ) • F.d = b X T - F.a • F.p - F.c • F.q := funext F.two_d
  rw [← smul_eq_mul,← smul_dotProduct,h]
  simp only [sub_dotProduct,smul_dotProduct,smul_eq_mul]

theorem dp : F.d ⬝ᵥ F.p = -2*F.m*F.a := by
  have h := F.basic F.p
  rw [dotProduct_comm (b X T),dotProduct_comm F.q,F.pb,F.pp,F.pq] at h
  apply mul_left_cancel₀ (by decide : (2:ℤ) ≠ 0)
  rw [h]
  linear_combination F.a*F.scale

theorem dq : F.d ⬝ᵥ F.q = -2*F.m*F.c := by
  have h := F.basic F.q
  rw [dotProduct_comm (b X T),F.qb,F.qq,F.pq] at h
  apply mul_left_cancel₀ (by decide : (2:ℤ) ≠ 0)
  rw [h]
  linear_combination F.c*F.scale

theorem db : F.d ⬝ᵥ b X T = 26*F.m := by
  have h := F.basic (b X T)
  have bb : b X T ⬝ᵥ b X T = 351 := by simp only [dotProduct,← sq,F.toData.mass]
  rw [bb,F.pb,F.qb] at h
  linarith only [h,F.scale]

theorem dd : F.d ⬝ᵥ F.d = F.m*(4*F.m-14) := by
  have h := F.basic F.d
  rw [dotProduct_comm (b X T),dotProduct_comm F.p,dotProduct_comm F.q,F.db,F.dp,F.dq] at h
  apply mul_left_cancel₀ (by decide : (2:ℤ) ≠ 0)
  rw [h]
  linear_combination -2*F.m*F.scale

theorem dx (hi : i ∈ T) : F.d ⬝ᵥ X i = 2*F.m := by
  have h := F.basic (X i)
  rw [dotProduct_comm (b X T),dotProduct_comm F.p,dotProduct_comm F.q,F.xp hi,F.xq hi,
    show X i ⬝ᵥ b X T = 27 from F.toData.line hi] at h
  linarith only [h,F.scale]

theorem Bp (l : I) : B X T l ⬝ᵥ F.p = 14*F.p l + F.a*b X T l := by
  have e : B X T l ⬝ᵥ B X T F.i = 14*B X T F.i l + b X T F.i*b X T l := by
    rw [dotProduct_comm,dotProduct,sum_congr rfl (fun k _ =>
      congrArg (B X T F.i k * ·) (symmetric X T l k)),F.toData.square]
  rw [p,dotProduct_smul,smul_eq_mul,e,← F.va,Pi.smul_apply,smul_eq_mul]
  ring

theorem Bq (l : I) : B X T l ⬝ᵥ F.q = 14*F.q l + F.c*b X T l := by
  have e : B X T l ⬝ᵥ B X T F.j = 14*B X T F.j l + b X T F.j*b X T l := by
    rw [dotProduct_comm,dotProduct,sum_congr rfl (fun k _ =>
      congrArg (B X T F.j k * ·) (symmetric X T l k)),F.toData.square]
  rw [q,dotProduct_smul,smul_eq_mul,e,← F.vc,Pi.smul_apply,smul_eq_mul]
  ring

variable {F} {s : Row}

theorem orth (eq : ∀ k l, F.S k l = s k*s l) (x : Row)
    (z : ∀ l, F.m*(B X T l ⬝ᵥ x - F.p l*(F.p ⬝ᵥ x) - F.q l*(F.q ⬝ᵥ x)) +
      F.d l*(F.d ⬝ᵥ x) = 0) : s ⬝ᵥ x = 0 := by
  by_cases e : ∀ l, s l = 0
  · simp [dotProduct,e]
  push Not at e
  obtain ⟨l,hl⟩ := e
  have f : s l • s = F.m • (B X T l - F.p l • F.p - F.q l • F.q) + F.d l • F.d :=
    funext fun k => (eq l k).symm
  apply mul_left_cancel₀ hl
  rw [mul_zero,← smul_eq_mul,← smul_dotProduct,f]
  simpa only [add_dotProduct,sub_dotProduct,smul_dotProduct,smul_eq_mul] using z l

theorem ps (eq : ∀ k l, F.S k l = s k*s l) : s ⬝ᵥ F.p = 0 := by
  apply orth eq
  intro l
  rw [F.Bp,F.pp,dotProduct_comm F.q,F.pq,F.dp]
  linear_combination -F.m*F.a*F.two_d l

theorem qs (eq : ∀ k l, F.S k l = s k*s l) : s ⬝ᵥ F.q = 0 := by
  apply orth eq
  intro l
  rw [F.Bq,F.qq,F.pq,F.dq]
  linear_combination -F.m*F.c*F.two_d l

theorem bs (eq : ∀ k l, F.S k l = s k*s l) : s ⬝ᵥ b X T = 0 := by
  apply orth eq
  intro l
  rw [show B X T l ⬝ᵥ b X T = -13 * b X T l from F.toData.eigen l,F.pb,F.qb,F.db]
  linear_combination 13*F.m*F.two_d l

theorem ds (eq : ∀ k l, F.S k l = s k*s l) : s ⬝ᵥ F.d = 0 := by
  have h := F.basic s
  rw [dotProduct_comm F.d,dotProduct_comm (b X T),dotProduct_comm F.p,dotProduct_comm F.q,
    ps eq,qs eq,bs eq] at h
  omega

theorem xs (eq : ∀ k l, F.S k l = s k*s l) (hi : i ∈ T) : s ⬝ᵥ X i = 0 := by
  apply orth eq
  intro l
  rw [dotProduct_comm (B X T l),dotProduct_comm F.p,dotProduct_comm F.q,F.toData.atB _ hi,
    F.xp hi,F.xq hi,F.dx hi]
  linear_combination F.m*F.two_d l

theorem ss (eq : ∀ k l, F.S k l = s k*s l) : s ⬝ᵥ s = 14*F.m := by
  have e : s ⬝ᵥ s = F.m*(29-F.p ⬝ᵥ F.p-F.q ⬝ᵥ F.q) + F.d ⬝ᵥ F.d := by
    rw [dotProduct,sum_congr rfl (fun l _ => (eq l l).symm)]
    simp only [S,F.toData.diag,sum_add_distrib,← mul_sum,sum_sub_distrib,sum_const,
      nsmul_eq_mul,card_univ,Fintype.card_fin,dotProduct]
    norm_num
  rw [e,F.pp,F.qq,F.dd]
  linear_combination F.m*F.scale

end Panel26.Anchor.Frame
