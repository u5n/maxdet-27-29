import Overlap.Transport
import Order29.Fibres

/-!
# A joint shifted-Gram rank bound for sign matrices of any order

With twin classes of sizes f and t and a positive shift d, write r
for rank over ℚ of X Xᵀ - dI. Then d(f+t+r) ≤ d(n+2)+ft.
No nonsingularity, normalization, or determinant condition is needed.
-/
namespace Overlap
open Exact Matrix Fibre
variable {n : ℕ}

theorem delta_rat (X : Sq n) (d : ℤ) :
    delta (rat X) d = rat (shift (gram X) d) := by
  ext i j
  simp [delta,rat,Matrix.mul_apply,gram,shift,Matrix.one_apply,mul_ite]

theorem killed {X : Sq n} {d : ℤ} {F : SetN n}
    (h : Class (gram X) d F) : center F * delta (rat X) d = 0 := by
  apply centered
  intro i hi k hk j
  have e := h i hi k hk j
  have sy : (shift (gram X) d)ᵀ = shift (gram X) d := by
    have g : (gram X)ᵀ = gram X := by simp [gram]
    ext a b
    simp only [shift,Matrix.transpose_apply,Matrix.of_apply]
    rw [show gram X b a = gram X a b from congrArg (fun M : Sq n => M a b) g]
    simp only [eq_comm]
  have flip (x y : Fin n) : shift (gram X) d y x = shift (gram X) d x y :=
    congrArg (fun M : Sq n => M x y) sy
  rw [delta_rat]
  simp only [rat,Matrix.map_apply,flip j i,flip j k,e]

theorem twins {X : Sq n} (s : Signs X) {d : ℤ} (dpos : 0 < d)
    {F T : SetN n} (f : F.Nonempty) (t : T.Nonempty)
    (hf : Class (gram X) d F) (ht : Class (gram Xᵀ) d T) :
    d * ((F.card:ℤ) + T.card + (rat (shift (gram X) d)).rank) ≤
      d * (n + 2) + F.card * (T.card:ℤ) := by
  have sign (i j) : rat X i j * rat X i j = 1 := by
    rcases s i j with e|e <;> simp [rat,e]
  have z : center T * delta (rat X)ᵀ d = 0 := killed ht
  have k := joint f t sign (by exact_mod_cast dpos : 0 < (d:ℚ)) (killed hf) z
  rw [delta_rat] at k
  exact_mod_cast k

theorem smaller {X : Sq 29} (s : Signs X)
    {F T : SetN 29} (hf : Class (gram X) 28 F) (ht : Class (gram Xᵀ) 28 T)
    {a b : ℕ} (pa : 0 < a) (pb : 0 < b) (la : a ≤ F.card) (lb : b ≤ T.card) :
    28 * (a + b + (rat (shift (gram X) 28)).rank) ≤ 868 + a*b := by
  obtain ⟨u,uf,cu⟩ := Finset.exists_subset_card_eq la
  obtain ⟨v,vt,cv⟩ := Finset.exists_subset_card_eq lb
  have f : u.Nonempty := Finset.card_pos.mp (cu ▸ pa)
  have t : v.Nonempty := Finset.card_pos.mp (cv ▸ pb)
  have z := twins s (show (0:ℤ)<28 by decide) f t
    (fun i hi j hj => hf i (uf hi) j (uf hj))
    (fun i hi j hj => ht i (vt hi) j (vt hj))
  rw [cu,cv] at z
  norm_num at z
  exact_mod_cast z

theorem nineteen {X : Sq 29} (s : Signs X)
    {F T : SetN 29} (hf : Class (gram X) 28 F) (ht : Class (gram Xᵀ) 28 T)
    (la : 19 ≤ F.card) (lb : 19 ≤ T.card) :
    (rat (shift (gram X) 28)).rank ≤ 5 := by
  have := smaller s hf ht (by decide : 0 < 19) (by decide : 0 < 19) la lb
  omega

theorem twenty_three {X : Sq 29} (s : Signs X)
    {F T : SetN 29} (hf : Class (gram X) 28 F) (ht : Class (gram Xᵀ) 28 T)
    (la : 23 ≤ F.card) (lb : 23 ≤ T.card) :
    (rat (shift (gram X) 28)).rank ≤ 3 := by
  have := smaller s hf ht (by decide : 0 < 23) (by decide : 0 < 23) la lb
  omega

#check twins
#print axioms twins
#print axioms nineteen
#print axioms twenty_three

end Overlap
