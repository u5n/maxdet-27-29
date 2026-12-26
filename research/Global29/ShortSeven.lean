import Mathlib.Data.Nat.Prime.Int
import Global29.ShortKernel
import Upper29.Place

/-!
# A common divisor of the 28-row cofactors

Subtract a representative from each duplicated old column of the shifted
Gram matrix. In every determinant monomial at most two of these columns
use one of the two new coordinates.
-/
namespace Global29.Short
open Matrix Exact Upper29
set_option maxHeartbeats 1200000

variable {g : Raw} {w : Fin 27 → I} {X G : Sq 29} {R : Set29} {k : I}

private theorem subtract (A : Set29)
    (copies : ∀ j∈A, ∃ k∉A, ∀ i∈R, (7:ℤ) ∣ G i j - G i k) :
    ∃ H : Sq 29, H.det=G.det ∧ (∀ j∉A, ∀ i, H i j=G i j) ∧
      (∀ j∈A, ∀ i∈R, (7:ℤ) ∣ H i j) := by
  induction A using Finset.induction_on with
  | empty => exact ⟨G,rfl,by simp,by simp⟩
  | @insert j A new ih =>
    obtain ⟨H,det,old,zero⟩ := ih (by
      intro x hx
      obtain ⟨y,ny,e⟩ := copies x (Finset.mem_insert_of_mem hx)
      exact ⟨y,fun p => ny (Finset.mem_insert_of_mem p),e⟩)
    obtain ⟨l,hl,sub⟩ := copies j (Finset.mem_insert_self _ _)
    simp only [Finset.mem_insert,not_or] at hl
    refine ⟨_,(H.det_updateCol_add_smul_self (Ne.symm hl.1) (-1)).trans det,?_,?_⟩
    · intro x hx i
      simp only [Finset.mem_insert,not_or] at hx
      simp [hx.1,old x hx.2]
    intro x hx i hi
    rcases Finset.mem_insert.mp hx with e|p
    · subst x
      simpa [updateCol_apply,old j new,old l hl.2,sub_eq_add_neg] using sub i hi
    have ne : x≠j := fun e => new (e ▸ p)
    simpa [updateCol_apply,ne] using zero x p i hi

private theorem power_prod (G : Sq 29) (A : Set29) (σ : Equiv.Perm I)
    (zero : ∀ i∈A, (7:ℤ) ∣ G (σ i) i) :
    (7:ℤ)^A.card ∣ ∏ i∈A, G (σ i) i := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert x A new ih =>
    rw [Finset.card_insert_of_notMem new,pow_succ',Finset.prod_insert new]
    exact mul_dvd_mul (zero _ (Finset.mem_insert_self _ _))
      (ih (fun i hi => zero _ (Finset.mem_insert_of_mem hi)))

private theorem power_det (A : Set29) (size : R.card=27)
    (copies : ∀ j∈A, ∃ k∉A, ∀ i∈R, (7:ℤ) ∣ G i j - G i k) :
    (7:ℤ)^(A.card-2) ∣ G.det := by
  obtain ⟨H,det,_,zero⟩ := subtract A copies
  rw [← det,det_apply']
  apply Finset.dvd_sum
  intro σ _
  let good := A.filter fun j => σ j ∈ R
  let bad := A.filter fun j => σ j ∉ R
  have bad_le : bad.card ≤ 2 := by
    have h : bad.image σ ⊆ Rᶜ := by
      intro x hx
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_compl.mpr (Finset.mem_filter.mp hj).2
    have v := Finset.card_le_card h
    rw [Finset.card_image_of_injective _ σ.injective,Finset.card_compl,Fintype.card_fin,size] at v
    exact v
  have high : A.card-2 ≤ good.card := by
    have a : good.card+bad.card=A.card := Finset.card_filter_add_card_filter_not _
    omega
  apply dvd_mul_of_dvd_right
  refine (pow_dvd_pow _ high).trans ((power_prod H good σ ?_).trans ?_)
  · intro i hi
    obtain ⟨a,b⟩ := Finset.mem_filter.mp hi
    exact zero i a _ b
  exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.subset_univ _)

private theorem old_power (place : Place G R (g.mat 27) w) :
    (7:ℤ)^(25-(units g).length) ∣ G.det := by
  classical
  let ref (v : Sparse) : Fin 27 :=
    if h : ∃ i : Fin 27, g.col i=v then Classical.choose h else 0
  have spec (i : Fin 27) : g.col (ref (g.col i))=g.col i := by
    have h : ∃ j : Fin 27, g.col j=g.col i := ⟨i,rfl⟩
    rw [show ref (g.col i)=Classical.choose h from dite_eq_left h]
    exact Classical.choose_spec h
  let P := (units g).toFinset.image (fun v => w (ref v))
  have mem (i : Fin 27) : w (ref (g.col i))∈P := by
    exact Finset.mem_image.mpr ⟨_,List.mem_toFinset.mpr
      (List.mem_eraseDups.mpr (List.mem_map.mpr ⟨i.val,List.mem_range.mpr i.isLt,rfl⟩)),rfl⟩
  have size : R.card=27 := by simpa using place.card
  have upper : P.card ≤ (units g).length := Finset.card_image_le.trans (List.toFinset_card_le _)
  let A := R\P
  have lower : 25-(units g).length ≤ A.card-2 := by
    have h : R.card-P.card≤A.card := Finset.le_card_sdiff _ _
    omega
  apply (pow_dvd_pow _ lower).trans
  apply power_det A size
  intro j hj
  obtain ⟨a,rfl⟩ := (place.range _).mp (Finset.mem_sdiff.mp hj).1
  refine ⟨w (ref (g.col a)),fun hm => (Finset.mem_sdiff.mp hm).2 (mem a),?_⟩
  intro i hi
  obtain ⟨b,rfl⟩ := (place.range _).mp hi
  rw [place.cell,place.cell]
  simp only [Raw.mat,Matrix.of_apply,Raw.cell,spec]
  split_ifs <;> omega

private theorem halve {x : ℤ} {n : ℕ} (h : (7:ℤ)^n ∣ x^2) : (7:ℤ)^((n+1)/2) ∣ x := by
  induction n using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    by_cases z : n=0
    · subst n;simp
    have p : Prime (7:ℤ) := Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 7)
    have d := p.dvd_of_dvd_pow ((dvd_pow_self (7:ℤ) z).trans h)
    by_cases u : n=1
    · subst n
      simpa using d
    obtain ⟨a,rfl⟩ := d
    have eq : n=2+(n-2) := by omega
    have a2 : (7:ℤ)^(n-2) ∣ a^2 := by
      rw [mul_pow] at h
      apply (mul_dvd_mul_iff_left (by decide : (7:ℤ)^2 ≠ 0)).mp
      rw [← pow_add,← eq]
      exact h
    rw [show (n+1)/2=(n-2+1)/2+1 by omega,pow_succ']
    exact mul_dvd_mul_left _ (ih _ (by omega) a2)

theorem cofactor_seven (place : Place (gram X) R (g.mat 27) w) (out : k∉R) (j : I) :
    (7:ℤ)^((26-(units g).length)/2) ∣ X.adjugate j k := by
  let Y := X.updateRow k (Pi.single j 1)
  have p : Place (gram Y) R (g.mat 27) w := by
    refine ⟨place.inj,place.range,?_⟩
    intro i l
    have fresh (a) : w a≠k := fun e => out (e ▸ place.mem a)
    rw [← place.cell]
    simp [Y,gram,Matrix.mul_apply,updateRow_apply,fresh]
  have v := old_power p
  rw [gram_det] at v
  rw [adjugate_apply,show (26-(units g).length)/2=(25-(units g).length+1)/2 by omega]
  exact halve v

end Global29.Short
