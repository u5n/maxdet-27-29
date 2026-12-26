import Global27.Join

/-!
# A lattice for the cross term of every relative placement

Write u for the adjugate times the first profile. Moving the second
profile within a swap class changes the cross term by a multiple of
the gcd of 4D and the 4(uᵢ−uⱼ) from those classes. One gcd works for
every second profile against that first profile. The common factor
does not require all the classes to have the same off-diagonal value.
-/
namespace Global27.Spacing
open Exact Matrix

def increments (g : Block) (r : ℕ) (u : Vec) :=
  (List.range r).flatMap fun i =>
    ((List.range r).filter (interchangeable g r i)).map (fun j => (4*(u i-u j)).natAbs)

def period (g : Block) (r : ℕ) (d : ℤ) (u : Vec) :=
  (increments g r u).foldr Nat.gcd (4*d).natAbs

def cross (r : ℕ) (d : ℤ) (u y : Vec) (t : ℤ) :=
  d*t-total (fun i => u i*y i) r

variable {g : Block} {r d : ℕ} {u x y : Vec} {D t : ℤ}

theorem divisor (L : List ℕ) (n : ℕ) :
    L.foldr Nat.gcd n ∣ n ∧ ∀ y ∈ L, L.foldr Nat.gcd n ∣ y := by
  induction L with
  | nil => exact ⟨dvd_refl _,by simp⟩
  | cons a L ih =>
    rw [List.foldr_cons]
    refine ⟨dvd_trans (Nat.gcd_dvd_right _ _) ih.1,fun y h => ?_⟩
    rcases List.mem_cons.mp h with rfl|hy
    · exact Nat.gcd_dvd_left _ _
    exact dvd_trans (Nat.gcd_dvd_right _ _) (ih.2 _ hy)

theorem dividesD (g : Block) (r : ℕ) (D : ℤ) (u : Vec) :
    (period g r D u:ℤ) ∣ 4*D := by
  rw [←Int.natAbs_dvd_natAbs,Int.natAbs_natCast]
  exact (divisor _ _).1

theorem positive (g : Block) (r : ℕ) {D : ℤ} (h : 0 < D) (u : Vec) :
    0 < period g r D u := by
  have := dividesD g r D u
  by_contra! k
  rw [Nat.eq_zero_of_le_zero k,Nat.cast_zero,zero_dvd_iff] at this
  omega

theorem divides {i j : Fin r} (h : Twin g i j) (D : ℤ) (u : Vec) :
    (period g r D u:ℤ) ∣ 4*(u i-u j) := by
  rw [←Int.natAbs_dvd_natAbs,Int.natAbs_natCast]
  apply (divisor _ _).2
  exact List.mem_flatMap.mpr ⟨i,List.mem_range.mpr i.isLt,List.mem_map.mpr
    ⟨j,List.mem_filter.mpr ⟨List.mem_range.mpr j.isLt,h⟩,rfl⟩⟩

def Grid (t : ℤ) : Prop := 4 ∣ t+1

theorem grid {v : ℤ} (h : v = -1 ∨ v = 3 ∨ v = -5 ∨ v = 7) : Grid v := by
  unfold Grid
  omega

theorem shift_cell (h : (d:ℤ) ∣ 4*D) (s : Grid t) :
    (d:ℤ) ∣ D*(t+1) := by
  obtain ⟨q,hq⟩ := s
  rw [hq,mul_left_comm D,←mul_assoc]
  exact dvd_mul_of_dvd_left h _

theorem congruent {p : Equiv.Perm (Fin r)} (h : Within g p)
    (same : ∀ j : Fin r, y j = x (p j)) (b : Band r x) (s : Grid t) (D : ℤ) (u : Vec) :
    (period g r D u:ℤ) ∣ cross r D u x t-cross r D u y (-1) := by
  let z := fun j : Fin r => (u j-u (p j))*(y j+1)
  have all : (period g r D u:ℤ) ∣ ∑ j, z j := by
    apply Finset.dvd_sum
    exact fun j _ => shift_cell (divides (h j) _ _) ((same j).symm ▸
      grid (b.letters (p j) (p j).isLt))
  have shift : (∑ j, z j) =
      total (fun i => u i*y i) r-total (fun i => u i*x i) r := by
    have swap : (∑ j, u (p j)*(y j+1)) = ∑ j : Fin r, u j*(x j+1) := by
      refine Fintype.sum_equiv p _ _ fun j => ?_
      rw [same j]
    simp only [z,sub_mul,Finset.sum_sub_distrib,swap,total_fin]
    simp only [mul_add,mul_one,Finset.sum_add_distrib]
    ring
  have add := dvd_add (shift_cell (dividesD g r D u) s) all
  rw [shift] at add
  convert add using 1
  rw [cross,cross]
  ring

end Global27.Spacing
