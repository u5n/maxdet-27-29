import Order29.Panel.Area

/-!
# A column constant on the selected rows

Deleting that column leaves a 27-by-28 rectangle with orthogonal rows.
The other column inner products must all be −1 by the sum of squares.
The area estimate uses a signed Cauchy inequality on those 28 columns.
-/
namespace Exact.DoublePanel
open Matrix hiding col
open Exact.Panel (col inner)
variable {X : Sq 29} {T : SetN 29} {i j k l : I}

def Ones (j : I) : V := fun k => if k=j then 0 else 1

def Rest (X : Sq 29) (T : SetN 29) (j : I) : V :=
  fun k => if k=j then -28 else col X T k

theorem Data.one (h : Data X T) (full : col X T j = 27)
    (hi : i ∈ T) : X i j = 1 := by
  have e : ∑ l ∈ T, (1 - X l j) = 0 := by
    rw [Finset.sum_sub_distrib,Finset.sum_const,h.size]
    unfold col at full
    norm_num [full]
  have b := Finset.single_le_sum (s:=T) (f:=fun l => 1-X l j)
    (fun l _ => by rcases h.signs l j with v|v <;> omega) hi
  rw [e] at b
  rcases h.signs i j with v|v <;> omega

theorem Data.side (h : Data X T) (full : col X T j = 27) (k : I) :
    inner X T k j = col X T k := by
  exact Finset.sum_congr rfl fun i hi => by rw [h.one full hi,mul_one]

theorem Data.background (h : Data X T) (full : col X T j = 27)
    (nk : k ≠ j) (nl : l ≠ j) (ne : k ≠ l) : inner X T k l = -1 := by
  have e := h.rest k
  have mem : j ∈ others k := by simp [others,Ne.symm nk]
  rw [← Finset.add_sum_erase _ _ mem,h.side full] at e
  have b := Finset.single_le_sum (s:=(others k).erase j)
    (f:=fun u => inner X T k u ^ 2 - 1)
    (fun u _ => sub_nonneg.mpr (h.inner_digit k u).cost)
    (show l ∈ (others k).erase j by simp [others,nl,Ne.symm ne])
  by_contra bad
  have := (h.inner_digit k l).exception bad
  linarith only [e,b,this]

theorem Data.zero_sum (h : Data X T) (full : col X T j = 27)
    (hi : i ∈ T) : ∑ k ∈ others j, X i k = 0 := by
  have val (k) (hk : k ∈ others j) (l) (hl : l ∈ others j) :
      inner X T k l = (if k=l then 28 else 0) - 1 := by
    by_cases ne : k=l
    · subst l;rw [h.diag,ite_eq_left rfl]; decide
    rw [h.background full (Finset.mem_erase.mp hk).1 (Finset.mem_erase.mp hl).1 ne,
      ite_eq_right ne]
    decide
  have row (k) (hk : k ∈ others j) : ∑ l ∈ others j, inner X T k l = 0 := by
    rw [Finset.sum_congr rfl (val k hk),Finset.sum_sub_distrib]
    simp [hk,others_card]
  have mass : ∑ u ∈ T, (∑ k ∈ others j, X u k)^2 = 0 := by
    have e (u) : (∑ k ∈ others j, X u k)^2 =
        ∑ k ∈ others j, ∑ l ∈ others j, X u k * X u l := by
      rw [sq,Finset.sum_mul]
      simp only [Finset.mul_sum]
    simp only [e]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro k hk
    rw [Finset.sum_comm]
    exact row k hk
  have u := Finset.single_le_sum (s:=T) (f:=fun a => (∑ k ∈ others j, X a k)^2)
    (fun _ _ => sq_nonneg _) hi
  rw [mass] at u
  nlinarith

theorem Data.sum_c (h : Data X T) (full : col X T j = 27) :
    ∑ k ∈ others j, col X T k = 0 := by
  unfold col
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun _ hi => h.zero_sum full hi

theorem Data.mass_c (h : Data X T) (full : col X T j = 27) :
    ∑ k ∈ others j, col X T k ^ 2 = 756 := by
  have v := h.mass
  rw [split_sum _ j,full] at v
  norm_num at v
  omega

theorem Data.qNull (h : Data X T) (full : col X T j = 27) : Null X T (Ones j) := by
  intro u hu
  rw [dot,split_sum _ j]
  have w (k) (hk : k ∈ others j) : X u k * Ones j k = X u k := by
    simp [Ones,(Finset.mem_erase.mp hk).1]
  rw [Finset.sum_congr rfl w,h.zero_sum full hu]
  simp [Ones]

theorem Data.rNull (h : Data X T) (full : col X T j = 27) :
    Null X T (Rest X T j) := by
  intro u hu
  have e := h.line hu
  rw [split_sum _ j,full,h.one full hu] at e
  rw [dot,split_sum _ j]
  have w (k) (hk : k ∈ others j) : X u k * Rest X T j k = X u k * col X T k := by
    simp [Rest,(Finset.mem_erase.mp hk).1]
  rw [Finset.sum_congr rfl w,h.one full hu]
  simp only [Rest, ↓reduceIte] at *
  linarith

theorem Data.fullVolume (h : Data X T) (full : col X T j = 27) :
    DoublePanel.volume (Ones j) (Rest X T j) = 43120 := by
  have q : dot (Ones j) (Ones j) = 28 := by
    rw [dot,split_sum _ j,Finset.sum_congr rfl (g:=fun _ => (1:ℤ))
      (fun k hk => by simp [Ones,(Finset.mem_erase.mp hk).1])]
    norm_num [Ones,others_card]
  have b : dot (Ones j) (Rest X T j) = 0 := by
    rw [dot,split_sum _ j,Finset.sum_congr rfl (g:=col X T)
      (fun k hk => by simp [Ones,Rest,(Finset.mem_erase.mp hk).1]),h.sum_c full]
    simp [Ones]
  have r : dot (Rest X T j) (Rest X T j) = 1540 := by
    rw [dot,split_sum _ j,Finset.sum_congr rfl (g:=fun k => col X T k ^ 2)
      (fun k hk => by simp [Rest,(Finset.mem_erase.mp hk).1,sq]),h.mass_c full]
    norm_num [Rest]
  rw [DoublePanel.volume,q,b,r]
  decide

def sideSum (j : I) (v : V) := ∑ k ∈ others j, v k

theorem qdot (x : V) (j : I) : dot x (Ones j) = sideSum j x := by
  rw [dot,split_sum _ j,Finset.sum_congr rfl (g:=x)
    (fun k hk => by simp [Ones,(Finset.mem_erase.mp hk).1])]
  simp [Ones,sideSum]

theorem rdot (x : V) (j : I) :
    dot x (Rest X T j) = -28*x j + ∑ k ∈ others j, col X T k * x k := by
  rw [dot,split_sum _ j,Finset.sum_congr rfl (g:=fun k => col X T k * x k)
    (fun k hk => by simp [Rest,(Finset.mem_erase.mp hk).1,mul_comm])]
  simp [Rest,mul_comm]

theorem area_switch (q r x y : V) (a b : ℤ) (ha : PM a) (hb : PM b) :
    |area q r (fun i => a*x i) (fun i => b*y i)| = |area q r x y| := by
  have e : area q r (fun i => a*x i) (fun i => b*y i) = a*b * area q r x y := by
    simp only [area,dot,mul_assoc,← Finset.mul_sum]
    ring
  rw [e]
  rcases pm_mul ha hb with u|u <;> simp [u]

theorem orient_sum (j : I) (v : V) : ∃ a : ℤ, PM a ∧ 0 ≤ sideSum j (fun i => a * v i) := by
  by_cases h : 0 ≤ sideSum j v
  · exact ⟨1,Or.inl rfl,by simpa using h⟩
  refine ⟨-1,Or.inr rfl,?_⟩
  unfold sideSum at *
  simpa using neg_nonneg.mpr (le_of_not_ge h)

theorem side_le (j : I) (x : V) (s : ∀ i, PM (x i)) : sideSum j x ≤ 28 := by
  have e := Finset.sum_le_sum (s:=others j) (f:=x) (g:=fun _ => (1:ℤ))
    (fun i _ => by rcases s i with a|a <;> omega)
  simpa [sideSum,others_card] using e

theorem face_cost (a b z : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b) (ua : a ≤ 28) (ub : b ≤ 28)
    (hz : a+b-28 ≤ z) :
    756 * (28*a^2+28*b^2-2*a*b*z) ≤ (5040 - 28*(a+b))^2 := by
  have f : 28*a^2+28*b^2-2*a*b*z ≤ 28*(a+b)*(56-(a+b)) := by
    have m := mul_nonneg (sub_nonneg.mpr ua) (sub_nonneg.mpr ub)
    have t := mul_le_mul_of_nonneg_left hz (mul_nonneg ha hb)
    nlinarith only [t,mul_nonneg (add_nonneg ha hb) m]
  have g : 756 * (28*(a+b)*(56-(a+b))) ≤ (5040 - 28*(a+b))^2 := by
    nlinarith only [sq_nonneg (7*(a+b)-234)]
  exact (mul_le_mul_of_nonneg_left f (by decide : (0:ℤ) ≤ 756)).trans g

theorem Data.face (h : Data X T) (full : col X T j = 27)
    (x y : V) (sx : ∀ i, PM (x i)) (sy : ∀ i, PM (y i))
    (ha : 0 ≤ sideSum j x) (hb : 0 ≤ sideSum j y) :
    |area (Ones j) (Rest X T j) x y| ≤ 5040 := by
  let a := sideSum j x
  let b := sideSum j y
  let z := ∑ k ∈ others j, x k * y k
  have ua : a ≤ 28 := side_le _ _ sx
  have ub : b ≤ 28 := side_le _ _ sy
  have hz : a+b-28 ≤ z := by
    have e := Finset.sum_le_sum (s:=others j) (f:=fun k => x k+y k-1)
      (g:=fun k => x k*y k) (fun k _ => by
        rcases sx k with v|v <;> rcases sy k with w|w <;> rw [v,w] <;> decide)
    simpa [a,b,z,sideSum,Finset.sum_sub_distrib,Finset.sum_add_distrib,others_card] using e
  let w := fun k => a*y k-b*x k
  have norm : (∑ k ∈ others j, w k ^ 2) = 28*a^2+28*b^2-2*a*b*z := by
    have e (k : I) : w k ^ 2 = a^2+b^2-2*a*b*(x k*y k) := by
      unfold w
      rcases sx k with v|v <;> rcases sy k with u|u <;> rw [v,u] <;> ring
    rw [Finset.sum_congr rfl (fun k _ => e k),Finset.sum_sub_distrib,Finset.sum_const,
      others_card,nsmul_eq_mul,← Finset.mul_sum]
    unfold z
    push_cast
    ring
  let C := ∑ k ∈ others j, col X T k * w k
  have lim : |C| ≤ 5040 - 28*(a+b) := by
    have cs := Finset.sum_mul_sq_le_sq_mul_sq (others j) (col X T) w
    rw [h.mass_c full,norm] at cs
    have e : C^2 ≤ (5040 - 28*(a+b))^2 := cs.trans (face_cost a b z ha hb ua ub hz)
    nlinarith [sq_abs C]
  have eq : area (Ones j) (Rest X T j) x y = C - 28*a*y j + 28*b*x j := by
    rw [area,qdot,qdot,rdot,rdot]
    have e : C = a * (∑ k ∈ others j, col X T k * y k) -
        b * (∑ k ∈ others j, col X T k * x k) := by
      simp only [C,w,Finset.mul_sum,← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [e]
    unfold a b
    ring
  rw [eq,abs_le]
  rw [abs_le] at lim
  change 0 ≤ a at ha
  change 0 ≤ b at hb
  rcases sx j with v|v <;> rcases sy j with u|u <;> rw [v,u] <;> constructor <;> linarith

theorem Data.full_cap (h : Data X T) (c : Candidate (gram X) X.det.natAbs)
    (full : col X T j = 27) : X.det.natAbs ≤ 2^28 * (315*7^12) := by
  refine h.cap c (Ones j) (Rest X T j) 43120 5040 (h.qNull full) (h.rNull full)
    (h.fullVolume full) ?_ (by decide) (by decide)
  intro x y sx sy
  obtain ⟨a,pa,ha⟩ := orient_sum j x
  obtain ⟨b,pb,hb⟩ := orient_sum j y
  rw [← area_switch _ _ _ _ a b pa pb]
  exact h.face full _ _ (fun i => pm_mul pa (sx i)) (fun i => pm_mul pb (sy i)) ha hb

end Exact.DoublePanel
