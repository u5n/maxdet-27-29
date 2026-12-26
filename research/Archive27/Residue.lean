import Archive27.Probe

/-!
# The ordinary score is −5 modulo 12 when the trailing sum is −2
-/

namespace Archive27.Contrast.Blocks
open Matrix Finset
open Exact (Sq Signs gram)

variable {Y : Sq 27} {o : Bool} {r : I} {a : J → I}

set_option maxHeartbeats 3000000 in
private theorem extract (o : Bool) (b g : J) (v : J → ℤ)
    (z : v 0 + v 1 + v 2 = 1) (u : v b = 1) :
    v g = (if b = g then 1 else 0) + tau o g b * v (plus o b) := by
  cases o <;> fin_cases b <;> fin_cases g <;>
    norm_num [T,recipe,plus,tau,Matrix.of_apply] at u ⊢ <;> omega

theorem Leaders.expand (s : Star Y o r) (h : Leaders Y a) (g : J) (j : I) :
    Y (a g) j = B g j +
      (∑ b : J, tau o g b * B b j * probe Y o a j) + small j * Y r j := by
  by_cases hj : j.val < 21
  · obtain ⟨b,hb⟩ := exists_B hj
    have z := extract o b g (fun u => Y (a u) j) (h.ordinary s j hj) (h.own s.model b j hb)
    simpa only [B,hb,← Fin.ext_iff,mul_ite,ite_mul,mul_one,mul_zero,zero_mul,
      Finset.sum_ite_eq,Finset.mem_univ,↓reduceIte,small,ite_eq_right (not_le.mpr hj),
      probe_on _ _ _ _ _ hb,add_zero] using z
  · have k := not_lt.mp hj
    rw [h.corner s _ _ k,small,ite_eq_left k,one_mul]
    have z (b : J) : B b j = 0 := ite_eq_right (by omega)
    simp [z]

def mixed (Y : Sq 27) (w : V) (i : I) (b : J) := part (fun j => Y i j * w j) b

theorem leaders_eq (s : Star Y o r) (h : Leaders Y a) (i : I) (g : J) :
    dot (Y i) (Y (a g)) =
      part (Y i) g + (∑ b, tau o g b * mixed Y (probe Y o a) i b) + H Y r i := by
  let w := probe Y o a
  have e (j : I) :
      Y i j * Y (a g) j = B g j * Y i j +
        (∑ b : J, tau o g b * (B b j * (Y i j * w j))) + small j * (Y i j * Y r j) := by
    rw [h.expand s g j,mul_add,mul_add,Finset.mul_sum]
    have q : ∑ b, Y i j * (tau o g b * B b j * probe Y o a j) =
        ∑ b, tau o g b * (B b j * (Y i j * w j)) :=
      Finset.sum_congr rfl (fun b _ => by unfold w;ring)
    rw [q]
    ring
  rw [dot]
  simp only [e,Finset.sum_add_distrib]
  rw [Finset.sum_comm (f:=fun j b => tau o g b * (B b j * (Y i j * w j)))]
  simp only [part,mixed,H,tailSum,Finset.mul_sum,w]

set_option maxHeartbeats 2000000 in
private theorem system (o : Bool) (b : J) (v : J → ℤ)
    (z : ∀ g : J, (if b=g then 3 else -1) =
      -2 + T o b g + ∑ k, tau o g k * v k) :
    v 0 + v 1 + v 2 = 3 * v b - 2 := by
  have z₀ := z 0
  have z₁ := z 1
  have z₂ := z 2
  cases o <;> fin_cases b <;>
    norm_num [T,recipe,tau,Matrix.of_apply,Fin.sum_univ_succ] at z₀ z₁ z₂ ⊢ <;> omega

theorem ordinary_score (s : Star Y o r) (h : Leaders Y a) (i : I)
    (b : J) (hb : i.val / 7 = b.val) (low : x Y i = -2) :
    scores Y (probe Y o a) i = 3 * mixed Y (probe Y o a) i b - 2 := by
  let w := probe Y o a
  have z (g : J) : (if b=g then 3 else -1) =
      -2 + T o b g + ∑ k, tau o g k * mixed Y w i k := by
    have dif : i ≠ a g := by
      intro e
      rw [e,h.zero] at low
      omega
    have t := leaders_eq s h i g
    rw [dot_row s.model,ite_eq_right dif,h.place,hb,
      part_row s.model,action_big _ _ _ b hb,s.mixed i (B_lt hb),low] at t
    unfold w
    simpa only [← Fin.ext_iff,show (6:ℤ) + 3 * (-2) = 0 by decide,add_zero] using t
  have e := system o b _ z
  have p : tailSum (fun j => Y i j * w j) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : 21 ≤ j.val
    · change small j * (Y i j * w j) = 0
      rw [show w j = 0 from probe_off _ _ _ _ hj,mul_zero,mul_zero]
    · simp [small,hj]
  rw [scores,dot,all (fun j => Y i j * w j),p,add_zero,combined]
  exact e

theorem mixed_parity (m : Model Y o) (h : Leaders Y a) (i : I)
    (b : J) (hb : i.val / 7 = b.val) (low : x Y i = -2) :
    4 ∣ mixed Y (probe Y o a) i b + 1 := by
  let w := probe Y o a
  have t : 4 ∣ ∑ j, (B b j - B b j * Y i j - B b j * w j + B b j * (Y i j * w j)) := by
    apply Finset.dvd_sum
    intro j _
    by_cases hn : j.val / 7 = b.val
    · have z : Exact.PM (w j) := by
        unfold w
        rw [probe_on Y o a j b hn]
        exact m.signs _ _
      rw [B,ite_eq_left hn]
      rcases m.signs i j with e|e <;> rcases z with f|f <;> rw [e,f] <;> decide
    · simp [B,hn]
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,B_sum] at t
  change 4 ∣ 7 - part (Y i) b - part (probe Y o a) b + mixed Y (probe Y o a) i b at t
  rw [part_row m,action_big _ _ _ b hb,low,T_diag,probe_part m h] at t
  omega

theorem residue (s : Star Y o r) (h : Leaders Y a) (i : I)
    (hi : i.val < 21) (low : x Y i = -2) :
    12 ∣ scores Y (probe Y o a) i + 5 := by
  obtain ⟨b,hb⟩ := exists_B hi
  rw [ordinary_score s h i b hb low]
  have t := mixed_parity s.model h i b hb low
  omega

#print axioms residue

end Archive27.Contrast.Blocks
