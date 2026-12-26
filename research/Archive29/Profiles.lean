import Archive29.Polynomial

/-! A signed column is represented in a box, then in precisely one of
the optionally split boxes.  Reduced residues need only exclude actual
zeroes or show vanishing of the second quadratic at those zeroes. -/

namespace Archive29.Row

open Archive27 (Box Point ZM energy signedSum each_iff lane place place_lt
  keep_lane multiple31_lane nonzero_zero lane_ones)

structure Structural (a : Row) : Prop where
  dpos : 0 < a.shift
  tpos : 0 < a.t
  wide : 15 ≤ a.w
  spare : a.r + 10 ≤ a.w
  small : a.tile.sum ≤ 29
  counts : a.groupsOK = true
  inverse : a.inverseOK = true

structure Valid (a : Row) : Prop extends Structural a where
  dual : a.kind = 0 ∨ a.target % 31 ≠ 0
  tested : ∀ j : Fin a.tiles, a.test j = true

theorem structural {a : Row} (h : a.basic = true) : Structural a := by
  simp only [basic,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hd,hp⟩,hw⟩,hr⟩,hs⟩,hg⟩,hi⟩,_⟩ := h
  exact ⟨hd,hp,hw,hr,hs,hg,hi⟩

theorem valid {a : Row} (h : a.ok = true) : Valid a := by
  simp only [ok,basic,Bool.and_eq_true,decide_eq_true_eq,each_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hd,hp⟩,hw⟩,hr⟩,hs⟩,hg⟩,hi⟩,hm⟩,ht⟩ := h
  exact ⟨⟨hd,hp,hw,hr,hs,hg,hi⟩,hm,ht⟩

variable {a : Row}

def next (a : Row) : Fin a.m := ⟨1,Nat.succ_lt_succ (Nat.succ_pos _)⟩

theorem find_tile {x : Point a.shape} (hx : Box a.shape x) :
    ∃ j : Fin a.tiles, ∃ y : Point a.tile, Box a.tile y ∧
      ∀ A : ZM, energy A (signedSum (a.origin j) y) = energy A (signedSum a.size x) := by
  let j := if a.split then x a.next else 0
  have hj : j < a.tiles := by
    have bound : x a.next ≤ a.second := hx a.next
    simp only [tiles,j]
    split <;> omega
  have small (i : Fin a.m) : offset j i ≤ x i := by
    unfold offset
    split
    · rename_i e
      have ht : i = a.next := Fin.ext e
      rw [ht]
      unfold j
      split <;> omega
    · omega
  let y (i : Fin a.m) := x i - offset j i
  refine ⟨⟨j,hj⟩,y,?_,?_⟩
  · intro i
    refine Fin.cases ?_ (fun h => ?_) i
    · exact le_trans (Nat.sub_le _ _) (hx a.descriptor.first)
    · refine Fin.cases ?_ (fun k => ?_) h
      · change x a.next - offset j 1 ≤ if a.split then 0 else a.second
        have bound : x a.next ≤ a.second := hx a.next
        simp only [offset,ite_true,j]
        split <;> omega
      · exact le_trans (Nat.sub_le _ _) (hx k.succ.succ)
  · intro A
    apply congrArg (energy A)
    refine funext (fun i : Fin a.m => ?_)
    change 2 * ((x i - offset j i : ℕ) : ℤ) - (a.size i - 2*(offset j i : ℤ)) =
      2 * (x i : ℤ) - a.size i
    rw [Nat.cast_sub (small i)]
    ring

theorem Structural.Q_zero (h : Structural a) {j : Fin a.tiles} {x : Point a.tile} (hx : Box a.tile x)
    (hc : energy a.C (signedSum (a.origin j) x) = a.goal) :
    lane a.w (a.Q j) (place a.tile x) % 2^a.r = 0 := by
  have hw := h.wide
  have hwidth : 2^a.r * 1024 ≤ 2^a.w := by
    rw [show (1024 : ℕ) = 2^10 by decide,← pow_add]
    exact Nat.pow_le_pow_right (by decide) h.spare
  have e := polynomial_lane29 (by omega) h.small hx (Nat.two_pow_pos _) hwidth
    (a.origin j) a.C a.goal
  rw [hc,sub_self,Int.modEq_zero_iff_dvd,Int.natCast_dvd_natCast] at e
  unfold Q
  rw [Nat.shiftLeft_eq,one_mul]
  exact Nat.mod_eq_zero_of_dvd e

theorem Valid.profile_dvd (h : Valid a) {v : Fin a.m → ℤ}
    (hp : a.descriptor.Profile v) (hc : energy a.C v = a.goal) :
    a.kind ≠ 0 ∧ 31 ∣ energy a.D v := by
  obtain ⟨x,hx,ex⟩ := hp.reflect
  obtain ⟨j,y,hy,ey⟩ := find_tile (a := a) hx
  have hv (A : ZM) : energy A (signedSum (a.origin j) y) = energy A v :=
    (ey A).trans (ex A)
  have hz := h.toStructural.Q_zero hy ((hv a.C).trans hc)
  have test := h.tested j
  have hw := h.wide
  have hr := h.spare
  unfold Row.test at test
  split at test
  · have nz := nonzero_zero (by omega) (place_lt hy) hz
    rw [of_decide_eq_true test,lane_ones (by omega) (place_lt hy)] at nz
    contradiction
  · refine ⟨by assumption,?_⟩
    have hwp : 31 * 1024 ≤ 2^a.w :=
      le_trans (show 31 * 1024 ≤ 2^15 by decide) (Nat.pow_le_pow_right (by decide) hw)
    have eq := polynomial_lane29 (by omega) h.small hy (by decide) hwp (a.origin j) a.D 0
    rw [sub_zero,hv] at eq
    apply eq.dvd_iff.mp
    have t := multiple31_lane (by omega) (place_lt hy) test
    unfold keepP at t
    rw [keep_lane (by omega) (place_lt hy) hz] at t
    exact Int.natCast_dvd_natCast.mpr t

theorem Valid.impossible (h : Valid a) (v : Fin 29 → Fin a.m → ℤ)
    (hp : ∀ j, a.descriptor.Profile (v j)) (hc : ∀ j, energy a.C (v j) = a.goal)
    (hd : ∑ j, energy a.D (v j) = a.target) : False := by
  have cols (j : Fin 29) := h.profile_dvd (hp j) (hc j)
  have dvd : 31 ∣ a.target := hd ▸ Finset.dvd_sum (fun j _ => (cols j).2)
  exact h.dual.resolve_left (cols 0).1 (Int.emod_eq_zero_of_dvd dvd)

end Archive29.Row
