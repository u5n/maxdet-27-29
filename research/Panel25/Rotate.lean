import Panel25.Metrics

namespace Panel25
variable {x y z w : V}

namespace High

theorem s12 (h : High x y z w) : High y x z w := by
  unfold High
  rw [show vol4 y x z w = -vol4 x y z w by unfold vol4 det3; ring, abs_neg]
  exact h

theorem s23 (h : High x y z w) : High x z y w := by
  unfold High
  rw [show vol4 x z y w = -vol4 x y z w by unfold vol4 det3; ring, abs_neg]
  exact h

theorem s34 (h : High x y z w) : High x y w z := by
  unfold High
  rw [show vol4 x y w z = -vol4 x y z w by unfold vol4 det3; ring, abs_neg]
  exact h

theorem neg (h : High x y z w) : High x.neg y z w := by
  unfold High
  rw [show vol4 x.neg y z w = -vol4 x y z w by unfold vol4 det3; simp only [V.neg]; ring,
    abs_neg]
  exact h

theorem neg4 (h : High x y z w) : High x y z w.neg :=
  h.s34.s23.s12.neg.s12.s23.s34

theorem swap (h : High x y z w) : High x.swap y.swap z.swap w.swap := by
  unfold High
  rw [show vol4 x.swap y.swap z.swap w.swap = -vol4 x y z w by
    unfold vol4 det3; simp only [V.swap]; ring, abs_neg]
  exact h

end High

theorem V.neg_N (x : V) : x.neg.N = x.N := by simp [V.N, V.ip, V.neg]

def V.exchange (x : V) : V := ⟨x.b,x.a,x.c,x.d⟩
def V.flip (x : V) : V := ⟨-x.a,x.b,x.c,x.d⟩

theorem V.exchange_N (x : V) : x.exchange.N = x.N := by
  simp only [V.N,V.ip,V.exchange]
  ring

theorem V.swap_N (x : V) : x.swap.N = x.N := by
  simp only [V.N,V.ip,V.swap]
  ring

theorem V.flip_N (x : V) : x.flip.N = x.N := by simp [V.N,V.ip,V.flip]

theorem High.exchange (h : High x y z w) : High x.exchange y.exchange z.exchange w.exchange := by
  unfold High
  rw [show vol4 x.exchange y.exchange z.exchange w.exchange = -vol4 x y z w by
    unfold vol4 det3; simp only [V.exchange]; ring, abs_neg]
  exact h

theorem High.flip (h : High x y z w) : High x.flip y.flip z.flip w.flip := by
  unfold High
  rw [show vol4 x.flip y.flip z.flip w.flip = -vol4 x y z w by
    unfold vol4 det3; simp only [V.flip]; ring, abs_neg]
  exact h

end Panel25
