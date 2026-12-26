import Upper29.Traversal

/-!
# Every admissible one-point extension occurs among the checked edges

At the last step we only keep determinants that could be squares.
This is a necessary test, without any appeal to the numerical accuracy
of the trial integer square root.
-/
namespace Upper29
open Matrix Exact
variable {r : ℕ} {p : Page} {g : Raw} {b : Input} {T E : ℤ}

theorem square_safe (d : ℕ) : possibleSquare (d^2) = true := by
  have safe (z : ℕ) : !(decide (z*z < d^2) && decide (d^2 < (z+1)*(z+1))) = true := by
    rcases lt_or_ge z d with h|h
    · have low := Nat.mul_le_mul h h
      simp [sq,not_lt.mpr low]
    have high := Nat.mul_le_mul h h
    simp [sq,not_lt.mpr high]
  exact safe _

theorem floor_safe {D W F a : ℤ} {n : ℕ}
    (hd : 0 < D) (hw : 0 < W) (ha : 0 < a)
    (floor : D * F^(n+1) ≤ T * W^(n+1))
    (eq : W*a = D*E) (big : T*D^n < a^(n+1)) : F < E := by
  have he : 0 < E := pos_of_mul_pos_right (eq ▸ mul_pos hw ha : 0 < D*E) hd.le
  by_contra! low
  have upper : D*E^(n+1) ≤ T*W^(n+1) :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he.le low _) hd.le).trans floor
  apply (not_le.mpr big)
  apply le_of_mul_le_mul_right _ (pow_pos hw (n+1))
  calc
    _ = (W*a)^(n+1) := by rw [mul_pow,mul_comm]
    _ = D*E^(n+1)*D^n := by rw [eq,mul_pow,pow_succ D];ring
    _ ≤ T*W^(n+1)*D^n := mul_le_mul_of_nonneg_right upper (pow_pos hd _).le
    _ = _ := by ring

def Top (A : Sq r) (x : Vec r) : Prop :=
  ∀ i : Fin r, (border A x).adjugate (.inl i) (.inl i) ≤ A.det

def SquareEnd (r : ℕ) (a : ℤ) : Prop :=
  r=28 → ∃ d : ℕ, a = (d:ℤ)^2

namespace Page

theorem Valid.finish {es : List Edge} (h : p.Valid g r T)
    (sy : (g.mat r)ᵀ = g.mat r) (pd : 0 < (g.mat r).det)
    (top : Top (g.mat r) (values b r))
    (square : SquareEnd r (border (g.mat r) (values b r)).det)
    (eq : p.W * (border (g.mat r) (values b r)).det = (g.mat r).det * E)
    (hit : p.finish es r (sparse b r) (E-p.floor) = true) :
    ∃ e ∈ es, sparse b r = e.profile := by
  simp only [Page.finish,sub_add_cancel,Bool.or_eq_true,Bool.and_eq_true,
    Bool.not_eq_true',decide_eq_true_eq,List.any_eq_true,beq_iff_eq] at hit
  rcases hit with (⟨atEnd,no⟩|no)|yes
  · obtain ⟨d,dv⟩ := square atEnd
    rw [h.det,dv] at eq
    have ne : 0 < p.W.toNat := by have := h.positive;omega
    rw [← eq,Int.toNat_mul h.positive.le (sq_nonneg _),Nat.mul_div_cancel_left _ ne,
       ← Nat.cast_pow,Int.toNat_natCast,square_safe] at no
    contradiction
  · have all : p.probes.all (fun q => q.passes r p.W E (sparse b r)) = true := by
      refine List.all_eq_true.mpr fun q member => ?_
      obtain ⟨lt,sum,ok⟩ := Probe.dual (h.probes q member)
      let i : Fin r := ⟨q.index,lt⟩
      have le := test_deletion sy _ _ i _ (ok i rfl) pd (top i) h.positive eq
      rw [as_sum,← sum] at le
      exact decide_eq_true le
    rw [all] at no
    contradiction
  exact yes

theorem certified {es : List Edge} (h : p.checked es g r T = true)
    (sy : (g.mat r)ᵀ = g.mat r) (pd : 0 < (g.mat r).det)
    (cap : Cap g b r)
    (top : Top (g.mat r) (values b r))
    (square : SquareEnd r (border (g.mat r) (values b r)).det)
    (pos : 0 < (border (g.mat r) (values b r)).det)
    (big : T * (g.mat r).det^(28-r) < (border (g.mat r) (values b r)).det^(28-r+1)) :
    ∃ e ∈ es, e.ok g r = true ∧ ∀ i : Fin r, 1+4*value e.profile i = values b r i := by
  rw [checked,Bool.and_eq_true,Bool.and_eq_true] at h
  obtain ⟨⟨a,nodes⟩,done⟩ := h
  have v := verified a
  have eq := v.energy sy pd.ne' (values b r)
  rw [v.total_price] at eq
  have limit := v.threshold
  rw [← v.det] at limit
  have less := floor_safe pd v.positive pos limit eq big
  have seen := v.traverse cap done (by omega)
  rw [sub_right_comm] at seen
  obtain ⟨e,mem,bv⟩ := v.finish sy pd top square eq seen
  refine ⟨e,mem,List.all_eq_true.mp nodes e mem,?_⟩
  intro i
  rw [← bv,sparse_value _ i.isLt]
  rfl

end Page
end Upper29
