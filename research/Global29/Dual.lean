import Global29.Pivots

/-!
# Extracting a one-point bound from a single principal cofactor
-/
namespace Global29
open Exact Matrix Upper29

variable {r f n i data : ℕ} {g : Raw} {u C : ℤ} {G : Sq 29} {R : FSet}
    {w : Fin r → I} {B : Sq r}

theorem deleted (place : Place G R B w) (i : Fin r) :
    B.adjugate i i = vol G (R.erase (w i)) := by
  cases r with
  | zero => exact Fin.elim0 i
  | succ r =>
    have sub : Place G (R.erase (w i)) (B.submatrix i.succAbove i.succAbove) (w ∘ i.succAbove) := by
      refine ⟨place.inj.comp Fin.succAbove_right_injective,?_,fun _ _ => place.cell _ _⟩
      intro k
      rw [Finset.mem_erase,place.range]
      constructor
      · rintro ⟨ne,j,rfl⟩
        obtain ⟨x,hx⟩ := Fin.exists_succAbove_eq (show j ≠ i from fun e => ne (by rw [e]))
        exact ⟨x,by simp [hx]⟩
      rintro ⟨x,rfl⟩
      exact ⟨place.inj.ne (Fin.succAbove_ne _ _),_,rfl⟩
    rw [Matrix.adjugate_fin_succ_eq_det_submatrix,sub.det,pow_add,← mul_pow]
    simp

theorem cofactor (place : Place G R B w) (i : Fin r) (v : Vec r)
    (eq : v ᵥ* B = Pi.single i u) :
    u*vol G (R.erase (w i)) = vol G R*v i := by
  have h := congrArg (fun z : Vec r => (z ᵥ* B.adjugate) i) eq
  rw [vecMul_vecMul,mul_adjugate,vecMul_smul,vecMul_one] at h
  rw [← deleted place i,place.det]
  simpa [vecMul,dotProduct,Pi.single_apply] using h.symm

theorem scaled {U V E D H : ℤ} (u : 0 < U) (v : 0 < V)
    (d : 0 < D) (eq : V*H = D*U) (step : E*H ≤ D^2)
    (up : scale*V ≤ C*U) : scale*E ≤ D*C := by
  have t : E*U ≤ D*V := by
    apply le_of_mul_le_mul_left _ d
    calc
      _ = E*(D*U) := by ring
      _ = E*H*V := by rw [← eq];ring
      _ ≤ D^2*V := mul_le_mul_of_nonneg_right step v.le
      _ = _ := by ring
  apply le_of_mul_le_mul_right _ u
  linarith only [mul_le_mul_of_nonneg_left t scale_pos.le,mul_le_mul_of_nonneg_left up d.le]

theorem cap_from_dual (place : Place G R (g.mat r) w) {d : ℕ} (c : Candidate G d)
    (limit : Limit G R) (h : blank g f = true) (size : f+n=r)
    (ok : dual g f n i data C = true) :
    ∀ j ∈ Rᶜ, scale*vol G (insert j R) ≤ vol G R*C := by
  simp only [dual,Bool.and_eq_true,decide_eq_true_eq,every_iff,Bool.or_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨lo,hi,up,vp,bound⟩,sum⟩,dots⟩ := ok
  let x : Fin r := ⟨i,by omega⟩
  let l := f+n-1
  let z : Vec r := fun k => coeff f l data k
  have fl : f ≤ l := by unfold l;omega
  have lr : l < r := by unfold l;omega
  have eq : z ᵥ* g.mat r = Pi.single x (dot g f l data i) := by
    funext k
    unfold z
    rw [evaluate fl lr sum,Pi.single_apply]
    by_cases e : k=x
    · subst k;simp [x]
    rw [ite_eq_right e]
    by_cases small : k.val < f
    · exact dot_old h fl _ small
    have ne : i ≠ f+(k.val-f) := by
      rw [Nat.add_sub_of_le (not_lt.mp small)]
      exact fun d => e (Fin.ext d.symm)
    have a := (dots (k.val-f) (by omega)).resolve_left ne
    rw [Nat.add_sub_of_le (not_lt.mp small)] at a
    exact a
  intro j hj
  exact scaled up vp (vol_pos c.pd _) (cofactor place x z eq)
    (limit (w x) (place.mem x) j (Finset.mem_compl.mp hj)) bound

#check cap_from_dual
#print axioms cap_from_dual
end Global29
