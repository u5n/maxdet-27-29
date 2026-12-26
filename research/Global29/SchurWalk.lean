import Global29.SchurKernel
import Upper29.Pass
import Mathlib.Data.Int.ModEq

/-!
# Exhaustion of the integer moment and cross terms
-/
namespace Global29.Schur
open Upper29 Upper29.Cover

variable {p : Plan} {F P T u : ℤ} {x y : View}

private theorem toll_nonneg (x : ℤ) : 0 ≤ toll x := by
  unfold toll
  by_cases h : x < 0
  · nlinarith [show x ≤ -1 by omega]
  nlinarith

private theorem options {x : ℤ} (h : toll x ≤ 19) :
    x ∈ ([-2,-1,0,1,2] : Z) := by
  unfold toll at h
  have a : -2 ≤ x := by by_contra! z; nlinarith [show x ≤ -3 by omega]
  have b : x ≤ 2 := by by_contra! z; nlinarith [show 3 ≤ x by omega]
  simp only [List.mem_cons,List.not_mem_nil]
  omega

theorem visit {n h : ℕ} (v : Fin n → ℤ) (z : Z)
    (ok : p.walk z h n = true) (cap : h ≤ 19)
    (fit : (∑ i, toll (v i)) + 3*u+P ≤ h)
    (non : -u ≤ P) (up : P ≤ u) (par : 2 ∣ P+u)
    (t0 : -T ≤ P) (t1 : P ≤ T) (t2 : T ≤ 2*u) (even : 2 ∣ T-P) :
    p.test (p.view (List.ofFn v ++ z) P (6*u+T)) = true := by
  induction n generalizing h z with
  | zero =>
    simp only [Finset.univ_eq_empty,Finset.sum_empty] at fit
    simp only [List.ofFn_zero,List.nil_append]
    rw [Plan.walk,Plan.moments] at ok
    simp only [every_iff] at ok
    let i := ((P+u)/2).toNat
    have hu : u.toNat < h/2+1 := by omega
    have hi : i < min u.toNat (h/2-u.toNat)+1 := by unfold i;omega
    have pi : 2*(i:ℤ)-u.toNat = P := by unfold i;omega
    have tpar : 2 ∣ T-(P.natAbs:ℤ) := by
      by_cases lo : 0 ≤ P
      · rw [Int.natAbs_of_nonneg lo]; exact even
      have no : (P.natAbs:ℤ) = -P := by omega
      rw [no]
      omega
    let k := (T.toNat-P.natAbs)/2
    have hk : k < (2*u.toNat-P.natAbs)/2+1 := by unfold k;omega
    have kt : (↑(P.natAbs+2*k):ℤ) = T := by unfold k;omega
    have a := ok _ hu _ hi
    rw [pi] at a
    specialize a _ hk
    rw [kt,Int.toNat_of_nonneg (by omega : 0 ≤ u)] at a
    exact a
  | succ n ih =>
    let a := v (Fin.last n)
    let w : Fin n → ℤ := fun i => v i.castSucc
    rw [Fin.sum_univ_castSucc] at fit
    change (∑ i, toll (w i)) + toll a + 3*u + P ≤ h at fit
    have nn : 0 ≤ ∑ i, toll (w i) := Finset.sum_nonneg fun i _ => toll_nonneg _
    have z0 := toll_nonneg a
    rw [Plan.walk] at ok
    have check := List.all_eq_true.mp ok a (options (by omega))
    simp only [show ¬(h:ℤ) < toll a by omega,decide_false,Bool.false_or] at check
    rw [List.ofFn_succ',List.concat_eq_append,List.append_assoc,List.singleton_append]
    exact ih w _ check (by omega) (by omega)

theorem accepted {v : Fin p.n → ℤ} (ok : p.done = true) (cap : p.fuel ≤ 19)
    (fit : (∑ i, toll (v i)) + 3*u+P ≤ p.fuel)
    (non : -u ≤ P) (up : P ≤ u) (par : 2 ∣ P+u)
    (t0 : -T ≤ P) (t1 : P ≤ T) (t2 : T ≤ 2*u) (even : 2 ∣ T-P)
    (val : x = p.view (List.ofFn v) P (6*u+T))
    (lo : p.lo*p.W < 1000*x.E) (hi : 1000*x.E ≤ 28076*p.W)
    (good : p.viable x = true) : p.approve x = true := by
  have h := visit v [] ok cap fit non up par t0 t1 t2 even
  rw [List.append_nil,← val,Plan.test] at h
  simpa only [not_le.mpr lo,not_lt.mpr hi,decide_false,Bool.false_or,
    good,Bool.not_true] using h

private theorem mask_ok (d : ℕ) : Plan.mask.testBit (d^2%143) = true := by
  have h : ∀ k : Fin 143, Plan.mask.testBit (k.val*k.val%143) = true := by decide +kernel
  rw [sq,Nat.mul_mod]
  exact h ⟨_,Nat.mod_lt _ (by decide)⟩

private theorem no_square {Q d : ℕ} (pos : 0 < Q) : Plan.free Q (Q*d^2) = false := by
  rw [Plan.free,Nat.mul_div_cancel_left _ pos,Nat.mul_mod_right,mask_ok,square_safe]
  rfl

private theorem climb_elim {Q D N T g b n d : ℕ} (pq : 0 < Q)
    (high : T < Q*d^2) (hit : Plan.climb N T D Q g b n = true)
    (k : ℕ) (eq : N = Q*d^2 + D*(b+g*k)*(b+g*k)) : False := by
  induction n generalizing b k with
  | zero =>
    rw [Plan.climb,decide_eq_true_eq] at hit
    have a := Nat.le_add_right b (g*k)
    have b := Nat.mul_le_mul (Nat.mul_le_mul_left D a) a
    omega
  | succ n ih =>
    rw [Plan.climb] at hit
    have a := Nat.le_add_right b (g*k)
    have bd := Nat.mul_le_mul (Nat.mul_le_mul_left D a) a
    have big : ¬ N-D*b*b ≤ T := by omega
    simp only [big,decide_false,Bool.false_or,Bool.and_eq_true] at hit
    cases k with
    | zero =>
      simp only [Nat.mul_zero,Nat.add_zero] at eq
      have h := hit.1
      rw [show N-D*b*b=Q*d^2 by omega,no_square pq] at h
      contradiction
    | succ k =>
      apply ih hit.2 k
      rw [eq,Nat.mul_succ]
      ring

private theorem in_ray {m r : ℤ} (pos : 0 < m) (res : m ∣ F-r) :
    ∃ b k : ℕ, (b=(r%m).toNat ∨ b=m.toNat-(r%m).toNat) ∧
      F^2 = ((b:ℤ)+m*k)^2 := by
  have e : r%m=F%m := Int.modEq_iff_dvd.mpr res
  have main := Int.emod_add_mul_ediv F m
  have nz := Int.emod_nonneg F pos.ne'
  have lt := Int.emod_lt_of_pos F pos
  rw [e]
  by_cases a : 0 ≤ F/m
  · refine ⟨(F%m).toNat,(F/m).toNat,.inl rfl,?_⟩
    rw [Int.toNat_of_nonneg nz,Int.toNat_of_nonneg a,main]
  refine ⟨m.toNat-(F%m).toNat,(-1-F/m).toNat,.inr rfl,?_⟩
  rw [Int.natCast_sub (by omega),Int.toNat_of_nonneg pos.le,
    Int.toNat_of_nonneg nz,Int.toNat_of_nonneg (by omega : 0 ≤ -1-F/m)]
  have neg : m-F%m + m*(-1-F/m) = -F := by linarith
  rw [neg,neg_sq]

theorem pair_elim {d : ℕ} (pw : 0 < p.W) (pd : 0 < p.D) (high : goal < (d:ℤ)^2)
    (eq : p.W^2 * (d:ℤ)^2 = p.D*(x.E*y.E - F^2))
    (hx : p.approve x = true) (hy : p.approve y = true)
    (xp : 0 < x.E) (le : x.E ≤ y.E)
    (res : p.stride ∣ F - p.residue x y) : False := by
  have h : p.target < p.D*x.E*y.E := by
    calc
      p.target < p.W^2 * (d:ℤ)^2 := by
        rw [Plan.target,mul_comm]
        exact mul_lt_mul_of_pos_left high (sq_pos_of_pos pw)
      _ ≤ _ := by
        rw [eq, mul_assoc p.D]
        exact mul_le_mul_of_nonneg_left
          (sub_le_self _ (sq_nonneg _)) pd.le
  have yy : p.target < p.D*y.E*y.E :=
    h.trans_le (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left le pd.le)
      (xp.le.trans le))
  simp only [Plan.approve,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at hx hy
  have top : y ∈ p.tops :=
    ((hy.2.resolve_left (not_le.mpr (yy.trans_le
      (mul_le_mul_of_nonneg_left hy.1 (mul_pos pd (xp.trans_le le)).le)))).1).resolve_left
        (not_le.mpr yy)
  have pair := List.all_eq_true.mp (hx.2.resolve_left (not_le.mpr (h.trans_le
    (mul_le_mul_of_nonneg_left hy.1 (mul_pos pd xp).le)))).2 y top
  simp only [Plan.refuse,not_lt.mpr le,not_le.mpr h,decide_false,Bool.false_or,
    Bool.and_eq_true] at pair
  have unit : p.W = 12*p.stride := by rw [Plan.W,Plan.stride];ring
  have ps : 0 < p.stride := by omega
  obtain ⟨b,k,part,same⟩ := in_ray ps res
  have hit : Plan.climb (p.D*x.E*y.E).toNat p.target.toNat p.D.toNat
      (quad p.W).toNat p.stride.toNat b 97 = true := by
    rcases part with rfl|rfl
    · exact pair.1
    exact pair.2
  have square : 0 < quad p.W := mul_pos pw pw
  have heavy : p.target.toNat < (quad p.W).toNat * d^2 := by
    have z := mul_lt_mul_of_pos_left high (sq_pos_of_pos pw)
    rw [Plan.target]
    have tt : 0 ≤ goal*p.W^2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
    apply Int.ofNat_lt.mp
    rw [Int.natCast_mul,Int.natCast_pow,Int.toNat_of_nonneg tt,Int.toNat_of_nonneg square.le,
      quad,← sq,mul_comm goal]
    exact z
  apply climb_elim (by omega) heavy hit k
  apply Nat.cast_injective (R := ℤ)
  have up := mul_pos (mul_pos pd xp) (xp.trans_le le)
  simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_pow,Int.toNat_of_nonneg pd.le,
    Int.toNat_of_nonneg ps.le,Int.toNat_of_nonneg square.le,Int.toNat_of_nonneg up.le]
  unfold quad
  rw [same] at eq
  nlinarith only [eq]

#print axioms accepted
#print axioms pair_elim
end Global29.Schur
