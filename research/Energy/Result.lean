import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Overlap.Steps

set_option maxHeartbeats 4000000

/-!
# A trace and determinant bound for the second moment

This is a one-sided form of the classical sharp bound on the
geometric mean at given arithmetic mean and variance, see B. Rodin,
arXiv:1409.0162. We give an independent proof by supporting a
logarithmic loss with a quadratic up to a specified right endpoint.
The proof uses only signs of first derivatives and rational comparisons
in the eventual numerical specializations.
-/
namespace Energy
open Real Finset

noncomputable def loss (a x : ℝ) := x-a-a*(log x-log a)
noncomputable def gap (a c x : ℝ) := loss a x-c*(x-a)^2

variable {a u v x c : ℝ}

theorem loss_nonneg (ha : 0 < a) (hx : 0 < x) : 0 ≤ loss a x := by
  have h := log_le_sub_one_of_pos (div_pos hx ha)
  rw [log_div hx.ne' ha.ne',le_sub_iff_add_le,le_div_iff₀ ha] at h
  unfold loss
  linarith

theorem loss_pos (ha : 0 < a) (h : a < x) : 0 < loss a x := by
  have hx := ha.trans h
  have b := log_lt_sub_one_of_pos (div_pos hx ha)
    (ne_of_gt ((one_lt_div ha).mpr h))
  rw [log_div hx.ne' ha.ne',lt_sub_iff_add_lt,lt_div_iff₀ ha] at b
  unfold loss
  linarith

theorem gap_deriv (a c : ℝ) (hx : 0 < x) :
    HasDerivAt (gap a c) ((x-a)*(1-2*c*x)/x) x := by
  have first := (hasDerivAt_id' x).sub_const a
  have second := ((Real.hasDerivAt_log hx.ne').sub_const (log a)).const_mul a
  have third := (first.pow 2).const_mul c
  convert! (first.sub second).sub third using 1
  field_simp
  ring

theorem increment (a c : ℝ) (hu : 0 < u) (h : u < v) :
    ∃ z, u < z ∧ z < v ∧
      gap a c v - gap a c u = (z-a)*(1-2*c*z)/z*(v-u) := by
  have cont : ContinuousOn (gap a c) (Set.Icc u v) := fun _ hz =>
    (gap_deriv a c (hu.trans_le hz.1)).continuousAt.continuousWithinAt
  obtain ⟨z,hz,d⟩ := exists_hasDerivAt_eq_slope (gap a c)
    (fun y => (y-a)*(1-2*c*y)/y) h cont (fun _ hy => gap_deriv a c (hu.trans hy.1))
  exact ⟨z,hz.1,hz.2,(eq_div_iff (sub_ne_zero.mpr h.ne')).mp d |>.symm⟩

theorem loss_quadratic (ha : 0 < a) (h : a < v) :
    2*a*loss a v ≤ (v-a)^2 := by
  obtain ⟨z,l,_,e⟩ := increment a (1/(2*a)) ha h
  have sign : 1-2*(1/(2*a))*z ≤ 0 := by
    field_simp
    linarith
  have b := mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr l.le) sign) (ha.trans l).le)
    (sub_nonneg.mpr h.le)
  have g : gap a (1/(2*a)) a = 0 := by simp [gap,loss]
  rw [g,sub_zero] at e
  have q := e.trans_le b
  rw [gap,sub_nonpos,one_div,inv_mul_eq_div,le_div_iff₀ (by positivity)] at q
  linarith

theorem support (ha : 0 < a) (hx : 0 < x) (xv : x ≤ v) (hc : 0 < c)
    (ca : 2*c*a ≤ 1) (cv : loss a v = c*(v-a)^2) :
    c*(x-a)^2 ≤ loss a x := by

  apply sub_nonneg.mp
  change 0 ≤ gap a c x
  have ga : gap a c a = 0 := by simp [gap,loss]
  have gv : gap a c v = 0 := sub_eq_zero.mpr cv
  rcases lt_trichotomy x a with h|h|h
  · obtain ⟨z,xz,za,e⟩ := increment a c hx h
    have p : 0 ≤ 1-2*c*z := by nlinarith only [ca,mul_pos hc (sub_pos.mpr za)]
    have b := mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr za.le) p)
      (hx.trans xz).le) (sub_nonneg.mpr h.le)
    linarith only [ga,e,b]
  · exact h.symm ▸ ga.ge
  by_cases xc : 2*c*x ≤ 1
  · obtain ⟨z,az,zx,e⟩ := increment a c ha h
    have p : 0 ≤ 1-2*c*z := by nlinarith only [xc,mul_pos hc (sub_pos.mpr zx)]
    have b := mul_nonneg (div_nonneg (mul_nonneg (sub_nonneg.mpr az.le) p)
      (ha.trans az).le) (sub_nonneg.mpr h.le)
    linarith only [ga,e,b]
  rcases xv.eq_or_lt with r|r
  · rw [r,gv]
  obtain ⟨z,xz,_,e⟩ := increment a c hx r
  have p : 1-2*c*z ≤ 0 := by nlinarith only [xc,mul_pos hc (sub_pos.mpr xz)]
  have b := mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (h.trans xz).le) p)
    (hx.trans xz).le) (sub_nonneg.mpr r.le)
  linarith only [gv,e,b]

theorem compare (ha : 0 < a) (av : a < v) (hx : 0 < x)
    (lc : loss a x < loss a v) : x < v := by
  by_contra! vx
  have vv := ha.trans av
  have h := log_le_sub_one_of_pos (div_pos hx vv)
  rw [log_div hx.ne' vv.ne',le_sub_iff_add_le,le_div_iff₀ vv] at h
  have p := Real.log_le_log vv vx
  unfold loss at lc
  nlinarith only [lc,h,mul_nonneg (sub_nonneg.mpr av.le) (sub_nonneg.mpr p)]

set_option maxHeartbeats 1000000 in
theorem variance {ι : Type} (S : Finset ι) (f : ι → ℝ) (pos : ∀ i ∈ S, 0 < f i)
    {n : ℕ} (card : S.card = n+1) (ha : 0 < a) (av : a < v)
    (sum : ∑ i ∈ S, f i = v+n*a) (prod : v*a^n < ∏ i ∈ S, f i) :
    ∑ i ∈ S, f i^2 < v^2+n*a^2 := by
  have hv := ha.trans av
  have l := Real.log_lt_log (mul_pos hv (pow_pos ha n)) prod
  rw [Real.log_mul hv.ne' (pow_pos ha n).ne',Real.log_pow,
    Real.log_prod (fun i hi => (pos i hi).ne')] at l
  have total : ∑ i ∈ S, loss a (f i) < loss a v := by
    unfold loss
    rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
      Finset.sum_sub_distrib,Finset.sum_const,Finset.sum_const,card,sum]
    simp only [nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    linarith only [mul_lt_mul_of_pos_left l ha]
  let t := loss a v/(v-a)^2
  have tp : 0 < t := div_pos (loss_pos ha av) (sq_pos_of_pos (sub_pos.mpr av))
  have eq : loss a v = t*(v-a)^2 := (div_mul_cancel₀ _ (sq_pos_of_pos (sub_pos.mpr av)).ne').symm
  have ca : 2*t*a ≤ 1 := by
    have h := loss_quadratic ha av
    rw [eq] at h
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos (sub_pos.mpr av))
    linarith only [h]
  have bound (i : ι) (hi : i ∈ S) : t*(f i-a)^2 ≤ loss a (f i) := by
    have ub := Finset.single_le_sum (f:=fun j => loss a (f j))
      (fun j hj => loss_nonneg ha (pos j hj)) hi
    exact support ha (pos i hi) (compare ha av (pos i hi) (ub.trans_lt total)).le tp ca eq
  have p := (Finset.sum_le_sum bound).trans_lt total
  rw [← Finset.mul_sum,eq] at p
  have w := lt_of_mul_lt_mul_left p tp.le
  have expand (i : ι) : (f i-a)^2 = f i^2-2*a*f i+a^2 := by ring
  simp only [expand,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,
    ← Finset.mul_sum,nsmul_eq_mul,card,sum,Nat.cast_add,Nat.cast_one] at w
  linarith only [w]

end Energy

/-!
# The real spectrum of the integer Gram

The rational rank is used only in the direction which bounds the
number of real eigenvalues away from the chosen shift.
-/
namespace Energy
open Matrix Exact Fibre Unitary
open scoped ComplexOrder

variable {n : ℕ}

abbrev R (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
noncomputable def lift (G : Sq n) : R n := G.map (Int.castRingHom ℝ)

theorem rank_cast (A : Overlap.Q n) :
    (A.map (algebraMap ℚ ℝ)).rank ≤ A.rank := by
  classical
  let V := LinearMap.range A.mulVecLin
  let b : Module.Basis (Fin A.rank) ℚ V := Module.finBasis ℚ V
  let L := V.subtype.comp b.equivFun.symm.toLinearMap
  let U := LinearMap.toMatrix' L
  have z (j : Fin n) : A.col j ∈ V := by
    unfold V;rw [Matrix.range_mulVecLin]
    exact Submodule.subset_span (Set.mem_range_self _)
  let v (j : Fin n) : V := ⟨A.col j,z j⟩
  let W := Matrix.of (fun i j => b.equivFun (v j) i)
  have e : U * W = A := by
    ext i j
    change (U *ᵥ b.equivFun (v j)) i = A i j
    rw [show U *ᵥ b.equivFun (v j) = L (b.equivFun (v j)) from
      LinearMap.toMatrix'_mulVec _ _]
    change (b.equivFun.symm (b.equivFun (v j))).val i = _
    rw [b.equivFun.symm_apply_apply]
    rfl
  have f := congrArg (fun M : Overlap.Q n => M.map (algebraMap ℚ ℝ)) e
  change (U*W).map (algebraMap ℚ ℝ) = _ at f
  rw [Matrix.map_mul] at f
  rw [← f]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width _)

theorem real_rank (G : Sq n) (d : ℤ) :
    (lift G - (d:ℝ) • (1 : R n)).rank ≤ (rat (shift G d)).rank := by
  have e : lift G - (d:ℝ) • (1 : R n) =
      (rat (shift G d)).map (algebraMap ℚ ℝ) := by
    ext i j
    by_cases a : i = j <;> simp [lift,rat,shift,a]
  rw [e]
  exact rank_cast _

theorem trace_sq {G : R n} (h : G.IsHermitian) :
    (G*G).trace = ∑ i, (h.eigenvalues i)^2 := by
  let D := diagonal h.eigenvalues
  let e := h.eigenvectorUnitary
  have diag : G = conjStarAlgAut ℝ _ e D := by
    simpa [D,e,Function.comp_def] using h.spectral_theorem
  conv_lhs => rw [diag,← map_mul,conjStarAlgAut_apply,Matrix.trace_mul_cycle,
    coe_star_mul_self,Matrix.one_mul]
  simp [D,Matrix.diagonal_mul_diagonal,Matrix.trace_diagonal,sq]

theorem shifted_rank {G : R n} (h : G.IsHermitian) (d : ℝ) :
    ((Finset.univ : Finset (Fin n)).filter (fun i => h.eigenvalues i ≠ d)).card =
      (G-d • (1 : R n)).rank := by
  classical
  let e := h.eigenvectorUnitary
  let D := diagonal h.eigenvalues
  have diag : G = conjStarAlgAut ℝ _ e D := by
    simpa [D,e,Function.comp_def] using h.spectral_theorem
  have eq : G - d • (1 : R n) = conjStarAlgAut ℝ _ e
      (diagonal (fun i => h.eigenvalues i - d)) := by
    have k : diagonal (fun i => h.eigenvalues i - d) = D - d • (1 : R n) := by
      ext i j;by_cases a : i = j <;> simp [D,a]
    rw [k,map_sub,map_smul,map_one,← diag]
  rw [eq,conjStarAlgAut_apply,← coe_star]
  simp [-isUnit_iff_ne_zero, -coe_star, Matrix.rank_diagonal,sub_ne_zero,
    Fintype.card_subtype]

structure Spectrum (X : Sq n) (f : Fin n → ℝ) : Prop where
  positive : ∀ i, 0 < f i
  total : ∑ i, f i = (n:ℝ)^2
  volume : ∏ i, f i = (X.det.natAbs:ℝ)^2
  moment : ∑ i, (f i)^2 = ((gram X * gram X).trace:ℝ)
  shifted (d : ℤ) : (Finset.univ.filter fun i => f i ≠ (d:ℝ)).card ≤
    (rat (shift (gram X) d)).rank

theorem spectrum {X : Sq n} (s : Signs X) (nz : X.det ≠ 0) :
    ∃ f, Spectrum X f := by
  let G := lift (gram X)
  have pos : G.PosSemidef := by
    have u := Matrix.posSemidef_self_mul_conjTranspose (lift X)
    rw [conjTranspose_eq_transpose_of_trivial] at u
    unfold G lift gram
    rw [Matrix.map_mul]
    exact u
  have det : G.det = (X.det.natAbs:ℝ)^2 := by
    have e : ( (gram X).det : ℝ) = G.det := (Int.castRingHom ℝ).map_det _
    rw [← e,gram_det,Int.cast_pow]
    rw [show (X.det.natAbs:ℝ) = |(X.det:ℝ)| by
      rw [←Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs],sq_abs]
  have p : G.PosDef := pos.posDef_iff_det_ne_zero.mpr (by
    rw [det]
    exact pow_ne_zero _ (by exact_mod_cast Int.natAbs_ne_zero.mpr nz))
  let f := p.isHermitian.eigenvalues
  refine ⟨f,p.eigenvalues_pos,?_,?_,?_,?_⟩
  · have e : G.trace = ∑ i, f i := by
      simpa [f] using p.isHermitian.trace_eq_sum_eigenvalues
    rw [← e]
    simp [G,lift,Matrix.trace,gram_diag s,sq]
  · have e : G.det = ∏ i, f i := by
      simpa [f] using p.isHermitian.det_eq_prod_eigenvalues
    exact e.symm.trans det
  · change ∑ i, (p.isHermitian.eigenvalues i)^2 = _
    rw [← trace_sq]
    have e : lift (gram X * gram X) = G * G := by unfold G lift;rw [Matrix.map_mul]
    rw [← e]
    simp [lift,Matrix.trace]
  intro d
  rw [shifted_rank p.isHermitian]
  exact real_rank _ _

end Energy

/-!
# Removing a known repeated eigenvalue

An upper bound on the shifted rank allows us to remove n−m−1
copies of the shift. The full inequality also applies without
prior rank information.
-/
namespace Energy
open Matrix Exact Fibre
variable {n : ℕ} {X : Sq n}

set_option maxHeartbeats 1200000 in
theorem trimmed (s : Signs X) (nz : X.det ≠ 0)
    {m k : ℕ} (count : m + 1 + k = n) {d : ℤ} (hd : 0 < d)
    (rank : (rat (shift (gram X) d)).rank ≤ m + 1)
    {a v : ℝ} (ha : 0 < a) (av : a < v)
    (total : (n:ℝ)^2 = v+m*a+k*d)
    (vol : v*a^m*(d:ℝ)^k < (X.det.natAbs:ℝ)^2) :
    ((gram X*gram X).trace:ℝ) < v^2+m*a^2+k*(d:ℝ)^2 := by
  classical
  obtain ⟨f,p⟩ := spectrum s nz
  obtain ⟨T,sub,_,sz⟩ := Finset.exists_subsuperset_card_eq
    (Finset.subset_univ _) ((p.shifted d).trans rank)
    (by rw [Finset.card_univ,Fintype.card_fin];omega)
  have size : Tᶜ.card = k := by
    rw [Finset.card_compl,sz,Fintype.card_fin]
    omega
  have out (i : Fin n) (hi : i ∈ Tᶜ) : f i = d := by
    by_contra h
    exact Finset.mem_compl.mp hi (sub (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
  have sum : ∑ i ∈ T, f i = v+m*a := by
    have t := Finset.sum_add_sum_compl T f
    rw [p.total,total,Finset.sum_congr (s₁:=Tᶜ) rfl out,Finset.sum_const,size,nsmul_eq_mul] at t
    exact add_right_cancel t
  have prod : v*a^m < ∏ i ∈ T, f i := by
    have t := Finset.prod_mul_prod_compl T f
    rw [p.volume,Finset.prod_congr (s₁:=Tᶜ) rfl out,Finset.prod_const,size] at t
    rw [← t] at vol
    exact lt_of_mul_lt_mul_right vol (pow_pos (by exact_mod_cast hd : (0:ℝ)<d) _).le
  have w := variance T f (fun i _ => p.positive i) sz ha av sum prod
  have e := Finset.sum_add_sum_compl T (fun i => (f i)^2)
  rw [p.moment,Finset.sum_congr (s₁:=Tᶜ) rfl (fun i hi => congrArg (· ^ 2) (out i hi)),
    Finset.sum_const,size,nsmul_eq_mul] at e
  rw [← e]
  exact add_lt_add_left w _

theorem whole {m : ℕ} (s : Signs X) (nz : X.det ≠ 0) (count : n = m+1)
    {a v : ℝ} (ha : 0 < a) (av : a < v)
    (total : (n:ℝ)^2 = v+m*a)
    (vol : v*a^m < (X.det.natAbs:ℝ)^2) :
    ((gram X*gram X).trace:ℝ) < v^2+m*a^2 := by
  obtain ⟨f,p⟩ := spectrum s nz
  rw [← p.moment]
  exact variance Finset.univ f (fun i _ => p.positive i)
    (by rw [Finset.card_univ,Fintype.card_fin,count]) ha av
    (p.total.trans total) (vol.trans_eq p.volume.symm)

theorem bound29 {Y : Sq 29} (s : Signs Y) (high : 1188957517256767569920 ≤ Y.det.natAbs) :
    (gram Y * gram Y).trace < 26241 := by
  have nz : Y.det ≠ 0 := by intro e;simp [e] at high
  have h : (1188957517256767569920:ℝ)^2 ≤ (Y.det.natAbs:ℝ)^2 :=
    pow_le_pow_left₀ (by norm_num) (by exact_mod_cast high) _
  have w := whole s nz (m:=28) rfl (a:=3079/112) (v:=285/4)
    (by norm_num) (by norm_num) (by norm_num) (lt_of_lt_of_le (by norm_num) h)
  have e : ((gram Y * gram Y).trace:ℝ) < 26241 := by linarith only [w]
  exact_mod_cast e

theorem bound27 {Y : Sq 27} (s : Signs Y) (high : 13293406466724593664 ≤ Y.det.natAbs) :
    (gram Y * gram Y).trace < 22465 := by
  have nz : Y.det ≠ 0 := by intro e;simp [e] at high
  have h : (13293406466724593664:ℝ)^2 ≤ (Y.det.natAbs:ℝ)^2 :=
    pow_le_pow_left₀ (by norm_num) (by exact_mod_cast high) _
  have w := whole s nz (m:=26) rfl (a:=65027/2600) (v:=7873/100)
    (by norm_num) (by norm_num) (by norm_num) (lt_of_lt_of_le (by norm_num) h)
  have e : ((gram Y * gram Y).trace:ℝ) < 22465 := by linarith only [w]
  exact_mod_cast e

theorem small_rank {Y : Sq 29} (s : Signs Y) (high : 1188957517256767569920 ≤ Y.det.natAbs)
    (r : Overlap.rank29 Y ≤ 4) : (gram Y * gram Y).trace < 26113 := by
  have nz : Y.det ≠ 0 := by intro e;simp [e] at high
  have raw : 2^28 * 322 * 7^12 ≤ Y.det.natAbs := by
    have d := Overlap.list_three s r high
    omega
  have h : ((2:ℝ)^28*322*7^12)^2 ≤ (Y.det.natAbs:ℝ)^2 :=
    pow_le_pow_left₀ (by norm_num) (by exact_mod_cast raw) _
  have w := trimmed s nz (m:=3) (k:=25) rfl (d:=28) (by decide) r
    (a:=287/12) (v:=277/4) (by norm_num) (by norm_num) (by norm_num)
    (lt_of_lt_of_le (by norm_num) h)
  have e : ((gram Y * gram Y).trace:ℝ) < 26113 := by linarith only [w]
  exact_mod_cast e

end Energy

/-!
# The integral budget for odd-order sign matrices

A pair of different rows incurs cost (g²−1)/8 at inner product g.
A vertex incurs the sum of the costs of its incident pairs.
The trace-square identity counts each unordered pair twice.
-/
namespace Energy
open Matrix Exact Finset
variable {n : ℕ} {X : Sq n}

def cost (z : ℤ) : ℤ := (z^2-1)/8
def edge (X : Sq n) (i j : Fin n) : ℤ := if i = j then 0 else cost (gram X i j)
def price (X : Sq n) (i : Fin n) : ℤ := ∑ j, edge X i j
def defect (X : Sq n) : ℤ := ∑ i, ∑ j, if i < j then edge X i j else 0

theorem odd_entry (s : Signs X) (odd : Odd n) (i j : Fin n) :
    Odd (gram X i j) := by
  have p := pm_mod (fun k => X i k * X j k) Finset.univ (fun k => pm_mul (s i k) (s j k))
  rw [Finset.card_univ,Fintype.card_fin,← gram_entry] at p
  obtain ⟨w,h⟩ := odd
  have m := pm_prod (fun k => X i k * X j k) Finset.univ (fun k => pm_mul (s i k) (s j k))
  obtain ⟨z,hz⟩ := p
  rcases m with u|u
  · exact ⟨(w:ℤ)+2*z,by omega⟩
  exact ⟨(w:ℤ)+2*z-1,by omega⟩

theorem formula {z : ℤ} (p : Odd z) : 8*cost z = z^2-1 := by
  obtain ⟨t,rfl⟩ := p
  apply Int.mul_ediv_cancel'
  rcases t.even_or_odd with ⟨m,rfl⟩|⟨m,rfl⟩
  · exact ⟨2*m^2+m,by ring⟩
  exact ⟨2*m^2+3*m+1,by ring⟩

theorem edge_nonneg (s : Signs X) (odd : Odd n) (i j : Fin n) : 0 ≤ edge X i j := by
  unfold edge
  split
  · exact le_rfl
  have := formula (odd_entry s odd i j)
  have := sq_nonneg (gram X i j)
  omega

theorem edge_symm (X : Sq n) (i j : Fin n) : edge X i j = edge X j i := by
  have e : (gram X)ᵀ = gram X := by simp [gram]
  have q : gram X j i = gram X i j := congrArg (fun M : Sq n => M i j) e
  simp only [edge,q,eq_comm]

theorem total_cost (X : Sq n) : ∑ i, price X i = 2*defect X := by
  unfold price defect
  rw [two_mul]
  conv_rhs => rhs; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [edge_symm X j i]
  rcases lt_trichotomy i j with h|h|h
  · simp [h,h.not_gt]
  · simp [h,edge]
  simp [h,h.not_gt]

theorem identity (s : Signs X) (odd : Odd n) :
    (gram X * gram X).trace = (n:ℤ)^3 + n*((n:ℤ)-1) + 16*defect X := by
  have individual (i : Fin n) :
      (gram X * gram X) i i = (n:ℤ)^2-1+n+8*price X i := by
    have e (j : Fin n) : gram X i j * gram X j i =
        (if i=j then (n:ℤ)^2-1 else 0)+1+8*edge X i j := by
      rcases eq_or_ne i j with he|he
      · simp [he,gram_diag s,edge,sq]
      have sym : gram X j i = gram X i j := by simp only [gram_entry,mul_comm]
      simp only [edge,he,↓reduceIte,sym,formula (odd_entry s odd i j)]
      ring
    rw [Matrix.mul_apply,Finset.sum_congr rfl (fun j _ => e j),
      Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum]
    simp [price]
  change ∑ i, (gram X*gram X) i i = _
  rw [Finset.sum_congr rfl (fun i _ => individual i),Finset.sum_add_distrib,
    ← Finset.mul_sum,total_cost,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

theorem budget29 {Y : Sq 29} (s : Signs Y) (high : 1188957517256767569920 ≤ Y.det.natAbs) :
    defect Y ≤ 64 := by
  have e := bound29 s high
  rw [identity s (by decide)] at e
  omega

theorem budget27 {Y : Sq 27} (s : Signs Y) (high : 13293406466724593664 ≤ Y.det.natAbs) :
    defect Y ≤ 129 := by
  have e := bound27 s high
  rw [identity s (by decide)] at e
  omega

theorem budget4 {Y : Sq 29} (s : Signs Y) (high : 1188957517256767569920 ≤ Y.det.natAbs)
    (r : Overlap.rank29 Y ≤ 4) : defect Y ≤ 56 := by
  have e := small_rank s high r
  rw [identity s (by decide)] at e
  omega

theorem cheap {b : ℤ} (sm : 2*defect X < (n:ℤ)*(b+1)) : ∃ i, price X i ≤ b := by
  by_contra! p
  have g : (∑ _ : Fin n, (b+1)) ≤ ∑ i, price X i :=
    Finset.sum_le_sum (fun i _ => by have := p i;omega)
  rw [total_cost,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at g
  exact sm.not_ge g

theorem local29 {Y : Sq 29} (s : Signs Y) (high : 1188957517256767569920 ≤ Y.det.natAbs) :
    ∃ i, price Y i ≤ 4 := cheap (by have := budget29 s high;omega)

theorem local27 {Y : Sq 27} (s : Signs Y) (high : 13293406466724593664 ≤ Y.det.natAbs) :
    ∃ i, price Y i ≤ 9 := cheap (by have := budget27 s high;omega)

theorem local4 {Y : Sq 29} (s : Signs Y) (high : 1188957517256767569920 ≤ Y.det.natAbs)
    (r : Overlap.rank29 Y ≤ 4) : ∃ i, price Y i ≤ 3 :=
  cheap (by have := budget4 s high r;omega)

end Energy

#check Energy.variance
#check Energy.budget27
#check Energy.budget29
#check Energy.budget4
#print axioms Energy.variance
#print axioms Energy.budget27
#print axioms Energy.budget29
#print axioms Energy.budget4
