import Trine.Result
import Tetra.Inverse

/-!
# Connecting the finite low-rank table with Exact.Sq

The Gram condition in this file only asks for a partition of the indices
into the given sizes and the displayed entries on all rectangles. The
normality conditions and the moment equations are derived separately.
-/
namespace Tetra
open Matrix Exact

set_option maxHeartbeats 2000000

variable {X : Sq 29} {g h : Input} {p q : Order → Slot}

theorem asSum (v : Order → ℤ) : total indices v = ∑ i, v i := (Fin.sum_univ_def v).symm

theorem asProduct (X : Sq 29) (i j : Order) :
    product indices (X i) (X j) = gram X i j := by
  rw [gram_entry]
  exact asSum _

structure Blocks (g : Input) (p : Order → Slot) (X : Sq 29) : Prop where
  counts : Counts indices g p
  entries : ∀ i j, Exact.Fibre.shift (gram X) 28 i j = expanded g p i j

theorem read_back (a : Matches indices g p X) : Blocks g p X := by
  refine ⟨a.sizes,?_⟩
  intro i j
  have e := a.gram.entries i j
  rw [asProduct X] at e
  change gram X i j - shift i j = _
  exact sub_eq_iff_eq_add.mpr e

theorem normalized (s : Signs X) (a : Matches indices g p X) (i : Order) :
    ∏ j, X i j = 1 := by
  have t := pm_mod (X i) Finset.univ (s i)
  have z := a.sums i
  rw [asSum] at z
  rw [Finset.card_univ,Fintype.card_fin] at t
  rcases pm_prod (X i) Finset.univ (s i) with u|u
  · exact u
  rw [u] at t
  obtain ⟨k,e⟩ := t
  have d (a k : ℤ) (h : a - ((29:ℕ):ℤ) + 1 - -1 = 4*k) (z : a%4 = 1) : False := by omega
  exact (d _ k e z).elim

theorem match_of_blocks (s : Signs X) (n : Normal X) (c : Blocks g p X) :
    Matches indices g p X := by
  refine ⟨c.counts,⟨?_,?_⟩,?_⟩
  · intro i j
    rw [asProduct X]
    exact sub_eq_iff_eq_add.mp (c.entries i j)
  · intro i
    rw [← c.entries i i]
    norm_num [Exact.Fibre.shift,gram_diag s]
  intro i
  have t := pm_mod (X i) Finset.univ (s i)
  rw [Finset.card_univ,Fintype.card_fin,n.1 i] at t
  rw [asSum]
  obtain ⟨k,e⟩ := t
  have d (a k : ℤ) (h : a - ((29:ℕ):ℤ) + 1 - 1 = 4*k) : a%4 = 1 := by omega
  exact d _ k e

def ones : Trine.V := fun _ => 1
def indic (p : Order → Slot) (s : Slot) : Trine.V := fun i => if p i = s then 1 else 0

theorem value {p : Order → Slot} (c : Counts indices g24 p) (s : Slot) :
    ∑ i, indic p s i = read g24.w s := by
  unfold Counts at c
  rw [← c,collect,read_vector,asSum]
  rfl

theorem rank_three_form (c : Blocks g24 p X) :
    Exact.Fibre.shift (gram X) 28 =
      Trine.L ones (indic p .b) (indic p .c) * Trine.K ones (indic p .b) (indic p .c) := by
  ext i j
  rw [c.entries]
  simp only [expanded,Matrix.mul_apply,Trine.L,Trine.K,Fin.sum_univ_three,
    Matrix.of_apply,indic,ones]
  have a := Inverse.genuine c.counts i
  have b := Inverse.genuine c.counts j
  generalize p i = s at a ⊢
  generalize p j = t at b ⊢
  cases s <;> cases t <;> first | rfl | exact absurd rfl a | exact absurd rfl b

theorem square_form (c : Counts indices g24 p) :
    Trine.K ones (indic p .b) (indic p .c) * Trine.L ones (indic p .b) (indic p .c) =
      Trine.compressed 0 4 3 4 3 := by
  have u : ∑ i, indic p .b i = 4 := value c .b
  have v : ∑ i, indic p .c i = 3 := value c .c
  have a : Trine.pairing ones ones = 29 + 8*0 := by simp [Trine.pairing,ones]
  have e : Trine.pairing (indic p .b) (indic p .c) = -0 := by
    unfold Trine.pairing
    rw [neg_zero]
    apply Finset.sum_eq_zero
    intro i _
    unfold indic
    cases p i <;> rfl
  rw [Trine.bilinear _ _ _ _ a e]
  have f (s : Slot) : Trine.pairing (indic p s) (indic p s) = ∑ i, indic p s i := by
    apply Finset.sum_congr rfl
    intro i _
    unfold indic
    split <;> simp
  have b (s : Slot) : Trine.pairing ones (indic p s) = ∑ i, indic p s i := by
    simp only [Trine.pairing,ones,one_mul]
  rw [f,f,b,b,u,v]

abbrev target : ℕ := 2^28 * 315 * 7^12

theorem exact_value (c : Blocks g24 p X) : X.det.natAbs = target := by
  have w : gram X = (28:ℤ) • (1 : Sq 29) + Exact.Fibre.shift (gram X) 28 := by
    ext i j
    simp only [Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,
      smul_eq_mul,mul_ite,mul_one,mul_zero,Exact.Fibre.shift,Matrix.of_apply]
    omega
  have d : (gram X).det = (X.det.natAbs:ℤ)^2 := by
    rw [Int.natCast_natAbs,sq_abs,gram_det]
  rw [w,rank_three_form c,Trine.sylvester,square_form c.counts,Trine.small_det] at d
  have t : (X.det.natAbs:ℤ)^2 = (target:ℤ)^2 := by
    rw [← d]
    decide
  have z : X.det.natAbs^2 = target^2 := by exact_mod_cast t
  exact (Nat.pow_left_inj (by decide : (2:ℕ) ≠ 0)).mp z

theorem exact_rank (c : Blocks g24 p X) : Overlap.rank29 X = 3 := by
  have u : Overlap.rank29 X ≤ 3 := by
    unfold Overlap.rank29 Exact.rat
    rw [rank_three_form c,Matrix.map_mul]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width _)
  by_contra h
  have d : (28:ℤ)^27 ∣ X.det^2 :=
    Overlap.gram_dvd (k:=27) (d:=28) (by change Overlap.rank29 X ≤ _;omega) (by decide)
  rw [← sq_abs,← Int.natCast_natAbs,exact_value c] at d
  exact absurd d (by decide)

end Tetra


/-!
# Determinant and shifted rank on the finite family

The pair theorem and both attained witnesses are unconditional.
Coverage is an explicit remaining premise of the unrestricted
low-rank theorem.
-/
namespace Tetra
open Matrix Exact

set_option maxHeartbeats 2000000

variable {X : Sq 29}

theorem rank_transposed (nz : X.det ≠ 0) : Overlap.rank29 X = Overlap.rank29 Xᵀ := by
  have d : (rat X).det ≠ 0 := by
    rw [← show (X.det:ℚ) = (rat X).det from (Int.castRingHom ℚ).map_det _]
    exact_mod_cast nz
  have e : Overlap.delta (rat X) 28 * rat X = rat X * Overlap.delta (rat X)ᵀ 28 := by
    simp only [Overlap.delta,transpose_transpose,Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,
      Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,Matrix.mul_assoc]
  have r := congrArg Matrix.rank e
  rw [Matrix.rank_mul_eq_left_of_det_ne_zero _ _ d,
    Matrix.rank_mul_eq_right_of_det_ne_zero _ _ d] at r
  unfold Overlap.rank29
  have tr : rat Xᵀ = (rat X)ᵀ := rfl
  rw [← Overlap.delta_rat,← Overlap.delta_rat,tr]
  simpa only [Int.cast_ofNat] using r

def Listed (X : Sq 29) : Prop := ∃ g ∈ inputs, ∃ p, Blocks g p X

theorem value_and_rank (s : Signs X) (n : Normal X) (a : Listed X) (b : Listed Xᵀ) :
    X.det.natAbs = target ∧ Overlap.rank29 X = 3 := by
  obtain ⟨g,hg,p,u⟩ := a
  obtain ⟨h,hh,q,v⟩ := b
  have e := order29 hg hh (X:=X) s (match_of_blocks s n u)
    (match_of_blocks (trans_sign s) (trans_normal n) v)
  rcases e with ⟨_,rfl⟩|⟨_,rfl⟩
  · have d := exact_value v
    rw [det_transpose] at d
    have nz : X.det ≠ 0 := by intro z;rw [z] at d;exact absurd d (by decide)
    exact ⟨d,(rank_transposed nz).trans (exact_rank v)⟩
  exact ⟨exact_value u,exact_rank u⟩

theorem realize {g h : Input} (hg : g ∈ inputs) (hh : h ∈ inputs) (r : Realized g h) :
    ∃ (X : Sq 29) (p q : Order → Slot), Signs X ∧ Normal X ∧
      Blocks g p X ∧ Blocks h q Xᵀ ∧ X.det.natAbs = target ∧ Overlap.rank29 X = 3 := by
  obtain ⟨A,p,q,t,a,b⟩ := r
  let X : Sq 29 := Matrix.of A
  have s : Signs X := t
  have n : Normal X := ⟨normalized s a,normalized (trans_sign s) b⟩
  have u := read_back (X:=X) a
  have v := read_back (X:=Xᵀ) b
  exact ⟨X,p,q,s,n,u,v,value_and_rank s n ⟨g,hg,p,u⟩ ⟨h,hh,q,v⟩⟩

theorem williamson_attained :
    ∃ (X : Sq 29) (p q : Order → Slot), Signs X ∧ Normal X ∧
      Blocks g10 p X ∧ Blocks g24 q Xᵀ ∧ X.det.natAbs = target ∧ Overlap.rank29 X = 3 :=
  realize (by simp [inputs]) (by simp [inputs]) first

theorem paley_attained :
    ∃ (X : Sq 29) (p q : Order → Slot), Signs X ∧ Normal X ∧
      Blocks g21 p X ∧ Blocks g24 q Xᵀ ∧ X.det.natAbs = target ∧ Overlap.rank29 X = 3 :=
  realize (by simp [inputs]) (by simp [inputs]) second

def Coverage : Prop :=
  ∀ Y : Sq 29, Signs Y → Normal Y → Overlap.rank29 Y ≤ 4 → target ≤ Y.det.natAbs → Listed Y

theorem low_rank_if_covered (cover : Coverage) (s : Signs X) (n : Normal X)
    (r : Overlap.rank29 X ≤ 4) (high : target ≤ X.det.natAbs) :
    X.det.natAbs = target ∧ Overlap.rank29 X = 3 := by
  have nz : X.det ≠ 0 := by intro e;rw [e] at high;exact absurd high (by decide)
  apply value_and_rank s n (cover X s n r high)
  apply cover Xᵀ (trans_sign s) (trans_normal n)
  · rwa [← rank_transposed nz]
  rwa [det_transpose]

theorem five_if_covered (cover : Coverage) (s : Signs X) (n : Normal X)
    (high : 1188957517256767569920 ≤ X.det.natAbs) : 5 ≤ Overlap.rank29 X := by
  by_contra! small
  have e := (low_rank_if_covered cover s n (by omega) (by unfold target;omega)).1
  unfold target at e
  omega

#print Listed
#print Coverage
#check value_and_rank
#check williamson_attained
#check paley_attained
#check low_rank_if_covered
#print axioms value_and_rank
#print axioms williamson_attained
#print axioms paley_attained
#print axioms low_rank_if_covered
#print axioms five_if_covered
end Tetra


/-!
# A sharp determinant theorem under the shifted rank-three hypothesis

There is no list-membership premise, no normalization premise and
no rank-four coverage premise. The upper bound uses Trine.four and
the divisor of the determinant. The lower bound is constructive.
-/
namespace Tetra
open Matrix Exact

set_option maxHeartbeats 2000000

theorem rank_reversal (D M : Matrix (Fin 29) (Fin 29) ℚ) (e : D*D = 1) :
    (D*M*D).rank = M.rank := by
  have t (A : Matrix (Fin 29) (Fin 29) ℚ) :
      (D*A*D).rank ≤ A.rank :=
    (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  have u := t (D*M*D)
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,e,Matrix.one_mul,Matrix.mul_assoc,e,Matrix.mul_one] at u
  exact le_antisymm (t M) u

/-- Signed normalization with the rational shifted rank preserved.
The row and column choices are those of Exact.normalise. -/
theorem normalize_rank {X : Sq 29} (s : Signs X) :
    ∃ Y : Sq 29, Signs Y ∧ Normal Y ∧ Y.det.natAbs = X.det.natAbs ∧
      Overlap.rank29 Y = Overlap.rank29 X ∧
      (∀ i j, |gram Y i j| = |gram X i j|) := by
  let r (i : Order) := ∏ j, X i j
  let c (j : Order) := ∏ i, X i j
  let t := ∏ i, r i
  have ht : ∏ j, c j = t := Finset.prod_comm
  have hr (i) : PM (r i) := pm_prod _ _ (s i)
  have hc (j) : PM (c j) := pm_prod _ _ (fun i => s i j)
  have hp : PM t := pm_prod r _ hr
  let a (i) := t * r i
  have ha i : PM (a i) := pm_mul hp (hr i)
  have hA : ∏ i, a i = 1 := by
    unfold a
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      pm_odd hp (by decide)]
    exact pm_sq hp
  let U : Sq 29 := Matrix.of fun i j => a i * X i j
  let Y : Sq 29 := Matrix.of fun i j => c j * U i j
  refine ⟨Y,fun i j => pm_mul (hc j) (pm_mul (ha i) (s i j)),⟨?_,?_⟩,?_,?_⟩
  · intro i
    change ∏ j, c j * (a i * X i j) = 1
    rw [Finset.prod_mul_distrib, ht, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ,Fintype.card_fin,pm_odd (ha i) (by decide)]
    change t * (a i * r i) = 1
    unfold a
    rw [mul_assoc t (r i),pm_sq (hr i),mul_one,pm_sq hp]
  · intro j
    change ∏ i, c j * (a i * X i j) = 1
    rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
      pm_odd (hc j) (by decide),Finset.prod_mul_distrib,hA,one_mul]
    exact pm_sq (hc j)
  · have eq : Y.det = (∏ j, c j) * ((∏ i, a i)*X.det) := by
      rw [← Matrix.det_mul_column a X]
      exact Matrix.det_mul_row c U
    rw [eq,hA,ht,one_mul]
    rcases hp with e|e <;> simp [e]
  have g (i j : Order) : gram Y i j = a i * gram X i j * a j := by
    rw [gram_entry,gram_entry,Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    change c k * (a i * X i k) * (c k * (a j * X j k)) = _
    rw [mul_mul_mul_comm,pm_sq (hc k),one_mul]
    ring
  refine ⟨?_,?_⟩
  swap
  ·
    intro i j
    rw [g]
    rcases ha i with t|t <;> rcases ha j with w|w <;> simp [t,w]
  let D : Matrix Order Order ℚ := diagonal (fun i => (a i:ℚ))
  have d : D * D = 1 := by
    rw [show D = diagonal (fun i => (a i:ℚ)) by rfl,Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases w : i = j
    · subst j
      simp only [Matrix.diagonal_apply_eq,Matrix.one_apply_eq]
      exact_mod_cast pm_sq (ha i)
    simp [w]
  have e : rat (Exact.Fibre.shift (gram Y) 28) =
      D * rat (Exact.Fibre.shift (gram X) 28) * D := by
    ext i j
    simp only [D,Matrix.mul_diagonal,Matrix.diagonal_mul,rat,Matrix.map_apply,
      Exact.Fibre.shift,Matrix.of_apply,g]
    by_cases w : i = j
    · subst j
      rcases ha i with u|u <;> simp [u]
    simp [w]
  unfold Overlap.rank29
  rw [e,rank_reversal D _ d]

theorem at_least_four {X : Sq 29} (s : Signs X)
    (high : 1188957517256767569920 ≤ X.det.natAbs) : 4 ≤ Overlap.rank29 X := by
  obtain ⟨Y,t,n,e,r,_⟩ := normalize_rank s
  rw [← r]
  exact Trine.four t n (by rwa [e])

theorem upper_three {X : Sq 29} (s : Signs X) (r : Overlap.rank29 X ≤ 3) :
    X.det.natAbs ≤ target := by
  obtain ⟨k,e⟩ := Overlap.rank_four s (r.trans (by decide))
  have h : X.det.natAbs < 1188957517256767569920 := by
    by_contra! b
    have := at_least_four s b
    omega
  unfold target
  omega

theorem three_sharp :
    (∀ X : Sq 29, Signs X → Overlap.rank29 X ≤ 3 → X.det.natAbs ≤ 2^28 * 315 * 7^12) ∧
    (∃ X : Sq 29, Signs X ∧ Overlap.rank29 X = 3 ∧ X.det.natAbs = 2^28 * 315 * 7^12) := by
  obtain ⟨X,_,_,s,_,_,_,v,r⟩ := williamson_attained
  exact ⟨fun _ => upper_three, X,s,r,v⟩

theorem four_sharp_if_covered (cover : Coverage) :
    (∀ X : Sq 29, Signs X → Overlap.rank29 X ≤ 4 → X.det.natAbs ≤ 2^28 * 315 * 7^12) ∧
    (∀ X : Sq 29, Signs X → Overlap.rank29 X ≤ 4 → X.det.natAbs = 2^28 * 315 * 7^12 →
       Overlap.rank29 X = 3) ∧
    (∃ X : Sq 29, Signs X ∧ Overlap.rank29 X = 3 ∧ X.det.natAbs = 2^28 * 315 * 7^12) := by
  have a (X : Sq 29) (s : Signs X) (r : Overlap.rank29 X ≤ 4) (h : target ≤ X.det.natAbs) :
      X.det.natAbs = target ∧ Overlap.rank29 X = 3 := by
    obtain ⟨Y,t,n,e,u,_⟩ := normalize_rank s
    rw [← u,← e]
    exact low_rank_if_covered cover t n (by rwa [u]) (by rwa [e])
  refine ⟨?_,fun X s r h => (a X s r h.ge).2,three_sharp.2⟩
  intro X s r
  exact (le_total target X.det.natAbs).elim (fun h => (a X s r h).1.le) id

theorem panel_of_three {X : Sq 29} (s : Signs X) (r : Overlap.rank29 X ≤ 3)
    (high : target ≤ X.det.natAbs) :
    ∃ T : SetN 29, 26 ≤ T.card ∧ DoublePanel.Panel X T := by
  obtain ⟨Y,t,n,e,f,a⟩ := normalize_rank s
  obtain ⟨T,big,pl⟩ := Trine.panel t n (by rwa [e]) (by rwa [f])
  refine ⟨T,big,?_⟩
  intro i hi j hj ne
  rw [← a]
  exact pl i hi j hj ne

theorem extremal_panels {X : Sq 29} (s : Signs X) (r : Overlap.rank29 X ≤ 3)
    (high : 2^28 * 315 * 7^12 ≤ X.det.natAbs) :
    X.det.natAbs = 2^28 * 315 * 7^12 ∧ Overlap.rank29 X = 3 ∧
    (∃ T : SetN 29, 26 ≤ T.card ∧ DoublePanel.Panel X T) ∧
    (∃ T : SetN 29, 26 ≤ T.card ∧ DoublePanel.Panel Xᵀ T) := by
  have eq := le_antisymm (upper_three s r) high
  have nz : X.det ≠ 0 := by intro e;rw [e] at high;exact absurd high (by decide)
  refine ⟨eq,?_,panel_of_three s r high,panel_of_three (trans_sign s)
    (by rwa [← rank_transposed nz]) (by rwa [det_transpose])⟩
  by_contra h
  have d : (28:ℤ)^27 ∣ X.det^2 :=
    Overlap.gram_dvd (k:=27) (d:=28) (by change Overlap.rank29 X ≤ _;omega) (by decide)
  rw [← sq_abs,← Int.natCast_natAbs,eq] at d
  exact absurd d (by decide)

#check extremal_panels
#print axioms extremal_panels
#check three_sharp
#check at_least_four
#check four_sharp_if_covered
#print axioms three_sharp
#print axioms at_least_four
#print axioms four_sharp_if_covered
end Tetra
