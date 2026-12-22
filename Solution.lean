module
public import Std

/-! # Arithmetic certificates for odd maximal determinants

No assertion identifying a solver trace with all sign matrices is assumed here.
The determinant substitutions, combinatorial coverage and search remain external.
-/
namespace MaxDet
public section

/-- All ordered pairs of rows of the order-27 witness, packed low bit first. -/
def witness : List Nat :=
 [32761793, 117308358, 121044168, 131018192, 56513344, 89767424, 93810711,
  25133214, 47900699, 109012541, 60661869, 121889070, 91021427, 4668139,
  1486710, 4578653, 51109623, 67810269, 1668602, 17592207, 131372987,
  120654683, 97536764, 105907399, 57686453, 100277615, 65025630]

def weight (x : Nat) : Nat → Nat
 | 0 => 0
 | j+1 => x%2 + weight (x/2) j

def rowCheck (i : Nat) : Bool :=
 (List.range (i+1)).all fun j =>
   weight (Nat.xor (witness[i]?.getD 0) (witness[j]?.getD 0)) 27 ==
     if i == j then 0 else if (i+1)/7 == (j+1)/7 then 12 else 14

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem gramBits : witness.length = 27 ∧
    witness.all (fun x => x < 2^27) = true ∧
    (List.range 27).all rowCheck = true := by decide +kernel

/-- Scan all nonincreasing lists of positive parts. The accumulators
    are the normalized product and the corresponding rank-one correction. -/
def exhaust : Nat → Nat → Nat → Nat → Nat → Bool
 | 0, _, m, w, u => decide (4*m ≤ w+u)
 | j+1, cap, m, w, u =>
   ((List.range (min (j+1) cap)).all fun t =>
     let r := t+1
     let x := 6^t * (6+r)
     exhaust (j-t) r (m*x) (w*x + m*r*6^t) u)
termination_by j _ _ _ _ => j
decreasing_by omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 30000000 in
theorem partitions27 :
    exhaust 25 25 1 0 1036520917757853696000 = true ∧
    exhaust 27 27 1 0 41939062234274385100800 = true := by
  decide +kernel

/-- Normalized determinant of the four classes of sizes 6,7,7,7. -/
theorem block27 :
    6^23 * (4*12*13^3 - 6*13^3 - 3*7*12*13^2) = (546*6^11 : Nat)^2 ∧
    2^26*(546*6^11 : Nat) = 13293406466724593664 := by decide +kernel

/-- Scaled Schur ratio at the record and trace exclusion at eigenvalue 250/3. -/
theorem schur27 :
    125*16*(546*6^11 : Nat)^2 = 75712*1036520917757853696000 ∧
    250*(3*25*27-250)^24*27^2 < (546*6^11 : Nat)^2*4^26*3^25*24^24 := by
  decide +kernel

/-- With X = normalized determinant, the inward inequality is
    107*16*25*X' >= 127*16*25*X - 20*13589*U25. -/
theorem threeSteps (x y z w : Int)
    (h : 39238535862641309515776 ≤ x)
    (h1 : 127*400*x ≤ 107*400*y + 20*13589*1036520917757853696000)
    (h2 : 127*400*y ≤ 107*400*z + 20*13589*1036520917757853696000)
    (h3 : 127*400*z ≤ 107*400*w + 20*13589*1036520917757853696000) :
    41939062234274385100800 < w := by omega

/-- Propagate the largest-deletion test one level towards the root. -/
theorem propagate (d b e T r : Nat) (hb : b > 0) (pick : e*b ≤ d^2)
    (goal : T*d^r < e^(r+1)) : T*b^(r+1) < d^(r+2) := by
  have h := Nat.mul_lt_mul_of_pos_right goal (Nat.pow_pos (n:=r+1) hb)
  have t := Nat.pow_le_pow_left pick (r+1)
  rw [Nat.mul_pow, ← Nat.pow_mul] at t
  have k := Nat.lt_of_lt_of_le h t
  rw [show 2*(r+1) = (r+2)+r by omega, Nat.pow_add d (r+2) r] at k
  rw [Nat.mul_assoc, Nat.mul_comm (d^r), ← Nat.mul_assoc] at k
  exact Nat.lt_of_mul_lt_mul_right k

/-- Given the two single extensions, greedy deletion and the mixed minor
    give both the prefix screen and the threshold for the better profile. -/
theorem twoProfiles (T d b e f z : Nat) (hb : 0 < b)
    (p : e*b ≤ d^2) (q : f*b ≤ d^2) (h : T*d + z^2 < e*f) :
    T*b^2 < d^3 ∧ T*d < (max e f)^2 := by
  have he : T*d < e*f := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h
  constructor
  · have u := Nat.mul_lt_mul_of_pos_right he (Nat.pow_pos (n:=2) hb)
    have v := Nat.mul_le_mul p q
    have w : T*b^2*d < d^3*d := by grind
    exact Nat.lt_of_mul_lt_mul_right w
  · have z' := Nat.mul_le_mul (Nat.le_max_left e f) (Nat.le_max_right e f)
    rw [Nat.pow_two]
    exact Nat.lt_of_lt_of_le he z'

/-- The loss after fixing one off-diagonal entry of absolute value z. -/
theorem barbaLoss (n z : Int) (hn : 5 ≤ n) (hz : 3 ≤ z) :
    (n-z)*((n-1)*(n+z)+(n-2)*(n+z-2)) + 4*(3*n-4) ≤
    (2*n-1)*(n-1)^2 := by
  have u := Int.mul_nonneg (show 0 ≤ n-5 by omega) (show 0 ≤ z-3 by omega)
  have v : 0 ≤ 2*n*z + 4*n - 3*z - 5 := by grind
  have w := Int.mul_nonneg (show 0 ≤ z-3 by omega) v
  grind

theorem minor32 (x : Nat) (h : x ≤ 4) :
    32^13*x < 2^28*(320*7^12) := by omega

theorem sharp11 : 28*11^2*(114688-320^2) = (363*114688 : Nat) := by decide

/-- Finite integer sums, with all indices starting at zero. -/
@[expose] noncomputable def sumi (n : Nat) (f : Nat → Int) : Int :=
  Nat.rec (motive := fun _ => Int) 0 (fun i s => s + f i) n

private theorem sumZero (f : Nat → Int) : sumi 0 f = 0 := rfl
private theorem sumSucc (n : Nat) (f : Nat → Int) :
    sumi (n+1) f = sumi n f + f n := rfl

private theorem s_add (n : Nat) (f g : Nat → Int) :
    sumi n (fun i => f i + g i) = sumi n f + sumi n g := by
  induction n with
  | zero => simp [sumZero]
  | succ n ih => simp only [sumSucc, ih]; omega

private theorem s_left (n : Nat) (f : Nat → Int) (a : Int) :
    a * sumi n f = sumi n (fun i => a * f i) := by
  induction n with
  | zero => simp [sumZero]
  | succ n ih => simp only [sumSucc, Int.mul_add, ih]

private theorem s_right (n : Nat) (f : Nat → Int) (a : Int) :
    sumi n f * a = sumi n (fun i => f i * a) := by
  induction n with
  | zero => simp [sumZero]
  | succ n ih => simp only [sumSucc, Int.add_mul, ih]

private theorem s_swap (m n : Nat) (f : Nat → Nat → Int) :
    sumi m (fun i => sumi n (fun j => f i j)) =
    sumi n (fun j => sumi m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [sumZero]
    induction n with
    | zero => rfl
    | succ n ih => simp only [sumSucc, Int.add_zero]; exact ih
  | succ m ih => simp only [sumSucc, ih, s_add]

abbrev Mat := Nat → Nat → Int
@[expose] def trn (X : Mat) : Mat := fun i j => X j i
@[expose] noncomputable def mulM (n : Nat) (A B : Mat) : Mat := fun i j => sumi n (fun k => A i k * B k j)
@[expose] noncomputable def traceM (n : Nat) (A : Mat) := sumi n (fun i => A i i)
/-- powP n A r is A to the positive power r+1. -/
@[expose] noncomputable def powP (n : Nat) (A : Mat) (r : Nat) : Mat :=
  Nat.rec (motive := fun _ => Mat) A (fun _ B => mulM n B A) r

private theorem powSucc (n : Nat) (A : Mat) (r : Nat) :
    powP n A (r+1) = mulM n (powP n A r) A := rfl

private theorem assocM (n : Nat) (A B C : Mat) :
    mulM n (mulM n A B) C = mulM n A (mulM n B C) := by
  funext i j
  simp only [mulM, s_right, s_left, Int.mul_assoc]
  exact s_swap n n (fun k l => A i l * (B l k * C k j))

private theorem cyclicM (n : Nat) (A B : Mat) :
    traceM n (mulM n A B) = traceM n (mulM n B A) := by
  unfold traceM mulM
  rw [s_swap n n (fun i j => A i j * B j i)]
  simp only [Int.mul_comm]

private theorem transport (n r : Nat) (A B : Mat) :
    mulM n (powP n (mulM n A B) r) A =
    mulM n A (powP n (mulM n B A) r) := by
  induction r with
  | zero => exact assocM n A B A
  | succ r ih =>
    simp only [powSucc]
    rw [← assocM n _ A B, ih]
    simp only [assocM]

/-- The trace and every diagonal moment used in the two-sided test. -/
theorem dualMoments (n r : Nat) (X : Mat) :
    let G := mulM n X (trn X)
    let H := mulM n (trn X) X
    traceM n (powP n H (r+1)) = traceM n (powP n G (r+1)) ∧
    ∀ j, powP n H (r+1) j j =
      sumi n (fun u => sumi n (fun v => X u j * (powP n G r u v * X v j))) := by
  intro G H
  have eq : powP n H (r+1) = mulM n (trn X) (mulM n (powP n G r) X) := by
    unfold G H
    rw [powSucc, ← assocM n _ (trn X) X, transport, assocM]
  rw [eq]
  constructor
  · rw [cyclicM, assocM]
    rfl
  · intro j
    simp only [mulM, trn, s_left]

/-- Quadratic form on the initial n coordinates. -/
@[expose] noncomputable def quad (n : Nat) (A : Mat) (x : Nat → Int) : Int :=
  sumi n (fun u => sumi n (fun v => x u * (A u v * x v)))

private theorem sum_congr (n : Nat) {f g : Nat → Int}
    (h : ∀ i, i < n → f i = g i) : sumi n f = sumi n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumSucc]
    rw [ih (fun i hi => h i (by omega)), h n (by omega)]

private theorem sum_const (n : Nat) (q : Int) :
    sumi n (fun _ => q) = n * q := by
  induction n with
  | zero => simp [sumZero]
  | succ n ih => simp [sumSucc, ih, Int.add_mul]

private theorem sum_diag (n i : Nat) (f : Nat → Int) :
    sumi n (fun k => if i = k then f k else 0) =
    if i < n then f i else 0 := by
  induction n with
  | zero => simp [sumZero]
  | succ n ih =>
    simp only [sumSucc, ih]
    split <;> split <;> split <;> first | omega | subst_vars; simp

private theorem sum_nonneg (n : Nat) (f : Nat → Int) (h : ∀ i, i < n → 0 ≤ f i) :
    0 ≤ sumi n f := by
  induction n with
  | zero => exact Int.le_refl _
  | succ n ih =>
    exact Int.add_nonneg (ih fun i hi => h i (by omega)) (h n (by omega))

private theorem term_le_sum (n i : Nat) (f : Nat → Int) (h : ∀ k, k < n → 0 ≤ f k)
    (hi : i < n) : f i ≤ sumi n f := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [sumSucc]
    by_cases e : i = n
    · have := sum_nonneg n f (fun k hk => h k (by omega))
      subst i
      omega
    · have := ih (fun k hk => h k (by omega)) (by omega)
      have := h n (by omega)
      omega

private theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have e : 0 ≤ -x := by omega
    have := Int.mul_nonneg e e
    grind

private theorem diag_left (A B : Mat) (n : Nat) (q : Int)
    (ha : ∀ i j, i < n → j < n → A i j = if i = j then q else 0)
    (i j : Nat) (hi : i < n) : mulM n A B i j = q * B i j := by
  unfold mulM
  have e := sum_diag n i (fun k => q * B k j)
  rw [ite_eq_left hi] at e
  refine Eq.trans ?_ e
  apply sum_congr
  intro k hk
  rw [ha i k hi hk]
  split <;> simp

/-- An integer scaled inverse of the row Gram forces every column to
have quadratic value q. The proof uses the squared length of each row of
Xᵀ K X and the trace. It assumes no diagonalization or field operations. -/
theorem columnNorm (n : Nat) (X K : Mat) (q : Int)
    (symm : ∀ i j, K i j = K j i)
    (hi : ∀ i j, i < n → j < n →
      mulM n K (mulM n X (trn X)) i j = if i = j then q else 0) :
    ∀ j, j < n → quad n K (fun i => X i j) = q := by
  let B := mulM n K X
  let L := mulM n (trn X) B
  let A := mulM n K (mulM n X (trn X))
  have tr : traceM n L = n * q := by
    unfold L B
    rw [cyclicM, assocM, ← sum_const]
    apply sum_congr
    intro i h
    rw [hi i i h h, ite_eq_left rfl]
  have s : ∀ i j, L i j = L j i := by
    intro i j
    unfold L B
    simp only [mulM, trn, s_left]
    rw [s_swap n n (fun u v => X u i * (K u v * X v j))]
    apply sum_congr
    intro u _
    apply sum_congr
    intro v _
    rw [symm v u]
    simp only [Int.mul_comm, Int.mul_left_comm]
  have sq : mulM n L L = mulM n (trn X) (mulM n A B) := by
    unfold L B A
    simp only [assocM]
  have bound (i : Nat) (hj : i < n) : L i i * L i i ≤ q * L i i := by
    have eq : mulM n L L i i = q * L i i := by
      rw [sq]
      change sumi n (fun u => X u i * mulM n A B u i) =
        q * sumi n (fun u => X u i * B u i)
      rw [s_left]
      apply sum_congr
      intro u hu
      rw [diag_left A B n q hi u i hu]
      exact Int.mul_left_comm _ _ _
    rw [← eq]
    apply term_le_sum n i (fun k => L i k * L k i) _ hj
    intro k _
    rw [s k i]
    exact sq_nonneg _
  intro j hj
  let D := fun i => q * q + (-q) * L i i
  have lo (i : Nat) (h : i < n) : (L i i - q) * (L i i - q) ≤ D i := by
    have := bound i h
    unfold D
    grind
  have nonneg : ∀ i, i < n → 0 ≤ D i := fun i h =>
    Int.le_trans (sq_nonneg _) (lo i h)
  have total : sumi n D = 0 := by
    unfold D
    rw [s_add, sum_const, ← s_left]
    unfold traceM at tr
    rw [tr]
    grind
  have le := Int.le_trans (lo j hj) (term_le_sum n j D nonneg hj)
  have e : L j j = q := by
    have z := sq_nonneg (L j j - q)
    have p : (L j j - q) * (L j j - q) = 0 := by omega
    rcases Int.mul_eq_zero.mp p with a | a <;> omega
  unfold L B at e
  simp only [mulM, trn, s_left] at e
  exact e

/-- Simultaneous separation test. A sign factor must supply one sign
column at each index that satisfies the inverse norm and *all* the
specified moments of the opposite Gram at that same index. -/
theorem columnMoments (n : Nat) (X K : Mat) (q : Int)
    (sign : ∀ i j, i < n → j < n → X i j = 1 ∨ X i j = -1)
    (symm : ∀ i j, K i j = K j i)
    (hi : ∀ i j, i < n → j < n →
      mulM n K (mulM n X (trn X)) i j = if i = j then q else 0) :
    let G := mulM n X (trn X)
    let H := mulM n (trn X) X
    (∀ r, traceM n (powP n H (r+1)) = traceM n (powP n G (r+1))) ∧
    ∀ j, j < n → ∃ x : Nat → Int,
      (∀ i, i < n → x i = 1 ∨ x i = -1) ∧ quad n K x = q ∧
      ∀ r, powP n H (r+1) j j = quad n (powP n G r) x := by
  intro G H
  refine ⟨fun r => (dualMoments n r X).1, ?_⟩
  intro j hj
  exact ⟨fun i => X i j, fun i h => sign i j h hj, columnNorm n X K q symm hi j hj,
    fun r => (dualMoments n r X).2 j⟩

/-- Exact quadratic for the two-profile test at order 29.
Here z0 is the sorted mixed minor, h is an integral inner-product loss
in the profile digits, and t changes the mutual entry by 4t. -/
theorem jointLoss (d e f z0 z D0 D h t : Int) (hd : d ≠ 0)
    (initial : d * D0 = e * f - z0 * z0)
    (paired : d * D = e * f - z * z)
    (change : 7 * z = 7 * z0 + d * (7 * t + h)) :
    49 * D = 49 * D0 - (14 * z0 + d * h) * h -
      (98 * z0 + 14 * d * h) * t - 49 * d * t * t := by
  have zz := congrArg (fun u : Int => u * u) change
  have key : d * (49 * D - (49 * D0 - (14 * z0 + d * h) * h -
      (98 * z0 + 14 * d * h) * t - 49 * d * t * t)) = 0 := by
    grind
  rcases Int.mul_eq_zero.mp key with bad | ok
  · exact False.elim (hd bad)
  · omega

end
end MaxDet
