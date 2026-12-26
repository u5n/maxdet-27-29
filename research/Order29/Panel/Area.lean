import Order29.Panel.Data

/-!
# Evaluating the last two rows by an area

For two integral null vectors q and r, replace the two missing rows with
these vectors to make W. The matrices XWᵀ and WWᵀ have zero upper right
block in the same ordering. Eliminating det W gives an integer identity.
-/
namespace Exact.DoublePanel
open Matrix hiding col
variable {X : Sq 29} {T : SetN 29} {i j k l : I}

def dot (x y : V) := ∑ u, x u * y u

def area (q r x y : V) := dot x q * dot y r - dot x r * dot y q

def volume (q r : V) := dot q q * dot r r - dot q r ^ 2

def Null (X : Sq 29) (T : SetN 29) (q : V) := ∀ i ∈ T, dot (X i) q = 0

def Box (q r : V) (m : ℤ) :=
  ∀ x y : V, (∀ i, PM (x i)) → (∀ i, PM (y i)) → |area q r x y| ≤ m

theorem dot_swap (x y : V) : dot x y = dot y x := by simp only [dot,mul_comm]

structure Missing (T : SetN 29) (i j : I) : Prop where
  ne : i ≠ j
  left : i ∉ T
  right : j ∉ T
  all : insert i (insert j T) = Finset.univ

theorem Data.missing (h : Data X T) : ∃ i j, Missing T i j := by
  obtain ⟨i,j,e,u,v,all⟩ := last_two (s:=T) (by rw [h.size])
  exact ⟨i,j,⟨e,u,v,all⟩⟩

theorem Missing.corner (m : Missing T i j) (B : Sq 29)
    (zero : ∀ l ∈ T, B l i = 0 ∧ B l j = 0) :
    B.det = vol B T * (B i i * B j j - B i j * B j i) := by
  let g := duo i j
  have e : B.submatrix (Sum.elim (ix (s:=T)) g) (Sum.elim (ix (s:=T)) g) =
      Matrix.fromBlocks (B.submatrix ix ix) 0 (B.submatrix g (ix (s:=T))) (B.submatrix g g) := by
    ext a b
    cases a with
    | inl u =>
      cases b with
      | inl => rfl
      | inr v =>
        fin_cases v
        · exact (zero u u.property).1
        · exact (zero u u.property).2
    | inr => cases b <;> rfl
  have h := double_eq B T m.left m.right m.ne
  rw [m.all,vol_all,fringe] at h
  change (B.submatrix (Sum.elim (ix (s:=T)) g) (Sum.elim (ix (s:=T)) g)).det = B.det at h
  rw [← h,e,Matrix.det_fromBlocks_zero₁₂,Matrix.det_fin_two]
  rfl

def replace (X : Sq 29) (i j : I) (q r : V) : Sq 29 :=
  Matrix.of fun a b => if a=i then q b else if a=j then r b else X a b

theorem Missing.evaluate (m : Missing T i j) (q r : V)
    (hq : Null X T q) (hr : Null X T r) (Y : Sq 29)
    (same : ∀ a ∈ T, ∀ b, Y a b = X a b) :
    Y.det * (replace X i j q r).det = vol (gram X) T * area q r (Y i) (Y j) := by
  let W := replace X i j q r
  have ei (a) : (Y * Wᵀ) a i = dot (Y a) q := by
    simp [Matrix.mul_apply,W,replace,dot]
  have ej (a) : (Y * Wᵀ) a j = dot (Y a) r := by
    simp [Matrix.mul_apply,W,replace,dot,Ne.symm m.ne]
  have sw (a) (ha : a ∈ T) (b : I) : W a b = X a b := by
    have u : a ≠ i := fun e => m.left (e ▸ ha)
    have v : a ≠ j := fun e => m.right (e ▸ ha)
    simp [W,replace,u,v]
  have z (l) (hl : l ∈ T) : (Y * Wᵀ) l i = 0 ∧ (Y * Wᵀ) l j = 0 := by
    rw [ei,ej,show Y l = X l from funext (same l hl)]
    exact ⟨hq l hl,hr l hl⟩
  have eq : vol (Y * Wᵀ) T = vol (gram X) T := by
    unfold vol
    congr 1
    ext u v
    simp only [submatrix_apply,ix,Matrix.mul_apply,transpose_apply,
      gram,same _ u.property,sw _ v.property]
  have h := m.corner _ z
  rw [det_mul,det_transpose,eq,ei,ej,ei,ej] at h
  exact h

theorem Missing.identity (m : Missing T i j) (q r : V)
    (hq : Null X T q) (hr : Null X T r) (nz : X.det ≠ 0) :
    X.det^2 * volume q r = vol (gram X) T * area q r (X i) (X j) ^ 2 := by
  let W := replace X i j q r
  have same (a) (ha : a ∈ T) (b : I) : W a b = X a b := by
    have u : a ≠ i := fun e => m.left (e ▸ ha)
    have v : a ≠ j := fun e => m.right (e ▸ ha)
    simp [W,replace,u,v]
  have wi : W i = q := by funext b;simp [W,replace]
  have wj : W j = r := by funext b;simp [W,replace,Ne.symm m.ne]
  have v : area q r (W i) (W j) = volume q r := by
    rw [wi,wj,area,volume,dot_swap r q,sq]
  have a := m.evaluate q r hq hr X (fun _ _ _ => rfl)
  have b := m.evaluate q r hq hr W same
  rw [v] at b
  apply mul_left_cancel₀ (vol_pos (gram_pd X nz) T).ne'
  calc
    _ = X.det^2 * (vol (gram X) T * volume q r) := by ring
    _ = (X.det * (replace X i j q r).det)^2 := by rw [← b]; unfold W;ring
    _ = _ := by rw [a];ring

theorem Data.volume (h : Data X T) (c : Candidate (gram X) X.det.natAbs) :
    vol (gram X) T = 55*28^26 := by
  have e := Flat.exact_volume c h.plain (by decide)
  rw [h.size] at e
  norm_num [Flat.P,Flat.B] at e ⊢
  omega

theorem Data.cap (h : Data X T) (c : Candidate (gram X) X.det.natAbs)
    (q r : V) (v m : ℤ)
    (hq : Null X T q) (hr : Null X T r) (vol : DoublePanel.volume q r = v)
    (box : Box q r m) (hv : 0 < v)
    (test : 55*28^26*m^2 ≤ (2^28 * (315*7^12))^2 * v) :
    X.det.natAbs ≤ 2^28 * (315*7^12) := by
  obtain ⟨i,j,miss⟩ := h.missing
  have e := miss.identity q r hq hr h.nz
  rw [vol,h.volume c] at e
  have high := pow_le_pow_left₀ (abs_nonneg _) (box _ _ (h.signs i) (h.signs j)) 2
  rw [sq_abs] at high
  have bound : X.det^2 ≤ (2^28 * (315*7^12):ℤ)^2 := by
    apply le_of_mul_le_mul_right _ hv
    rw [e]
    exact (mul_le_mul_of_nonneg_left high (by decide : (0:ℤ) ≤ 55*28^26)).trans test
  have result : |X.det| ≤ (2^28 * (315*7^12):ℤ) := by
    by_contra! bad
    have strict := pow_lt_pow_left₀ bad (by decide : (0:ℤ) ≤ 2^28*(315*7^12)) (by decide : 2 ≠ 0)
    rw [sq_abs] at strict
    exact strict.not_ge bound
  rw [← Int.natCast_natAbs] at result
  exact_mod_cast result

end Exact.DoublePanel
