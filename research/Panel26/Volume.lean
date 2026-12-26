import Panel26.Basic
import Order29.Panel.Bound

/-!
# Reducing the last three rows to an integral volume

Choose null vectors p,q,r of the panel. Replace the last three rows of
the completed matrix by these vectors. Two block triangular determinants
then give an identity involving the squared projected volume.
-/
namespace Panel26
open Exact Matrix
variable {X : Sq 29} {T : SetN 29} {i j k : I}

def minor (p q y z : Row) : ℤ :=
  (y ⬝ᵥ p)*(z ⬝ᵥ q) - (y ⬝ᵥ q)*(z ⬝ᵥ p)

def triple (p q r x y z : Row) : ℤ :=
  minor p q y z * (x ⬝ᵥ r) + minor p q z x * (y ⬝ᵥ r) + minor p q x y * (z ⬝ᵥ r)

def Null (X : Sq 29) (T : SetN 29) (v : Row) := ∀ i ∈ T, X i ⬝ᵥ v = 0

structure Missing (T : SetN 29) (i j k : I) : Prop where
  ij : i ≠ j
  ik : i ≠ k
  jk : j ≠ k
  complement : Tᶜ = {i,j,k}

theorem missing (size : T.card = 26) : ∃ i j k, Missing T i j k := by
  have a : Tᶜ.card = 3 := by rw [Finset.card_compl,Fintype.card_fin,size]
  obtain ⟨i,j,k,ij,ik,jk,eq⟩ := Finset.card_eq_three.mp a
  exact ⟨i,j,k,ij,ik,jk,eq⟩

theorem panel_volume (s : Signs X) (nz : X.det ≠ 0) (size : T.card = 26)
    (pl : Flat.Plain (gram X) T 1) : vol (gram X) T = 54*28^25 := by
  have absPl : DoublePanel.Panel X T := by
    intro i hi j hj ne
    rw [pl i hi j hj ne,abs_one]
  obtain ⟨Y,sy,_,_,c,flat⟩ := DoublePanel.prepare s nz absPl
  have e := Flat.exact_volume c flat (by decide)
  have same : vol (gram X) T = vol (gram Y) T := by
    unfold vol
    congr 1
    ext i j
    simp only [Matrix.submatrix_apply,ix]
    by_cases h : i.val=j.val
    · rw [h,gram_diag s,gram_diag sy]
    rw [pl _ i.property _ j.property h,flat _ i.property _ j.property h]
  rw [same]
  rw [size] at e
  norm_num [Flat.P,Flat.B] at e ⊢
  omega

namespace Missing

theorem apart (m : Missing T i j k) {a} (ha : a ∈ T) : a ≠ i ∧ a ≠ j ∧ a ≠ k := by
  have n : a ∉ Tᶜ := by simp [ha]
  simpa [m.complement] using n

theorem corner (m : Missing T i j k) (B : Sq 29)
    (z : ∀ u ∈ T, B u i = 0 ∧ B u j = 0 ∧ B u k = 0) :
    B.det = vol B T *
      ((B j i*B k j - B j j*B k i)*B i k +
       (B k i*B i j - B k j*B i i)*B j k +
       (B i i*B j j - B i j*B j i)*B k k) := by
  let g : Fin 3 → I := ![i,j,k]
  have covers (u : I) : (∃ a, g a = u) ↔ u ∈ Tᶜ := by
    rw [m.complement]
    simp [Fin.exists_fin_succ,g,eq_comm]
  have fresh (a) : g a ∉ T := Finset.mem_compl.mp ((covers _).mp ⟨a,rfl⟩)
  have inj : Function.Injective g := by
    intro a b
    fin_cases a <;> fin_cases b <;> simp [g,m.ij,m.ik,m.jk,Ne.symm m.ij,Ne.symm m.ik,Ne.symm m.jk]
  have eq := fringe_eq B T Finset.univ g fresh inj (fun a => by
    rw [covers,Finset.mem_compl]; exact iff_of_true (Finset.mem_univ _) (em _))
  have block : B.submatrix (Sum.elim (ix (s:=T)) g) (Sum.elim (ix (s:=T)) g) =
      Matrix.fromBlocks (B.submatrix ix ix) 0 (B.submatrix g (ix (s:=T))) (B.submatrix g g) := by
    ext a b
    cases a with
    | inl u =>
      cases b with
      | inl => rfl
      | inr v =>
        fin_cases v
        · exact (z u u.property).1
        · exact (z u u.property).2.1
        · exact (z u u.property).2.2
    | inr => cases b <;> rfl
  rw [fringe,vol_all] at eq
  rw [← eq,block,Matrix.det_fromBlocks_zero₁₂,Matrix.det_fin_three]
  congr 1
  simp [g]
  ring

def replace (X : Sq 29) (i j k : I) (p q r : Row) : Sq 29 :=
  Matrix.of fun a b => if a=i then p b else if a=j then q b else if a=k then r b else X a b

theorem same (m : Missing T i j k) (p q r : Row) (a) (ha : a ∈ T) :
    replace X i j k p q r a = X a := by
  obtain ⟨u,v,w⟩ := m.apart ha
  funext b
  simp [replace,u,v,w]

theorem evaluate (m : Missing T i j k) (p q r : Row)
    (hp : Null X T p) (hq : Null X T q) (hr : Null X T r) (Y : Sq 29)
    (eq : ∀ a ∈ T, Y a = X a) :
    Y.det * (replace X i j k p q r).det =
      vol (gram X) T * triple p q r (Y i) (Y j) (Y k) := by
  let W := replace X i j k p q r
  have ei (a) : (Y * Wᵀ) a i = Y a ⬝ᵥ p := by
    simp [Matrix.mul_apply,W,replace,dotProduct]
  have ej (a) : (Y * Wᵀ) a j = Y a ⬝ᵥ q := by
    simp [Matrix.mul_apply,W,replace,dotProduct,Ne.symm m.ij]
  have ek (a) : (Y * Wᵀ) a k = Y a ⬝ᵥ r := by
    simp [Matrix.mul_apply,W,replace,dotProduct,Ne.symm m.ik,Ne.symm m.jk]
  have z (u) (hu : u ∈ T) : (Y * Wᵀ) u i = 0 ∧ (Y * Wᵀ) u j = 0 ∧ (Y * Wᵀ) u k = 0 := by
    rw [ei,ej,ek,eq u hu]
    exact ⟨hp u hu,hq u hu,hr u hu⟩
  have e : vol (Y * Wᵀ) T = vol (gram X) T := by
    unfold vol
    congr 1
    ext u v
    have sw : W v.val = X v.val := m.same _ _ _ _ v.property
    simp only [submatrix_apply,ix,Matrix.mul_apply,transpose_apply,
      gram,eq _ u.property,sw]
  have h := m.corner _ z
  simp only [det_mul,det_transpose,e,ei,ej,ek] at h
  exact h

theorem identity (m : Missing T i j k) (p q r : Row)
    (hp : Null X T p) (hq : Null X T q) (hr : Null X T r) (nz : X.det ≠ 0) :
    X.det^2 * triple p q r p q r = vol (gram X) T * triple p q r (X i) (X j) (X k)^2 := by
  let W := replace X i j k p q r
  have wi : W i = p := by funext b;simp [W,replace]
  have wj : W j = q := by funext b;simp [W,replace,Ne.symm m.ij]
  have wk : W k = r := by funext b;simp [W,replace,Ne.symm m.ik,Ne.symm m.jk]
  have a := m.evaluate p q r hp hq hr X (fun _ _ => rfl)
  have b := m.evaluate p q r hp hq hr W (m.same _ _ _)
  rw [wi,wj,wk] at b
  apply mul_left_cancel₀ (vol_pos (gram_pd X nz) T).ne'
  calc
    _ = X.det^2 * (vol (gram X) T * triple p q r p q r) := by ring
    _ = (X.det * (replace X i j k p q r).det)^2 := by rw [← b];unfold W;ring
    _ = _ := by rw [a];ring

end Missing
end Panel26
