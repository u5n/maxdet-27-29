import Order27.ThreeRat
import Order27.Coordinates

/-! # Elementary invariance under a change of orthogonal basis

A weighted coordinate system is changed in two coordinates at a time.
Each step makes one specified row vanish in one more coordinate while
preserving every Gram entry and the total local residue. Positivity
keeps the denominators nonzero.
-/
namespace Order27.Three

variable {ι κ : Type} [DecidableEq ι] [DecidableEq κ] [Fintype κ]

def Rows (d : ι → ℚ) (w : κ → ℚ) (X : ι → κ → ℚ) :=
  ∀ i j, ∑ k, w k * X i k * X j k = if i = j then d i else 0

def replace (p q : κ) (a b : ℚ) (f : κ → ℚ) (k : κ) :=
  if k = p then a else if k = q then b else f k

theorem sum_change {α : Type} [AddCommMonoid α] {f g : κ → α}
    {p q : κ} (ne : p ≠ q) (same : ∀ k, k ≠ p → k ≠ q → f k = g k)
    (pair : f p + f q = g p + g q) : ∑ k, f k = ∑ k, g k := by
  let s := (Finset.univ : Finset κ).erase p
  have hq : q ∈ s := Finset.mem_erase.mpr ⟨ne.symm,Finset.mem_univ _⟩
  have eq : ∑ k ∈ s.erase q, f k = ∑ k ∈ s.erase q, g k := by
    apply Finset.sum_congr rfl
    intro k hk
    have e := Finset.mem_erase.mp hk
    exact same _ (Finset.mem_erase.mp e.2).1 e.1
  rw [← Finset.add_sum_erase _ f (Finset.mem_univ p),
    ← Finset.add_sum_erase _ g (Finset.mem_univ p),
    ← Finset.add_sum_erase _ f hq, ← Finset.add_sum_erase _ g hq,
    ← add_assoc, ← add_assoc, pair, eq]

theorem pivot_identity (a b u v t x y z w : ℚ) (eq : t = a*u^2+b*v^2) (nz : t ≠ 0) :
    t * ((a*u*x+b*v*y)/t) * ((a*u*z+b*v*w)/t) +
      a*b*t * ((u*y-v*x)/t) * ((u*w-v*z)/t) = a*x*z+b*y*w := by
  field_simp
  rw [eq]
  ring

theorem pivot_mark {a b u v t : ℚ} (ha : 0 < a) (hb : 0 < b)
    (hu : u ≠ 0) (hv : v ≠ 0) (eq : t = a*u^2+b*v^2) :
    mark a + mark b = mark t + mark (a*b*t) := by
  have ax := mul_pos ha (sq_pos_of_ne_zero hu)
  have by' := mul_pos hb (sq_pos_of_ne_zero hv)
  have pos : 0 < t := eq.symm ▸ add_pos ax by'
  have r := binary ax by'
  rw [← eq,Three.mul_sq ha hu,Three.mul_sq hb hv,
    show a*u^2*(b*v^2)*t = a*b*t*(u*v)^2 by ring,
    Three.mul_sq (mul_pos (mul_pos ha hb) pos) (mul_ne_zero hu hv)] at r
  exact r

variable {d : ι → ℚ} {w : κ → ℚ} {X : ι → κ → ℚ} {i : ι} {p q : κ}

theorem eliminate (h : Rows d w X) (pw : ∀ j, 0 < w j) (ne : p ≠ q)
    (hp : X i p ≠ 0) (hq : X i q ≠ 0) :
    ∃ (w' : κ → ℚ) (Y : ι → κ → ℚ),
      (∀ j, 0 < w' j) ∧ Rows d w' Y ∧ Y i p ≠ 0 ∧ Y i q = 0 ∧
      (∀ k, k ≠ p → k ≠ q → Y i k = X i k) ∧
      (∑ j, mark (w j)) = ∑ j, mark (w' j) := by
  let a := w p
  let b := w q
  let u := X i p
  let v := X i q
  let t := a*u^2+b*v^2
  have pos : 0 < t := add_pos (mul_pos (pw p) (sq_pos_of_ne_zero hp))
    (mul_pos (pw q) (sq_pos_of_ne_zero hq))
  let w' := replace p q t (a*b*t) w
  let Y (j : ι) := replace p q ((a*u*X j p + b*v*X j q)/t)
    ((u*X j q - v*X j p)/t) (X j)
  refine ⟨w',Y,?_,?_,?_,?_,?_,?_⟩
  · intro j
    unfold w' replace
    split
    · exact pos
    split
    · exact mul_pos (mul_pos (pw p) (pw q)) pos
    · exact pw j
  · intro r s
    rw [← h r s]
    apply sum_change ne
    · intro k kp kq
      simp [Y,w',replace,kp,kq]
    · simp only [Y,w',replace,ite_eq_right ne.symm]
      exact pivot_identity a b u v t _ _ _ _ rfl pos.ne'
  · have num : a*u*X i p + b*v*X i q = t := by unfold t u v; ring
    simp [Y,replace,num,pos.ne']
  · simp [Y,replace,ne.symm,u,v,mul_comm]
  · intro k kp kq
    simp [Y,replace,kp,kq]
  · apply sum_change ne
    · intro k kp kq
      simp [w',replace,kp,kq]
    · simp only [w',replace,ite_eq_right ne.symm]
      exact pivot_mark (pw p) (pw q) hp hq rfl

theorem concentrate (h : Rows d w X) (pw : ∀ j, 0 < w j) (hp : X i p ≠ 0)
    (s : Finset κ) (miss : p ∉ s) :
    ∃ (w' : κ → ℚ) (Y : ι → κ → ℚ),
      (∀ j, 0 < w' j) ∧ Rows d w' Y ∧ Y i p ≠ 0 ∧
      (∀ k ∈ s, Y i k = 0) ∧ (∑ j, mark (w j)) = ∑ j, mark (w' j) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨w,X,pw,h,hp,by simp,rfl⟩
  | @insert q s hq ih =>
    have away : p ∉ s := fun e => miss (Finset.mem_insert_of_mem e)
    have ne : p ≠ q := by rintro rfl; exact miss (Finset.mem_insert_self _ _)
    obtain ⟨u,Z,pu,r,nz,zero,sg⟩ := ih away
    by_cases val : Z i q = 0
    · refine ⟨u,Z,pu,r,nz,?_,sg⟩
      intro k hk
      rcases Finset.mem_insert.mp hk with e|e
      · exact e.symm ▸ val
      · exact zero k e
    obtain ⟨u',Z',pu',r',nz',killed,same,total⟩ := eliminate r pu ne nz val
    refine ⟨u',Z',pu',r',nz',?_,sg.trans total⟩
    intro k hk
    rcases Finset.mem_insert.mp hk with e|e
    · exact e.symm ▸ killed
    · have kp : k ≠ p := by rintro rfl; exact away e
      have kq : k ≠ q := by rintro rfl; exact hq e
      exact (same _ kp kq).trans (zero _ e)

end Order27.Three
