import Closure.Certificate

/-! A column obstruction independent of the choice of partner.
The first form selects possible normalized columns.  The second form has
one residue on that level set, incompatible with the required trace. -/
namespace Exact.Quadratic
open Matrix
variable {n m k : ℕ} {G H K : Sq n} {b d z : ℤ}

def agree : List ℕ → Kernel → Lin → ℤ → Kernel → Lin → ℤ → ℤ → Bool
  | [], _, _, x, _, _, y, p => decide (x ≠ 0) || decide (p ∣ y)
  | c::cs, a, u, x, f, w, y, p =>
    (digits c).all fun t =>
      agree cs (shrink a) (shift a u t) (x - t * (u 0 + a 0 0 * t))
        (shrink f) (shift f w t) (y - t * (w 0 + f 0 0 * t)) p

theorem agree_sound {cs : List ℕ} {a f : Kernel} {u w : Lin} {x y p : ℤ}
    (h : agree cs a u x f w y p = true) (v : Fin cs.length → ℤ)
    (box : ∀ i, v i ∈ digits cs[i]) (hx : score a u v = x) :
    p ∣ y - score f w v := by
  induction cs generalizing a f u w x y with
  | nil => simp [score] at hx ⊢; simpa [agree,← hx] using h
  | cons c cs ih =>
    rw [agree] at h
    have tail (i : Fin cs.length) : v i.succ ∈ digits cs[i] := box i.succ
    rw [score_step] at hx ⊢
    rw [← sub_sub]
    exact ih (List.all_eq_true.mp h _ (box 0)) (fun i => v i.succ) tail (by omega)

def obstructs (G K : Sq n) (k : ℕ) (b d z : ℤ) : Prop :=
  (¬ d ∣ (n:ℤ)*z - ((G^3).trace + b*(G^2).trace)) ∧
  ∀ v : Fin n → ℤ, (∀ i, PM (v i)) → form K v = 4*(k:ℤ)^2 →
    d ∣ z - form (Input.poly G b) v

theorem form_linear (G : Sq n) (b : ℤ) (v : Fin n → ℤ) :
    form (Input.poly G b) v = form (G^2) v + b*form G v := by
  simp only [Input.poly,form,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
    add_mul,mul_add,Finset.sum_add_distrib,mul_assoc,← Finset.mul_sum]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro _ _
  ring

theorem obstructs.no (e : obstructs G K k b d z) (H : Sq n) : ¬ Passed G H K k := by
  rintro ⟨h₂,h₃,_,cols⟩
  apply e.1
  rw [← h₂,← h₃]
  have each (i : Fin n) : d ∣ z - ((H^3) i i + b*(H^2) i i) := by
    obtain ⟨v,sg,f,_,r,s,_⟩ := cols i
    rw [← s,← r,← form_linear]
    exact e.2 v sg f
  have h := Finset.dvd_sum (s:=Finset.univ) (fun i _ => each i)
  simpa [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,Matrix.trace] using h

structure Duo where
  t : Input
  inv : Coeff
  correction : Vec
  mult : ℤ
  modulus : ℤ
  residue : ℤ

namespace Duo
def cell (q : Duo) (i j : ℕ) : ℤ := get (q.inv[i]?.getD []) j
def entry (q : Duo) (i j : ℕ) :=
  q.cell (q.t.idx i) (q.t.idx j) + if i = j then get q.correction i else 0
def key (q : Duo) (n : ℕ) : Sq n := Matrix.of fun i j => q.entry i.val j.val
def inverse (q : Duo) (n k : ℕ) : Bool :=
  (List.range n).all fun i => (List.range n).all fun j => decide
    (total (fun h => q.t.rawAt i h * q.entry h j) n = if i=j then 4*(k:ℤ)^2 else 0)
def mismatch (q : Duo) (n : ℕ) : Bool :=
  let tr := total (fun i => total (fun j => q.t.model i j * q.t.rawAt j i) n) n
  decide (¬ q.modulus ∣ (n:ℤ)*q.residue - tr)
def columns (q : Duo) (n k : ℕ) : Bool :=
  agree q.t.sizes q.cell (fun _ => 0) (4*(k:ℤ)^2 - total (get q.correction) n)
    q.t.cellAt (fun _ => 0) (q.residue - total (get q.t.offset) n) q.modulus
def ok (q : Duo) (n k : ℕ) :=
  q.t.triangle n k && q.t.entries n q.mult && q.t.boxes n &&
    q.inverse n k && q.mismatch n && q.columns n k

variable {q : Duo}

theorem product (h : q.inverse n k = true) : Product (q.t.A n) (q.key n) k := by
  simp only [inverse,List.all_eq_true,List.mem_range,decide_eq_true_eq,total_fin] at h
  unfold Product
  ext i j
  rw [Matrix.mul_apply, Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
  have e := h i.val i.isLt j.val j.isLt
  simp only [Fin.val_inj,mul_ite,mul_one,mul_zero] at e ⊢
  exact e

theorem mismatch_sound (h : q.mismatch n = true) (e : q.t.entries n q.mult = true) :
    ¬ q.modulus ∣ (n:ℤ)*q.residue -
      (((q.t.A n)^3).trace + q.mult*((q.t.A n)^2).trace) := by
  have tr : (Input.poly (q.t.A n) q.mult * q.t.A n).trace =
      ((q.t.A n)^3).trace + q.mult*((q.t.A n)^2).trace := by
    rw [Input.poly,Matrix.add_mul,Matrix.smul_mul,← pow_succ,← sq,
      Matrix.trace_add,Matrix.trace_smul,smul_eq_mul]
  rw [← tr]
  simp only [mismatch,decide_eq_true_eq,total_fin] at h
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,(Input.expand_model e).2]
  exact h

theorem columns_sound (c : q.columns n k = true) (e : q.t.entries n q.mult = true)
    (bc : q.t.boxes n = true) (v : Fin n → ℤ) (sg : ∀ i, PM (v i))
    (nm : form (q.key n) v = 4*(k:ℤ)^2) :
    q.modulus ∣ q.residue - form (Input.poly (q.t.A n) q.mult) v := by
  have step (i j : Fin n) : Input.poly (q.t.A n) q.mult i j =
      q.t.cellAt (q.t.f i).val (q.t.f j).val + if i = j then get q.t.offset i.val else 0 := by
    simp only [(Input.expand_model e).2,Input.model,Fin.val_inj]
    rfl
  have step' (i j : Fin n) : q.key n i j =
      q.cell (q.t.f i).val (q.t.f j).val + if i = j then get q.correction i.val else 0 := by
    simp only [key,Matrix.of_apply,entry,Fin.val_inj]
    rfl
  have per (a : Fin q.t.sizes.length) : amount (n:=n) q.t.f a = q.t.sizes[a] := by
    have p := (List.all_eq_true.mp bc) a (List.mem_finRange _)
    rw [decide_eq_true_eq,Input.count_fin] at p
    simp only [amount,← Fin.val_inj]
    exact p
  have range (a : Fin q.t.sizes.length) : sumPart q.t.f v a ∈ digits q.t.sizes[a] :=
    per a ▸ sumPart_box q.t.f sg a
  rw [decompose q.t.f sg q.cell (fun i => get q.correction i.val) _ step'] at nm
  rw [decompose q.t.f sg q.t.cellAt (fun i => get q.t.offset i.val) _ step,
      add_comm,← sub_sub]
  unfold columns at c
  rw [total_fin,total_fin] at c
  exact agree_sound c _ range (by omega)

theorem checked (h : q.ok n k = true) :
    (q.t.A n).det = cut n k ∧ Product (q.t.A n) (q.key n) k ∧
    obstructs (q.t.A n) (q.key n) k q.mult q.modulus q.residue := by
  simp only [ok,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨tr,e⟩,bc⟩,inv⟩,bad⟩,c⟩ := h
  exact ⟨Input.det tr,product inv,mismatch_sound bad e,columns_sound c e bc⟩
end Duo
end Exact.Quadratic
