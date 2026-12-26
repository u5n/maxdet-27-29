import Direct.Core
import Slices.Bound

/-!
# Correctness of sparse modular certificates

In contrast with a bit slice, the selected shifted-column class of the
row Gram may now be any class and the row relations may use any modulus.
The same small-kernel inequalities are used in both cases.
-/
namespace Direct
open Exact Exact.Fibre Matrix
abbrev I := Fin 29

theorem represent (z : Lin) :
    ∃ u : I → ℤ, ∀ g : ℕ → ℤ, combo g z = ∑ k, u k * g k.val := by
  induction z with
  | nil => exact ⟨fun _ => 0,fun g => by simp [combo]⟩
  | cons t z ih =>
      obtain ⟨k,x⟩ := t
      obtain ⟨u,e⟩ := ih
      let j : I := ⟨k%29,Nat.mod_lt _ (by decide)⟩
      refine ⟨fun i => unit j x i + u i,?_⟩
      intro g
      simp [combo,e,add_mul,Finset.sum_add_distrib,unit,ite_mul,j]

theorem total_eq (g : ℕ → ℤ) (n : ℕ) : total g n = ∑ i ∈ Finset.range n, g i := by
  induction n <;> simp_all [total,Finset.sum_range_succ]

theorem total_fin (g : ℕ → ℤ) (n : I) :
    total g n.val = ∑ i ∈ Finset.Iio n, g i.val := by
  have eq : Finset.Iio n = Finset.univ.filter (fun i : I => i.val < n.val) := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_Iio]
    rfl
  rw [eq,Finset.sum_filter,total_eq,Fin.sum_univ_eq_sum_range
    (fun i => if i < n.val then g i else 0),← Finset.sum_range_add_sum_Ico _ n.isLt.le]
  rw [Finset.sum_eq_zero (s:=Finset.Ico n.val 29) (fun i hi =>
      ite_eq_right (not_lt.mpr (Finset.mem_Ico.mp hi).1)),add_zero]
  exact Finset.sum_congr rfl fun i hi => (ite_eq_left (Finset.mem_range.mp hi)).symm

namespace Row

def A (a : Row) : Sq 29 := of fun i j => a.entry i j
def B (a : Row) : Sq 29 := of fun i j => a.basis i j
def G (a : Row) : Sq 29 := of fun i j => a.charge i j

variable {a : Row} {i j : I}

structure Valid (a : Row) : Prop where
  pos : 0 < a.f
  small : a.f < 29
  ne : 0 < a.t
  le : a.t ≤ 29
  nontrivial : ¬ (a.q:ℤ) ∣ 1
  anchor : 29 ≤ a.anchor ∨ ∀ j < 29, a.entry a.anchor j = 0
  equal : ∀ i < 29, ∀ j < a.t, a.entry i (29-a.t+j) = a.entry i 28
  cost : a.reject = true
  cert : ∀ i < a.f,
    (if a.forced then a.target i == 0 else decide (¬(a.q:ℤ) ∣ (a.target i:ℤ))) = true ∧
    ∀ j < 29, a.side i j = true

theorem valid (ok : a.ok = true) : Valid a := by
  simp only [Row.ok,group,Bool.and_eq_true,Bool.or_eq_true,Slices.every_iff,
    beq_iff_eq,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨p,s,n,l,u⟩,t⟩,e⟩,c⟩,z⟩ := ok
  exact ⟨p,s,n,l,u,t,e,c,z⟩

theorem dec (a : Row) (i j : I) : shift a.G 28 i j = 1 + 4 * a.A i j := by
  simp only [shift,G,A,of_apply,charge,Fin.val_inj]
  omega

theorem Valid.twins (h : Valid a) :
    ∃ T : SetI 29, Class a.G 28 T ∧ T.card = a.t := by
  let n : I := ⟨29-a.t,by have := h.ne;omega⟩
  have e (j : I) (hj : j ∈ Finset.Ici n) (i : I) :
      shift a.G 28 i j = 1 + 4 * a.entry i 28 := by
    have lo : n ≤ j := Finset.mem_Ici.mp hj
    change 29-a.t ≤ j.val at lo
    have eq := h.equal i.val i.isLt (j.val-(29-a.t)) (by have := h.le;omega)
    rw [Nat.add_sub_of_le lo] at eq
    simp only [dec,A,of_apply,eq]
  refine ⟨Finset.Ici n,fun j hj k hk i => (e j hj i).trans (e k hk i).symm,?_⟩
  rw [Fin.card_Ici]
  change 29-(29-a.t) = _
  have := h.le
  omega

theorem Valid.strip (h : Valid a) {v : I → ℤ} (z : SmallZero (shift a.G 28) v) :
    SmallZero a.B v := by
  by_cases small : a.anchor < 29
  · let k : I := ⟨a.anchor,small⟩
    have e : Isolated a.G 28 1 k := by
      intro j
      rw [dec]
      simp only [A,of_apply,show k.val = a.anchor by rfl,
        h.anchor.resolve_left (not_le.mpr small) _ j.isLt,mul_zero,add_zero]
    have eq : a.B = a.A := by ext i j;simp [B,A,basis,small]
    rw [eq]
    exact e.strip (by decide) (by decide : (4:ℤ) ≠ 0) a.dec z
  have eq : a.B = shift a.G 28 := by
    ext i j
    simp [B,basis,small,dec,A]
  rw [eq]
  exact z

theorem Valid.certificate (h : Valid a) (hi : i.val < a.f) :
    ∃ z, RowCert a.B a.q z (unit i 1 + unit 0 (a.target i)) := by
  obtain ⟨z,d⟩ := represent (a.weights i)
  refine ⟨z,?_⟩
  intro j
  have e := (h.cert i hi).2 j j.isLt
  rw [side,decide_eq_true_eq,d] at e
  have k : j.val = 0 ↔ j = 0 := ⟨fun b => Fin.ext b,fun b => by rw [b];rfl⟩
  simpa only [B,of_apply,unit,Pi.add_apply,k,Fin.val_inj,show i=j ↔ j=i from eq_comm] using e

theorem Valid.fixed (h : Valid a) (w : a.forced = true) (hi : i.val < a.f) :
    Forced (shift a.G 28) i := by
  have e := (h.cert _ hi).1
  simp only [w,↓reduceIte,beq_iff_eq] at e
  obtain ⟨z,c⟩ := h.certificate hi
  have u : unit (0 : I) (a.target i) = 0 := by rw [e];funext b;simp [unit]
  rw [u,add_zero] at c
  exact fun v t => c.force h.nontrivial v (h.strip t)

theorem Valid.link (h : Valid a) (w : a.forced = false) (hi : i.val < a.f) :
    Linked (shift a.G 28) i 0 := by
  have e := (h.cert _ hi).1
  simp only [w,Bool.false_eq_true,↓reduceIte,decide_eq_true_eq] at e
  obtain ⟨z,c⟩ := h.certificate hi
  exact fun v t => c.link h.nontrivial e v (h.strip t)

end Row
end Direct
