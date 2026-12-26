import Upper29.Nodes
import Upper29.Core
import Catalogue29.Smaller
import Order29.Panel.Bound

/-!
# Two terminal criteria for the order-29 search

The first checks that all nonzero deviations from 28 I + J meet two
vertices. The remaining 27 vertices are then a panel. The second uses a
one- or two-row certificate over F₂ in the deviation matrix D. With 18
isolated vertices, even a pair of linked coordinates is impossible
whenever the absolute inner product of the pair is at most five.
Neither criterion uses a determinant label or an external leaf list.
-/

namespace Upper29.Terminal

open Matrix Exact Exact.Fibre
abbrev Pos := Fin 29

def panelOK (g : Raw) (u v : Pos) :=
  decide (u ≠ v) && every 29 fun j =>
    decide (j = u.val ∨ j = v.val) ||
      (g.col j).all fun x => decide (x.1 = u.val ∨ x.1 = v.val)

private theorem away {u v i : Pos} (inu : i ≠ u) (inv : i ≠ v)
    {z : Sparse} (h : ∀ x ∈ z, x.1 = u.val ∨ x.1 = v.val) : value z i = 0 := by
  unfold value
  induction z with
  | nil => rfl
  | cons x z ih =>
    obtain ⟨j,w⟩ := x
    have e : j = u.val ∨ j = v.val := h _ List.mem_cons_self
    have d : i.val ≠ j := by
      rintro eq
      exact e.elim (fun c => inu (Fin.ext (eq.trans c))) (fun c => inv (Fin.ext (eq.trans c)))
    rw [applySparse,ih (fun y hy => h y (List.mem_cons_of_mem _ hy)),ite_eq_right d]
    ring

theorem panel {g : Raw} (u v : Pos) (check : panelOK g u v = true)
    {X : Sq 29} (s : Signs X) (e : gram X = g.mat 29) :
    X.det.natAbs ≤ 2^28 * (315*7^12) := by
  simp only [panelOK,every,Bool.and_eq_true,Bool.or_eq_true,List.all_eq_true,
    List.mem_range,decide_eq_true_eq] at check
  let T := (Finset.univ.erase u).erase v
  have h : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨check.1.symm,Finset.mem_univ _⟩
  have sz : T.card = 27 := by
    rw [show T = _ from rfl,Finset.card_erase_of_mem h,Finset.card_erase_of_mem
      (Finset.mem_univ u),Finset.card_univ,Fintype.card_fin]
  apply DoublePanel.bound s sz
  intro i hi j hj ne
  simp only [T,Finset.mem_erase] at hi hj
  have d : ¬(j.val = u.val ∨ j.val = v.val) := by
    rintro (z|z)
    · exact hj.2.1 (Fin.ext z)
    · exact hj.1 (Fin.ext z)
  have p := (check.2 j j.isLt).resolve_left d
  rw [e]
  change |g.cell i j| = 1
  rw [Raw.cell,away hi.2.1 hi.1 p,ite_eq_right (show i.val ≠ j.val from
    fun q => ne (Fin.ext q))]
  decide

def D (g : Raw) : Sq 29 := Matrix.of fun i j => value (g.col j) i

private theorem decompose (g : Raw) (i j : Pos) :
    shift (g.mat 29) 28 i j = 1 + 4 * D g i j := by
  simp only [shift,Raw.mat,Raw.cell,D,Matrix.of_apply,Fin.val_inj,add_sub_cancel_right]

def pairOK (g : Raw) (i j k l : Pos) : Bool :=
  decide (i ≠ j ∧ |g.cell i j| ≤ 5 ∧ |g.cell j i| ≤ 5) &&
    every 18 (fun b => decide (g.col b = [])) &&
    every 29 (fun b => decide (
      (2:ℤ) ∣ value (g.col b) k + (if k=l then 0 else 1) * value (g.col b) l -
        ((if b=i.val then 1 else 0) + (if b=j.val then 1 else 0))))

theorem pair {g : Raw} (i j k l : Pos) (check : pairOK g i j k l = true)
    {X : Sq 29} (s : Signs X) (sm : Catalogue29.Smaller (gram X) (gram Xᵀ)) :
    gram X ≠ g.mat 29 := by
  intro eq
  simp only [pairOK,every,Bool.and_eq_true,List.all_eq_true,List.mem_range,
    decide_eq_true_eq] at check
  obtain ⟨⟨⟨ne,ij,ji⟩,zeros⟩,cert⟩ := check
  have iso (b : Pos) (hb : b.val < 18) (a : Pos) : shift (gram X) 28 a b = 1 := by
    rw [eq,decompose,D,Matrix.of_apply,zeros _ hb]
    rfl
  let T := Finset.Iio (⟨18,by decide⟩ : Pos)
  have t : Class (gram X) 28 T :=
    class_of_columns (a:=1) (fun b hb => iso b (show b < (⟨18,by decide⟩ : Pos) from Finset.mem_Iio.mp hb))
  obtain ⟨U,cls,sz⟩ := sm T t
  have size : T.card = 18 := Fin.card_Iio _
  rw [size] at sz
  have one : Isolated (gram X) 28 1 0 := by
    intro b
    have e : gram X 0 b = gram X b 0 := by
      rw [gram_entry,gram_entry]
      exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
    have p := iso 0 (by decide) b
    simp only [shift,Matrix.of_apply] at p ⊢
    simpa only [e,eq_comm] using p
  have z : RowCert (D g) 2 (unit k 1 + unit l (if k=l then 0 else 1))
      (unit i 1 + unit j 1) := by
    intro b
    have d := cert b b.isLt
    simpa only [unit,Pi.add_apply,add_mul,ite_mul,zero_mul,one_mul,
      Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte,D,
      Matrix.of_apply,Fin.val_inj] using d
  have dc (a b : Pos) : shift (gram X) 28 a b = 1 + 4 * D g a b := by
    rw [eq,decompose]
  have link := one.link (by decide) (by decide : (4:ℤ) ≠ 0) dc
    (z.link (by decide) (by decide))
  let F : SetI 29 := {i,j}
  have r : Rect (shift (gram X) 28) F := by
    intro a ha b hb
    simp only [F,Finset.mem_insert,Finset.mem_singleton] at ha hb
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
    · exact Linked.refl _ _
    · exact link
    · exact link.symm
    · exact Linked.refl _ _
  have flat (a) (ha : a ∈ F) (b) (hb : b ∈ F) (dif : a ≠ b) : |gram X a b| ≤ 5 := by
    rw [eq]
    simp only [F,Finset.mem_insert,Finset.mem_singleton] at ha hb
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
    · exact (dif rfl).elim
    · exact ij
    · exact ji
    · exact (dif rfl).elim
  have szf : F.card = 2 := by simp [F,ne]
  have bad := cls.thin s r (Finset.card_pos.mp (by omega)) 5 flat
  rw [szf] at bad
  omega

#print axioms panel
#print axioms pair

end Upper29.Terminal

/-!
# Terminal exclusions above the normalized cut 7^15 − 1

Generated by Upper29/Terminal/generate.py. Each proof checks its
certificate against the corresponding Raw object in Upper29.Nodes.
-/

namespace Upper29
open Exact Matrix
set_option maxHeartbeats 5000000

theorem stop0 : ∀ X : Sq 29, Signs X →
    Catalogue29.Smaller (gram X) (gram Xᵀ) →
    2^28 * (7^15-1) < X.det.natAbs → gram X ≠ g29_0.mat 29 := by
  intro X s sm _
  exact Terminal.pair 20 22 0 21 (by decide +kernel) s sm

theorem stop1 : ∀ X : Sq 29, Signs X →
    Catalogue29.Smaller (gram X) (gram Xᵀ) →
    2^28 * (7^15-1) < X.det.natAbs → gram X ≠ g29_1.mat 29 := by
  intro X s sm _
  exact Terminal.pair 19 20 19 20 (by decide +kernel) s sm

theorem stop2 : ∀ X : Sq 29, Signs X →
    Catalogue29.Smaller (gram X) (gram Xᵀ) →
    2^28 * (7^15-1) < X.det.natAbs → gram X ≠ g29_2.mat 29 := by
  intro X s sm _
  exact Terminal.pair 21 26 0 23 (by decide +kernel) s sm

theorem stop3 : ∀ X : Sq 29, Signs X →
    Catalogue29.Smaller (gram X) (gram Xᵀ) →
    2^28 * (7^15-1) < X.det.natAbs → gram X ≠ g29_3.mat 29 := by
  intro X s sm _
  exact Terminal.pair 21 25 0 22 (by decide +kernel) s sm

theorem stop4 : ∀ X : Sq 29, Signs X →
    Catalogue29.Smaller (gram X) (gram Xᵀ) →
    2^28 * (7^15-1) < X.det.natAbs → gram X ≠ g29_4.mat 29 := by
  intro X s sm _
  exact Terminal.pair 23 26 0 24 (by decide +kernel) s sm

theorem stop5 : ∀ X : Sq 29, Signs X →
    Catalogue29.Smaller (gram X) (gram Xᵀ) →
    2^28 * (7^15-1) < X.det.natAbs → gram X ≠ g29_5.mat 29 := by
  intro X s sm _
  exact Terminal.pair 21 22 0 25 (by decide +kernel) s sm

theorem stop6 : ∀ X : Sq 29, Signs X →
    Catalogue29.Smaller (gram X) (gram Xᵀ) →
    2^28 * (7^15-1) < X.det.natAbs → gram X ≠ g29_6.mat 29 := by
  intro X s sm _
  exact Terminal.pair 20 21 0 22 (by decide +kernel) s sm

theorem stop7 : ∀ X : Sq 29, Signs X →
    Catalogue29.Smaller (gram X) (gram Xᵀ) →
    2^28 * (7^15-1) < X.det.natAbs → gram X ≠ g29_7.mat 29 := by
  intro X s sm _
  exact Terminal.pair 25 26 0 23 (by decide +kernel) s sm

theorem stop8 : ∀ X : Sq 29, Signs X →
    Catalogue29.Smaller (gram X) (gram Xᵀ) →
    2^28 * (7^15-1) < X.det.natAbs → gram X ≠ g29_8.mat 29 := by
  intro X s sm _
  exact Terminal.pair 25 26 0 23 (by decide +kernel) s sm

theorem stop9 : ∀ X : Sq 29, Signs X →
    Catalogue29.Smaller (gram X) (gram Xᵀ) →
    2^28 * (7^15-1) < X.det.natAbs → gram X ≠ g29_9.mat 29 := by
  intro X s sm _
  exact Terminal.pair 23 24 0 21 (by decide +kernel) s sm

theorem stop10 : ∀ X : Sq 29, Signs X →
    Catalogue29.Smaller (gram X) (gram Xᵀ) →
    2^28 * (7^15-1) < X.det.natAbs → gram X ≠ g29_10.mat 29 := by
  intro X s sm _
  exact Terminal.pair 25 26 0 24 (by decide +kernel) s sm

theorem stop11 : ∀ X : Sq 29, Signs X →
    Catalogue29.Smaller (gram X) (gram Xᵀ) →
    2^28 * (7^15-1) < X.det.natAbs → gram X ≠ g29_11.mat 29 := by
  intro X s sm _
  exact Terminal.pair 27 28 0 26 (by decide +kernel) s sm

theorem stop12 : ∀ X : Sq 29, Signs X →
    Catalogue29.Smaller (gram X) (gram Xᵀ) →
    2^28 * (7^15-1) < X.det.natAbs → gram X ≠ g29_12.mat 29 := by
  intro X s sm _
  exact Terminal.pair 26 27 0 23 (by decide +kernel) s sm

theorem stop13 : ∀ X : Sq 29, Signs X →
    Catalogue29.Smaller (gram X) (gram Xᵀ) →
    2^28 * (7^15-1) < X.det.natAbs → gram X ≠ g29_13.mat 29 := by
  intro X s sm _
  exact Terminal.pair 27 28 20 22 (by decide +kernel) s sm

theorem stop14 : ∀ X : Sq 29, Signs X →
    Catalogue29.Smaller (gram X) (gram Xᵀ) →
    2^28 * (7^15-1) < X.det.natAbs → gram X ≠ g29_14.mat 29 := by
  intro X s _ big e
  have cap := Terminal.panel (g:=g29_14) 27 28 (by decide +kernel) s e
  exact big.not_ge (cap.trans (by decide))

theorem stop15 : ∀ X : Sq 29, Signs X →
    Catalogue29.Smaller (gram X) (gram Xᵀ) →
    2^28 * (7^15-1) < X.det.natAbs → gram X ≠ g29_15.mat 29 := by
  intro X s _ big e
  have cap := Terminal.panel (g:=g29_15) 25 26 (by decide +kernel) s e
  exact big.not_ge (cap.trans (by decide))

theorem stop16 : ∀ X : Sq 29, Signs X →
    Catalogue29.Smaller (gram X) (gram Xᵀ) →
    2^28 * (7^15-1) < X.det.natAbs → gram X ≠ g29_16.mat 29 := by
  intro X s _ big e
  have cap := Terminal.panel (g:=g29_16) 26 27 (by decide +kernel) s e
  exact big.not_ge (cap.trans (by decide))

theorem stop17 : ∀ X : Sq 29, Signs X →
    Catalogue29.Smaller (gram X) (gram Xᵀ) →
    2^28 * (7^15-1) < X.det.natAbs → gram X ≠ g29_17.mat 29 := by
  intro X s _ big e
  have cap := Terminal.panel (g:=g29_17) 26 28 (by decide +kernel) s e
  exact big.not_ge (cap.trans (by decide))

theorem stop18 : ∀ X : Sq 29, Signs X →
    Catalogue29.Smaller (gram X) (gram Xᵀ) →
    2^28 * (7^15-1) < X.det.natAbs → gram X ≠ g29_18.mat 29 := by
  intro X s sm _
  exact Terminal.pair 25 27 0 28 (by decide +kernel) s sm

theorem stop19 : ∀ X : Sq 29, Signs X →
    Catalogue29.Smaller (gram X) (gram Xᵀ) →
    2^28 * (7^15-1) < X.det.natAbs → gram X ≠ g29_19.mat 29 := by
  intro X s sm _
  exact Terminal.pair 26 28 0 24 (by decide +kernel) s sm

theorem stop20 : ∀ X : Sq 29, Signs X →
    Catalogue29.Smaller (gram X) (gram Xᵀ) →
    2^28 * (7^15-1) < X.det.natAbs → gram X ≠ g29_20.mat 29 := by
  intro X s _ big e
  have cap := Terminal.panel (g:=g29_20) 26 28 (by decide +kernel) s e
  exact big.not_ge (cap.trans (by decide))

theorem stop21 : ∀ X : Sq 29, Signs X →
    Catalogue29.Smaller (gram X) (gram Xᵀ) →
    2^28 * (7^15-1) < X.det.natAbs → gram X ≠ g29_21.mat 29 := by
  intro X s _ big e
  have cap := Terminal.panel (g:=g29_21) 27 28 (by decide +kernel) s e
  exact big.not_ge (cap.trans (by decide))

theorem stop22 : ∀ X : Sq 29, Signs X →
    Catalogue29.Smaller (gram X) (gram Xᵀ) →
    2^28 * (7^15-1) < X.det.natAbs → gram X ≠ g29_22.mat 29 := by
  intro X s _ big e
  have cap := Terminal.panel (g:=g29_22) 26 28 (by decide +kernel) s e
  exact big.not_ge (cap.trans (by decide))

theorem stop23 : ∀ X : Sq 29, Signs X →
    Catalogue29.Smaller (gram X) (gram Xᵀ) →
    2^28 * (7^15-1) < X.det.natAbs → gram X ≠ g29_23.mat 29 := by
  intro X s _ big e
  have cap := Terminal.panel (g:=g29_23) 25 26 (by decide +kernel) s e
  exact big.not_ge (cap.trans (by decide))

theorem stop24 : ∀ X : Sq 29, Signs X →
    Catalogue29.Smaller (gram X) (gram Xᵀ) →
    2^28 * (7^15-1) < X.det.natAbs → gram X ≠ g29_24.mat 29 := by
  intro X s _ big e
  have cap := Terminal.panel (g:=g29_24) 27 28 (by decide +kernel) s e
  exact big.not_ge (cap.trans (by decide))

theorem stop25 : ∀ X : Sq 29, Signs X →
    Catalogue29.Smaller (gram X) (gram Xᵀ) →
    2^28 * (7^15-1) < X.det.natAbs → gram X ≠ g29_25.mat 29 := by
  intro X s _ big e
  have cap := Terminal.panel (g:=g29_25) 27 28 (by decide +kernel) s e
  exact big.not_ge (cap.trans (by decide))

theorem stop26 : ∀ X : Sq 29, Signs X →
    Catalogue29.Smaller (gram X) (gram Xᵀ) →
    2^28 * (7^15-1) < X.det.natAbs → gram X ≠ g29_26.mat 29 := by
  intro X s _ big e
  have cap := Terminal.panel (g:=g29_26) 27 28 (by decide +kernel) s e
  exact big.not_ge (cap.trans (by decide))

theorem stop27 : ∀ X : Sq 29, Signs X →
    Catalogue29.Smaller (gram X) (gram Xᵀ) →
    2^28 * (7^15-1) < X.det.natAbs → gram X ≠ g29_27.mat 29 := by
  intro X s _ big e
  have cap := Terminal.panel (g:=g29_27) 25 26 (by decide +kernel) s e
  exact big.not_ge (cap.trans (by decide))

theorem stop28 : ∀ X : Sq 29, Signs X →
    Catalogue29.Smaller (gram X) (gram Xᵀ) →
    2^28 * (7^15-1) < X.det.natAbs → gram X ≠ g29_28.mat 29 := by
  intro X s _ big e
  have cap := Terminal.panel (g:=g29_28) 27 28 (by decide +kernel) s e
  exact big.not_ge (cap.trans (by decide))

theorem stop29 : ∀ X : Sq 29, Signs X →
    Catalogue29.Smaller (gram X) (gram Xᵀ) →
    2^28 * (7^15-1) < X.det.natAbs → gram X ≠ g29_29.mat 29 := by
  intro X s _ big e
  have cap := Terminal.panel (g:=g29_29) 26 27 (by decide +kernel) s e
  exact big.not_ge (cap.trans (by decide))

theorem stop30 : ∀ X : Sq 29, Signs X →
    Catalogue29.Smaller (gram X) (gram Xᵀ) →
    2^28 * (7^15-1) < X.det.natAbs → gram X ≠ g29_30.mat 29 := by
  intro X s _ big e
  have cap := Terminal.panel (g:=g29_30) 0 27 (by decide +kernel) s e
  exact big.not_ge (cap.trans (by decide))

theorem stop31 : ∀ X : Sq 29, Signs X →
    Catalogue29.Smaller (gram X) (gram Xᵀ) →
    2^28 * (7^15-1) < X.det.natAbs → gram X ≠ g29_31.mat 29 := by
  intro X s _ big e
  have cap := Terminal.panel (g:=g29_31) 26 27 (by decide +kernel) s e
  exact big.not_ge (cap.trans (by decide))

theorem stop32 : ∀ X : Sq 29, Signs X →
    Catalogue29.Smaller (gram X) (gram Xᵀ) →
    2^28 * (7^15-1) < X.det.natAbs → gram X ≠ g29_32.mat 29 := by
  intro X s _ big e
  have cap := Terminal.panel (g:=g29_32) 0 27 (by decide +kernel) s e
  exact big.not_ge (cap.trans (by decide))

theorem stop33 : ∀ X : Sq 29, Signs X →
    Catalogue29.Smaller (gram X) (gram Xᵀ) →
    2^28 * (7^15-1) < X.det.natAbs → gram X ≠ g29_33.mat 29 := by
  intro X s _ big e
  have cap := Terminal.panel (g:=g29_33) 0 27 (by decide +kernel) s e
  exact big.not_ge (cap.trans (by decide))

theorem stop34 : ∀ X : Sq 29, Signs X →
    Catalogue29.Smaller (gram X) (gram Xᵀ) →
    2^28 * (7^15-1) < X.det.natAbs → gram X ≠ g29_34.mat 29 := by
  intro X s _ big e
  have cap := Terminal.panel (g:=g29_34) 0 28 (by decide +kernel) s e
  exact big.not_ge (cap.trans (by decide))

theorem stop35 : ∀ X : Sq 29, Signs X →
    Catalogue29.Smaller (gram X) (gram Xᵀ) →
    2^28 * (7^15-1) < X.det.natAbs → gram X ≠ g29_35.mat 29 := by
  intro X s _ big e
  have cap := Terminal.panel (g:=g29_35) 0 28 (by decide +kernel) s e
  exact big.not_ge (cap.trans (by decide))

theorem stop36 : ∀ X : Sq 29, Signs X →
    Catalogue29.Smaller (gram X) (gram Xᵀ) →
    2^28 * (7^15-1) < X.det.natAbs → gram X ≠ g29_36.mat 29 := by
  intro X s _ big e
  have cap := Terminal.panel (g:=g29_36) 0 28 (by decide +kernel) s e
  exact big.not_ge (cap.trans (by decide))

#print axioms stop0
#print axioms stop1
#print axioms stop2
#print axioms stop3
#print axioms stop4
#print axioms stop5
#print axioms stop6
#print axioms stop7
#print axioms stop8
#print axioms stop9
#print axioms stop10
#print axioms stop11
#print axioms stop12
#print axioms stop13
#print axioms stop14
#print axioms stop15
#print axioms stop16
#print axioms stop17
#print axioms stop18
#print axioms stop19
#print axioms stop20
#print axioms stop21
#print axioms stop22
#print axioms stop23
#print axioms stop24
#print axioms stop25
#print axioms stop26
#print axioms stop27
#print axioms stop28
#print axioms stop29
#print axioms stop30
#print axioms stop31
#print axioms stop32
#print axioms stop33
#print axioms stop34
#print axioms stop35
#print axioms stop36

end Upper29
