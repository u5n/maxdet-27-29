import Overlap.Cone

/-!
# Losses for the six rows outside a class of size 23

The one-row multiplier is at most 1456/51. A row with exceptional
entry against the class costs at most 1272/51, and an edge between
ordinary rows tightens the later multiplier to 1435/51.
-/
namespace Overlap.Cone
open Exact Matrix Fibre

variable {X : Sq 29} {P S : Set29} {o i j : I}
variable (t : Large X P o)
include t

abbrev V (X : Sq 29) (S : Set29) := vol (gram X) S

theorem cand : Candidate (gram X) X.det.natAbs :=
  candidate t.s t.n (by have := t.high;omega)

theorem positive (U : Set29) : 0 < V X U := vol_pos (cand t).pd _

theorem base : V X P = 51 * 28^22 := by
  have h := Flat.exact_volume (cand t) (flat t) (by decide)
  rw [t.size] at h
  norm_num [Flat.P,Flat.B] at h
  unfold V
  omega

theorem cross (hi : i ∉ P) {k : I} (hk : k ∈ P) : gram X i k = A X o i := by
  rw [actual X (show i ≠ k from fun u => hi (u ▸ hk)),at_anchor t i hk]

theorem next_cost (hi : i ∉ P) :
    51 * V X (insert i P) = V X P * (1479 - 23 * (A X o i)^2) := by
  have e := Flat.step (cand t) (flat t) i hi
  have w : Flat.weight (gram X) P i = 23 * A X o i := by
    rw [Flat.weight,Finset.sum_congr rfl (fun _ hk => cross t hi hk),Finset.sum_const,
      nsmul_eq_mul,t.size]
    rfl
  have b : Flat.energy (gram X) P i = 23 * A X o i ^ 2 := by
    rw [Flat.energy,Finset.sum_congr rfl (fun _ hk => congrArg (fun x : ℤ => x^2) (cross t hi hk)),
      Finset.sum_const,nsmul_eq_mul,t.size]
    rfl
  rw [t.size,w,b] at e
  norm_num [Flat.B,Flat.P] at e
  unfold V
  linarith only [e]

theorem normal_cost (hi : i ∉ P) (gi : A X o i = 1) :
    51 * V X (insert i P) = V X P * 1456 := by
  rw [next_cost t hi,gi]
  ring

theorem transport {U : Set29} {c : ℤ} (sub : U ⊆ S) (hi : i ∉ S)
    (localBound : 51 * V X (insert i U) ≤ V X U * c) :
    51 * V X (insert i S) ≤ V X S * c := by
  have r := ratio_mono (cand t).pd (cand t).sym sub hi
  apply le_of_mul_le_mul_left _ (positive t U)
  have b := mul_le_mul_of_nonneg_left localBound (positive t S).le
  unfold V at *
  linarith only [b,r]

theorem values (hi : i ∉ P) : A X o i = 1 ∨ A X o i ≤ -3 ∨ 5 ≤ A X o i := by
  have r := (cand t).residue i o
  rw [cross t hi t.anchor] at r
  omega

theorem ordinary (sub : P ⊆ S) (hi : i ∉ S) :
    51 * V X (insert i S) ≤ V X S * 1456 := by
  have x : i ∉ P := fun k => hi (sub k)
  apply transport t sub hi
  rw [next_cost t x]
  apply mul_le_mul_of_nonneg_left _ (positive t P).le
  rcases values t x with h|h|h <;> nlinarith only [h]

theorem unusual (sub : P ⊆ S) (hi : i ∉ S) (bad : A X o i ≠ 1) :
    51 * V X (insert i S) ≤ V X S * 1272 := by
  have x : i ∉ P := fun k => hi (sub k)
  apply transport t sub hi
  rw [next_cost t x]
  apply mul_le_mul_of_nonneg_left _ (positive t P).le
  rcases (values t x).resolve_left bad with h|h <;> nlinarith only [h]

theorem mixed_value (hi : i ∉ P) (hj : j ∉ P)
    (gi : A X o i = 1) (gj : A X o j = 1) :
    51 * mixed (gram X) P i j = V X P * (51 * gram X i j - 23) := by
  let G := gram X
  have same (k : P) : rat G k j = rat G k i := by
    apply congrArg (Int.cast : ℤ → ℚ)
    rw [show G = gram X from rfl,Flat.sym (cand t) j k,Flat.sym (cand t) i k,
      cross t hi k.property,cross t hj k.property,gi,gj]
  have residual_eq : residual G P i j = residual G P i i + (G i j:ℚ) - 29 := by
    have diag : rat G i i = 29 := by
      change (gram X i i:ℚ) = _
      rw [gram_diag t.s]; rfl
    unfold residual
    simp only [same,diag]
    change (G i j:ℚ) - _ = _
    ring
  have pos := positive t P
  have hx := one_border G P pos i j
  have hy := one_border G P pos i i
  rw [residual_eq] at hx
  rw [single_eq _ _ hi] at hy
  have normal : 51 * (vol G (insert i P):ℚ) = (vol G P:ℚ) * 1456 := by
    exact_mod_cast normal_cost t hi gi
  apply Int.cast_injective (α:=ℚ)
  push_cast
  change 51 * (mixed G P i j:ℚ) = (vol G P:ℚ) * (51 * (G i j:ℚ) - 23)
  linarith only [hx,hy,normal]

theorem edge_cost (hi : i ∉ P) (hj : j ∉ P) (ne : i ≠ j)
    (gi : A X o i = 1) (gj : A X o j = 1) (e : A X i j ≠ 1) :
    51 * V X (insert i (insert j P)) ≤ V X (insert j P) * 1435 := by
  have m := mixed_value t hi hj gi gj
  have a := normal_cost t hi gi
  have b := normal_cost t hj gj
  have d : 176^2 ≤ (51 * gram X i j - 23)^2 := by
    have q := (cand t).residue i j
    rw [← actual X ne] at e
    have u : gram X i j ≤ -3 ∨ 5 ≤ gram X i j := by omega
    rcases u with f|f <;> nlinarith only [f]
  have z := mul_le_mul_of_nonneg_left d (sq_nonneg (V X P))
  rw [← mul_pow,← mul_pow,← m] at z
  have k := jacobi (cand t).pd (cand t).sym P hi hj ne
  apply le_of_mul_le_mul_left _ (positive t P)
  have r := congrArg (fun x : ℤ => x * V X (insert j P)) a
  have y := congrArg (fun x : ℤ => x * V X P) b
  have nonneg := sq_nonneg (V X P)
  unfold V at *
  linarith only [k,z,r,y,nonneg]

theorem ordinary_edge (sub : P ⊆ S) (hi : i ∉ S) (hj : j ∈ S) (fresh : j ∉ P)
    (gi : A X o i = 1) (gj : A X o j = 1) (e : A X i j ≠ 1) :
    51 * V X (insert i S) ≤ V X S * 1435 :=
  transport t (Finset.insert_subset hj sub) hi
    (edge_cost t (fun x => hi (sub x)) fresh (fun x => hi (x ▸ hj)) gi gj e)

end Overlap.Cone

/-!
# An analytic obstruction to two classes of size 23

The six outside rows include two with exceptional correlations by the
rank-three bipartition. If there is a third such row, the one-point
costs already suffice. Otherwise two steps among the four remaining
rows must incur the improved edge cost.
-/
namespace Overlap.Cone
open Matrix Exact Fibre

variable {X : Sq 29} {P W : Set29} {o : I}
variable (t : Large X P o)
include t

theorem regular (out : Disjoint P W) :
    51 ^ W.card * V X (P ∪ W) ≤ 1456 ^ W.card * V X P := by
  induction W using Finset.induction_on with
  | empty => simp
  | @insert i W hi ih =>
    have a : i ∉ P := fun h => Finset.disjoint_left.mp out h (Finset.mem_insert_self ..)
    have b := ordinary t (Finset.subset_union_left (s₂:=W)) (i:=i) (by simp [a,hi])
    have e := ih (out.mono_right (Finset.subset_insert _ _))
    rw [Finset.card_insert_of_notMem hi,pow_succ,pow_succ,Finset.union_insert]
    have k := mul_le_mul_of_nonneg_left b (pow_nonneg (by decide : (0:ℤ) ≤ 51) W.card)
    linarith only [e,k]

theorem remove_bad (out : Disjoint P W) (bad : ¬ Good X o W) :
    ∃ U : Set29, Disjoint P U ∧ U.card + 1 = W.card ∧
      51 * V X (P ∪ W) ≤ V X (P ∪ U) * 1272 := by
  unfold Good at bad
  push Not at bad
  obtain ⟨i,hi,b⟩ := bad
  refine ⟨W.erase i,out.mono_right (Finset.erase_subset _ _),
    Finset.card_erase_add_one hi,?_⟩
  have a : i ∉ P := fun h => Finset.disjoint_left.mp out h hi
  have e := unusual t (Finset.subset_union_left (s₂:=W.erase i)) (i:=i) (by simp [a]) b
  rw [← Finset.union_insert,Finset.insert_erase hi] at e
  exact e

theorem remove_edge (out : Disjoint P W) (good : Good X o W) (size : 3 ≤ W.card) :
    ∃ U : Set29, Disjoint P U ∧ Good X o U ∧ U.card + 1 = W.card ∧
      51 * V X (P ∪ W) ≤ V X (P ∪ U) * 1435 := by
  obtain ⟨i,hi,j,hj,ne,e⟩ := edge t out good size
  refine ⟨W.erase i,out.mono_right (Finset.erase_subset _ _),
    fun k hk => good k (Finset.mem_of_mem_erase hk),Finset.card_erase_add_one hi,?_⟩
  have a : i ∉ P := fun h => Finset.disjoint_left.mp out h hi
  have b : j ∉ P := fun h => Finset.disjoint_left.mp out h hj
  have r := ordinary_edge t (Finset.subset_union_left (s₂:=W.erase i)) (i:=i)
    (by simp [a]) (j:=j) (by simp [hj,ne.symm]) b (good i hi) (good j hj) e
  rw [← Finset.union_insert,Finset.insert_erase hi] at r
  exact r

set_option maxHeartbeats 1800000 in
theorem impossible (rank : (rat (A X)).rank ≤ 3) : False := by
  have p : Disjoint P Pᶜ := disjoint_compl_right
  have q : Pᶜ.card = 6 := by rw [Finset.card_compl,t.size,Fintype.card_fin]
  have lower : (1188957517256767569920:ℤ)^2 ≤ V X (P ∪ Pᶜ) := by
    rw [V,Finset.union_compl,vol_all,(cand t).square]
    exact pow_le_pow_left₀ (by decide) (by exact_mod_cast t.high) 2
  obtain ⟨U,u,k,h⟩ := remove_bad t p (fun a => by have := sparse t rank p a;omega)
  obtain ⟨W,w,l,g⟩ := remove_bad t u (fun a => by have := sparse t rank u a;omega)
  have height : W.card = 4 := by omega
  have start := base t
  by_cases normal : Good X o W
  · obtain ⟨D,d,nd,r,e⟩ := remove_edge t w normal (by omega)
    obtain ⟨E,y,_,z,f⟩ := remove_edge t d nd (by omega)
    have upper := regular t y
    rw [show E.card = 2 by omega] at upper
    linarith only [lower,start,h,g,e,f,upper]
  obtain ⟨D,d,r,e⟩ := remove_bad t w normal
  have upper := regular t d
  rw [show D.card = 3 by omega] at upper
  linarith only [lower,start,h,g,e,upper]

omit t in
theorem at_most (s : Signs X) (n : Normal X)
    (high : 1188957517256767569920 ≤ X.det.natAbs) {F T : Set29}
    (hf : Class (gram X) 28 F) (ht : Class (gram Xᵀ) 28 T) :
    F.card ≤ 22 ∨ T.card ≤ 22 := by
  by_contra! h
  have r := twenty_three s hf ht h.1 h.2
  obtain ⟨U,uf,sz⟩ := Finset.exists_subset_card_eq h.1
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < U.card by omega)
  exact impossible (X:=X) (P:=U) (o:=a)
    ⟨s,n,high,fun i hi j hj => hf i (uf hi) j (uf hj),sz,ha⟩ r

#check at_most
#print axioms at_most
end Overlap.Cone

/-!
# The cost of nonzero column sums

An exact strengthening of the joint shifted-rank bound keeps
the contribution of the row-averaging projection. In particular,
an odd number of rows rules out equality in the earlier bound.
-/
namespace Overlap
open Matrix Exact Fibre

variable {n : ℕ}

theorem average_cost {F : SetN n} (f : F.Nonempty) (T : SetN n) (X : Q n) :
    (F.card:ℚ) * Projection.energy (average F) X (mask T) =
      ∑ j ∈ T, (∑ i ∈ F, X i j)^2 := by
  have nz : (F.card:ℚ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr f).ne'
  rw [Projection.energy,Matrix.trace_mul_comm,Matrix.trace,Finset.mul_sum]
  have eq (j : Fin n) : (F.card:ℚ) * (Xᵀ * (average F * X * mask T)).diag j =
      if j ∈ T then (∑ i ∈ F, X i j)^2 else 0 := by
    rw [Matrix.diag_apply,Matrix.mul_apply]
    by_cases hj : j ∈ T
    · simp only [mul_mask,hj,ite_true,average_mul,Matrix.transpose_apply,mul_ite,mul_zero,
        ← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,← Finset.sum_mul]
      field_simp
    simp [mul_mask,hj]
  rw [Finset.sum_congr rfl (fun j _ => eq j)]
  simp

theorem with_cost {F T : SetN n} {X : Q n} {d : ℚ}
    (f : F.Nonempty) (t : T.Nonempty)
    (s : ∀ i j, X i j * X i j = 1) (dpos : 0 < d)
    (hf : center F * delta X d = 0) (ht : center T * delta Xᵀ d = 0) :
    F.card * (d * (F.card + (T.card:ℚ) + (delta X d).rank)) +
      ∑ j ∈ T, (∑ i ∈ F, X i j)^2 ≤
      F.card * (d * (n + 2) + F.card * (T.card:ℚ)) := by
  have low := rank_bound (center_proj F) (send_proj (center_proj T) dpos ht)
    hf (send_kills ht)
  rw [trace_center f,send_trace dpos ht,trace_center t,
    send,Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul] at low
  have p := mul_le_mul_of_nonneg_left low dpos.le
  rw [mul_add d (n:ℚ),← mul_assoc d d⁻¹,mul_inv_cancel₀ dpos.ne',one_mul] at p
  have up := (center_proj F).nonneg (average_proj T) X
  have all := mask_energy F T s
  rw [← average_cost f]
  have diff : average F = mask F - center F := by rw [center,sub_sub_cancel]
  rw [diff]
  apply le_of_sub_nonneg
  rw [show ∀ a b c q : ℚ, q*a - (q*b + q*c) = q*(a-b-c) by intros;ring]
  apply mul_nonneg (Nat.cast_nonneg _)
  simp only [Projection.energy,Matrix.sub_mul,Matrix.mul_sub,Matrix.trace_sub,
    Matrix.mul_assoc] at up all p ⊢
  linarith only [up,all,p]

theorem integer_cost {X : Sq n} (s : Signs X) {d : ℤ} (dpos : 0 < d)
    {F T : SetN n} (f : F.Nonempty) (t : T.Nonempty)
    (hf : Class (gram X) d F) (ht : Class (gram Xᵀ) d T) :
    F.card * (d * ((F.card:ℤ) + T.card + (rat (shift (gram X) d)).rank)) +
      ∑ j ∈ T, (∑ i ∈ F, X i j)^2 ≤
      F.card * (d * (n + 2) + F.card * (T.card:ℤ)) := by
  have sign (i j) : rat X i j * rat X i j = 1 := by
    rcases s i j with e|e <;> simp [rat,e]
  have z : center T * delta (rat X)ᵀ d = 0 := killed ht
  have k := with_cost f t sign (by exact_mod_cast dpos : 0 < (d:ℚ)) (killed hf) z
  rw [delta_rat] at k
  simp only [rat,Matrix.map_apply,Int.coe_castRingHom] at k
  exact_mod_cast k

theorem odd_cost {X : Sq n} (s : Signs X) {d : ℤ} (dpos : 0 < d)
    {F T : SetN n} (f : Odd F.card) (t : T.Nonempty)
    (hf : Class (gram X) d F) (ht : Class (gram Xᵀ) d T) :
    F.card * (d * ((F.card:ℤ) + T.card + (rat (shift (gram X) d)).rank)) + T.card ≤
      F.card * (d * (n + 2) + F.card * (T.card:ℤ)) := by
  obtain ⟨m,hm⟩ := f
  have bound := integer_cost s dpos (Finset.card_pos.mp (show 0 < F.card by omega)) t hf ht
  apply le_trans _ bound
  apply add_le_add_right
  have b (j : Fin n) : 1 ≤ (∑ i ∈ F, X i j)^2 := by
    have eq (U : SetN n) : ∃ k : ℤ, (∑ i ∈ U, X i j) = U.card - 2*k := by
      induction U using Finset.induction_on with
      | empty => exact ⟨0,by simp⟩
      | @insert i U hi ih =>
        obtain ⟨k,eq⟩ := ih
        rw [Finset.sum_insert hi,Finset.card_insert_of_notMem hi,eq]
        rcases s i j with e|e
        · exact ⟨k,by omega⟩
        exact ⟨k+1,by omega⟩
    obtain ⟨k,e⟩ := eq F
    have u : (∑ i ∈ F, X i j) ≤ -1 ∨ 1 ≤ (∑ i ∈ F, X i j) := by omega
    rcases u with r|r <;> nlinarith only [r]
  simpa using Finset.sum_le_sum (s:=T) (fun j _ => b j)

#print axioms integer_cost
#print axioms odd_cost
end Overlap
