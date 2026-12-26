import Global29.Profiles
import Global29.Mean

/-!
# The oriented prefix rejection theorem

The hypothesis on the old minor follows from maximality among its
size or from one greedy extension that is maximal among the next size.
The coordinates in the distinguishing set may be any subset of the tail.
No compatibility of maximal minors at different sizes is needed.
-/
namespace Global29
open Exact Matrix Fibre Upper29.Cover

variable {X G : Sq 29} {R U F J M Y : FSet} {j : I} {d : ℕ}
    {a : Rates} {b T : ℤ}

def Limit (G : Sq 29) (R : FSet) : Prop :=
  ∀ i ∈ R, ∀ j ∉ R, vol G (insert j R) * vol G (R.erase i) ≤ vol G R ^ 2

theorem limit_maximum (c : Candidate G d) (mx : Maximum G R) : Limit G R :=
  fun _ hi _ hj => extend_bound c.pd c.sym (mx.greedy hj) hi

theorem limit_grow (c : Candidate G d) (mx : Maximum G (insert j R))
    (gr : Greedy G R j) : Limit G R := by
  intro i hi k hk
  have h := mx (insert k R) (by
    rw [Finset.card_insert_of_notMem gr.1,Finset.card_insert_of_notMem hk])
  exact (mul_le_mul_of_nonneg_right h (vol_pos c.pd _).le).trans
    (extend_bound c.pd c.sym gr hi)

def Isolated (G : Sq 29) (R F : FSet) : Prop :=
  ∀ i ∈ F, ∀ k ∈ R, i ≠ k → G i k = 1

theorem Isolated.twins (iso : Isolated (gram X) R F)
    (c : Candidate (gram X) d) : TwinsOn (A X) R F := by
  have one (i) (h : i ∈ F) (k) (hk : k ∈ R) : A X i k = 1 := by
    by_cases eq : i=k
    · subst k;simp [A,rat,shift,c.diag]
    simp [A,rat,shift,eq,iso i h k hk eq]
  exact fun i hi j hj k hk => (one i hi k hk).trans (one j hj k hk).symm

theorem Cut.cost (cut : Cut X R U J Y) (c : Candidate (gram X) d)
    (iso : Isolated (gram X) R F) (sub : F ⊆ R)
    (size : 1 < U.card + Rᶜ.card) :
    demand F.card J.card ((28*(Rᶜ.card-J.card+1))/(U.card+Rᶜ.card-1) : ℕ)
      ≤ ∑ j ∈ J, expense (gram X) F j := by
  have mx := cut.rank
  rw [Finset.card_sdiff_of_subset cut.outside] at mx
  have rank : Y.card ≤ (28*(Rᶜ.card-J.card+1))/(U.card+Rᶜ.card-1) := by
    apply (Nat.le_div_iff_mul_le (by omega)).mpr
    rw [Nat.mul_sub,Nat.mul_one,Nat.mul_comm Y.card]
    omega
  have h := cut.payments c sub (iso.twins c)
  have rk : (Y.card:ℤ) ≤ ↑((28*(Rᶜ.card-J.card+1))/(U.card+Rᶜ.card-1) : ℕ) := by
    exact_mod_cast rank
  unfold demand
  exact max_le (by linarith only [h.1,rk])
    (by linarith only [h.2,mul_le_mul_of_nonneg_left rk (show 0 ≤ (J.card:ℤ)+2 by positivity)])

def allowance (G : Sq 29) (F J : FSet) (a : Rates) (i : I) :=
  if i ∈ J then a.offer (expense G F i) else a.hi

theorem Cut.sum (cut : Cut X R U J Y) (c : Candidate (gram X) d)
    (iso : Isolated (gram X) R F) (sub : F ⊆ R)
    (rates : a.Valid Rᶜ.card F.card M.card U.card b (vol (gram X) R) T) :
    ∑ i ∈ Rᶜ, allowance (gram X) F J a i ≤ Rᶜ.card*a.avg := by
  have need := mul_le_mul_of_nonneg_left (cut.cost c iso sub rates.size) rates.sp
  have pay := (rates.split J.card (Finset.card_le_card cut.outside)).trans need
  have eq (i : I) : allowance (gram X) F J a i =
      a.hi + if i ∈ J then a.shift-a.slope*expense (gram X) F i else 0 := by
    unfold allowance Rates.offer
    split <;> ring
  have fl : Rᶜ.filter (· ∈ J) = J := Finset.filter_mem_eq_inter.trans
    (Finset.inter_eq_right.mpr cut.outside)
  rw [Finset.sum_congr rfl (fun i _ => eq i),Finset.sum_add_distrib,
    ← Finset.sum_filter,fl,Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,
    Finset.sum_const,nsmul_eq_mul,nsmul_eq_mul]
  linarith only [pay]

theorem reject (s : Signs X) (c : Candidate (gram X) d)
    (sm : Catalogue29.Smaller (gram X) (gram Xᵀ))
    (pins : U ⊆ R) (pin : ∀ i ∈ U, Pinned (A X) R i)
    (iso : Isolated (gram X) R F) (sub : F ⊆ R) (rem : M = R \ F)
    (bc : blockCost (gram X) M F.card ≤ b)
    (rates : a.Valid Rᶜ.card F.card M.card U.card b (vol (gram X) R) T)
    (cap : ∀ i ∈ Rᶜ, scale * vol (gram X) (insert i R) ≤ vol (gram X) R * a.hi) :
    (gram X).det ≤ T := by
  by_contra! high
  obtain ⟨J,Y,cut⟩ := prefix_cut s sm pins pin
  have low := schur_floor c high scale_pos cap rates.lo
  have pl : Flat.Plain (gram X) F 1 := fun i h k hk => iso i h k (sub hk)
  have flat (i) (hi : i ∈ F) (k) (hk : k ∈ M) : gram X i k = 1 := by
    obtain ⟨mem,out⟩ := Finset.mem_sdiff.mp (show k ∈ R \ F from rem ▸ hk)
    exact iso i hi k mem fun e => out (e ▸ hi)
  let B := allowance (gram X) F J a
  have each (i) (hi : i ∈ Rᶜ) :
      scale*vol (gram X) (insert i R) ≤ vol (gram X) R * B i := by
    unfold B allowance
    split
    · exact offer_bound c sub rem pl flat (Finset.mem_compl.mp hi) bc rates (low i hi) (cap i hi)
    exact cap i hi
  have pos (i) (hi : i ∈ Rᶜ) : 0 ≤ B i :=
    (pos_of_mul_pos_right
      ((mul_pos scale_pos (vol_pos c.pd _)).trans_le (each i hi)) (vol_pos c.pd _).le).le
  have bound := mean_bound Rᶜ B rates.ap pos (cut.sum c iso sub rates)
  have result := (schur_all c scale_pos each).trans
    ((mul_le_mul_of_nonneg_left bound (vol_pos c.pd _).le).trans rates.avg)
  exact (not_le.mpr (mul_lt_mul_of_pos_left high (pow_pos scale_pos _))) result

#check limit_grow
#check reject
#print axioms reject
end Global29
