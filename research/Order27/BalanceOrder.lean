import Order27.BalanceWeight

/-! # Passing between weak compositions and sorted positive partitions -/
namespace Order27.Balance
open Exact.Blocks
variable {h n cap : ℕ} {L : List ℕ}

theorem fits_positive (v : fits cap L = true) : Positive L := by
  induction L generalizing cap with
  | nil => simp [Positive]
  | cons r L ih =>
    simp only [fits,Bool.and_eq_true,decide_eq_true_eq] at v
    intro x hx
    rcases List.mem_cons.mp hx with rfl|m
    · exact v.1.1
    · exact ih v.2 x m

theorem fits_sorted (v : fits cap L = true) : List.Pairwise (· ≥ ·) L ∧
    ∀ x ∈ L, x ≤ cap := by
  induction L generalizing cap with
  | nil => simp
  | cons r L ih =>
    simp only [fits,Bool.and_eq_true,decide_eq_true_eq] at v
    obtain ⟨u,b⟩ := ih v.2
    refine ⟨List.pairwise_cons.mpr ⟨b,u⟩,?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl|m
    · exact v.1.2
    · exact (b x m).trans v.1.2

theorem sorted_fits (pos : Positive L) (ord : List.Pairwise (· ≥ ·) L)
    (le : ∀ x ∈ L, x ≤ cap) : fits cap L = true := by
  induction L generalizing cap with
  | nil => rfl
  | cons r L ih =>
    obtain ⟨a,b⟩ := List.pairwise_cons.mp ord
    simp only [fits,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨⟨pos.head,le r (.head _)⟩,ih pos.tail b a⟩

theorem sort_positive (pos : Positive L) :
    ∃ M, L.Perm M ∧ fits L.sum M = true := by
  let f := fun x y : ℕ => decide (x ≥ y)
  have e := (List.mergeSort_perm L f).symm
  have s : List.Pairwise (· ≥ ·) (L.mergeSort f) := by
    have t := List.pairwise_mergeSort (le:=f)
      (by intro a b c; simp only [f,decide_eq_true_eq];omega)
      (by intro a b; simp only [f,Bool.or_eq_true,decide_eq_true_eq];omega) L
    simpa only [f,decide_eq_true_eq] using t
  refine ⟨_,e,sorted_fits (pos.perm e) s ?_⟩
  intro x hx
  exact List.single_le_sum (fun _ _ => Nat.zero_le _) x (e.mem_iff.mpr hx)

theorem omit_zero (hh : 0 < h) (L : List ℕ) :
    ∃ M, Positive M ∧ M.sum = L.sum ∧ volume h M = volume h L ∧ total h M = total h L := by
  induction L with
  | nil => exact ⟨[],by simp [Positive],rfl,rfl,rfl⟩
  | cons r L ih =>
    by_cases zr : r = 0
    · subst r
      have ne : (h:ℚ) ≠ 0 := by positivity
      simpa [volume_cons,total_cons,gain,load,ne] using ih
    obtain ⟨M,p,s,e,t⟩ := ih
    refine ⟨r::M,?_,by rw [List.sum_cons,List.sum_cons,s],
      by rw [volume_cons,volume_cons,e],by rw [total_cons,total_cons,t]⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl|m
    · omega
    · exact p x m

theorem sort_any (hh : 0 < h) (L : List ℕ) :
    ∃ M, fits L.sum M = true ∧ M.sum = L.sum ∧ index h M = index h L := by
  obtain ⟨R,p,s,e,t⟩ := omit_zero hh L
  obtain ⟨M,u,v⟩ := sort_positive p
  refine ⟨M,s ▸ v,u.sum_eq.symm.trans s,?_⟩
  rw [← index_perm h u,index,index,e,t]

end Order27.Balance
