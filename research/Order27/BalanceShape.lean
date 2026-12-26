import Order27.BalanceSeven
import Order27.BalanceOrder

/-! # The canonical balanced shape for each number of cells -/
namespace Order27.Balance
open Exact.Blocks

def shape (n k : ℕ) :=
  List.replicate (n%k) (n/k+1) ++ List.replicate (k-n%k) (n/k)

variable {h n k a : ℕ} {L : List ℕ}

theorem shape_length (n : ℕ) (hk : 0 < k) : (shape n k).length = k := by
  rw [shape,List.length_append,List.length_replicate,List.length_replicate]
  exact Nat.add_sub_of_le (Nat.mod_lt n hk).le

theorem shape_sum (n : ℕ) (hk : 0 < k) : (shape n k).sum = n := by
  have le := (Nat.mod_lt n hk).le
  simp only [shape,List.sum_append,List.sum_replicate,smul_eq_mul]
  calc
    _ = n%k+(n%k+(k-n%k))*(n/k) := by ring
    _ = n := by rw [Nat.add_sub_of_le le,Nat.mod_add_div]

theorem shape_sorted (n k : ℕ) : List.Pairwise (· ≥ ·) (shape n k) := by
  have rep (t a : ℕ) : List.Pairwise (· ≥ ·) (List.replicate t a) := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [List.replicate_succ,List.pairwise_cons]
      exact ⟨fun x hx => ((List.mem_replicate.mp hx).2).le,ih⟩
  rw [shape,List.pairwise_append]
  refine ⟨rep _ _,rep _ _,?_⟩
  intro x hx y hy
  rw [(List.mem_replicate.mp hx).2,(List.mem_replicate.mp hy).2]
  omega

theorem shape_fits (hk : 0 < k) (le : k ≤ n) : fits n (shape n k) = true := by
  apply sorted_fits _ (shape_sorted n k)
  · intro x hx
    rw [← shape_sum n hk]
    exact List.single_le_sum (fun _ _ => Nat.zero_le _) x hx
  · intro x hx
    rcases List.mem_append.mp hx with m|m
    · rw [(List.mem_replicate.mp m).2]
      exact Nat.succ_pos _
    · rw [(List.mem_replicate.mp m).2]
      exact Nat.div_pos le hk

theorem split_two (b : ∀ x ∈ L, x = a ∨ x = a+1) :
    ∃ r s, L.Perm (List.replicate r (a+1) ++ List.replicate s a) := by
  induction L with
  | nil => exact ⟨0,0,List.Perm.refl _⟩
  | cons x L ih =>
    obtain ⟨r,s,e⟩ := ih (fun y m => b y (.tail _ m))
    rcases b x (.head _) with rfl|rfl
    · refine ⟨r,s+1,?_⟩
      rw [List.replicate_succ]
      exact (e.cons _).trans List.perm_middle.symm
    · refine ⟨r+1,s,?_⟩
      rw [List.replicate_succ,List.cons_append]
      exact e.cons _

theorem canonical (b : Balanced L) (ne : L ≠ []) :
    L.Perm (shape L.sum L.length) := by
  obtain ⟨a,R,e,lb⟩ := smallest ne
  have u (x) (m : x ∈ R) : x = a ∨ x = a+1 := by
    have l := lb x m
    have t := b x (e.mem_iff.mpr (.tail _ m)) a (e.mem_iff.mpr (.head _))
    omega
  obtain ⟨r,s,f⟩ := split_two u
  have v : L.Perm (List.replicate r (a+1) ++ List.replicate (s+1) a) := by
    rw [List.replicate_succ]
    exact (e.trans (f.cons a)).trans List.perm_middle.symm
  have len := v.length_eq
  simp only [List.length_append,List.length_replicate] at len
  have t : L.sum = a*L.length+r := by
    rw [v.sum_eq,len]
    simp only [List.sum_append,List.sum_replicate,smul_eq_mul]
    ring
  have q : L.sum/L.length = a := by
    apply Nat.div_eq_of_lt_le
    · omega
    · rw [Nat.add_mul,one_mul]
      omega
  have m : L.sum%L.length = r := by
    have v := Nat.mod_add_div L.sum L.length
    rw [q,mul_comm L.length] at v
    omega
  rw [shape,q,m,show L.length-r = s+1 by omega]
  exact v

theorem sorted_canonical (v : fits n L = true) (b : Balanced L) (ne : L ≠ []) :
    L = shape L.sum L.length :=
  List.Perm.eq_of_pairwise (fun _ _ _ _ x y => le_antisymm y x) (fits_sorted v).1
    (shape_sorted _ _) (canonical b ne)

end Order27.Balance
