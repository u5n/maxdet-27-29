import Order27.Column
import Order27.Clusters

/-! # Recognizing extensions that preserve the clique decomposition -/
namespace Order27.Extensions
open Matrix
variable {ι : Type} {L : List ℕ} {G : Mat ι}

def Compatible (G : Mat ι) (x : ι → ℚ) :=
  ∀ i, x i = 3 → ∀ j, j ≠ i → x j = G j i

theorem isolated {x : Fin L.sum → ℚ} (h : Ordinary x)
    (v : vacant (digits L x) = true) (i : Fin L.sum) : x i = -1 := by
  induction L with
  | nil => exact Fin.elim0 i
  | cons r L ih =>
    simp only [vacant,digits,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at v
    obtain ⟨i,rfl⟩ := (divide r L).symm.surjective i
    rcases i with i|i
    · exact count_empty h.head v.1 i
    · exact ih h.tail v.2 i

theorem simple_compatible {x : Fin L.sum → ℚ} (h : Ordinary x)
    (s : simple L (digits L x) = true) : Compatible (model 6 L) x := by
  induction L with
  | nil => exact fun i => Fin.elim0 i
  | cons r L ih =>
    simp only [digits,simple] at s
    intro i hi j ji
    obtain ⟨i,rfl⟩ := (divide r L).symm.surjective i
    obtain ⟨j,rfl⟩ := (divide r L).symm.surjective j
    simp only [model, packed, Matrix.sub_apply, submatrix_apply, Equiv.apply_symm_apply,ones_entry]
    have neq : j ≠ i := fun e => ji (congrArg _ e)
    by_cases z : count (head r L x) = 0
    · rw [ite_eq_left z] at s
      rcases i with i|i
      · have em := count_empty h.head z i
        change head r L x i = 3 at hi
        exact False.elim (by linarith only [hi,em])
      rcases j with j|j
      · change head r L x j = 0-1
        rw [count_empty h.head z, zero_sub]
      · have e := ih h.tail s i hi j (fun t => neq (congrArg _ t))
        rw [model,Matrix.sub_apply,ones_entry] at e
        exact e
    · rw [ite_eq_right z,Bool.and_eq_true,decide_eq_true_eq] at s
      rcases i with i|i
      · rcases j with j|j
        · change head r L x j = dense 6 _ j i - 1
          rw [count_full s.1,dense_entry,ite_eq_right (fun t => neq (congrArg _ t))]
          norm_num
        · change tail r L x j = 0 - 1
          rw [isolated h.tail s.2, zero_sub]
      · have em := isolated h.tail s.2 i
        change tail r L x i = 3 at hi
        exact False.elim (by linarith only [hi,em])

theorem compatible_face {x : ι → ℚ} {n : ℚ} (g : G.PosDef) (c : Clustered G)
    (h : Ordinary x) (t : Compatible G x) : Clustered (face G x n) := by
  constructor
  · rintro (i|⟨⟩) (j|⟨⟩) ij
    · exact c.values i j (fun e => ij (congrArg _ e))
    · exact h i
    · exact h j
    · exact (ij rfl).elim
  · rintro (i|⟨⟩) (j|⟨⟩) ij e (k|⟨⟩) ki kj
    · exact c.twins i j (fun a => ij (congrArg _ a)) e k
        (fun a => ki (congrArg _ a)) (fun a => kj (congrArg _ a))
    · change x i = x j
      change G i j = 3 at e
      rcases h i with ni|pi
      · rcases h j with nj|pj
        · exact ni.trans nj.symm
        · exact ((t j pj i (fun a => ij (congrArg _ a))).trans e).trans pj.symm
      · have pj := t i pi j (fun a => ij (congrArg _ a.symm))
        rw [mirror g j i,e] at pj
        exact pi.trans pj.symm
    · exact (t i e k (fun a => ki (congrArg _ a))).symm
    · exact (kj rfl).elim
    · exact t j e k (fun a => kj (congrArg _ a))
    · exact (ki rfl).elim
    · exact (ij rfl).elim
    · exact (ij rfl).elim

end Order27.Extensions
