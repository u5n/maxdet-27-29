import Global27.Packing
import Global27.Limits

/-! # Five independent indices on either side of any strict improvement -/
namespace Global27.Hull
open Order27 Exact
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Mat ι}

theorem transversal (p : High G) (big : Above G) :
    ∃ (L : List ℕ) (f : ι → ι) (B : List ι),
      L ∈ shapes ∧ Summit G f ∧ Shape f B L ∧ G.det ≤ (pull G f).det ∧
      B.length = L.length ∧ ∀ i ∈ B, ∀ j ∈ B, i ≠ j → G i j = -1 := by
  obtain ⟨f,t,h⟩ := coarsen p
  obtain ⟨L,m,_,_,B,s⟩ := partition t.high t.free (lt_of_lt_of_le big h)
  refine ⟨L,f,B,m,t,s,h,by rw [←s.sizes,List.length_map],?_⟩
  intro i hi j hj ne
  obtain ⟨k,rfl⟩ := s.live i hi
  obtain ⟨l,rfl⟩ := s.live j hj
  exact t.free k l ne

theorem five (p : High G) (big : Above G) :
    ∃ S : Finset ι, S.card=5 ∧ ∀ i ∈ S, ∀ j ∈ S, i ≠ j → G i j = -1 := by
  obtain ⟨L,_,B,m,_,s,_,e,h⟩ := transversal p big
  have n : 5 ≤ B.length := by rw [e];exact (sizes m).1
  refine ⟨(B.take 5).toFinset,?_,fun i hi j hj =>
    h i (List.mem_of_mem_take (List.mem_toFinset.mp hi))
      j (List.mem_of_mem_take (List.mem_toFinset.mp hj))⟩
  rw [List.toFinset_card_of_nodup (s.distinct.take : (B.take 5).Nodup),List.length_take,min_eq_left n]

variable {A X : Sq 27} {k : ℕ}

def Anchor (A : Sq 27) (s : Set27) :=
  s.card=5 ∧ ∀ i ∈ s, ∀ j ∈ s, i ≠ j → A i j = -1

theorem above (c : Candidate A (2^26*k)) (hk : 198087192576 < k) :
    Above (liftQ A) := by
  rw [Above,candidate_det c,R]
  exact mul_lt_mul_of_pos_left
    (pow_lt_pow_left₀ (by exact_mod_cast hk) (by norm_num) (by decide)) (by positivity)

theorem five_candidate (c : Candidate A (2^26*k)) (hk : 198087192576 < k) :
    ∃ s, Anchor A s := by
  obtain ⟨s,n,m⟩ := five (candidate_high c hk.le) (above c hk)
  refine ⟨s,n,fun i hi j hj ne => ?_⟩
  have h := m i hi j hj ne
  rw [liftQ_apply] at h
  exact_mod_cast h

theorem clique (c : Candidate A (2^26*k)) (hk : 198087192576 < k)
    (S : Set27) (e : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → A i j ≠ -1) : S.card ≤ 11 := by
  let u := fun i => if i ∈ S then none else some i
  have h : Cliques (liftQ A) u := by
    intro i j ne m
    rw [liftQ_apply]
    by_cases hi : i ∈ S
    · by_cases hj : j ∈ S
      · exact_mod_cast (e i hi j hj ne)
      simp [u,hi,hj] at m
    by_cases hj : j ∈ S <;> simp [u,ne,hi,hj] at m
  apply (pack_limits (candidate_high c hk.le) (above c hk) h S).1
  refine Finset.card_le_one.mpr ?_
  intro a ha b hb
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hb
  simp [u,hi,hj]

theorem anchor_sign (s : Signs X) (n : Normal X) (big : 13293406466724593664 < X.det.natAbs) :
    ∃ a, Anchor (gram X) a := by
  obtain ⟨k,hk,eq⟩ := step_above s 198087192576 (by omega)
  have c := candidate s n (fun e => by rw [e] at big;omega)
  rw [eq] at c
  exact five_candidate c hk

theorem both_anchors (s : Signs X) (n : Normal X) (big : 13293406466724593664 < X.det.natAbs) :
    (∃ a, Anchor (gram X) a) ∧ ∃ b, Anchor (gram X.transpose) b :=
  ⟨anchor_sign s n big,anchor_sign (trans_sign s) (trans_normal n)
    (by rw [Matrix.det_transpose];exact big)⟩

end Global27.Hull
