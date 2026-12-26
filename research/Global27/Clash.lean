import Global27.Independence
import Global27.Branches

/-! # Rejecting any active label containing the forbidden minor -/
namespace Global27.Width
open Order27 Matrix Exact Packed
open Archive27 (lane)
variable {r d x z : ℕ} {s : Set27} {G : Sq 27} {f : Fin r → I}

theorem high_of_cut (c : Candidate G d) (large : cut < G.det) : High (liftQ G) := by
  rw [c.square] at large
  have ge : (13293406466724593664:ℤ) ≤ d := by
    by_contra! low
    exact large.not_ge (pow_le_pow_left₀ (Int.natCast_nonneg d)
      (show (d:ℤ) ≤ 13293406466724593664-1 by omega) _)
  refine ⟨candidate_relax c,by decide,level_low_iff.mpr ?_⟩
  rw [liftQ_det,c.square,Int.cast_pow,Int.cast_natCast,
    show 4^26*R^2=(13293406466724593664:ℚ)^2 by norm_num [R]]
  exact pow_le_pow_left₀ (by norm_num) (by exact_mod_cast ge) _

/-- The positions are packed little-endian with five bits per index. -/
def clash (r x z : ℕ) :=
  all 15 fun i => decide (lane 5 z i < r) &&
    all 15 fun j => i==j || lane 6 x (lane 5 z i*r+lane 5 z j)==31

theorem collision (h : clash r x z=true) (c : Candidate G d) (large : cut < G.det)
    (b : Place G s (mat (unpack r x) r) f) : False := by
  simp only [clash,all_true,Bool.and_eq_true,decide_eq_true_eq,
    Bool.or_eq_true,beq_iff_eq] at h
  let pick := fun i : Fin 15 => (⟨lane 5 z i,(h i i.isLt).1⟩ : Fin r)
  let w := fun i => f (pick i)
  have e (i j : Fin 15) (ne : i ≠ j) : G (w i) (w j) = -1 := by
    have p := ((h i i.isLt).2 j j.isLt).resolve_left (fun eq => ne (Fin.ext eq))
    change G (f (pick i)) (f (pick j)) = _
    rw [b.cell]
    change cell (unpack r x) (pick i) (pick j) = _
    rw [unpack,cell_block _ (pick i).isLt (pick j).isLt,Box.v,
      Archive27.lane_nested (pick j).isLt]
    change (lane 6 x (lane 5 z i*r+lane 5 z j):ℤ)-32 = -1
    rw [p]
    norm_num
  have inj : Function.Injective w := by
    intro i j eq
    by_contra ne
    have y := e i j ne
    rw [eq,c.diag] at y
    norm_num at y
  have a : Calm (liftQ G) (Finset.univ.image w) := by
    intro i hi j hj ne
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hj
    rw [liftQ_apply,e i j (fun v => ne (congrArg w v))]
    norm_num
  have v := bound (high_of_cut c large) a
  rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin] at v
  omega

theorem reject {A : List ℕ} {L : List (ℕ × ℕ)}
    (ok : (L.map Prod.fst == A && L.all (fun t => clash r t.1 t.2))=true) :
    Solved r A := by
  rw [Bool.and_eq_true,beq_iff_eq] at ok
  rintro _ _ _ c _ h _ _ ⟨x,m,f,b⟩
  rw [←ok.1] at m
  obtain ⟨q,mq,rfl⟩ := List.mem_map.mp m
  exact (collision (List.all_eq_true.mp ok.2 q mq) c h b).elim

end Global27.Width
