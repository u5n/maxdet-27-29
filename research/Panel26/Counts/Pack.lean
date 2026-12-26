import Panel26.Counts.Walk

namespace Panel26.Counts
open Hull

theorem total_put (d : Cell) (L : List Cell) (f : ℤ → ℤ → ℤ → ℤ) :
    total f (put d L) = d.count*f d.a d.b d.c + total f L := by
  induction L with
  | nil => rfl
  | cons e L h =>
    rw [put]
    split
    · next a =>
        obtain ⟨x,y,z⟩ := a
        simp only [total,x,y,z,add_mul,add_assoc]
    split
    · rfl
    simp only [total,h,add_left_comm]

theorem total_pack (M : Param) (L : Bag) (f : ℤ → ℤ → ℤ → ℤ)
    (even : ∀ a b c, f (-a) (-b) (-c) = f a b c) :
    total f (pack M L) = score (fun x => f (P M x) (Q M x) (R M x)) L := by
  induction L with
  | nil => rfl
  | cons d L h =>
    obtain ⟨x,n⟩ := d
    rw [pack,score]
    split
    · next e => simp only [e,h,zero_mul,zero_add]
    rw [total_put,h]
    unfold orient
    split
    · simp only [even]
    rfl

structure Measure (M : Param) (n : Key → ℤ) : Prop where
  nn : ∀ d, 0 ≤ n d
  left : 0 < n ⟨1,0,0,0⟩
  right : 0 < n ⟨0,1,0,0⟩
  pp : score Key.pp (bag n M.all) = 14 + M.a*M.a
  qq : score Key.qq (bag n M.all) = 14 + M.c*M.c
  pq : score Key.pq (bag n M.all) = M.a*M.c
  ph : score Key.ph (bag n M.all) = -M.s*M.a
  qh : score Key.qh (bag n M.all) = -M.s*M.c
  pk : score Key.pk (bag n M.all) = -M.r*M.a
  qk : score Key.qk (bag n M.all) = -M.r*M.c
  w : score Key.w (bag n M.all) = M.w
  u : score Key.u (bag n M.all) = M.u
  v : score Key.v (bag n M.all) = M.v

variable {M : Param} {n : Key → ℤ} {E : Bag}

theorem score_cat (n : Key → ℤ) (M : Param) (f : Key → ℤ) :
    score f (bag n M.all) = score f (bag n M.extra) + score f (bag n free) := by
  simp only [bag,Param.all,List.map_append,score_append]

theorem Measure.extras (h : Measure M n) :
    score Key.w (bag n M.extra) = M.w ∧ score Key.u (bag n M.extra) = M.u ∧
    score Key.v (bag n M.extra) = M.v ∧ score Key.pq (bag n M.extra) = M.a*M.c := by
  have a := h.w
  have b := h.u
  have c := h.v
  have d := h.pq
  rw [score_cat] at a b c d
  norm_num [free,bag,score,Key.w,Key.u,Key.v,Key.pq] at a b c d
  exact ⟨a,b,c,d⟩

theorem Measure.unique (h : Measure M n)
    (eq : ∀ f, score f E = score f (bag n M.extra)) :
    remaining M E = bag n free := by
  have a := h.pp
  have b := h.qq
  have c := h.ph
  have d := h.qh
  have e := h.pk
  have g := h.qk
  rw [score_cat,← eq] at a b c d e g
  norm_num [free,bag,score,Key.pp,Key.qq,Key.ph,Key.qh,Key.pk,Key.qk] at a b c d e g
  change remaining M E = tailBag (n ⟨1,0,0,0⟩) (n ⟨0,1,0,0⟩) (n ⟨1,0,-1,0⟩)
    (n ⟨0,1,-1,0⟩) (n ⟨1,0,0,-1⟩) (n ⟨0,1,0,-1⟩)
  dsimp only [remaining]
  congr 1 <;> linarith only [a,b,c,d,e,g]

theorem Measure.valid_free (h : Measure M n) : valid (bag n free) = true := by
  simp [bag,free,valid,h.left,h.right,h.nn]

theorem Measure.pack_mem (h : Measure M n) (cost : costTest M = true)
    (lim : M.w ≤ 3 ∧ M.u ≤ 6 ∧ M.v ≤ 6)
    (yes : proved M = true) :
    ∃ L ∈ family M.r, ∀ f : ℤ → ℤ → ℤ → ℤ, (∀ a b c, f (-a) (-b) (-c) = f a b c) →
      score (fun x => f (P M x) (Q M x) (R M x)) (bag n M.all) = total f L := by
  obtain ⟨a,b,c,d⟩ := h.extras
  obtain ⟨E,good,eq⟩ := solve h.nn cost lim a b c yes
  rw [check,h.unique eq,h.valid_free,eq,d,ite_eq_left (by simp),decide_eq_true_eq] at good
  refine ⟨_,good,fun f even => ?_⟩
  rw [total_pack M _ _ even,score_append,eq,score_cat]

end Panel26.Counts
