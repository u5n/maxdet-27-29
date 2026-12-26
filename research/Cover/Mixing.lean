import Cover.Chart

/-!
# Closing the last two rows over the same 27-point placement

A change of the relative order inside an old twin class changes the
mixed minor by a multiple of 4D/7. We prove the scaled identity over
the integers, including its precise signed correction.
-/
namespace Upper29.Cover.Ends
open Exact Matrix
open scoped Matrix

variable {g : Raw} {G : Sq 29} {R : Set29} {i j : I} {w : J → I}
    {A : Sq 27} {d : ℕ} {v : Vec 27} {x y : Input}
    {π : Equiv.Perm J} {s : Sheet}

def varied (A : Sq 27) (a b : Vec 27) (c : ℤ) : Upper29.Large 27 :=
  fromBlocks A (Matrix.of fun u _ => a u) (Matrix.of fun _ k => b k)
    (Matrix.of fun _ _ => c)

theorem placed_mixed (p : Place G R A w) (c : Candidate G d) (i j : I) :
    mixed G R i j = (varied A (row G w i) (row G w j) (G i j)).det := by
  let e := Equiv.sumCongr p.index (Equiv.refl Unit)
  let B := G.submatrix (Sum.elim (ix (s:=R)) (fun _ : Unit => i))
    (Sum.elim (ix (s:=R)) (fun _ : Unit => j))
  have E : Bᵀ.submatrix e e = varied A (row G w i) (row G w j) (G i j) := by
    ext (a|⟨⟩) (b|⟨⟩)
    · change G (w b) (w a) = A a b
      rw [p.cell]
      exact congrArg (fun M : Sq 27 => M a b) (p.sym c)
    · exact congrArg (fun M : Sq 29 => M (w a) i) c.sym
    all_goals rfl
  rw [← E,det_submatrix_equiv_self,det_transpose]
  rfl

theorem varied_eval (a b : Vec 27) (z : ℤ) (p : 0 < A.det)
    (sys : A *ᵥ v = A.det • a) :
    (varied A a b z).det = A.det*z - v ⬝ᵥ b := by
  let B := varied A a b z
  let u : Vec 27 := fun i => B.adjugate (.inl i) last
  have lastEq : B.adjugate last last = A.det := last_cofactor _
  have sol : A *ᵥ u = -(A.det • a) := by
    funext i
    have h := congrArg (fun M : Upper29.Large 27 => M (.inl i) last) (mul_adjugate B)
    simp only [Matrix.mul_apply,Fintype.sum_sum_type,Fintype.sum_unique,Matrix.smul_apply,
      smul_eq_mul,Matrix.one_apply,mul_ite,mul_one,mul_zero] at h
    change (A *ᵥ u) i + a i * B.adjugate last last = (if Sum.inl i = last then B.det else 0) at h
    rw [lastEq,ite_eq_right (by simp [last])] at h
    rw [Pi.neg_apply,Pi.smul_apply,smul_eq_mul,mul_comm]
    exact eq_neg_of_add_eq_zero_left h
  have uv : u = -v := by
    apply mulVec_injective_of_det_ne_zero (M:=A) p.ne'
    rw [mulVec_neg,sys,sol]
  have h := congrArg (fun M : Upper29.Large 27 => M last last) (mul_adjugate B)
  simp only [Matrix.mul_apply,Fintype.sum_sum_type,Fintype.sum_unique,
    Matrix.smul_apply,smul_eq_mul,Matrix.one_apply_eq,mul_one] at h
  change b ⬝ᵥ u + z * B.adjugate last last = B.det at h
  rw [lastEq,uv,dotProduct_neg,dotProduct_comm] at h
  exact h.symm.trans (by ring)

def Dual (g : Raw) (x : Input) (v : Vec 27) : Prop :=
  g.mat 27 *ᵥ v = (g.mat 27).det • values x 27

theorem dual_exists (g : Raw) (x : Input) : ∃ v, Dual g x v := by
  refine ⟨(g.mat 27).adjugate *ᵥ values x 27,?_⟩
  rw [Dual,mulVec_mulVec,mul_adjugate,smul_mulVec,one_mulVec]

theorem twin_difference (sy : (g.mat 27)ᵀ=g.mat 27)
    (h : Dual g x v) (a b : J) (same : g.col a=g.col b) :
    7*v a - (g.mat 27).det*x a = 7*v b - (g.mat 27).det*x b := by
  let base (k : J) : ℤ := ∑ u : J, v u * (1+4*value (g.col k) u)
  have rep (k : J) : base k + 28*v k = (g.mat 27).det * (1+4*x k) := by
    have f := congrFun (show (g.mat 27) *ᵥ v = _ from h) k
    rw [← sy] at f
    -- Only the left matrix in the system is needed transposed.
    rw [det_transpose] at f
    change (∑ u : J, g.mat 27 u k * v u) = (g.mat 27).det * (1+4*x k) at f
    rw [← f]
    have line (u : J) : g.mat 27 u k * v u =
        v u * (1+4*value (g.col k) u) + (if u=k then 28*v k else 0) := by
      simp only [Raw.mat,Matrix.of_apply,Raw.cell,Fin.val_inj]
      split
      · rename_i e;rw [e];ring
      ring
    simp only [base,line,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte]
  have eq : base a=base b := by unfold base;rw [same]
  linarith only [rep a,rep b,eq]

def loss (x y : Input) (π : Equiv.Perm J) : ℤ :=
  ∑ k : J, x k * (y k - y (π k))

theorem dual_loss (sy : (g.mat 27)ᵀ=g.mat 27) (h : Dual g x v)
    (kept : ∀ k : J, g.col (π k)=g.col k) (y : Input) :
    7*(v ⬝ᵥ values y 27 - v ⬝ᵥ (values y 27 ∘ π)) = 4*(g.mat 27).det*loss x y π := by
  let z (k : J) := 7*v k - (g.mat 27).det * x k
  have sum : ∑ k : J, z k * y (π k) = ∑ k : J, z k * y k := by
    rw [← Equiv.sum_comp π (fun k : J => z k * y k)]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact congrArg (· * y (π k)) (twin_difference sy h _ _ (kept k)).symm
  have vanish : ∑ k : J, 4*z k*(y k-y (π k)) = 0 := by
    simp only [mul_assoc,mul_sub,Finset.sum_sub_distrib,← Finset.mul_sum]
    rw [sum,sub_self]
  rw [← add_zero (4*(g.mat 27).det*loss x y π),← vanish,dotProduct,dotProduct,
    ← Finset.sum_sub_distrib,Finset.mul_sum,loss,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [values,Function.comp_apply,z]
  ring

def baseMixed (g : Raw) (v : Vec 27) (y : Input) : ℤ :=
  (g.mat 27).det - v ⬝ᵥ values y 27

theorem Chart.mixed_eq (a : Chart s G R i j) (c : Candidate G d) (ne : i≠j)
    (h : Dual s.g a.x v) :
    7*mixed G R i j = 7*baseMixed s.g v a.y +
      4*(s.g.mat 27).det*(7*letter (G i j)+loss a.x a.y a.π) := by
  have p : 0 < (s.g.mat 27).det := by rw [← a.place.det];exact vol_pos c.pd _
  rw [placed_mixed a.place c,a.rowX,a.rowY,varied_eval _ _ _ p h,baseMixed]
  have eq := dual_loss (a.place.sym c) h a.align.1 a.y
  linear_combination eq - 7*(s.g.mat 27).det * (encode c i j ne).2.2

end Upper29.Cover.Ends
