import Global27.Clash
import Global27.Rapid
import Global27.Join
import Global27.Alive
import Cover.Maximum

set_option maxHeartbeats 5000000
set_option maxRecDepth 6000

/-!
# An upper envelope for every completion of a prescribed principal block

The outer points may be cloned while the core is held fixed.  Each
surviving class has one original profile at the core.  A lower bound on
all their inverse energies controls diagonal blocks of the residual plus
the matrix of ones.  A separate estimate controls the cost of subtracting
that matrix again.  Off-block entries of the residual need no sign rule.
-/
namespace Global27.Envelope
open Order27 Matrix Hull
open Width (atDiag class_sum test_q omitAt fibre_step reserve)

variable {α β : Type} [Fintype α] [DecidableEq α] [DecidableEq β]
  {H : Mat α} {u : α → β} {d : ℚ}

def weight (d : ℚ) (s : ℕ) := 1+s*d/24

theorem weight_pos (nn : 0 ≤ d) (s : ℕ) : 0 < weight d s := by
  unfold weight
  positivity

structure Bands (H : Mat α) (u : α → β) (d : ℚ) : Prop where
  pd : H.PosDef
  nn : 0 ≤ d
  cell : ∀ b, ∃ a ≤ d, ∀ i j, u i=b → u j=b → H i j=atDiag i j+a

omit [Fintype α] [DecidableEq β] in
theorem Bands.restrict (c : Bands H u d) (i : α) :
    Bands (Order27.front H i) (omitAt u i) d := by
  refine ⟨c.pd.submatrix Subtype.val_injective,c.nn,?_⟩
  intro b
  obtain ⟨a,ha,f⟩ := c.cell b
  refine ⟨a,ha,fun j k hj hk => ?_⟩
  simpa only [Order27.front,Matrix.submatrix_apply,atDiag,Subtype.val_inj] using
    f j k hj hk

theorem unit_step (s : ℕ) {a : ℚ} (nn : 0 ≤ d) (ha : a ≤ d) :
    let t := d/(24+s*d)
    24+a-(2*(s*(a*t))-s*(t*(24*t+s*(a*t)))) ≤ 24*weight d (s+1)/weight d s := by
  dsimp only
  have den : 0 < 24+s*d := by positivity
  have w : weight d s = (24+s*d)/24 := by unfold weight;ring
  rw [w]
  unfold weight
  push_cast
  field_simp
  linarith only [ha]

theorem face (p : H.PosDef) (u : α → β) (b : β) (x : α → ℚ) (a t : ℚ)
    (val : ∀ i, u i=b → x i=a)
    (band : ∀ i j, u i=b → u j=b → H i j=atDiag i j+a) :
    2*(fibre u b*(a*t))-fibre u b*(t*(24*t+fibre u b*(a*t))) ≤ q H x x := by
  let v := fun j => if u j=b then t else 0
  have dot : x ⬝ᵥ v = fibre u b*(a*t) := by
    rw [dotProduct,←class_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases e : u i=b
    · simp [v,e,val _ e]
    simp [v,e]
  have row (i : α) (e : u i=b) : (H *ᵥ v) i=24*t+fibre u b*(a*t) := by
    calc
      _ = ∑ j, ((if j=i then 24*t else 0)+(if u j=b then a*t else 0)) := by
        apply Finset.sum_congr rfl
        intro j _
        change H i j * v j = _
        by_cases y : u j=b
        · rw [band i j e y]
          by_cases z : j=i
          · simp [v,z,e,atDiag,add_mul]
          simp [v,y,z,Ne.symm z,atDiag]
        have ne : j ≠ i := fun h => y (h ▸ e)
        simp [v,y,ne]
      _ = _ := by rw [Finset.sum_add_distrib,class_sum u b];simp
  have eval : v ⬝ᵥ H *ᵥ v = fibre u b*(t*(24*t+fibre u b*(a*t))) := by
    rw [dotProduct]
    conv => rhs; rw [←class_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases e : u i=b
    · rw [row i e,ite_eq_left e,show v i=t from ite_eq_left e]
    simp [v,e]
  rw [←eval,←dot]
  exact test_q p x v

theorem Bands.next (c : Bands H u d) (i : α) :
    H.det ≤ (Order27.front H i).det *
      (24*weight d (fibre (omitAt u i) (u i)+1)/weight d (fibre (omitAt u i) (u i))) := by
  obtain ⟨a,ha,e⟩ := c.cell (u i)
  rw [det_one c.pd,e i i rfl rfl,atDiag,ite_eq_left rfl]
  have p := (c.restrict i).pd
  apply mul_le_mul_of_nonneg_left _ p.det_pos.le
  apply le_trans _ (unit_step _ c.nn ha)
  apply sub_le_sub_left
  apply face p
  · intro j hj
    rw [tailCol,e j i hj rfl,atDiag,ite_eq_right j.property,zero_add]
  intro j k hj hk
  simpa only [Order27.front,Matrix.submatrix_apply,atDiag,Subtype.val_inj] using e j k hj hk

variable [Fintype β]

def volume (u : α → β) (d : ℚ) := ∏ b, weight d (fibre u b)

theorem volume_step (u : α → β) (nn : 0 ≤ d) (i : α) :
    volume u d = volume (omitAt u i) d *
      (weight d (fibre (omitAt u i) (u i)+1)/weight d (fibre (omitAt u i) (u i))) := by
  rw [volume,volume,←Finset.prod_erase_mul _ _ (Finset.mem_univ (u i)),
    ←Finset.prod_erase_mul _ (fun b => weight d (fibre (omitAt u i) b)) (Finset.mem_univ (u i))]
  have same : (∏ b ∈ Finset.univ.erase (u i), weight d (fibre u b)) =
      ∏ b ∈ Finset.univ.erase (u i), weight d (fibre (omitAt u i) b) := by
    refine Finset.prod_congr rfl ?_
    intro b hb
    rw [fibre_step u i b,ite_eq_right (Finset.mem_erase.mp hb).1.symm,Nat.add_zero]
  rw [same,fibre_step u i (u i),ite_eq_left rfl]
  have h := weight_pos nn (fibre (omitAt u i) (u i))
  field_simp

theorem Bands.product (c : Bands H u d) :
    H.det ≤ 24^Fintype.card α * volume u d := by
  generalize e : Fintype.card α = n
  induction n using Nat.strong_induction_on generalizing α with
  | _ n ih =>
    rcases isEmpty_or_nonempty α with empty|ne
    · simp [←e,volume,fibre,weight]
    obtain ⟨i⟩ := ne
    have count := drop_card i
    rw [e] at count
    have l := ih (Fintype.card (Drop i)) (by omega) (c.restrict i) rfl
    refine (c.next i).trans ?_
    refine (mul_le_mul_of_nonneg_right l ?_).trans_eq ?_
    · have := weight_pos c.nn (fibre (omitAt u i) (u i)+1)
      have := weight_pos c.nn (fibre (omitAt u i) (u i))
      positivity
    rw [←count,pow_succ,volume_step u c.nn i]
    ring

end Global27.Envelope

namespace Global27.Envelope
open Order27 Matrix Hull
open Width (atDiag class_sum test_q reserve)
variable {α β γ : Type} [Fintype α] [DecidableEq α] [DecidableEq β]
  [Fintype γ] [DecidableEq γ] {u : α → β} {H Y : Mat α}
  {B : Mat γ} {X : Matrix γ α ℚ} {d : ℚ}

def price (s : ℕ) : ℚ := 1/(24+4*s)
def bill (u : α → β) := ∑ i, price (fibre u (u i))

theorem price_eq (s : ℕ) : 24*price s+s*(4*price s)=1 := by
  unfold price
  field_simp

theorem bill_le (p : H.PosDef) (diff : (Y-H).PosSemidef)
    (cell : ∀ i j, Y i j=atDiag i j + if u i=u j then 4 else 0) :
    bill u ≤ q H 1 1 := by
  let v := fun i => price (fibre u (u i))
  have row : Y *ᵥ v=1 := by
    ext i
    calc
      _ = ∑ j, ((if j=i then 24*v i else 0)+(if u j=u i then 4*v i else 0)) := by
        apply Finset.sum_congr rfl
        intro j _
        change Y i j * v j = _
        rw [cell]
        by_cases z : j=i
        · subst j
          simp [atDiag,add_mul]
        by_cases e : u j=u i
        · simp [v,e,z,Ne.symm z,atDiag]
        simp [e,Ne.symm e,z,Ne.symm z,atDiag]
      _ = 1 := by rw [Finset.sum_add_distrib,class_sum u (u i)];simp; exact price_eq _
  have left : (1 : α → ℚ) ⬝ᵥ v = bill u := by simp only [one_dotProduct,v,bill]
  have a := diff.dotProduct_mulVec_nonneg v
  simp only [star_trivial,sub_mulVec,row,dotProduct_sub,dotProduct_comm v (1 : α → ℚ)] at a
  have e := test_q p 1 v
  linarith only [left,a,e]

noncomputable def bandMat (B : Mat γ) (X : Matrix γ α ℚ) (Y : Mat α) : Mat α :=
  Y-Xᵀ*B⁻¹*X+ones α

omit [DecidableEq α] [Fintype α] in
theorem band_entry (B : Mat γ) (X : Matrix γ α ℚ) (Y : Mat α) (i j : α) :
    bandMat B X Y i j = Y i j+1-q B (fun k => X k i) (fun k => X k j) := by
  have eq : (Xᵀ * (B⁻¹ * X)) i j =
      q B (fun k => X k i) (fun k => X k j) := by
    rw [q,dotProduct,Matrix.mul_apply]
    exact Finset.sum_congr rfl (fun k _ => rfl)
  rw [bandMat,Matrix.add_apply,Matrix.sub_apply,Matrix.mul_assoc,eq,ones,vecMulVec_apply]
  simp only [Pi.one_apply,one_mul]
  ring

structure Tail (B : Mat γ) (X : Matrix γ α ℚ) (Y : Mat α) (u : α → β)
    (d : ℚ) : Prop where
  core : B.PosDef
  pd : (fromBlocks B X Xᵀ Y).PosDef
  cell : ∀ i j, Y i j+1=atDiag i j + if u i=u j then 4 else 0
  same : ∀ i j, u i=u j → ∀ k, X k i=X k j
  nn : 0 ≤ d
  energy : ∀ i, 4-q B (fun k => X k i) (fun k => X k i) ≤ d

theorem Tail.bands (c : Tail B X Y u d) : Bands (bandMat B X Y) u d := by
  have z : (ones α).PosSemidef := by
    simpa only [ones,star_trivial] using posSemidef_vecMulVec_self_star (1 : α → ℚ)
  refine ⟨((schur_pd c.core X Y).mp c.pd).add_posSemidef z,c.nn,?_⟩
  intro b
  by_cases h : ∃ i, u i=b
  · obtain ⟨i,rfl⟩ := h
    refine ⟨_,c.energy i,fun j k hj hk => ?_⟩
    rw [band_entry,c.cell,ite_eq_left (hj.trans hk.symm),
      show (fun a => X a j)=(fun a => X a i) from funext (c.same _ _ hj),
      show (fun a => X a k)=(fun a => X a i) from funext (c.same _ _ hk)]
    ring
  exact ⟨0,c.nn,fun i _ hi _ => (h ⟨i,hi⟩).elim⟩

theorem Tail.bill (c : Tail B X Y u d) : bill u ≤ q (bandMat B X Y) 1 1 := by
  apply bill_le c.bands.pd (Y:=Y+ones α)
  · have eq : Y + ones α - bandMat B X Y = Xᵀ * B⁻¹ * X := by
      rw [bandMat,add_sub_add_right_eq_sub,sub_sub_cancel]
    rw [eq]
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      c.core.inv.posSemidef.conjTranspose_mul_mul_same X
  intro i j
  simpa only [Matrix.add_apply,ones,vecMulVec_apply,Pi.one_apply,one_mul] using c.cell i j

variable [Fintype β]

theorem Tail.upper (c : Tail B X Y u d) :
    (fromBlocks B X Xᵀ Y).det ≤ B.det * (24^Fintype.card α *
      (volume u d * (1-Envelope.bill u))) := by
  let L := bandMat B X Y
  have a : Y-Xᵀ*B⁻¹*X=shift L 1 1 := by
    rw [shift,one_smul]
    exact (add_sub_cancel_right (Y-Xᵀ*B⁻¹*X) (ones α)).symm
  have schur := (schur_pd c.core X Y).mp c.pd
  have pos := schur.det_pos
  rw [a,shift_det c.bands.pd,one_mul] at pos
  have nn := (pos_of_mul_pos_right pos c.bands.pd.det_pos.le).le
  have bound := c.bands.product
  rw [schur_det c.core,a,shift_det c.bands.pd,one_mul,←mul_assoc (24^_ : ℚ)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul bound (sub_le_sub_left c.bill _) nn (c.bands.pd.det_pos.le.trans bound))
    c.core.det_pos.le

end Global27.Envelope

namespace Global27.Envelope
open Order27 Matrix Hull Finset
open Width (atDiag class_sum test_q reserve)

structure Rate where
  d : ℚ
  a : ℚ
  b : ℚ
  c : ℚ

def Rate.factor (p : Rate) (s : ℕ) := 1+(price s-p.c)/p.b

def Rate.valid (p : Rate) (m : ℕ) :=
  0 ≤ p.d ∧ 0 ≤ p.a ∧ 0 < p.b ∧ m*p.c+p.b=1 ∧
  ∀ s : Fin (m+1), 0 ≤ p.factor s ∧ weight p.d s ≤ (p.a*p.factor s)^s.val

instance (p : Rate) (m : ℕ) : Decidable (p.valid m) := by
  unfold Rate.valid
  infer_instance

def Rate.bound (p : Rate) (m : ℕ) := 24^m * (p.a^m*p.b)

variable {α β γ : Type} [Fintype α] [Fintype β] [DecidableEq β]
    {p : Rate} {m : ℕ} {u : α → β}

theorem Rate.fold (v : p.valid m) (u : α → β) (size : Fintype.card α=m)
    (left : 0 ≤ 1-bill u) : volume u p.d * (1-bill u) ≤ p.a^m*p.b := by
  obtain ⟨d0,a0,b0,mean,compare⟩ := v
  have f (i : β) : 0 ≤ p.factor (fibre u i) ∧ weight p.d (fibre u i) ≤
      (p.a*p.factor (fibre u i))^(fibre u i) := by
    have hi : fibre u i ≤ m := (Fintype.card_subtype_le _).trans_eq size
    exact compare ⟨_,Nat.lt_succ_of_le hi⟩
  let a := fun i => p.a * p.factor (fibre u i)
  let b := fun i => p.factor (fibre u (u i))
  have upper : volume u p.d ≤ p.a^m * ∏ i, b i := by
    have eq : (∏ i : α, a (u i)) = p.a^m * ∏ i, b i := by
      simp only [a,b,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,size]
    rw [←eq,←Fintype.prod_fiberwise' u a]
    apply Finset.prod_le_prod₀ (fun i _ => (weight_pos d0 _).le)
    intro i _
    simpa only [Finset.prod_const,Finset.card_univ,a,fibre] using (f i).2
  have sum : (∑ i : α, b i)+(1-bill u)/p.b ≤ (univ : Finset α).card+1 := by
    simp only [b,factor,Finset.sum_add_distrib,div_eq_mul_inv,←Finset.sum_mul,
      Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,size,nsmul_eq_mul,bill]
    field_simp
    linarith only [mean]
  have r := reserve _ b _ (div_nonneg left b0.le) (fun i _ => (f _).1) sum
  refine (mul_le_mul_of_nonneg_right upper left).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg a0 m)
  rw [←mul_div_assoc,div_le_iff₀ b0,one_mul] at r
  exact r

variable [DecidableEq α] [Fintype γ] [DecidableEq γ] {Y : Mat α}
    {B : Mat γ} {X : Matrix γ α ℚ}

theorem Tail.density (t : Tail B X Y u p.d) (v : p.valid m) (size : Fintype.card α=m) :
    (fromBlocks B X Xᵀ Y).det ≤ B.det * p.bound m := by
  have pos := t.pd.det_pos.trans_le t.upper
  have n := pos_of_mul_pos_right pos t.core.det_pos.le
  have y := pos_of_mul_pos_right n (by positivity)
  have z : 0 < volume u p.d := Finset.prod_pos (fun _ _ => weight_pos t.nn _)
  have b := Rate.fold v u size (pos_of_mul_pos_right y z.le).le
  refine t.upper.trans ?_
  rw [size,Rate.bound]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left b (by positivity)) t.core.det_pos.le

end Global27.Envelope

namespace Global27.Envelope
open Order27 Matrix Exact Hull
open Width (atDiag Inside Other)
variable {G : Sq 27} {s : Set27} {d : ℕ} {j : I} {p : Rate}

def core (G : Sq 27) (s : Set27) : Mat (Inside s) :=
  (liftQ G).submatrix (ix (s:=s)) ix

def line (G : Sq 27) (s : Set27) (j : I) : Inside s → ℚ :=
  fun i => liftQ G i j

theorem core_det (G : Sq 27) (s : Set27) : (core G s).det=(vol G s:ℚ) :=
  (cast_minor G (ix (s:=s)) ix).symm

theorem extension (c : Candidate G d) (fresh : j ∉ s) :
    (vol G (insert j s) : ℚ) =
    (vol G s:ℚ) * (27 - q (core G s) (line G s j) (line G s j)) := by
  let f := Sum.elim (ix (s:=s)) (fun _ : Unit => j)
  have pd := liftQ_pd c.pd
  have u : (liftQ G).submatrix f f = Order27.face (core G s) (line G s j) 27 := by
    ext (a|⟨⟩) (b|⟨⟩)
    · rfl
    · rfl
    · exact mirror pd j b
    change liftQ G j j = 27
    rw [liftQ_apply,c.diag];norm_num
  have e := cast_minor G f f
  change (Exact.mixed G s j j : ℚ) = ((liftQ G).submatrix f f).det at e
  have bp : (core G s).PosDef := pd.submatrix Subtype.val_injective
  rwa [single_eq _ _ fresh,u,Order27.face_det bp,core_det] at e

/-- This is a universal necessary condition at every fixed subset.
No choice of path or maximizer is required. -/
theorem density (c : Candidate G d) (h : cut < G.det)
    (valid : p.valid (27-s.card))
    (cap : ∀ j, j ∉ s → (vol G (insert j s) : ℚ) ≤ (vol G s:ℚ)*(23+p.d)) :
    (G.det:ℚ) ≤ (vol G s:ℚ) * p.bound (27-s.card) := by
  have high := Width.high_of_cut c h
  obtain ⟨f,k⟩ := pinned high s
  let e := Equiv.sumCompl (fun i => i ∈ s)
  have size : Fintype.card (Other s)=27-s.card := by
    have n := Fintype.card_congr e
    rw [Fintype.card_sum,Fintype.card_fin] at n
    change Fintype.card (Inside s)+Fintype.card (Other s)=27 at n
    have a : Fintype.card (Inside s)=s.card := Fintype.card_coe s
    omega
  let T := pull (liftQ G) f
  let X : Matrix (Inside s) (Other s) ℚ := Matrix.of fun i j => T i.val j.val
  let Y : Mat (Other s) := Matrix.of fun i j => T i.val j.val
  let u := fun i : Other s => f i.val
  have shape : T.submatrix e e=fromBlocks (core G s) X Xᵀ Y := by
    ext (i|i) (j|j)
    · exact k.principal _ i.property _ j.property
    · rfl
    · exact mirror k.high.pd _ _
    rfl
  have profile (i : Other s) : (fun a => X a i)=line G s (u i) :=
    funext (fun a => k.profile a.val a.property i.val i.property)
  have tail : Tail (core G s) X Y u p.d := by
    have bp : (core G s).PosDef := high.pd.submatrix Subtype.val_injective
    have pd := k.high.pd.submatrix e.injective
    rw [shape] at pd
    refine ⟨bp,pd,?_,?_,valid.1,?_⟩
    · intro i j
      change pull (liftQ G) f i.val j.val+1=_
      by_cases ne : i=j
      · subst j
        rw [Hull.diag,atDiag,ite_eq_left rfl,ite_eq_left rfl]
        norm_num
      rw [k.tail _ i.property _ j.property (fun h => ne (Subtype.ext h)),atDiag,
        ite_eq_right ne]
      by_cases same : u i=u j
      · rw [ite_eq_left same,ite_eq_left (show f i.val=f j.val from same)]
        norm_num
      rw [ite_eq_right same,ite_eq_right (show f i.val ≠ f j.val from same)]
      norm_num
    · intro i j eq a
      exact congrFun ((profile i).trans ((congrArg (line G s) eq).trans (profile j).symm)) a
    intro i
    rw [profile]
    have fresh : u i ∉ s := k.away _ i.property
    have a := cap (u i) fresh
    rw [extension c fresh] at a
    have le := le_of_mul_le_mul_left a (show (0:ℚ)<vol G s by exact_mod_cast vol_pos c.pd s)
    linarith only [le]
  have upper := tail.density valid size
  rw [←shape,det_submatrix_equiv_self,core_det] at upper
  rw [←liftQ_det]
  exact k.gain.trans upper

end Global27.Envelope

/-!
# A certificate for excluding individual labels at every largest minor

Each item uses a determinant certificate and one of two ways of bounding
the next ratio. A single large deletion can suffice. Otherwise all
greedy columns above the resulting cutoff must be absent. Both tests
are applied only to claims about maximal minors.
-/
namespace Global27.Envelope
open Exact Matrix Packed
open Upper29.Cover (Maximum)
open Archive27 (archive Listed winner)

structure Item where
  box : Box
  index : ℕ
  lo : ℕ

def Item.label (v : Item) := v.box.small

def Item.check (v : Item) (p : Rate) (r : ℕ) :=
  v.box.r == r && v.box.ready &&
  decide ((v.box.det:ℚ)*p.bound (27-r)<(cut:ℚ)) &&
  (if v.index < r then
    decide ((v.box.det:ℚ) ≤ (v.box.a v.index v.index:ℚ)*(23+p.d))
  else
    decide ((v.lo:ℚ) ≤ (v.box.det:ℚ)*(23+p.d)) &&
      (v.box.entriesFrom v.lo).isEmpty)

def Reject (r : ℕ) (A : List ℕ) : Prop :=
  ∀ {d} {G : Sq 27} {s : Set27}, Candidate G d → Sparse G → cut < G.det →
    Maximum G s → Held G s r A → False

def Pool (r : ℕ) (A : List ℕ) : Prop :=
  ∀ {d} {G : Sq 27} {s : Set27}, Candidate G d → Sparse G → cut < G.det →
    Maximum G s → s.card=r → Held G s r A

def Settled (r : ℕ) (A : List ℕ) : Prop :=
  ∀ {d} {G : Sq 27} {s : Set27}, Candidate G d → Sparse G → cut < G.det →
    Maximum G s → Held G s r A → Listed archive G

variable {G X : Sq 27} {s : Set27} {d r k : ℕ} {p : Rate} {v : Item}
    {A B C D : List ℕ} {j : I} {b : Box} {f : Fin b.r → I}

theorem by_diagonal (ok : b.ready=true) (c : Candidate G d)
    (z : Place G s (mat b.g b.r) f) (gr : Greedy G s j)
    (i : Fin b.r) {a : ℚ} (nn : 0 ≤ a)
    (test : (b.det:ℚ) ≤ (b.a i i:ℚ) * a) :
    (vol G (insert j s):ℚ) ≤ (vol G s:ℚ)*a := by
  have g := z.good c
  have e : b.det=vol G s := (Box.final_det ok g).trans z.det.symm
  have m := mul_le_mul_of_nonneg_left (z.top c gr i) g.pos.le
  rw [update_diag g.pos.ne' g.sym] at m
  have h : b.a i i * vol G (insert j s) ≤ vol G s * vol G s := by
    rw [Box.adjugate ok g i i,←z.value_col c gr.1,z.det]
    rw [show value b.g b.r (column G f j) = _ from
      (eval_border g.pos.ne' (proj (column G f j) b.r)).symm]
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans m
  rw [e] at test
  have pos : (0:ℚ)<vol G s := by exact_mod_cast vol_pos c.pd s
  have big : (0:ℚ)<b.a i i := pos_of_mul_pos_left (pos.trans_le test) nn
  apply le_of_mul_le_mul_left _ big
  calc
    _ ≤ (vol G s:ℚ) * vol G s := by exact_mod_cast h
    _ ≤ (vol G s:ℚ) * ((b.a i i:ℚ)*a) := mul_le_mul_of_nonneg_left test pos.le
    _ = _ := by ring

theorem by_sprint (ok : b.ready=true) (c : Candidate G d) (q : Sparse G)
    (z : Place G s (mat b.g b.r) f) (gr : Greedy G s j)
    {lo : ℕ} (empty : (b.entriesFrom lo).isEmpty=true) :
    vol G (insert j s) ≤ (lo:ℤ) := by
  by_contra! high
  obtain ⟨w,o,sort,_⟩ := z.sorted c j j
  rw [←o.value_col c gr.1] at high
  have hit := Box.sprint_hit ok (o.good c) (o.band q gr.1) sort (o.top c gr) high
    (Nat.zero_add b.r) (fun hb i _ hi => Bool.eq_false_iff.mpr
      (fun e => o.free q gr.1 hb ⟨i,hi,e⟩))
  have mem : Box.encode (column G w j) b.r ∈ b.entriesFrom lo := by
    simpa [Box.entriesFrom,Box.correct_unusual,Box.encode,Box.packed,
      Archive27.spread,Box.weight,value_zero] using hit
  rw [List.isEmpty_iff.mp empty] at mem
  contradiction

theorem reject_one (valid : p.valid (27-r)) (check : v.check p r=true)
    (c : Candidate G d) (q : Sparse G) (h : cut<G.det)
    (top : Maximum G s)
    (pos : ∃ f, Place G s (mat (unpack r v.label) r) f) : False := by
  simp only [Item.check,Bool.and_eq_true,beq_iff_eq] at check
  obtain ⟨⟨⟨rfl,ok⟩,small⟩,how⟩ := check
  obtain ⟨f,z⟩ := pos
  change Place G s (mat v.box.g v.box.r) f at z
  have card : s.card=v.box.r := z.card.trans (Fintype.card_fin _)
  have det : v.box.det=vol G s := (Box.final_det ok (z.good c)).trans z.det.symm
  have all (j : I) (fresh : j ∉ s) :
      (vol G (insert j s):ℚ) ≤ (vol G s:ℚ)*(23+p.d) := by
    by_cases ii : v.index < v.box.r
    · rw [ite_eq_left ii,decide_eq_true_eq] at how
      exact by_diagonal ok c z (top.greedy fresh) ⟨_,ii⟩ (add_nonneg (by norm_num) valid.1) how
    rw [ite_eq_right ii,Bool.and_eq_true,decide_eq_true_eq,det] at how
    have le := by_sprint ok c q z (top.greedy fresh) how.2
    exact (show (vol G (insert j s):ℚ) ≤ (v.lo:ℚ) by exact_mod_cast le).trans how.1
  rw [decide_eq_true_eq,det,←card] at small
  rw [←card] at valid
  exact (density c h valid all).not_gt (small.trans (by exact_mod_cast h))

theorem group {L : List Item} (valid : p.valid (27-r))
    (check : (L.map Item.label == A && L.all (fun v => v.check p r))=true) :
    Reject r A := by
  rw [Bool.and_eq_true,beq_iff_eq] at check
  rintro d G s c q h t ⟨n,m,z⟩
  rw [←check.1] at m
  obtain ⟨v,mv,rfl⟩ := List.mem_map.mp m
  exact reject_one valid (List.all_eq_true.mp check.2 v mv) c q h t z

theorem Reject.append (a : Reject r A) (b : Reject r B) : Reject r (A++B) := by
  rintro _ _ _ c q h t ⟨m,mem,e⟩
  rcases List.mem_append.mp mem with y|y
  · exact a c q h t ⟨m,y,e⟩
  exact b c q h t ⟨m,y,e⟩

theorem pool (front : Frontier r A) (removed : Reject r B)
    (left : included (prune A B) C=true) : Pool r C := by
  intro d G s c q h m size
  obtain ⟨x,inA,e⟩ := front c q (m.reach c h) size
  have n : x ∉ B := fun y => removed c q h m ⟨x,y,e⟩
  exact ⟨x,incl left (mem_prune inA n),e⟩

theorem Pool.choose (hr : r ≤ 27) (cp : Pool r A)
    (c : Candidate G (2^26*k)) (hk : 198087192576 ≤ k) :
    ∃ s, Maximum G s ∧ s.card=r ∧ Held G s r A := by
  obtain ⟨s,z,m⟩ := Upper29.Cover.choose G hr
  exact ⟨s,m,z,cp c (rare c hk) (over c hk) m z⟩

theorem covered (hr : r ≤ 27) (cp : Pool r A) (done : Settled r A)
    (c : Candidate G (2^26*k)) (hk : 198087192576 ≤ k) :
    Listed archive G := by
  obtain ⟨s,m,_,w⟩ := cp.choose hr c hk
  exact done c (rare c hk) (over c hk) m w

theorem optimal (hr : r ≤ 27) (cp : Pool r A) (done : Settled r A) :
    Exact.Optimal 27 13293406466724593664 :=
  Archive27.optimal_of_coverage (fun _ hk _ c => covered hr cp done c hk.le)

theorem rigidity (hr : r ≤ 27) (cp : Pool r A) (done : Settled r A)
    (sg : Signs X) (n : Normal X) (big : 13293406466724593664 ≤ X.det.natAbs) :
    X.det.natAbs = 13293406466724593664 ∧
    (∃ e : Equiv.Perm I, gram X=winner.submatrix e e) ∧
    (∃ e : Equiv.Perm I, gram Xᵀ=winner.submatrix e e) := by
  have row {Y : Sq 27} (sy : Signs Y) (ny : Normal Y) (b : 13293406466724593664 ≤ Y.det.natAbs) :
      Y.det.natAbs = 13293406466724593664 ∧
        ∃ e : Equiv.Perm I, gram Y=winner.submatrix e e := by
    obtain ⟨k,hk,eq⟩ := step_above sy 198087192575 (by omega)
    have c := candidate sy ny (fun e => by rw [e] at b;omega)
    rw [eq] at c
    exact Archive27.listed sy (covered hr cp done c hk)
  have v := row sg n big
  exact ⟨v.1,v.2,(row (trans_sign sg) (trans_normal n) (by rw [det_transpose];exact big)).2⟩

end Global27.Envelope

/-!
# Conditional thresholds at arbitrary supersets of a chosen core

If the still unused columns have bounded ratio at the core, the same
upper bound holds at the enlarged set. The envelope therefore applies
at the enlarged set even when earlier columns were more expensive.
-/
namespace Global27.Envelope
open Exact Matrix Packed
open Upper29.Cover (Maximum)
variable {G : Sq 27} {s t : Set27} {d r : ℕ} {p : Rate} {i j : I}

def Limit (G : Sq 27) (s t : Set27) (p : Rate) : Prop :=
  ∀ i, i ∉ t → (vol G (insert i s):ℚ) ≤ (vol G s:ℚ)*(23+p.d)

theorem inherited (c : Candidate G d) (sub : s ⊆ t) (cap : Limit G s t p) :
    Limit G t t p := by
  intro i fresh
  have a := ratio_mono c.pd c.sym sub fresh
  have b : (vol G s:ℚ)*vol G (insert i t) ≤ (vol G t:ℚ)*vol G (insert i s) := by
    exact_mod_cast a
  have pos (u) : 0 < (vol G u:ℚ) := by exact_mod_cast vol_pos c.pd u
  apply le_of_mul_le_mul_left _ (pos s)
  exact (b.trans (mul_le_mul_of_nonneg_left (cap i fresh) (pos t).le)).trans_eq (by ring)

theorem remaining (c : Candidate G d) (high : cut < G.det)
    (valid : p.valid (27-t.card)) (sub : s ⊆ t) (cap : Limit G s t p) :
    (cut:ℚ) < (vol G t:ℚ)*p.bound (27-t.card) :=
  (show (cut:ℚ)<G.det by exact_mod_cast high).trans_le
    (density c high valid (inherited c sub cap))

/-- For choices ordered by decreasing one-column value at the fixed
core, this test applies at every step to the largest remaining value. -/
theorem next_threshold (c : Candidate G d) (high : cut < G.det) (valid : p.valid (27-t.card))
    (sub : s ⊆ t) (test : (vol G t:ℚ)*p.bound (27-t.card) ≤ (cut:ℚ))
    (best : ∀ i, i ∉ t → vol G (insert i s) ≤ vol G (insert j s)) :
    (vol G s:ℚ)*(23+p.d) < vol G (insert j s) := by
  by_contra! miss
  apply test.not_gt (remaining c high valid sub ?_)
  intro i fresh
  exact (show (vol G (insert i s):ℚ) ≤ vol G (insert j s) by
    exact_mod_cast best i fresh).trans miss

theorem column_bound (c : Candidate G d) (high : cut < G.det)
    (valid : p.valid (26-s.card)) (cap : Limit G s s p) (fresh : i ∉ s) :
    (cut:ℚ)<(vol G (insert i s):ℚ)*p.bound (26-s.card) := by
  have eq : 27-(insert i s).card=26-s.card := by
    rw [Finset.card_insert_of_notMem fresh];omega
  rw [←eq] at valid ⊢
  exact remaining c high valid (Finset.subset_insert i s)
    (fun j f => cap j (fun m => f (Finset.mem_insert_of_mem m)))

theorem pair_bound (c : Candidate G d) (high : cut < G.det)
    (valid : p.valid (25-s.card)) (cap : Limit G s s p)
    (fi : i ∉ s) (fj : j ∉ s) (ne : i ≠ j) :
    (cut:ℚ)*vol G s <
      ((vol G (insert i s):ℚ)*vol G (insert j s)-(Exact.mixed G s i j:ℚ)^2)*
        p.bound (25-s.card) := by
  have fresh : i ∉ insert j s := by simp [ne,fi]
  have sub : s ⊆ insert i (insert j s) :=
    Finset.Subset.trans (Finset.subset_insert j s) (Finset.subset_insert i _)
  have eq : 27-(insert i (insert j s)).card=25-s.card := by
    rw [Finset.card_insert_of_notMem fresh,Finset.card_insert_of_notMem fj];omega
  have z := remaining (s:=s) (p:=p) (t:=insert i (insert j s)) c high (eq.symm ▸ valid) sub
    (fun k f => cap k (fun m => f (sub m)))
  have a := congrArg (fun m : ℤ => (m:ℚ)) (jacobi c.pd c.sym s fi fj ne)
  simp only [Int.cast_mul,Int.cast_sub,Int.cast_pow] at a
  rw [eq] at z
  rw [←a,mul_comm (cut:ℚ),mul_assoc]
  exact mul_lt_mul_of_pos_left z (by exact_mod_cast vol_pos c.pd s)

variable {b : Box} {f : Fin b.r → I} {lo : ℕ}

/-- The absolute tentative threshold can be supplied as an integer
rather than obtained by evaluating a rational quotient. -/
theorem profile (c : Candidate G d) (q : Sparse G) (high : cut < G.det)
    (valid : p.valid (26-s.card)) (cap : Limit G s s p)
    (ok : b.ready=true) (test : (lo:ℚ)*p.bound (26-s.card) ≤ (cut:ℚ))
    (z : Place G s (mat b.g b.r) f) (top : Maximum G s) (fresh : i ∉ s) :
    ∃ w, Place G s (mat b.g b.r) w ∧
      Box.encode (column G w i) b.r ∈ b.entriesFrom lo := by
  have better := test.trans_lt (column_bound c high valid cap fresh)
  have nn : 0 ≤ p.bound (26-s.card) := by
    have ha := valid.2.1
    have hb := valid.2.2.1
    unfold Rate.bound
    positivity
  have large : (lo:ℤ) < vol G (insert i s) := by
    exact_mod_cast lt_of_mul_lt_mul_right better nn
  obtain ⟨w,o,sort,_⟩ := z.sorted c i i
  rw [←o.value_col c fresh] at large
  have hit := Box.sprint_hit ok (o.good c) (o.band q fresh) sort (o.top c (top.greedy fresh))
    large (Nat.zero_add b.r) (fun hb j _ hj => Bool.eq_false_iff.mpr
      (fun e => o.free q fresh hb ⟨j,hj,e⟩))
  refine ⟨w,o,?_⟩
  simpa [Box.entriesFrom,Box.correct_unusual,Box.encode,Box.packed,
    Archive27.spread,Box.weight,value_zero] using hit

end Global27.Envelope

/-!
# The first two exterior points ranked at a maximum principal block

The two columns are sorted separately within invariant twin classes.
Their relative position is represented by a permutation inside these
classes, which remains available to any later completion check.
-/
namespace Global27.Envelope
open Exact Matrix Packed
open Upper29.Cover (Maximum)
open Archive27 (archive Listed)

/-- Compute an extension determinant by the verified elimination rows. -/
def delta (b : Box) (x : ℕ) : ℕ → ℤ
  | 0 => 27
  | i+1 => b.step i (poly b.w (i+1) (Box.v x)) (delta b x i)

def permit (D E : ℤ) (p : Rate) (m lo : ℕ) :=
  decide (p.valid m ∧ (E:ℚ)*p.bound m ≤ (cut:ℚ) ∧ (lo:ℚ) ≤ (D:ℚ)*(23+p.d))

structure Row where
  code : ℕ
  rate : Rate
  lo : ℕ
  allowed : List ℕ

def Row.check (b : Box) (a : Row) :=
  let E := delta b a.code b.r
  permit b.det E a.rate (26-b.r) a.lo &&
  (b.entriesFrom a.lo).all (fun y =>
    decide (E < delta b y b.r) || a.allowed.contains y)

structure Book where
  box : Box
  rate : Rate
  lo : ℕ
  rows : List Row

def Book.label (b : Book) := b.box.small

def Book.check (r : ℕ) (b : Book) :=
  b.box.r == r && b.box.ready &&
  permit b.box.det b.box.det b.rate (27-r) b.lo &&
  b.rows.all (Row.check b.box) &&
  (b.box.entriesFrom b.lo).all (fun v => (b.rows.map Row.code).contains v)

def auditBooks (r : ℕ) (A : List ℕ) (L : List Book) :=
  L.map Book.label == A && L.all (Book.check r)

structure Highest (G : Sq 27) (s : Set27) (i j : I) : Prop where
  first : i ∉ s
  second : j ∉ insert i s
  upper : ∀ k, k ∉ s → vol G (insert k s) ≤ vol G (insert i s)
  lower : ∀ k, k ∉ insert i s → vol G (insert k s) ≤ vol G (insert j s)

def Match (G : Sq 27) (s : Set27) (i j : I) (b : Box) (x y : ℕ) :=
  ∃ f : Fin b.r → I, ∃ u : Equiv.Perm (Fin b.r), Within b.g u ∧
    Place G s (mat b.g b.r) f ∧ Place G s (mat b.g b.r) (f ∘ u) ∧
    proj (Box.v x) b.r = Global27.row G f i ∧
    proj (Box.v y) b.r = Global27.row G (f ∘ u) j ∧
    Sorted b.g b.r (column G f i) (column G f j)

def Ordered (G : Sq 27) (s : Set27) (L : List Book) :=
  ∃ i j, Highest G s i j ∧
    ∃ b ∈ L, ∃ a ∈ b.rows, ∃ y ∈ a.allowed, Match G s i j b.box a.code y

def Decided (r : ℕ) (L : List Book) : Prop :=
  ∀ b ∈ L, ∀ a ∈ b.rows, ∀ y ∈ a.allowed, ∀ {d} {G : Sq 27} {s : Set27} {i j : I},
    Candidate G d → Sparse G → cut < G.det → Maximum G s → s.card=r →
    Highest G s i j → Match G s i j b.box a.code y → Listed archive G

variable {G : Sq 27} {s t : Set27} {i j : I} {d r n lo : ℕ} {p : Rate}
    {b : Box} {f : Fin b.r → I} {x : Vec} {q : Book} {A : List ℕ} {L : List Book}

theorem delta_ok (ok : b.ready=true) (g : Good b.g b.r) (hx : Band b.r x)
    (le : n ≤ b.r) : delta b (Box.encode x b.r) n = value b.g n x := by
  induction n with
  | zero => rw [delta,value_zero]
  | succ m ih =>
    have eq : poly b.w (m+1) (Box.v (Box.encode x b.r)) = poly b.w (m+1) x := by
      rw [poly,poly]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Box.encoded hx le_rfl ((Finset.mem_range.mp hi).trans_le le)]
    rw [delta,eq,ih (by omega)]
    exact Box.advance ok g hx le

theorem permit_hit (c : Candidate G d) (q : Sparse G) (high : cut < G.det)
    (ok : b.ready=true) (z : Place G s (mat b.g b.r) f)
    (sub : s ⊆ t) (best : ∀ k, k ∉ t → vol G (insert k s) ≤ vol G (insert j s))
    (sort : Sorted b.g b.r zero (column G f j)) (gr : Greedy G s j)
    (pass : permit b.det (vol G t) p (27-t.card) lo=true) :
    Box.encode (column G f j) b.r ∈ b.entriesFrom lo := by
  rw [permit,decide_eq_true_eq,Box.final_det ok (z.good c),←z.det] at pass
  have e := pass.2.2.trans_lt (next_threshold c high pass.1 sub pass.2.1 best)
  have lower : (lo:ℤ) < value b.g b.r (column G f j) := by
    rw [z.value_col c gr.1]
    exact_mod_cast e
  have hit := Box.sprint_hit ok (z.good c) (z.band q gr.1) sort (z.top c gr)
    lower (Nat.zero_add b.r) (fun hb k _ hk => Bool.eq_false_iff.mpr
      (fun h => z.free q gr.1 hb ⟨k,hk,h⟩))
  simpa [Box.entriesFrom,Box.correct_unusual,Box.encode,Box.packed,
    Archive27.spread,Box.weight,value_zero] using hit

theorem Highest.fresh (h : Highest G s i j) : j ∉ s :=
  fun m => h.second (Finset.mem_insert_of_mem m)

theorem Book.cover (ck : q.check r=true) (c : Candidate G d) (sp : Sparse G)
    (high : cut < G.det) (top : Maximum G s) (order : Highest G s i j)
    (rep : ∃ w, Place G s (mat (unpack r q.label) r) w) :
    ∃ a ∈ q.rows, ∃ y ∈ a.allowed, Match G s i j q.box a.code y := by
  simp only [Book.check,Bool.and_eq_true,beq_iff_eq] at ck
  obtain ⟨⟨⟨⟨rfl,ok⟩,left⟩,checks⟩,every⟩ := ck
  obtain ⟨w,h⟩ := rep
  change Place G s (mat q.box.g q.box.r) w at h
  have size : s.card=q.box.r := h.card.trans (Fintype.card_fin _)
  have det : q.box.det=vol G s := (Box.final_det ok (h.good c)).trans h.det.symm
  obtain ⟨f,z,sort,fix⟩ := h.sorted c i j
  let x := Box.encode (column G f i) q.box.r
  have first : x ∈ q.box.entriesFrom q.lo := by
    refine permit_hit c sp high ok z (Finset.Subset.refl _) order.upper sort
      (top.greedy order.first) (p:=q.rate) ?_
    rw [size,←det]
    exact left
  obtain ⟨a,ha,ax⟩ := List.mem_map.mp
    (List.contains_iff_mem.mp (List.all_eq_true.mp every x first))
  have e : delta q.box a.code q.box.r=vol G (insert i s) := by
    rw [ax]
    exact (delta_ok ok (z.good c) (z.band sp order.first) le_rfl).trans
      (z.value_col c order.first)
  have check := List.all_eq_true.mp checks a ha
  simp only [Row.check,Bool.and_eq_true,e] at check
  obtain ⟨u,within,place,sorted⟩ := z.independent c j
  let y := Box.encode (column G (f ∘ u) j) q.box.r
  have second : y ∈ q.box.entriesFrom a.lo := by
    refine permit_hit c sp high ok place (Finset.subset_insert i s) order.lower sorted
      (top.greedy order.fresh) (p:=a.rate) ?_
    rw [Finset.card_insert_of_notMem order.first,size,show 27-(q.box.r+1)=26-q.box.r by omega]
    exact check.1
  have lower : delta q.box y q.box.r=vol G (insert j s) :=
    (delta_ok ok (place.good c) (place.band sp order.fresh) le_rfl).trans
      (place.value_col c order.fresh)
  have hit := List.all_eq_true.mp check.2 y second
  rw [Bool.or_eq_true,decide_eq_true_eq,lower,List.contains_iff_mem] at hit
  have legal := hit.resolve_left (order.upper j order.fresh).not_gt
  refine ⟨a,ha,y,legal,f,u,within,z,place,?_,?_,fix⟩
  · rw [ax,←proj_col]
    exact funext (fun k => Box.encoded (z.band sp order.first) le_rfl k.isLt)
  rw [←proj_col]
  exact funext (fun k => Box.encoded (place.band sp order.fresh) le_rfl k.isLt)

theorem two (G : Sq 27) (s : Set27) (size : s.card ≤ 25) :
    ∃ i j, Highest G s i j := by
  have best (t : Set27) (ht : t.card ≤ 26) :
      ∃ j, j ∉ t ∧ ∀ k, k ∉ t → vol G (insert k s) ≤ vol G (insert j s) := by
    have ne : (Finset.univ \ t).Nonempty := by
      apply Finset.card_pos.mp
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ t), Finset.card_univ,Fintype.card_fin]
      omega
    obtain ⟨j,m,h⟩ := Finset.exists_max_image _ (fun k => vol G (insert k s)) ne
    exact ⟨j,(Finset.mem_sdiff.mp m).2,fun k f =>
      h k (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,f⟩)⟩
  obtain ⟨i,fi,u⟩ := best s (by omega)
  obtain ⟨j,fj,v⟩ := best (insert i s) (by rw [Finset.card_insert_of_notMem fi];omega)
  exact ⟨i,j,fi,fj,u,v⟩

theorem completeBooks (le : r ≤ 25) (ok : auditBooks r A L=true)
    (c : Candidate G d) (sp : Sparse G) (high : cut < G.det)
    (top : Maximum G s) (size : s.card=r) (rep : Held G s r A) :
    Ordered G s L := by
  obtain ⟨i,j,order⟩ := two G s (size.trans_le le)
  rw [auditBooks,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨a,ma,z⟩ := rep
  rw [←ok.1] at ma
  obtain ⟨b,mb,rfl⟩ := List.mem_map.mp ma
  exact ⟨i,j,order,b,mb,Book.cover (List.all_eq_true.mp ok.2 b mb) c sp high top order z⟩

theorem ordered_settled (le : r ≤ 25) (ok : auditBooks r A L=true)
    (jobs : Decided r L) : Settled r A := by
  intro d G s c sp high top rep
  have size : s.card=r := by
    obtain ⟨_,_,_,z⟩ := rep
    exact z.card.trans (Fintype.card_fin _)
  obtain ⟨i,j,order,b,mb,a,ma,y,my,h⟩ := completeBooks le ok c sp high top size rep
  exact jobs b mb a ma y my c sp high top size order h

theorem ordered_optimal (le : r ≤ 25) (cp : Pool r A) (ok : auditBooks r A L=true)
    (jobs : Decided r L) : Exact.Optimal 27 13293406466724593664 :=
  Envelope.optimal (by omega) cp (ordered_settled le ok jobs)

end Global27.Envelope

namespace Global27.Envelope
open Exact Matrix
variable {G : Sq 27} {s t : Set27} {d : ℕ} {p : Rate} {j : I}

/-- The one-column determinants at the fixed core multiply to an upper
bound for the current determinant after clearing the core denominator. -/
theorem projected (c : Candidate G d) (away : ∀ i ∈ t, i ∉ s) :
    vol G (s ∪ t) * vol G s ^ t.card ≤
      vol G s * ∏ i ∈ t, vol G (insert i s) := by
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    have fresh : i ∉ s := away i (Finset.mem_insert_self _ _)
    have f : i ∉ s ∪ t := by simp [fresh,hi]
    have a := ih (fun k hk => away _ (Finset.mem_insert_of_mem hk))
    have sub : s ⊆ s ∪ t := fun _ h => Finset.mem_union.mpr (.inl h)
    have b := ratio_mono c.pd c.sym sub f
    have eq : s ∪ insert i t=insert i (s ∪ t) := by ext; simp
    rw [eq,Finset.card_insert_of_notMem hi,pow_succ,Finset.prod_insert hi]
    calc
      _ = (vol G s * vol G (insert i (s ∪ t))) * vol G s ^ t.card := by ring
      _ ≤ (vol G (s ∪ t) * vol G (insert i s)) * vol G s ^ t.card :=
        mul_le_mul_of_nonneg_right b (pow_pos (vol_pos c.pd _) _).le
      _ = vol G (s ∪ t) * vol G s ^ t.card * vol G (insert i s) := by ring
      _ ≤ vol G s * (∏ k ∈ t, vol G (insert k s)) * vol G (insert i s) :=
        mul_le_mul_of_nonneg_right a (vol_pos c.pd _).le
      _ = _ := by ring

/-- A profile-only test for the next point in a nonincreasing ordering.
No cross entries among the preceding outside points occur in the test. -/
theorem next_product (c : Candidate G d) (high : cut < G.det)
    (away : ∀ i ∈ t, i ∉ s) (valid : p.valid (27-(s ∪ t).card))
    (test : ((vol G s * ∏ i ∈ t, vol G (insert i s):ℤ):ℚ)*p.bound (27-(s ∪ t).card)
      ≤ (cut:ℚ)*(vol G s:ℚ)^t.card)
    (best : ∀ i, i ∉ s ∪ t → vol G (insert i s) ≤ vol G (insert j s)) :
    (vol G s:ℚ)*(23+p.d) < vol G (insert j s) := by
  have sub : s ⊆ s ∪ t := fun _ h => Finset.mem_union.mpr (.inl h)
  refine next_threshold c high valid sub ?_ best
  have nn : 0 ≤ p.bound (27-(s ∪ t).card) := by
    have ha := valid.2.1
    have hb := valid.2.2.1
    unfold Rate.bound
    positivity
  have pos : (0:ℚ)<vol G s := by exact_mod_cast vol_pos c.pd s
  have a : ((vol G (s ∪ t) * vol G s ^ t.card:ℤ):ℚ) ≤
      ((vol G s * ∏ i ∈ t, vol G (insert i s):ℤ):ℚ) :=
    Int.cast_le.mpr (projected c away)
  rw [Int.cast_mul,Int.cast_pow] at a
  apply le_of_mul_le_mul_right _ (pow_pos pos t.card)
  rw [mul_right_comm]
  exact (mul_le_mul_of_nonneg_right a nn).trans test

end Global27.Envelope

/-!
# Restoring a simultaneous arrangement of both exterior points

This list is independent of the later coordinates.  The two added
indices are distinguished and the rest of the completion still has to
be checked. The tie case of equal single-column values is included.
-/
namespace Global27.Envelope
open Exact Matrix Packed
open Upper29.Cover (Maximum)
open Archive27 (archive Listed)

def key (b : Box) (n : ℕ) : Choice :=
  ⟨Box.v n,value b.g b.r (Box.v n),used b.g b.r || hot b.r (Box.v n)⟩

def arrangements (b : Box) (x y : ℕ) : List Block :=
  let a := key b x
  (restore b.g b.r a (key b y)).flatMap (fun z =>
    (digits z.busy).map (finish b.g b.r a z))

def pairsOf (b : Book) : List Block :=
  b.rows.flatMap (fun a => a.allowed.flatMap (arrangements b.box a.code))

def layouts (L : List Book) : List Block := L.flatMap pairsOf

def Roots (G : Sq 27) (s : Set27) (r : ℕ) (gs : List Block) :=
  ∃ i j, Highest G s i j ∧ ∃ g ∈ gs, ∃ f : Fin r → I,
    Place G s (mat g r) f ∧
    Place G (insert i s) (mat g (r+1)) (add f i) ∧
    Place G (insert j (insert i s)) (mat g (r+2)) (add (add f i) j)

variable {G : Sq 27} {s : Set27} {i j : I} {d r x y : ℕ} {b : Box}
    {f : Fin b.r → I} {A : List ℕ} {L : List Book}

theorem key_fits (e : proj (Box.v x) b.r = Global27.row G f i) :
    Fits b.g b.r (column G f i) (used b.g b.r) (key b x) := by
  rw [←proj_col] at e
  have same : ∀ k < b.r, Box.v x k=column G f i k :=
    fun k hk => congrFun e ⟨k,hk⟩
  refine ⟨same,?_,?_⟩
  · change value b.g b.r (Box.v x) = _
    rw [value,value,e]
  intro h
  rcases Bool.or_eq_true_iff.mp h with h|h
  · exact Or.inl h
  simp only [hot,List.any_eq_true,List.mem_range] at h
  obtain ⟨k,hk,t⟩ := h
  exact .inr ⟨k,hk,(congrArg exceptional (same k hk)).symm.trans t⟩

theorem old_short (g : Block) (r : ℕ) (x : Vec) : mat (new g (r+1) x) r = mat g r := by
  exact congrArg (fun A : Sq (r+1) =>
    A.submatrix (Fin.castLE (Nat.le_succ r)) (Fin.castLE (Nat.le_succ r))) (old_mat g (r+1) x)

theorem match_roots (c : Candidate G d) (p : Sparse G)
    (order : Highest G s i j) (eq : Match G s i j b x y) :
    Roots G s b.r (arrangements b x y) := by
  obtain ⟨f,u,within,z,o,hx,hy,sort⟩ := eq
  have ne : i ≠ j := fun e => order.second (Finset.mem_insert.mpr (.inl e.symm))
  have first := key_fits (b:=b) hx
  have second := key_fits (b:=b) hy
  have free : (key b x).busy=true → ¬Hot b.r (column G f j) := by
    intro busy
    rcases first.busyOr busy with e|e
    · exact z.free p order.fresh e
    exact z.different p order.fresh ne e
  have same : (key b y).val = value b.g b.r (column G f j) :=
    (second.val.trans (o.value_col c order.fresh)).trans (z.value_col c order.fresh).symm
  obtain ⟨w,m,v⟩ := restore_complete (within.stock_of (z.good c) second)
    (z.band p order.fresh) (sort.replace first.same) free same
  have left := z.extend c order.first first.col
  have right := left.extend c order.second (tab_add i v.col)
  have letter := z.mutual p order.first order.fresh ne first v
  refine ⟨i,j,order,finish b.g b.r (key b x) w (G i j),?_,f,?_,?_,right⟩
  · exact List.mem_flatMap.mpr ⟨w,m,List.mem_map.mpr ⟨G i j,letter,rfl⟩⟩
  · rw [finish,old_short,old_mat]
    exact z
  rw [finish,old_mat]
  exact left

theorem roots (ok : auditBooks r A L=true) (c : Candidate G d) (p : Sparse G)
    (o : Ordered G s L) : Roots G s r (layouts L) := by
  obtain ⟨i,j,hi,t,ht,u,hu,y,hy,e⟩ := o
  rw [auditBooks,Bool.and_eq_true] at ok
  have chk := List.all_eq_true.mp ok.2 t ht
  simp only [Book.check,Bool.and_eq_true,beq_iff_eq] at chk
  rw [←chk.1.1.1.1]
  obtain ⟨i,j,h,g,m,f,place⟩ := match_roots c p hi e
  exact ⟨i,j,h,g,List.mem_flatMap.mpr ⟨t,ht,List.mem_flatMap.mpr
    ⟨u,hu,List.mem_flatMap.mpr ⟨y,hy,m⟩⟩⟩,f,place⟩

def Checked (r : ℕ) (gs : List Block) : Prop :=
  ∀ {d} {G : Sq 27} {s : Set27}, Candidate G d → Sparse G → cut < G.det →
    Maximum G s → s.card=r → Roots G s r gs → Listed archive G

theorem from_roots (le : r ≤ 25) (cp : Pool r A) (ok : auditBooks r A L=true)
    (jobs : Checked r (layouts L)) : Exact.Optimal 27 13293406466724593664 := by
  refine ordered_optimal le cp ok ?_
  intro b hb a ha y hy d G s i j c p h top z order e
  exact jobs c p h top z (roots ok c p ⟨i,j,order,b,hb,a,ha,y,hy,e⟩)

end Global27.Envelope
