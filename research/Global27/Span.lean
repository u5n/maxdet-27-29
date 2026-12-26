import Global27.Ladder

/-!
# The largest eight-minor captures independence up to size eight

A strict improvement containing an independent set of size 6, 7 or 8
forces a corresponding lower bound on every largest order-8 minor.
Conversely, the retained labels above that bound contain an independent
set of the same size. Thus earlier tests on the independence number can
be applied directly at the chosen eight-set.
-/
namespace Global27.Envelope.Rise
open Exact Matrix Packed Packed.Pages
open Upper29.Cover (Maximum)
open Order27 (q shift shift_det solution_unique)
open Width (plain plain_pd Inside Independent)
set_option maxHeartbeats 50000000
set_option maxRecDepth 12000

variable {G X : Sq 27} {s : Set27} {r d k n : ℕ} {L : ℤ}

def Has (G : Sq 27) (r : ℕ) := ∃ a : Set27, a.card=r ∧ Independent G a
def InsideSet (G : Sq 27) (s : Set27) (r : ℕ) :=
  ∃ a : Set27, a ⊆ s ∧ a.card=r ∧ Independent G a

theorem InsideSet.has (h : InsideSet G s r) : Has G r := by
  obtain ⟨a,_,e,p⟩ := h
  exact ⟨a,e,p⟩

theorem InsideSet.down (h : InsideSet G s r) (le : n ≤ r) : InsideSet G s n := by
  obtain ⟨a,sub,e,p⟩ := h
  obtain ⟨t,v,m⟩ := Finset.exists_subset_card_eq (le.trans_eq e.symm)
  exact ⟨t,Finset.Subset.trans v sub,m,fun i hi j hj => p i (v hi) j (v hj)⟩

theorem Has.lower (h : Has G (r+1)) (c : Candidate G d) :
    Tall G (r+1) ((28:ℤ)^r*(27-r)) := by
  obtain ⟨t,e,p⟩ := h
  have eq : core G t=Order27.shift (plain (Inside t)) 1 1 := by
    ext i j
    change (G i j : ℚ) = _
    rw [Order27.shift,one_smul,Matrix.sub_apply,plain,Matrix.smul_apply,smul_eq_mul,
      Matrix.one_apply,vecMulVec_apply,Pi.one_apply,Pi.one_apply]
    by_cases a : i=j
    · subst j
      norm_num [c.diag]
    have u := p i i.property j j.property (fun z => a (Subtype.ext z))
    norm_num [u,a]
  have n : Fintype.card (Inside t)=r+1 := (Fintype.card_coe t).trans e
  have at_one : q (plain (Inside t)) 1 1=((r:ℚ)+1)/28 := by
    have z : plain (Inside t) *ᵥ ((1/28:ℚ) • (1 : Inside t → ℚ)) = 1 := by
      rw [plain,smul_mulVec,one_mulVec,smul_smul]
      norm_num
    rw [q,solution_unique (plain_pd _) z]
    norm_num [dotProduct,e]
    ring
  refine ⟨t,e,le_of_eq ?_⟩
  apply Int.cast_injective (α:=ℚ)
  rw [←core_det,eq,shift_det (plain_pd _),at_one,plain,det_smul,n,Matrix.det_one,pow_succ]
  push_cast
  ring

def places (m : ℕ) (L : ℤ) (p : ℕ → ℕ) (b : Book) :=
  decide (b.box.det < L) || all m fun i => decide (p i<b.box.r) &&
    all m fun j => decide (i ≠ j → cell b.box.g (p i) (p j) = -1)

theorem support {p : ℕ → ℕ} (checked : books.all (places n L p)=true) (c : Candidate G d)
    (o : Ordered G s books) (lower : L ≤ vol G s) : InsideSet G s n := by
  obtain ⟨_,_,_,b,m,_,_,_,_,f,_,_,z,_⟩ := o
  have ck := usable
  rw [auditBooks,Bool.and_eq_true] at ck
  have h := List.all_eq_true.mp ck.2 b m
  simp only [Book.check,Bool.and_eq_true,beq_iff_eq] at h
  have ok := List.all_eq_true.mp checked b m
  simp only [places,Bool.or_eq_true,all_true,Bool.and_eq_true,decide_eq_true_eq,
    Box.final_det h.1.1.1.2 (z.good c),←z.det] at ok
  have test := ok.resolve_left lower.not_gt
  let pos := fun i : Fin n => (⟨p i,(test i i.isLt).1⟩ : Fin b.box.r)
  let w := f ∘ pos
  have letter (i j : Fin n) (ne : i ≠ j) : G (w i) (w j) = -1 := by
    exact (z.cell (pos i) (pos j)).trans ((test i i.isLt).2 j j.isLt (fun a => ne (Fin.ext a)))
  have inj : Function.Injective w := by
    intro i j eq
    by_contra ne
    have v := letter i j ne
    rw [eq,c.diag] at v
    norm_num at v
  refine ⟨Finset.univ.image w,?_,?_,?_⟩
  · intro i hi
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hi
    exact z.mem (pos i)
  · rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin]
  intro i hi j hj ne
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hj
  exact letter _ _ (fun e => ne (congrArg w e))

theorem test5 : books.all (places 5 261257803334
    (fun i => if i<3 then 2*i else i+3))=true := by decide +kernel

theorem test6 : books.all (places 6 263428973446
    (fun i => if i<2 then 2*i else i+2))=true := by decide +kernel

theorem test7 : books.all (places 7 265591431599
    (fun i => if i=0 then 0 else i+1))=true := by decide +kernel

theorem test8 : books.all (places 8 269858570240 id)=true := by decide +kernel

theorem up6 : confirm 6 378628096 9971170909 Level6 steps6=true := by decide +kernel
theorem up67 : confirm 7 9971170909 263428973446 Panel07.labels steps7=true := by decide +kernel
theorem up7 : confirm 7 10119696384 265591431599 Panel07.labels steps7=true := by decide +kernel

theorem six (c : Candidate G (2^26*k)) (hk : 198087192576 < k)
    (z : s.card=8) (m : Maximum G s) :
    Has G 6 ↔ 263428973446 ≤ vol G s := by
  refine ⟨fun h => ?_,fun h => (support test6 c (chosen established c hk z m) h).has⟩
  have a : Tall G 6 378628096 := Has.lower (r:=5) h c
  have b := lift (by decide) (from_front frontier6) up6 c hk.le a
  exact (lift (by decide) Panel07.keep up67 c hk.le b).lower z m

theorem seven (c : Candidate G (2^26*k)) (hk : 198087192576 < k)
    (z : s.card=8) (m : Maximum G s) :
    Has G 7 ↔ 265591431599 ≤ vol G s := by
  refine ⟨fun h => ?_,fun h => (support test7 c (chosen established c hk z m) h).has⟩
  have a : Tall G 7 10119696384 := Has.lower (r:=6) h c
  exact (lift (by decide) Panel07.keep up7 c hk.le a).lower z m

theorem eight (c : Candidate G (2^26*k)) (hk : 198087192576 < k)
    (z : s.card=8) (m : Maximum G s) :
    Has G 8 ↔ 269858570240 ≤ vol G s := by
  refine ⟨fun h => ?_,fun h => (support test8 c (chosen established c hk z m) h).has⟩
  have a : Tall G 8 269858570240 := Has.lower (r:=7) h c
  exact a.lower z m

theorem captures (c : Candidate G (2^26*k)) (hk : 198087192576 < k)
    (z : s.card=8) (m : Maximum G s) (le : r ≤ 8) :
    Has G r ↔ InsideSet G s r := by
  refine ⟨fun h => ?_,InsideSet.has⟩
  have o := chosen established c hk z m
  rcases (show r ≤ 5 ∨ r=6 ∨ r=7 ∨ r=8 by omega) with a|rfl|rfl|rfl
  · exact (support test5 c o ((established c hk).lower z m)).down a
  · exact support test6 c o ((six c hk z m).mp h)
  · exact support test7 c o ((seven c hk z m).mp h)
  exact support test8 c o ((eight c hk z m).mp h)


set_option maxHeartbeats 500000000 in
set_option maxRecDepth 60000 in
theorem positions : (layouts books).length=184 := by decide +kernel

def Controlled (G : Sq 27) : Prop :=
  ∀ s : Set27, s.card=8 → Maximum G s →
    Matching G s ∧ Roots G s 8 (layouts books) ∧ ∀ r ≤ 8, Has G r ↔ InsideSet G s r

theorem controlled (c : Candidate G (2^26*k)) (hk : 198087192576 < k) : Controlled G := by
  intro s z m
  have h := maximum c hk z m
  exact ⟨h.2.2.1,h.2.2.2.2,fun _ le => captures c hk z m le⟩

theorem controls (x : Signs X) (n : Normal X) (high : 13293406466724593664 < X.det.natAbs) :
    Controlled (gram X) ∧ Controlled (gram Xᵀ) := by
  have side {Y : Sq 27} (u : Signs Y) (v : Normal Y)
      (big : 13293406466724593664 < Y.det.natAbs) : Controlled (gram Y) := by
    obtain ⟨k,hk,eq⟩ := step_above u 198087192576 (by omega)
    have c := candidate u v (fun e => by rw [e] at big;omega)
    rw [eq] at c
    exact controlled c hk
  exact ⟨side x n high,
    side (trans_sign x) (trans_normal n) (by rw [det_transpose];exact high)⟩

end Global27.Envelope.Rise
