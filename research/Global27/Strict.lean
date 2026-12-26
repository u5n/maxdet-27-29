import Global27.Clustered
import Global27.Duo08
import Global27.Panel07
import Global27.Anchor

/-!
# Passing from a strict improvement to a small family of maximum minors

This argument does not assume that successive global maxima are nested.
At a maximum in each rank separately, a certificate forces some extension
above the required determinant. A new maximum is chosen in the next
rank. The first rank is supplied by five independent indices.
-/
namespace Global27.Envelope.Rise
open Exact Matrix Packed Packed.Pages
open Upper29.Cover (Maximum)
open Order27 (q shift shift_det solution_unique)
open Width (plain plain_pd head Inside)
open Archive27 (Listed archive)
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000

variable {G X : Sq 27} {s : Set27} {r d k : ℕ} {L U : ℤ} {A : List ℕ}

def Tall (G : Sq 27) (r : ℕ) (L : ℤ) :=
  ∃ t : Set27, t.card=r ∧ L ≤ vol G t

theorem Tall.lower (h : Tall G r L) (size : s.card=r) (max : Maximum G s) :
    L ≤ vol G s := by
  obtain ⟨t,e,a⟩ := h
  exact a.trans (max t (e.trans size.symm))

theorem independent (c : Candidate G d) (ind : Hull.Anchor G s) : vol G s=14137088 := by
  have eq : core G s=Order27.shift (plain (Inside s)) 1 1 := by
    ext i j
    change (G i j : ℚ) = _
    rw [Order27.shift,one_smul,Matrix.sub_apply,plain,Matrix.smul_apply,smul_eq_mul,
      Matrix.one_apply,vecMulVec_apply,Pi.one_apply,Pi.one_apply]
    by_cases h : i=j
    · subst j
      norm_num [c.diag]
    have u := ind.2 i i.property j j.property (fun e => h (Subtype.ext e))
    norm_num [u,h]
  have n : Fintype.card (Inside s)=5 := (Fintype.card_coe s).trans ind.1
  have at_one : q (plain (Inside s)) 1 1=5/28 := by
    have z : plain (Inside s) *ᵥ ((1/28:ℚ) • (1 : Inside s → ℚ)) = 1 := by
      rw [plain,smul_mulVec,one_mulVec,smul_smul]
      norm_num
    rw [q,solution_unique (plain_pd _) z]
    norm_num [dotProduct,ind.1]
  have a := core_det G s
  rw [eq,shift_det (plain_pd _),at_one,plain,det_smul,n,Matrix.det_one] at a
  norm_num at a
  exact_mod_cast a.symm

theorem start (c : Candidate G (2^26*k)) (hk : 198087192576 < k) :
    Tall G 5 14137088 := by
  obtain ⟨s,a⟩ := Hull.five_candidate c hk
  exact ⟨s,a.1,(independent c a).symm.le⟩

structure Step where
  box : Box
  price : Rate

def Step.label (x : Step) := x.box.small

def Step.check (r : ℕ) (L U : ℤ) (x : Step) :=
  x.box.r==r && x.box.ready &&
  decide (x.box.det<L ∨
    (x.price.valid (27-r) ∧ (x.box.det:ℚ)*x.price.bound (27-r)≤(cut:ℚ) ∧
      ((U:ℚ)-1) ≤ (x.box.det:ℚ)*(23+x.price.d)))

def confirm (r : ℕ) (L U : ℤ) (A : List ℕ) (steps : List Step) :=
  steps.map Step.label == A && steps.all (Step.check r L U)

theorem lift {steps : List Step} (hr : r ≤ 25) (pool : Pool r A)
    (ok : confirm r L U A steps=true)
    (c : Candidate G (2^26*k)) (hk : 198087192576 ≤ k) (lower : Tall G r L) :
    Tall G (r+1) U := by
  obtain ⟨s,m,z,t,w,rep⟩ := pool.choose (by omega) c hk
  have known := lower.lower z m
  obtain ⟨i,_,h⟩ := two G s (z.trans_le hr)
  rw [confirm,Bool.and_eq_true,beq_iff_eq] at ok
  rw [←ok.1] at w
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp w
  have chk := List.all_eq_true.mp ok.2 x hx
  simp only [Step.check,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at chk
  obtain ⟨⟨rfl,pass⟩,test⟩ := chk
  obtain ⟨f,p⟩ := rep
  change Place G s (mat x.box.g x.box.r) f at p
  rw [Box.final_det pass (p.good c),←p.det,←z] at test
  obtain ⟨valid,small,price⟩ := test.resolve_left known.not_gt
  have a := price.trans_lt (next_threshold c (over c hk) valid
    (Finset.Subset.refl _) small h.upper)
  have b : U-1 < vol G (insert i s) := by exact_mod_cast a
  exact ⟨insert i s,by rw [Finset.card_insert_of_notMem h.first,z],by omega⟩

theorem from_front (frontier : Frontier r A) : Pool r A :=
  fun c p h m z => frontier c p (m.reach c h) z

def Strong : Prop :=
  ∀ {k} {G : Sq 27}, Candidate G (2^26*k) → 198087192576 < k →
    Tall G 8 261257803334

theorem strong {x y z : List Step}
    (a : confirm 5 14137088 373586688 Level5 x=true)
    (b : confirm 6 373586688 9885050930 Level6 y=true)
    (e : confirm 7 9885050930 261257803334 Panel07.labels z=true) : Strong := by
  intro k G c hk
  have s6 := lift (by decide) (from_front frontier5) a c hk.le (start c hk)
  have s7 := lift (by decide) (from_front frontier6) b c hk.le s6
  exact lift (by decide) Panel07.keep e c hk.le s7

def books := Duo08.books.filter (fun t => decide (261257803334 ≤ t.box.det))
def labels := books.map Book.label

theorem usable : auditBooks 8 labels books=true := by
  have f := Duo08.accepted
  rw [auditBooks,Bool.and_eq_true] at f ⊢
  refine ⟨beq_iff_eq.mpr rfl,List.all_eq_true.mpr ?_⟩
  intro b m
  exact List.all_eq_true.mp f.2 b (List.mem_filter.mp m).1

theorem chosen (step : Strong) (c : Candidate G (2^26*k)) (hk : 198087192576 < k)
    (size : s.card=8) (top : Maximum G s) : Ordered G s books := by
  obtain ⟨i,j,h,b,hb,a,ha,y,hy,m⟩ := Duo08.every c hk.le size top
  refine ⟨i,j,h,b,?_,a,ha,y,hy,m⟩
  have ck := Duo08.accepted
  rw [auditBooks,Bool.and_eq_true] at ck
  have test := List.all_eq_true.mp ck.2 b hb
  simp only [Book.check,Bool.and_eq_true,beq_iff_eq] at test
  obtain ⟨f,_,_,p,_⟩ := m
  refine List.mem_filter.mpr ⟨hb,decide_eq_true ?_⟩
  rw [Box.final_det test.1.1.1.2 (p.good c),←p.det]
  exact (step c hk).lower size top

theorem held (o : Ordered G s books) : Held G s 8 labels := by
  obtain ⟨_,_,_,b,m,_,_,_,_,f,_,_,rep,_⟩ := o
  have ck := usable
  rw [auditBooks,Bool.and_eq_true] at ck
  have test := List.all_eq_true.mp ck.2 b m
  simp only [Book.check,Bool.and_eq_true,beq_iff_eq] at test
  refine ⟨b.label,List.mem_map.mpr ⟨b,m,rfl⟩,?_⟩
  rw [←test.1.1.1.1]
  exact ⟨f,rep⟩

def matching (r x : ℕ) :=
  let B := cell (unpack r x)
  all r fun i => all r fun j => all r fun k =>
    decide (B i j=3 → B i k=3 → k=j)

def Matching (G : Sq 27) (s : Set27) :=
  ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s, G i j=3 → G i k=3 → k=j

theorem matching_of (test : A.all (matching r)=true) (h : Held G s r A) :
    Matching G s := by
  obtain ⟨x,m,f,z⟩ := h
  have checked := List.all_eq_true.mp test x m
  simp only [matching,all_true,decide_eq_true_eq] at checked
  intro i hi j hj k hk
  obtain ⟨i,rfl⟩ := (z.range _).mp hi
  obtain ⟨j,rfl⟩ := (z.range _).mp hj
  obtain ⟨k,rfl⟩ := (z.range _).mp hk
  rw [z.cell,z.cell]
  exact fun a b => congrArg f (Fin.ext (checked i i.isLt j j.isLt k k.isLt a b))

set_option maxHeartbeats 120000000 in
theorem disjoint : labels.all (matching 8)=true := by decide +kernel
theorem count : labels.length=4 := by decide +kernel
theorem first : (books.flatMap Book.rows).length=11 := by decide +kernel
theorem pairs : ((books.flatMap Book.rows).flatMap Row.allowed).length=38 := by decide +kernel

def Tasks : Prop :=
  ∀ {k} {G : Sq 27} {s : Set27}, Candidate G (2^26*k) → 198087192576 < k →
    s.card=8 → Maximum G s → Roots G s 8 (layouts books) → Listed archive G

theorem verify (step : Strong) (remaining : Tasks) : Exact.Optimal 27 13293406466724593664 := by
  apply Archive27.optimal_of_coverage
  intro k hk G c
  obtain ⟨s,z,m⟩ := Upper29.Cover.choose G (r:=8) (by decide)
  exact remaining c hk z m (roots usable c (rare c hk.le) (chosen step c hk z m))

end Global27.Envelope.Rise
