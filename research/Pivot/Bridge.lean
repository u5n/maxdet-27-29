import Overlap.Cone
import Overlap.Steps
import Pivot.Kernel
import Six29.Formulas
import Six29.Result

/-!
# A fixed class of twenty-one shifted twins

The Schur correction to any outside entry is exactly 3/7 times
the product of its two correlations with the class. We retain this
factor for every extension, even after adding arbitrary other rows.
-/
namespace Pivot
open Matrix Exact Fibre Overlap Overlap.Cone

structure Big (X : Sq 29) (P : Set29) (o : I) : Prop where
  s : Signs X
  n : Normal X
  high : 1188957517256767569920 ≤ X.det.natAbs
  same : Class (gram X) 28 P
  size : P.card = 21
  anchor : o ∈ P

abbrev V (X : Sq 29) (S : Set29) := vol (gram X) S

namespace Big
variable {X : Sq 29} {P S : Set29} {o i j : I}
variable (t : Big X P o)
include t

theorem cand : Candidate (gram X) X.det.natAbs :=
  candidate t.s t.n (by have := t.high;omega)

theorem positive (U : Set29) : 0 < V X U := vol_pos t.cand.pd _

theorem self (i : I) : A X i i = 1 := by
  norm_num [A,shift,gram_diag t.s]

theorem together {i j : I} (hi : i ∈ P) (hj : j ∈ P) :
    A X i j = 1 := (t.same j hj i hi i).trans (t.self i)

theorem flat : Flat.Plain (gram X) P 1 :=
  fun _ hi _ hj ne => (actual X ne).trans (t.together hi hj)

theorem base : V X P = 49 * 28^20 := by
  have h := Flat.exact_volume t.cand t.flat (by decide)
  rw [t.size] at h
  norm_num [Flat.P,Flat.B] at h
  unfold V
  omega

theorem cross (hi : i ∉ P) {k : I} (hk : k ∈ P) : gram X i k = A X o i := by
  rw [actual X (show i ≠ k from fun u => hi (u ▸ hk)),
    show A X i k = A X i o from t.same k hk o t.anchor i,Cone.sym X o i]

theorem mix (hi : i ∉ P) (hj : j ∉ P) :
    7 * mixed (gram X) P i j = V X P * (7*gram X i j-3*A X o i*A X o j) := by
  let G := gram X
  let M := (rat G).submatrix (ix (s:=P)) (ix (s:=P))
  have z : IsUnit M.det := by
    have da : M.det = (vol G P : ℚ) := (cast_minor _ _ _).symm
    rw [da,isUnit_iff_ne_zero]
    exact_mod_cast (t.positive P).ne'
  have val (k l : P) : M k l = (if k=l then 28 else 0) + 1 := by
    change (gram X k l:ℚ) = _
    by_cases e : k = l
    · subst l; norm_num [gram_diag t.s]
    rw [t.flat _ k.property _ l.property (Subtype.val_injective.ne e)]
    simp [e]
  have q := Flat.evaluate M 28 1 val z (fun _ => 1)
  norm_num [Fintype.card_coe,t.size] at q
  change 1372*(∑ k : P, ∑ l : P, M⁻¹ l k) = 588 at q
  have r (k : P) : rat G i k = (A X o i:ℚ) :=
    congrArg (Int.cast : ℤ → ℚ) (t.cross hi k.property)
  have c (k : P) : rat G k j = (A X o j:ℚ) :=
    congrArg (Int.cast : ℤ → ℚ) ((Flat.sym t.cand j k).trans (t.cross hj k.property))
  have h := one_border G P (t.positive P) i j
  simp only [residual,r,c,← Finset.mul_sum,← Finset.sum_mul] at h
  change (mixed G P i j:ℚ) = (vol G P:ℚ)*((G i j:ℚ) -
    (A X o i:ℚ)*(∑ k : P, ∑ l : P, M⁻¹ l k)*(A X o j:ℚ)) at h
  apply Int.cast_injective (α:=ℚ)
  push_cast
  change 7*(mixed G P i j:ℚ) = (vol G P:ℚ)*(7*(G i j:ℚ)-3*(A X o i:ℚ)*(A X o j:ℚ))
  have e := congrArg (fun x : ℚ => x * (vol G P:ℚ) * (A X o i:ℚ) * (A X o j:ℚ)) q
  linarith only [h,e]

theorem step (hi : i ∉ P) :
    7 * V X (insert i P) = V X P * (203 - 3 * (A X o i)^2) := by
  have m := t.mix hi hi
  rw [single_eq _ _ hi,gram_diag t.s] at m
  unfold V at *
  norm_num at m
  linarith only [m]

theorem ordinary (sub : P ⊆ S) (hi : i ∉ S) :
    7 * V X (insert i S) ≤ V X S * 200 := by
  have x : i ∉ P := fun k => hi (sub k)
  have a : 7 * V X (insert i P) ≤ V X P * 200 := by
    rw [t.step x]
    apply mul_le_mul_of_nonneg_left _ (t.positive P).le
    have r := t.cand.residue i o
    rw [t.cross x t.anchor] at r
    have u : A X o i ≤ -3 ∨ 1 ≤ A X o i := by omega
    rcases u with e|e <;> nlinarith only [e]
  have r := ratio_mono t.cand.pd t.cand.sym sub hi
  apply le_of_mul_le_mul_left _ (t.positive P)
  have b := mul_le_mul_of_nonneg_left a (t.positive S).le
  unfold V at *
  linarith only [b,r]

theorem needed (sub : P ⊆ S) :
    7^(29-S.card) * (1188957517256767569920:ℤ)^2 ≤ V X S * 200^(29-S.card) := by
  have h := Flat.extend_all t.cand (by decide : (0:ℤ)<7) (by decide : (0:ℤ)≤200)
    (fun _ hi => t.ordinary sub hi)
  apply le_trans _ h
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (by decide) _)
  rw [t.cand.square]
  exact pow_le_pow_left₀ (by decide) (by exact_mod_cast t.high) 2

end Big
end Pivot

/-!
# Exact finite alphabets for the pivot search

Each outside row has correlation 1 or −3 with the class. Any
two of them have shifted inner product among seven integers.
-/
namespace Pivot.Big
open Matrix Exact Fibre Overlap Overlap.Cone Scalar
variable {X : Sq 29} {P S : Set29} {o i j : I}
variable (t : Big X P o)
include t

theorem two (hi : i ∉ P) :
    A X o i = -3 ∨ A X o i = 1 := by
  have m := t.needed (Finset.subset_insert i P)
  rw [Finset.card_insert_of_notMem hi,t.size] at m
  have b := t.step hi
  rw [t.base] at b
  have r := t.cand.residue i o
  rw [t.cross hi t.anchor] at r
  by_contra! no
  have h : A X o i ≤ -7 ∨ 5 ≤ A X o i := by omega
  norm_num at m b
  rcases h with q|q <;> nlinarith only [q,m,b]

theorem pair (hi : i ∉ P) (hj : j ∉ P) (ne : i ≠ j) :
    49 * V X (insert i (insert j P)) =
      V X P * ((203-3*(A X o i)^2)*(203-3*(A X o j)^2)-
        (7*gram X i j-3*A X o i*A X o j)^2) := by
  have jcb := jacobi t.cand.pd t.cand.sym P hi hj ne
  have a := t.step hi
  have b := t.step hj
  have m := t.mix hi hj
  apply mul_left_cancel₀ (t.positive P).ne'
  calc
    _ = 49 * (V X P * V X (insert i (insert j P))) := by ring
    _ = (7*V X (insert i P))*(7*V X (insert j P)) -
        (7*mixed (gram X) P i j)^2 := by unfold V; rw [jcb]; ring
    _ = _ := by rw [a,b,m];ring

set_option maxHeartbeats 1200000 in
theorem seven (hi : i ∉ P) (hj : j ∉ P) (ne : i ≠ j) :
    -11 ≤ gram X i j ∧ gram X i j ≤ 13 := by
  have m := t.needed ((Finset.subset_insert j P).trans (Finset.subset_insert i _))
  rw [Finset.card_insert_of_notMem (show i ∉ insert j P by simp [hi,ne]),
    Finset.card_insert_of_notMem hj,t.size] at m
  have b := t.pair hi hj ne
  rw [t.base] at b
  have r := t.cand.residue i j
  by_contra bad
  have h : gram X i j ≤ -15 ∨ 17 ≤ gram X i j := by omega
  norm_num at m
  rcases t.two hi with p|p <;> rcases t.two hj with q|q <;>
    rw [p,q] at b <;> norm_num at b <;>
    rcases h with v|v <;> nlinarith only [v,m,b]

theorem initial (hi : i ∉ P) : A X o i ∈ first := by
  simpa [first] using t.two hi

theorem letter (hi : i ∉ P) (hj : j ∉ P) : A X i j ∈ alphabet := by
  by_cases ne : i = j
  · subst j; rw [t.self];decide
  have w := t.seven hi hj ne
  have r := t.cand.residue i j
  rw [← actual X ne]
  simp only [alphabet,List.mem_cons,List.not_mem_nil,or_false]
  omega

end Pivot.Big

/-!
# An anchored principal pivot

For a symmetric shifted Gram, extend the anchor column to a basis
of the column space. The corresponding principal submatrix is
invertible even though the shifted matrix need not be positive.
-/
namespace Pivot
open Matrix Exact Fibre Overlap Overlap.Cone

abbrev qmap {α β : Type} (M : Matrix α β ℤ) := M.map (Int.castRingHom ℚ)

structure Factor {r : ℕ} (X : Sq 29) (D : Sq r)
    (Z : Matrix I (Fin r) ℤ) : Prop where
  nz : D.det ≠ 0
  factor : ∃ B : Matrix (Fin r) I ℚ,
    rat (A X) = qmap Z * B ∧ rat D * B = (qmap Z)ᵀ

theorem basis (X : Sq 29) (P : Set29) (o : I) (mem : o ∈ P) (diag : A X o o = 1)
    (same : Class (gram X) 28 P) {r : ℕ} [NeZero r] (size : (rat (A X)).rank = r) :
    ∃ u : Fin r → I, u 0 = o ∧ Function.Injective u ∧ (∀ i, i ≠ 0 → u i ∉ P) ∧
      Factor X ((A X).submatrix u u) ((A X).submatrix id u) := by
  classical
  let M := rat (A X)
  have one : LinearIndepOn ℚ M.col {o} := by
    apply (linearIndepOn_singleton_iff ℚ).mpr
    intro e
    have h := congrFun e o
    change (A X o o:ℚ) = 0 at h
    simp [diag] at h
  obtain ⟨b,_,sub,gen,ind⟩ := exists_linearIndepOn_extension one (Set.subset_univ _)
  rw [Set.image_univ] at gen
  have sp : Submodule.span ℚ (Set.range M.col) =
      Submodule.span ℚ (Set.range (fun j : b => M.col j)) := by
    have e : Set.range (fun j : b => M.col j) = M.col '' b := by
      ext v; simp
    rw [e]
    exact le_antisymm (Submodule.span_le.mpr gen)
      (Submodule.span_mono (Set.image_subset_range _ _))
  have card : Fintype.card b = r := by
    change M.rank = r at size
    rw [Matrix.rank_eq_finrank_span_cols,sp,finrank_span_eq_card ind] at size
    exact size
  let e := Fintype.equivFinOfCardEq card
  let a : b := ⟨o,sub (Set.mem_singleton o)⟩
  let g := (Equiv.swap (0 : Fin r) (e a)).trans e.symm
  let u (i : Fin r) := (g i).val
  have base : u 0 = o := by simp [u,g,a]
  have inj : Function.Injective u := Subtype.val_injective.comp g.injective
  let Z := M.submatrix id u
  let D := M.submatrix u u
  have li : LinearIndependent ℚ Z.col := LinearIndependent.comp ind g g.injective
  refine ⟨u,base,inj,?_,?_⟩
  · intro i ne hi
    apply ne
    apply li.injective
    funext k
    change (A X k (u i):ℚ) = (A X k (u 0):ℚ)
    rw [base,show A X k (u i) = A X k o from same _ hi _ mem k]
  have rg : Set.range Z.col = M.col '' b := by
    ext v
    constructor
    · rintro ⟨j,rfl⟩
      exact ⟨u j,(g j).property,rfl⟩
    rintro ⟨j,hj,rfl⟩
    obtain ⟨i,hi⟩ := g.surjective ⟨j,hj⟩
    exact ⟨i,show M.col (g i).val = M.col j by rw [hi]⟩
  have solve (j : I) : ∃ w : Fin r → ℚ, Z.mulVecLin w = M.col j := by
    change M.col j ∈ LinearMap.range Z.mulVecLin
    rw [Matrix.range_mulVecLin,rg]
    exact gen (Set.mem_range_self j)
  choose w hw using solve
  let B := Matrix.of fun i j => w j i
  have f : M = Z * B := by
    ext i j
    exact (congrFun (hw j) i).symm
  have k : D * B = Zᵀ := by
    ext i j
    calc
      _ = M (u i) j := congrArg (fun U : Matrix I I ℚ => U (u i) j) f.symm
      _ = _ := congrArg (Int.cast : ℤ → ℚ) (Cone.sym X j (u i))
  have dd : IsUnit D := by
    apply Matrix.linearIndependent_row_iff_isUnit.mp
    apply LinearIndependent.of_comp B.vecMulLinear
    change LinearIndependent ℚ (D*B).row
    rw [k,Matrix.row_transpose]
    exact li
  have nz : D.det ≠ 0 := (D.isUnit_iff_isUnit_det.mp dd).ne_zero
  refine ⟨?_,B,f,k⟩
  change ((rat (A X)).submatrix u u).det ≠ 0 at nz
  rw [← cast_minor] at nz
  exact_mod_cast nz

end Pivot

/-!
# Scalar state as an integer matrix

The recursive state is the same symmetric four-dimensional matrix
after every rank-one update. These identities fix the convention for
the six off-diagonal coordinates.
-/
namespace Pivot
open Matrix Exact Fibre Overlap.Cone

abbrev J := Fin 4
abbrev Grid := Matrix I J ℤ

def outer (p : J → ℤ) : Sq 4 := Matrix.of fun i j => p i * p j
def moment (D : Sq 4) (Z : Grid) (S : Set29) : Sq 4 :=
  (28:ℤ) • D + ∑ i ∈ S, outer (Z i)

theorem insert_moment (D : Sq 4) (Z : Grid) (S : Set29) (i : I) (h : i ∉ S) :
    moment D Z (insert i S) = moment D Z S + outer (Z i) := by
  unfold moment; rw [Finset.sum_insert h,add_comm (outer (Z i)),add_assoc]

namespace Scalar
def decode (p : Vec) : J → ℤ := ![p.a,p.b,p.c,p.d]
def encode (v : J → ℤ) : Vec := ⟨v 0,v 1,v 2,v 3⟩
def matrix (M : Mat) : Sq 4 :=
  Six29.Scalar.block4 M.a M.b M.c M.d M.x M.y M.z M.u M.v M.w

@[simp] theorem reading (v : J → ℤ) : decode (encode v) = v := by
  funext i;fin_cases i <;> rfl

@[simp] theorem coding (p : Vec) : encode (decode p) = p := rfl

theorem determinant (M : Mat) : det M = (matrix M).det :=
  (Six29.Scalar.det4 ..).symm

theorem update (M : Mat) (t : ℤ) (p : Vec) :
    matrix (add M t p) = matrix M + t • outer (decode p) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [matrix,add,Six29.Scalar.block4,outer,decode] <;> ring

theorem plus (M : Mat) (p : Vec) :
    matrix (add M 1 p) = matrix M + outer (decode p) := by
  rw [update,one_smul]

theorem minus (M : Mat) (p : Vec) :
    matrix (add M (-1) p) = matrix M - outer (decode p) := by
  rw [update,neg_one_smul,sub_eq_add_neg]

theorem scaled (M : Mat) : matrix (scale M) = (28:ℤ) • matrix M := by
  ext i j;fin_cases i <;> fin_cases j <;> rfl

theorem profile0 (M : Mat) : decode (r0 M) = matrix M 0 := rfl
theorem profile1 (M : Mat) : decode (r1 M) = matrix M 1 := rfl
theorem profile2 (M : Mat) : decode (r2 M) = matrix M 2 := rfl
theorem profile3 (M : Mat) : decode (r3 M) = matrix M 3 := rfl

theorem card_count (L : List Vec) : L.toFinset.card = count L := by
  induction L with
  | nil => rfl
  | cons p ps ih =>
    rw [List.toFinset_cons,count]
    by_cases a : p ∈ ps
    · rw [ite_eq_left a,Finset.insert_eq_of_mem (List.mem_toFinset.mpr a),ih]
    rw [ite_eq_right a,Finset.card_insert_of_notMem (by simpa using a),ih]

end Scalar
end Pivot

/-!
# Compression by a symmetric pivot

The state determinant is signed and the pivot is allowed to have
either sign. The identities avoid divisions in the integer statement.
-/
namespace Pivot
open Matrix Exact Fibre Overlap.Cone

theorem sylvester {α : Type} [Fintype α] [DecidableEq α]
    (U : Matrix α J ℚ) (W : Matrix J α ℚ) :
    28^4 * ((28:ℚ) • (1 : Matrix α α ℚ) + U * W).det =
      28^(Fintype.card α) * ((28:ℚ) • (1 : Matrix J J ℚ) + W * U).det := by
  let L := (28:ℚ) • (1 : Matrix α α ℚ)
  let R := (28:ℚ) • (1 : Matrix J J ℚ)
  have eq :
      fromBlocks L 0 0 (1 : Matrix J J ℚ) * fromBlocks 1 (-U) W R =
      fromBlocks L (-U) W 1 * fromBlocks (1 : Matrix α α ℚ) 0 0 R := by
    rw [fromBlocks_multiply,fromBlocks_multiply]
    simp only [Matrix.zero_mul,Matrix.mul_zero,Matrix.mul_one,Matrix.one_mul,
      zero_add,add_zero,smul_zero,L,R,Matrix.smul_mul,Matrix.mul_smul]
  have h := congrArg Matrix.det eq
  rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_fromBlocks_zero₂₁,Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_fromBlocks_one₁₁,Matrix.det_fromBlocks_one₂₂,Matrix.mul_neg,Matrix.neg_mul,
    sub_neg_eq_add,sub_neg_eq_add,det_one,det_one,mul_one,one_mul] at h
  have u : L.det = 28^Fintype.card α := by unfold L; rw [det_smul,det_one,mul_one]
  have v : R.det = 28^4 := by unfold R; rw [det_smul,det_one,mul_one,Fintype.card_fin]
  rw [u,v,mul_comm _ ((28:ℚ)^4)] at h
  exact h.symm

variable {X : Sq 29} {D : Sq 4} {Z : Grid} (h : Factor X D Z)
include h

theorem Factor.shell (sign : Signs X) (i : I) :
    (D - outer (Z i)).det = 0 := by
  obtain ⟨B,f,g⟩ := h.factor
  let b := B.col i
  have self : ∑ j, (Z i j:ℚ) * b j = 1 := by
    calc
      _ = rat (A X) i i := congrArg (fun M : Matrix I I ℚ => M i i) f.symm
      _ = 1 := by norm_num [rat,A,shift,gram_diag sign]
  let L := rat (D - outer (Z i))
  have van : L *ᵥ b = 0 := by
    funext j
    have q : (∑ k, (D j k:ℚ)*b k) = (Z i j:ℚ) :=
      congrArg (fun M : Matrix J I ℚ => M j i) g
    change (∑ k, ((D - outer (Z i)) j k:ℚ) * b k) = 0
    simp only [Matrix.sub_apply,outer,Matrix.of_apply,Int.cast_sub,Int.cast_mul,sub_mul,
      mul_assoc,Finset.sum_sub_distrib,← Finset.mul_sum,self,q,mul_one,sub_self]
  by_contra nz
  have nz' : L.det ≠ 0 := by
    have e : ((D - outer (Z i)).det:ℚ) = L.det := (Int.castRingHom ℚ).map_det _
    rw [← e];exact_mod_cast nz
  have inj := Matrix.mulVec_injective_of_isUnit (L.isUnit_iff_isUnit_det.mpr
    (isUnit_iff_ne_zero.mpr nz'))
  have z : b = 0 := inj (van.trans (Matrix.mulVec_zero L).symm)
  simp [z] at self

theorem Factor.volume (S : Set29) :
    28^4 * D.det * vol (gram X) S = 28^S.card * (moment D Z S).det := by
  obtain ⟨B,f,g⟩ := h.factor
  let U := (qmap Z).submatrix (ix (s:=S)) id
  let W := B.submatrix id (ix (s:=S))
  have eq : (rat (gram X)).submatrix (ix (s:=S)) ix =
      (28:ℚ) • (1 : Matrix S S ℚ) + U * W := by
    ext i j
    have e : (U * W) i j = (A X i j:ℚ) :=
      congrArg (fun M : Matrix I I ℚ => M i j) f.symm
    change (gram X i j:ℚ) = _
    simp only [Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul,e]
    by_cases w : i = j
    · subst j;norm_num [A,shift]
    rw [actual X (Subtype.val_injective.ne w)]
    simp [w]
  have transport : rat D * W = Uᵀ := by
    ext i j
    exact congrArg (fun M : Matrix J I ℚ => M i j) g
  have momentEq : rat (moment D Z S) = (28:ℚ) • rat D + Uᵀ * U := by
    ext i j
    change ((moment D Z S i j):ℚ) = _
    unfold moment
    simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.sum_apply,outer,
      Matrix.of_apply,Int.cast_add,Int.cast_mul,Int.cast_sum,Int.cast_ofNat,
      Matrix.mul_apply,Matrix.transpose_apply]
    rw [← Finset.sum_coe_sort S]
    rfl
  have t := sylvester U W
  rw [← eq,← cast_minor,Fintype.card_coe] at t
  have l : rat D * ((28:ℚ) • (1 : Matrix J J ℚ) + W * U) = rat (moment D Z S) := by
    rw [momentEq,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_one,← Matrix.mul_assoc,transport]
  have c := congrArg Matrix.det l
  rw [Matrix.det_mul] at c
  have d1 : (D.det:ℚ) = (rat D).det := (Int.castRingHom ℚ).map_det _
  have d2 : ((moment D Z S).det:ℚ) = (rat (moment D Z S)).det := (Int.castRingHom ℚ).map_det _
  apply Int.cast_injective (α:=ℚ)
  simp only [Int.cast_mul,Int.cast_pow,Int.cast_ofNat]
  rw [d1,d2,← c]
  unfold vol
  linear_combination (rat D).det * t

end Pivot

/-!
# Three-dimensional pivots use the same four-dimensional arithmetic

The fourth pivot is an isolated unit coordinate. No fourth row of
the original matrix is selected, and the new profile entry is zero.
-/
namespace Pivot
open Exact Matrix Overlap.Cone

def pad (D : Sq 3) : Sq 4 :=
  !![D 0 0,D 0 1,D 0 2,0;
     D 1 0,D 1 1,D 1 2,0;
     D 2 0,D 2 1,D 2 2,0;
     0,0,0,1]

def extra (Z : Matrix I (Fin 3) ℤ) : Grid :=
  Matrix.of fun i => ![Z i 0,Z i 1,Z i 2,0]

private def more (B : Matrix (Fin 3) I ℚ) : Matrix J I ℚ :=
  Matrix.of fun i j => ![B 0 j,B 1 j,B 2 j,0] i

theorem det_pad (D : Sq 3) : (pad D).det = D.det := by
  simp only [Matrix.det_succ_row_zero (n:=3),Fin.sum_univ_four,Matrix.det_fin_three,
    Matrix.submatrix_apply]
  norm_num [pad,Fin.succAbove,Fin.succ]
  ring

theorem Factor.pad {X : Sq 29} {D : Sq 3} {Z : Matrix I (Fin 3) ℤ}
    (h : Factor X D Z) : Factor X (Pivot.pad D) (extra Z) := by
  obtain ⟨B,e,f⟩ := h.factor
  refine ⟨by rw [det_pad];exact h.nz,more B,?_,?_⟩
  · rw [e]
    ext i j
    simp [Matrix.mul_apply,Fin.sum_univ_four,Fin.sum_univ_three,qmap,extra,more]
  ext i j
  have eq (k : Fin 3) := congrArg (fun M : Matrix (Fin 3) I ℚ => M k j) f
  fin_cases i
  · simpa [rat,qmap,Pivot.pad,extra,more,Matrix.mul_apply,Fin.sum_univ_four,
      Fin.sum_univ_three] using eq 0
  · simpa [rat,qmap,Pivot.pad,extra,more,Matrix.mul_apply,Fin.sum_univ_four,
      Fin.sum_univ_three] using eq 1
  · simpa [rat,qmap,Pivot.pad,extra,more,Matrix.mul_apply,Fin.sum_univ_four,
      Fin.sum_univ_three] using eq 2
  simp [rat,qmap,Pivot.pad,extra,more,Matrix.mul_apply,Fin.sum_univ_four]

end Pivot

/-!
# Every threshold matrix supplies an accepted path

The integer threshold passed to the search is multiplied by the
square of the signed pivot determinant. At the terminal it is enough
to test three exact integer identities.
-/
namespace Pivot
open Matrix Exact Fibre Overlap Overlap.Cone Scalar

variable {X : Sq 29} {P S : Set29} {o : I} {M D : Mat} {Z : Grid}

theorem at_least_three (s : Signs X) (high : 1188957517256767569920 ≤ X.det.natAbs) :
    3 ≤ rank29 X := by
  by_contra! r
  have b : (28:ℤ)^27 ∣ (X.det.natAbs:ℤ)^2 := by
    rw [Int.natCast_natAbs,sq_abs]
    exact gram_dvd (k:=27) (d:=28) (by change rank29 X ≤ 2;omega) (by decide)
  rcases list_three s (by omega) high with e|e|e <;>
    rw [e] at b <;> exact absurd b (by decide)

theorem Factor.threshold (h : Factor X (matrix D) Z)
    (t : Big X P o) (sub : P ⊆ S) (eq : matrix M = moment (matrix D) Z S)
    {k : ℕ} (n : S.card + k = 29) :
    high (Scalar.det D) M k = true := by
  have v := h.volume S
  rw [← eq] at v
  have b := t.needed sub
  rw [show 29 - S.card = k by omega] at b
  unfold V at b
  have a := mul_le_mul_of_nonneg_left b (show 0 ≤ 28^4 * (matrix D).det^2 * 28^k from
    mul_nonneg (mul_nonneg (by decide) (sq_nonneg _)) (pow_nonneg (by decide) _))
  have c : 28^4 * (matrix D).det^2 * 28^k * vol (gram X) S =
      28^29 * (matrix M).det * (matrix D).det := by
    calc
      _ = 28^k * (matrix D).det * (28^4 * (matrix D).det * vol (gram X) S) := by ring
      _ = _ := by rw [v,← congrArg (fun z : ℕ => (28:ℤ)^z) n,pow_add];ring
  unfold high
  rw [decide_eq_true_eq,determinant,determinant]
  apply le_of_mul_le_mul_left _ (by decide : (0:ℤ) < 28^28)
  rw [show (196:ℤ) = 7*28 by decide,mul_pow]
  rw [← mul_assoc _ (vol (gram X) S),c] at a
  linarith only [a]

theorem Factor.terminal (h : Factor X (matrix D) Z)
    (t : Big X P o) (low : rank29 X ≤ 4)
    (eq : matrix M = moment (matrix D) Z Finset.univ) :
    hit (Scalar.det D) M = true := by
  have v := h.volume Finset.univ
  rw [← eq,Finset.card_univ,Fintype.card_fin,vol_all,t.cand.square] at v
  unfold hit
  simp only [decide_eq_true_eq,determinant]
  rcases list_three t.s low t.high with e|e|e
  · left; rw [e] at v;norm_num at v;linarith only [v]
  · right;left; rw [e] at v;norm_num at v;linarith only [v]
  right;right; rw [e] at v;norm_num at v;linarith only [v]

theorem Factor.rows (h : Factor X (matrix D) Z) {seen : List Scalar.Vec}
    (cover : ∀ i, encode (Z i) ∈ seen) :
    Six29.rowCount (gram X) ≤ count seen := by
  classical
  obtain ⟨B,f,_⟩ := h.factor
  let key (p : Scalar.Vec) (j : I) : ℚ := ∑ k, (decode p k:ℚ) * B k j
  let cast (z : I → ℤ) := fun i => (z i:ℚ)
  have inj : Function.Injective cast := by
    intro y z e;funext i;exact Int.cast_injective (congrFun e i)
  have sub : (Finset.univ.image fun i => Six29.shifted (gram X) i).image cast ⊆
      seen.toFinset.image key := by
    intro y hy
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
    refine Finset.mem_image.mpr ⟨encode (Z i),List.mem_toFinset.mpr (cover i),?_⟩
    funext j
    unfold key
    rw [reading]
    have e : (A X i j:ℚ) = (∑ k, (Z i k:ℚ) * B k j) :=
      congrArg (fun M : Matrix I I ℚ => M i j) f
    rw [← e]
    simp only [cast,A,shift,Six29.shifted,Matrix.sub_apply,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,mul_ite,mul_one,mul_zero]
  unfold Six29.rowCount
  rw [← Finset.card_image_of_injective _ inj,← card_count]
  exact (Finset.card_le_card sub).trans Finset.card_image_le

end Pivot

/-!
# Coverage of the suffix search

Select the first profile in the current candidate list belonging
to some unprocessed row. The suffix still contains all profiles
needed by the other rows. In particular it may be used again.
-/
namespace Pivot
open Exact Matrix Fibre Overlap Overlap.Cone Scalar

variable {X : Sq 29} {P S : Set29} {o : I} {D M : Mat} {Z : Grid}

theorem earliest {p : Scalar.Vec → List Scalar.Vec → Bool} {L : List Scalar.Vec}
    (ok : suffix p L = true) (miss : ∃ i, i ∉ S)
    (avail : ∀ i ∉ S, encode (Z i) ∈ L) :
    ∃ i ∉ S, ∃ T, (∀ j ∉ S, encode (Z j) ∈ T) ∧ p (encode (Z i)) T = true := by
  induction L with
  | nil =>
    obtain ⟨i,hi⟩ := miss
    exact False.elim (List.not_mem_nil (avail i hi))
  | cons a L ih =>
    rw [suffix,Bool.and_eq_true] at ok
    by_cases use : ∃ i ∉ S, encode (Z i) = a
    · obtain ⟨i,hi,e⟩ := use
      exact ⟨i,hi,a::L,avail,by rw [e];exact ok.1⟩
    apply ih ok.2
    intro j hj
    exact (List.mem_cons.mp (avail j hj)).resolve_left (fun u => use ⟨j,hj,u⟩)

theorem Factor.walk (h : Factor X (matrix D) Z)
    (t : Big X P o) (low : rank29 X ≤ 4)
    {k : ℕ} {seen L : List Scalar.Vec} (size : S.card + k = 29)
    (sub : P ⊆ S) (eq : matrix M = moment (matrix D) Z S)
    (used : ∀ i ∈ S, encode (Z i) ∈ seen)
    (avail : ∀ i ∉ S, encode (Z i) ∈ L)
    (ok : run (Scalar.det D) k M seen L = true) :
    Six29.rowCount (gram X) ≤ 6 := by
  induction k generalizing S M seen L with
  | zero =>
    have u : S = Finset.univ := Finset.eq_univ_of_card S (by simpa using size)
    subst S
    rw [run,h.terminal t low eq] at ok
    simp only [Bool.not_true,Bool.false_or,decide_eq_true_eq] at ok
    exact (h.rows (fun i => used i (Finset.mem_univ _))).trans ok
  | succ k ih =>
    have miss : ∃ i, i ∉ S := by
      by_contra! all
      have b : S = Finset.univ := Finset.eq_univ_of_forall all
      rw [b,Finset.card_univ,Fintype.card_fin] at size
      omega
    rw [run] at ok
    obtain ⟨i,hi,T,haveT,ok'⟩ := earliest ok miss avail
    have a : (insert i S).card + k = 29 := by rw [Finset.card_insert_of_notMem hi];omega
    have b : P ⊆ insert i S := sub.trans (Finset.subset_insert ..)
    have c : matrix (add M 1 (encode (Z i))) = moment (matrix D) Z (insert i S) := by
      rw [Scalar.plus,reading,eq,insert_moment _ _ _ _ hi]
    have e := h.threshold t b c a
    change (!high (Scalar.det D) (add M 1 (encode (Z i))) k ||
      run (Scalar.det D) k (add M 1 (encode (Z i))) (encode (Z i)::seen) T) = true at ok'
    simp only [e,Bool.not_true,Bool.false_or] at ok'
    refine ih a b c ?_ ?_ ok'
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl|u
      · exact List.mem_cons_self
      exact List.mem_cons_of_mem _ (used j u)
    exact fun j hj => haveT j (fun u => hj (Finset.mem_insert_of_mem u))

structure Layout (X : Sq 29) (P : Set29) (D : Mat) (small : Bool)
    (Z : Grid) (S : Set29) : Prop where
  factor : Factor X (matrix D) Z
  size : S.card + (if small then 6 else 5) = 29
  sub : P ⊆ S
  eq : matrix (seed D small) = moment (matrix D) Z S
  used : ∀ i ∈ S, encode (Z i) ∈ start D small
  listed : ∀ i ∉ S, encode (Z i) ∈ profiles small

theorem Layout.result {small : Bool} (L : Layout X P D small Z S)
    (t : Big X P o) (low : rank29 X ≤ 4)
    (checked : test small D = true) : False := by
  have a : Scalar.det D ≠ 0 := by rw [determinant];exact L.factor.nz
  have b := L.factor.threshold t L.sub L.eq L.size
  simp only [test,decide_eq_false a,b,Bool.not_true,Bool.false_or] at checked
  have poolOK (i : I) (hi : i ∉ S) : encode (Z i) ∈ pool D small := by
    apply List.mem_filter.mpr
    refine ⟨L.listed i hi,?_⟩
    rw [Bool.and_eq_true,decide_eq_true_eq]
    constructor
    · rw [determinant,minus,reading]
      exact L.factor.shell t.s i
    apply L.factor.threshold t (L.sub.trans (Finset.subset_insert i S))
    · rw [Scalar.plus,reading,L.eq,insert_moment _ _ _ _ hi]
    rw [Finset.card_insert_of_notMem hi]
    have n := L.size
    cases small <;> simp at n ⊢ <;> omega
  have q := L.factor.walk t low L.size L.sub L.eq L.used poolOK checked
  have gt : 1188957517256767569920 < X.det.natAbs := by
    have v := list_three t.s low t.high
    omega
  exact (Nat.not_lt_of_ge q) (Six29.beyond t.s t.n gt).1

end Pivot

/-!
# Initial states and complete profile pools

Use only the forced large class and an arbitrary anchored column
basis. No canonical ordering or maximal pivot assumption is made.
-/
namespace Pivot
open Matrix Exact Fibre Overlap Overlap.Cone Scalar

variable {X : Sq 29} {P : Set29} {o : I} (t : Big X P o)

theorem fixed_moment {D : Mat} {Z : Grid}
    (len : P.card = 21) (same : ∀ i ∈ P, Z i = decode (r0 D)) :
    matrix (add (scale D) 21 (r0 D)) = moment (matrix D) Z P := by
  rw [update,scaled,moment,Finset.sum_congr rfl
    (fun i hi => congrArg outer (same i hi)),Finset.sum_const,len]
  ext i j
  simp

theorem member {small : Bool} {a b c d : ℤ} (ha : a ∈ first)
    (hb : b ∈ alphabet) (hc : c ∈ alphabet) (hd : d ∈ if small then [0] else alphabet) :
    (⟨a,b,c,d⟩ : Scalar.Vec) ∈ profiles small :=
  List.mem_flatMap.mpr ⟨a,ha,List.mem_flatMap.mpr ⟨b,hb,
    List.mem_flatMap.mpr ⟨c,hc,List.mem_map.mpr ⟨d,hd,rfl⟩⟩⟩⟩

include t

theorem Big.same_row {i : I} (hi : i ∈ P) (j : I) :
    A X i j = A X o j := (Cone.sym X j i).trans
      ((t.same i hi o t.anchor j).trans (Cone.sym X o j))

set_option maxHeartbeats 1600000 in
theorem third (rank : rank29 X = 3)
    (checked : ∀ x ∈ first, ∀ y ∈ first, ∀ z ∈ alphabet, three x y z = true) : False := by
  obtain ⟨u,e,inj,out,fac⟩ := basis X P o t.anchor (t.self o) t.same rank
  have a := out 1 (by decide)
  have b := out 2 (by decide)
  have ba : u 2 ≠ u 1 := inj.ne (by decide)
  let D : Mat := ⟨1,1,1,1,A X o (u 1),A X o (u 2),A X (u 1) (u 2),0,0,0⟩
  let Z := extra ((A X).submatrix id u)
  let S := insert (u 2) (insert (u 1) P)
  have key : matrix D = pad ((A X).submatrix u u) := by
    ext i j;fin_cases i <;> fin_cases j <;>
      norm_num [Scalar.matrix,Six29.Scalar.block4,pad,D,e,t.self,
        Cone.sym X o (u 1),Cone.sym X o (u 2),Cone.sym X (u 1) (u 2)]
  have z0 (i : I) (hi : i ∈ P) : Z i = decode (r0 D) := by
    funext j;fin_cases j <;> norm_num [Z,D,extra,decode,r0,e,t.same_row hi,t.self]
  have z1 : Z (u 1) = decode (r1 D) := by
    funext j;fin_cases j <;> norm_num [Z,D,extra,decode,r1,e,t.self,Cone.sym X o (u 1)]
  have z2 : Z (u 2) = decode (r2 D) := by
    funext j;fin_cases j <;> norm_num [Z,D,extra,decode,r2,e,t.self,Cone.sym X o (u 2),
      Cone.sym X (u 1) (u 2)]
  have fresh : u 2 ∉ insert (u 1) P := by simp [ba,b]
  have L : Layout X P D true Z S := by
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · rw [key];exact fac.pad
    · unfold S;rw [Finset.card_insert_of_notMem fresh,
        Finset.card_insert_of_notMem a,t.size]
      rfl
    · exact (Finset.subset_insert ..).trans (Finset.subset_insert ..)
    · change matrix (add (add (add (scale D) 21 (r0 D)) 1 (r1 D)) 1 (r2 D)) =
        moment (matrix D) Z (insert (u 2) (insert (u 1) P))
      rw [Scalar.plus,Scalar.plus,fixed_moment t.size z0,insert_moment _ _ _ _ fresh,
        insert_moment _ _ _ _ a,z1,z2]
    · intro i hi
      simp only [S,Finset.mem_insert] at hi
      rcases hi with rfl|rfl|p
      · simp [start,z2]
      · simp [start,z1]
      simp [start,z0 i p]
    intro i hi
    have io : i ∉ P := fun p => hi (by simp [S,p])
    have l0 : A X i (u 0) ∈ first := by rw [e,Cone.sym X o i];exact t.initial io
    exact member (small:=true) (d:=0) l0
      (t.letter io a) (t.letter io b) (by decide)
  exact L.result t (by omega) (checked _ (t.initial a) _ (t.initial b) _ (t.letter a b))

set_option maxHeartbeats 1600000 in
theorem fourth (rank : rank29 X = 4)
    (checked : ∀ x ∈ first, ∀ y ∈ first, ∀ z ∈ alphabet,
      ∀ u ∈ first, ∀ v ∈ alphabet, ∀ w ∈ alphabet, four x y z u v w = true) : False := by
  obtain ⟨u,e,inj,out,fac⟩ := basis X P o t.anchor (t.self o) t.same rank
  have a := out 1 (by decide)
  have b := out 2 (by decide)
  have ba : u 2 ≠ u 1 := inj.ne (by decide)
  have c := out 3 (by decide)
  have ca : u 3 ≠ u 1 := inj.ne (by decide)
  have cb : u 3 ≠ u 2 := inj.ne (by decide)
  let D : Mat := ⟨1,1,1,1,A X o (u 1),A X o (u 2),A X (u 1) (u 2),
    A X o (u 3),A X (u 1) (u 3),A X (u 2) (u 3)⟩
  let Z := (A X).submatrix id u
  let S := insert (u 3) (insert (u 2) (insert (u 1) P))
  have key : matrix D = (A X).submatrix u u := by
    ext i j;fin_cases i <;> fin_cases j <;>
      norm_num [Scalar.matrix,Six29.Scalar.block4,D,e,t.self,
        Cone.sym X o (u 1),Cone.sym X o (u 2),Cone.sym X (u 1) (u 2),
        Cone.sym X o (u 3),Cone.sym X (u 1) (u 3),Cone.sym X (u 2) (u 3)]
  have z0 (i : I) (hi : i ∈ P) : Z i = decode (r0 D) := by
    funext j;fin_cases j <;> norm_num [Z,D,decode,r0,e,t.same_row hi,t.self]
  have z1 : Z (u 1) = decode (r1 D) := by
    funext j;fin_cases j <;> norm_num [Z,D,decode,r1,e,t.self,Cone.sym X o (u 1)]
  have z2 : Z (u 2) = decode (r2 D) := by
    funext j;fin_cases j <;> norm_num [Z,D,decode,r2,e,t.self,Cone.sym X o (u 2),
      Cone.sym X (u 1) (u 2)]
  have z3 : Z (u 3) = decode (r3 D) := by
    funext j;fin_cases j <;> norm_num [Z,D,decode,r3,e,t.self,Cone.sym X o (u 3),
      Cone.sym X (u 1) (u 3),Cone.sym X (u 2) (u 3)]
  have last : u 3 ∉ insert (u 2) (insert (u 1) P) := by simp [ca,cb,c]
  have fresh : u 2 ∉ insert (u 1) P := by simp [ba,b]
  have L : Layout X P D false Z S := by
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · rw [key];exact fac
    · unfold S;rw [Finset.card_insert_of_notMem last,Finset.card_insert_of_notMem fresh,
        Finset.card_insert_of_notMem a,t.size]
      rfl
    · exact (Finset.subset_insert ..).trans ((Finset.subset_insert ..).trans (Finset.subset_insert ..))
    · change matrix (add (add (add (add (scale D) 21 (r0 D)) 1 (r1 D)) 1 (r2 D)) 1 (r3 D)) =
        moment (matrix D) Z (insert (u 3) (insert (u 2) (insert (u 1) P)))
      rw [Scalar.plus,Scalar.plus,Scalar.plus,fixed_moment t.size z0,insert_moment _ _ _ _ last,
        insert_moment _ _ _ _ fresh,
        insert_moment _ _ _ _ a,z1,z2,z3]
    · intro i hi
      simp only [S,Finset.mem_insert] at hi
      rcases hi with rfl|rfl|rfl|p
      · simp [start,z3]
      · simp [start,z2]
      · simp [start,z1]
      simp [start,z0 i p]
    intro i hi
    have io : i ∉ P := fun p => hi (by simp [S,p])
    have l0 : A X i (u 0) ∈ first := by rw [e,Cone.sym X o i];exact t.initial io
    exact member (small:=false) l0
      (t.letter io a) (t.letter io b) (t.letter io c)
  exact L.result t (by omega) (checked _ (t.initial a) _ (t.initial b) _ (t.letter a b)
    _ (t.initial c) _ (t.letter a c) _ (t.letter b c))

end Pivot
