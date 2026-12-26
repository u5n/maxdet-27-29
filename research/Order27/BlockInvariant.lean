import Order27.Congruence

/-! # A fast local obstruction for every block partition

For each block of size r the incremental pivots are
4h(h+k+1)/(h+k), 0 ≤ k < r. The final pivot accounts for the all-ones
column removed in passing to the canonical model. We evaluate marks
on integer numerator-denominator products only.
-/
namespace Order27.Three
open Matrix Exact.Blocks

def denseMark (h : ℕ) : ℕ → Fin 4
  | 0 => 0
  | k+1 => denseMark h k + sig (tag (4*h*(h+k+1)*(h+k)))

def blockMark (h : ℕ) (L : List ℕ) : Fin 4 :=
  (L.map (denseMark h)).sum + sig (tag (value h L * (4*prodPart h L)))

variable {ι : Type} [Fintype ι] [DecidableEq ι] {h cap : ℕ} {L : List ℕ}

theorem dense_pivot (hh : 0 < h) (ι : Type) [Fintype ι] [DecidableEq ι] :
    let v := (4:ℚ) • (1 : ι → ℚ)
    let d := (4:ℚ)*h + 4 - q (dense h ι) v v
    0 < d ∧ mark d =
      sig (tag (4*h*(h+Fintype.card ι+1)*(h+Fintype.card ι))) := by
  let v := (4:ℚ) • (1 : ι → ℚ)
  let D := dense h ι
  let t := (h:ℚ) + Fintype.card ι
  have sym : (4:ℚ) * (h + Fintype.card ι) = t*4 := mul_comm _ _
  have veq : t • v = D *ᵥ 1 := by
    rw [dense_mul,sym,smul_smul]
  have unit : IsUnit D.det := isUnit_iff_ne_zero.mpr (dense_pd hh ι).det_pos.ne'
  have qeq : t * q D v v = 4 * Fintype.card ι := by
    rw [q,← smul_eq_mul,← dotProduct_smul,← mulVec_smul,veq,mulVec_mulVec,
      nonsing_inv_mul _ unit,one_mulVec]
    simp [v,dotProduct,mul_comm]
  have eq : (4*h + 4 - q D v v) * ((h + Fintype.card ι : ℕ) : ℚ) =
      ((4*h*(h+Fintype.card ι+1) : ℕ) : ℚ) := by
    unfold t at qeq
    push_cast
    linarith only [qeq]
  have hp : 0 < h + Fintype.card ι := by omega
  have hn : 0 < 4*h*(h+Fintype.card ι+1) := by positivity
  exact ⟨pos_of_mul_pos_left (eq.trans_gt (by exact_mod_cast hn)) (by positivity),
    mark_repr hn hp eq⟩

omit [Fintype ι] in
theorem dense_step (hh : 0 < h) (i : ι) :
    (dense h ι).submatrix (oneEquiv i) (oneEquiv i) =
      face (dense h (Drop i)) ((4:ℚ) • 1) (4*h+4) := by
  rw [one_block (dense_pd hh ι), dense_entry,ite_eq_left rfl]
  have sub : front (dense h ι) i = dense h (Drop i) := by
    ext j k
    simp only [front,submatrix_apply,dense_entry,Subtype.val_inj]
  have col : tailCol (dense h ι) i = (4:ℚ) • 1 := by
    ext j
    simp [tailCol,dense_entry,j.property]
  rw [sub,col]

theorem dense_cert (hh : 0 < h) :
    Certificate (dense h ι) (denseMark h (Fintype.card ι)) := by
  generalize size : Fintype.card ι = n
  induction n generalizing ι with
  | zero =>
    have := Fintype.card_eq_zero_iff.mp size
    exact Certificate.empty _
  | succ n ih =>
    obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card ι by omega)
    have count : Fintype.card (Drop i) = n := by have := drop_card i;omega
    obtain ⟨pos,eq⟩ := dense_pivot hh (Drop i)
    have b := (ih count).bordered (dense_pd hh _)
      ((4:ℚ) • (1 : Drop i → ℚ)) pos
    rw [← dense_step hh i,eq,count] at b
    have back := b.reindex (oneEquiv i).symm
    rw [submatrix_submatrix,Equiv.self_comp_symm,submatrix_id_id] at back
    exact back

theorem packed_cert (hh : 0 < h) (L : List ℕ) :
    Certificate (packed h L) (L.map (denseMark h)).sum := by
  induction L with
  | nil =>
    have : IsEmpty (Fin ([] : List ℕ).sum) := by rw [List.sum_nil]; infer_instance
    exact Certificate.empty _
  | cons r L ih =>
    have c := dense_cert (ι:=Fin r) hh
    rw [Fintype.card_fin] at c
    rw [List.map_cons,List.sum_cons (a:=denseMark h r),packed]
    exact (c.joined ih).reindex (divide r L)

/-- A rational Gram realization forces the entire finite test to vanish. -/
theorem block_obstruction (hh : 0 < h) (valid : fits cap L = true)
    (small : L.sum ≤ 4*h+3) (p : RationalGram (model h L)) :
    blockMark h L = 0 := by
  have st := packed_stats hh valid
  have lt := partSum_lt hh valid small
  have pos : 0 < value h L := Nat.sub_pos_of_lt lt
  have den : 0 < 4*prodPart h L := Nat.mul_pos (by decide) (prod_pos hh L)
  have eq : (1 - q (packed h L) 1 1) * ((4*prodPart h L : ℕ) : ℚ) = (value h L : ℚ) := by
    rw [value,Nat.cast_sub lt.le,Nat.cast_mul]
    norm_num
    linarith only [st.inverse_sum]
  have pivot : 0 < 1 - q (packed h L) 1 1 :=
    pos_of_mul_pos_left (eq.trans_gt (by exact_mod_cast pos)) (by positivity)
  have diag := (packed_cert hh L).bordered st.pd 1 pivot
  rw [mark_repr pos den eq] at diag
  exact diag.zero (augment p)

end Order27.Three
