import Order27.Extremum

/-! # Continuous weights for Ehlich's full-order partition maximum

The normalization by h to the power of the total size makes a cell
of size zero inert. This allows comparisons with coarser partitions
without a change of scale. -/
namespace Order27.Balance
open Exact.Blocks

def gain (h r : ℕ) : ℚ := ((h:ℚ)+r)/h
def load (h r : ℕ) : ℚ := (r:ℚ)/(h+r:ℚ)
def volume (h : ℕ) (L : List ℕ) := (L.map (gain h)).prod
def total (h : ℕ) (L : List ℕ) := (L.map (load h)).sum
def index (h : ℕ) (L : List ℕ) := volume h L * (4 - total h L)

/-- Competitors may have zero parts and may be in any order. -/
def Top (h : ℕ) (L : List ℕ) :=
  ∀ M : List ℕ, M.sum = L.sum → index h M ≤ index h L

def Positive (L : List ℕ) := ∀ r ∈ L, 0 < r

variable {h cap a b : ℕ} {L M : List ℕ}

theorem total_cons (h a : ℕ) (L : List ℕ) :
    total h (a::L) = load h a + total h L := rfl

theorem volume_cons (h a : ℕ) (L : List ℕ) :
    volume h (a::L) = gain h a * volume h L := rfl

theorem volume_pos (hh : 0 < h) (L : List ℕ) : 0 < volume h L := by
  induction L with
  | nil => simp [volume]
  | cons r L ih =>
    rw [volume_cons]
    exact mul_pos (by unfold gain; positivity) ih

theorem load_pos (hh : 0 < h) (ha : 0 < a) : 0 < load h a := by
  unfold load
  positivity

theorem load_le (hh : 0 < h) : load h a ≤ load h b ↔ a ≤ b := by
  unfold load
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have pos : (0:ℚ) < h := by exact_mod_cast hh
  constructor
  · intro le
    have t : (a:ℚ) * h ≤ (b:ℚ) * h := by linarith only [le]
    exact_mod_cast le_of_mul_le_mul_right t pos
  · intro le
    have t : (a:ℚ) * h ≤ (b:ℚ) * h := mul_le_mul_of_nonneg_right (by exact_mod_cast le) pos.le
    linarith only [t]

theorem index_zero (hh : 0 < h) (L : List ℕ) : index h (0::L) = index h L := by
  have ne : (h:ℚ) ≠ 0 := by positivity
  simp [index,volume_cons,total_cons,gain,load,ne]

theorem index_perm (h : ℕ) (e : L.Perm M) : index h L = index h M := by
  unfold index volume total
  rw [(e.map (gain h)).prod_eq,(e.map (load h)).sum_eq]

theorem Top.perm (p : Top h L) (e : L.Perm M) : Top h M := by
  intro R s
  rw [← index_perm h e]
  exact p R (s.trans e.sum_eq.symm)

theorem Positive.perm (p : Positive L) (e : L.Perm M) : Positive M :=
  fun r m => p r (e.mem_iff.mpr m)

theorem Positive.tail (p : Positive (a::L)) : Positive L :=
  fun r m => p r (.tail _ m)

theorem Positive.head (p : Positive (a::L)) : 0 < a := p a (.head _)

theorem volume_formula (hh : 0 < h) (L : List ℕ) :
    (h:ℚ)^L.length * volume h L = (L.map fun x : ℕ => (h:ℚ)+x).prod := by
  induction L with
  | nil => simp [volume]
  | cons r L ih =>
    rw [List.length_cons,pow_succ,volume_cons,gain,List.map_cons,List.prod_cons,← ih]
    field_simp

theorem normalized (hh : 0 < h) (valid : fits cap L = true) :
    blockExpr h L = (h:ℚ)^L.sum * index h L := by
  have le := (prodPart_formula h valid).1
  unfold blockExpr index
  rw [← volume_formula hh L,← mul_assoc,← pow_add,Nat.sub_add_cancel le]
  rw [mul_assoc]
  rfl

theorem pair_formula (hh : 0 < h) (a b : ℕ) (L : List ℕ) :
    index h (a::b::L) =
      volume h L / (h:ℚ)^2 *
        (((h:ℚ)+a)*(h+b)*(2-total h L) + h*(2*(h:ℚ)+a+b)) := by
  simp only [index,volume_cons,total_cons,gain,load]
  field_simp
  ring

end Order27.Balance
