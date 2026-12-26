import Cover.Kernel
import Upper29.Sorted

/-!
# Exact encoding of placed prefixes

Read the first unequal digit of two tables. All later terms are
multiples of the next power of sixteen, whereas a nonzero difference
of allowed digits has magnitude at most fourteen.
-/
namespace Upper29.Cover
open Matrix Exact Finset

variable {r d : ℕ} {g : Raw} {G : Sq 29} {s : Set29} {f : Fin r → I}

theorem site_bounds (x y : ℕ) :
    max x y * max x y ≤ site x y ∧ site x y < (max x y+1)*(max x y+1) := by
  unfold site
  split
  · next h => rw [max_eq_right h.le]; constructor <;> nlinarith
  next h => rw [max_eq_left (le_of_not_gt h)]; constructor <;> nlinarith

theorem site_limit {x y u v : ℕ} (h : site x y ≤ site u v) :
    max x y ≤ max u v := by
  by_contra! hh
  have lower := Nat.mul_le_mul hh hh
  exact (not_lt.mpr (lower.trans ((site_bounds x y).1.trans h))) (site_bounds u v).2

theorem site_inj {x y u v : ℕ} (h : site x y = site u v) : x = u ∧ y = v := by
  have e := le_antisymm (site_limit h.le) (site_limit h.ge)
  unfold site at h
  split at h <;> rename_i h₁ <;> split at h <;> rename_i h₂
  · have : y = v := by omega
    rw [this] at h
    omega
  · have : y = u := by omega
    rw [this] at h
    omega
  · have : x = v := by omega
    rw [this] at h
    omega
  have : x = u := by omega
  rw [this] at h
  omega

def pos (p : Fin r × Fin r) : ℕ := site (r-1-p.1.val) (r-1-p.2.val)

theorem pos_injective : Function.Injective (pos (r:=r)) := by
  intro x y eq
  obtain ⟨h,k⟩ := site_inj eq
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

def pack (v : Fin r → Fin r → ℤ) : ℤ :=
  ∑ j : Fin r, ∑ i : Fin r, weight r i j * v i j

theorem weight_formula (i j : Fin r) :
    weight r i j = 16 ^ pos (i,j) := by
  unfold weight pos
  rw [Nat.shiftLeft_eq,one_mul,pow_mul]
  norm_num

theorem pack_formula (v : Fin r → Fin r → ℤ) :
    pack v = ∑ p : Fin r × Fin r, 16^pos p * v p.1 p.2 := by
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  simp only [pack,weight_formula]

theorem pack_inj {v w : Fin r → Fin r → ℤ}
    (hv : ∀ i j, (v i j).natAbs ≤ 7) (hw : ∀ i j, (w i j).natAbs ≤ 7)
    (eq : pack v = pack w) : v = w := by
  classical
  by_contra ne
  let a := fun p : Fin r × Fin r => v p.1 p.2 - w p.1 p.2
  let t := univ.filter (fun p => a p ≠ 0)
  have some : t.Nonempty := by
    by_contra notSome
    apply ne
    ext i j
    exact sub_eq_zero.mp (by
      by_contra h
      exact notSome ⟨(i,j),mem_filter.mpr ⟨mem_univ _,h⟩⟩)
  obtain ⟨p,hp,small⟩ := t.exists_min_image pos some
  have nonzero := (mem_filter.mp hp).2
  have e : ∑ u, 16^pos u * a u = 0 := by
    simp only [a,mul_sub,sum_sub_distrib,← pack_formula,eq,sub_self]
  rw [← sum_erase_add _ _ (mem_univ p)] at e
  have divisor : (16:ℤ)^(pos p + 1) ∣ ∑ u ∈ univ.erase p, 16^pos u * a u := by
    apply Finset.dvd_sum
    intro u hu
    by_cases h : a u = 0
    · rw [h,mul_zero];exact dvd_zero _
    have hne : pos p ≠ pos u := fun hh => (mem_erase.mp hu).1 (pos_injective hh.symm)
    have hle := small u (mem_filter.mpr ⟨mem_univ _,h⟩)
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ (show pos p+1 ≤ pos u by omega)) _
  rw [eq_neg_of_add_eq_zero_left e,dvd_neg,pow_succ] at divisor
  obtain ⟨q,hq⟩ := (Int.mul_dvd_mul_iff_left (by positivity)).mp divisor
  have x := hv p.1 p.2
  have y := hw p.1 p.2
  unfold a at hq nonzero
  omega

theorem value_width (v : Sparse) (i : ℕ) : (value v i).natAbs ≤ width v := by
  induction v with
  | nil => exact le_rfl
  | cons x xs ih =>
    rcases x with ⟨j,t⟩
    unfold value at ih ⊢
    simp only [applySparse,width]
    split
    · rw [mul_one]
      exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)
    rw [mul_zero,zero_add];omega

def field (g : Raw) (r : ℕ) : Fin r → Fin r → ℤ := fun i j => value (g.col j) i

theorem field_small (ok : suitable g r = true) :
    ∀ i j, (field g r i j).natAbs ≤ 7 := by
  simp only [suitable,every_iff,decide_eq_true_eq] at ok
  exact fun i j => (value_width _ _).trans (ok j j.isLt)

theorem drawing_eq (r : ℕ) (g : Raw) (w : ℕ → ℕ → ℤ) :
    drawing r g w = ∑ j : Fin r, ∑ i : Fin r, w i j * field g r i j := by
  rw [drawing,total_fin]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← sparse_lemma _ (by intro i hi; exact ite_eq_right (not_lt.mpr hi))]
  simp [field]

theorem key_eq (r : ℕ) (g : Raw) : key r g = pack (field g r) :=
  drawing_eq r g (weight r)

/-- The signed alphabet of a normalized Gram in the checked coordinates. -/
def digit (G : Sq 29) (f : Fin r → I) (i j : Fin r) : ℤ :=
  if i=j then 0 else letter (G (f i) (f j))

theorem digit_small (c : Candidate G d) (inj : Function.Injective f)
    (i j : Fin r) : (digit G f i j).natAbs ≤ 7 := by
  unfold digit
  split
  · decide
  next ne =>
    obtain ⟨a,b,_⟩ := encode c _ _ (inj.ne ne)
    omega

theorem digit_eq (h : Place G s (g.mat r) f) (c : Candidate G d) : digit G f = field g r := by
  ext i j
  have a := h.cell i j
  simp only [Raw.mat,Matrix.of_apply,Raw.cell,Fin.val_inj] at a
  unfold digit letter field
  by_cases e : i=j
  · subst j
    rw [c.diag,ite_eq_left rfl] at a
    rw [ite_eq_left rfl]
    omega
  rw [ite_eq_right e] at a
  rw [ite_eq_right e]
  omega

structure Presented (G : Sq 29) (s : Set29) (z : ℤ) (f : Fin r → I) : Prop where
  inj : Function.Injective f
  range : ∀ k, k ∈ s ↔ ∃ i, f i = k
  code : pack (digit G f) = z

theorem presented (h : Place G s (g.mat r) f) (c : Candidate G d) :
    Presented G s (key r g) f :=
  ⟨h.inj,h.range,by rw [digit_eq h c,key_eq]⟩

theorem Presented.place {z : ℤ} (h : Presented G s z f) (c : Candidate G d)
    (ok : suitable g r = true) (e : key r g = z) :
    Place G s (g.mat r) f := by
  have digits := pack_inj (digit_small c h.inj) (field_small ok) (h.code.trans
    (e.symm.trans (key_eq r g)))
  refine ⟨h.inj,h.range,?_⟩
  intro i j
  have k := congrFun (congrFun digits i) j
  simp only [digit,field] at k
  simp only [Raw.mat,Matrix.of_apply,Raw.cell,Fin.val_inj]
  by_cases b : i=j
  · subst j
    rw [ite_eq_left rfl] at k
    rw [ite_eq_left rfl,← k,c.diag]
    norm_num
  rw [ite_eq_right b] at k
  rw [ite_eq_right b,← k,add_zero]
  exact (encode c _ _ (h.inj.ne b)).2.2.symm

end Upper29.Cover
