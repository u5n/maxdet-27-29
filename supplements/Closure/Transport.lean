import Closure.Bareiss

namespace Exact.Tree
open Matrix
variable {n : ℕ} {G A : Sq n} {s t : SetN n} {p i j : Fin n} {e : Equiv.Perm (Fin n)}

def front (n m : ℕ) : SetN n := Finset.univ.filter (fun i => i.val < m)
@[simp] theorem mem_front {m : ℕ} : i ∈ front n m ↔ i.val < m := by simp [front]
@[simp] theorem front_zero (n : ℕ) : front n 0 = ∅ := by ext; simp
@[simp] theorem front_end (n : ℕ) : front n n = Finset.univ := by ext; simp

theorem front_step (i : Fin n) : front n (i.val+1) = insert i (front n i.val) := by
  ext j
  rw [mem_front,Finset.mem_insert,mem_front]
  omega

def Agrees (A G : Sq n) (e : Equiv.Perm (Fin n)) (s : SetN n) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, A i j = G (e i) (e j)

theorem Agrees.sub (h : Agrees A G e s) (ht : t ⊆ s) : Agrees A G e t :=
  fun i hi j hj => h i (ht hi) j (ht hj)

theorem Agrees.vol_eq (h : Agrees A G e s) :
    vol A s = vol G (s.map e.toEmbedding) := by
  let f : s → ↥(s.map e.toEmbedding) :=
    fun x => ⟨e x.val,Finset.mem_map.mpr ⟨x.val,x.property,rfl⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · intro a b hab
      exact Subtype.ext (e.injective (congrArg (fun x : ↥(s.map e.toEmbedding) => x.val) hab))
    · rintro ⟨y,hy⟩
      obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hy
      exact ⟨⟨x,hx⟩,rfl⟩
  let g := Equiv.ofBijective f hf
  unfold vol
  conv_rhs => rw [← Matrix.det_submatrix_equiv_self g]
  congr 1
  ext a b
  exact h a.val a.property b.val b.property

theorem Agrees.calc_eq (h : Agrees A G e s) (pd : G.PosDef) :
    principal A s = vol G (s.map e.toEmbedding) := by
  have reg : Regular A s := by
    intro t ht
    rw [(h.sub ht).vol_eq]
    exact vol_pos pd _
  exact (principal_ok reg).trans h.vol_eq

theorem Agrees.replace (h : Agrees A G e s) {f : Equiv.Perm (Fin n)}
    (same : ∀ i ∈ s, f i = e i) : Agrees A G f s := by
  intro i hi j hj
  rw [same i hi,same j hj]
  exact h i hi j hj

/-- Put the specified new point next without disturbing the existing block. -/
theorem align (hp : p ∉ s) (hj : j ∉ s.map e.toEmbedding) :
    ∃ f : Equiv.Perm (Fin n), f p = j ∧
      (∀ i ∈ s, f i = e i) ∧ s.map f.toEmbedding = s.map e.toEmbedding := by
  let f := (Equiv.swap p (e.symm j)).trans e
  have old (x : Fin n) (hx : x ∈ s) : f x = e x := by
    have a : x ≠ p := by rintro rfl;contradiction
    have b : x ≠ e.symm j := by
      rintro rfl
      exact hj (Finset.mem_map.mpr ⟨_,hx,e.apply_symm_apply _⟩)
    simp [f, Equiv.swap_apply_of_ne_of_ne a b]
  refine ⟨f,by simp [f],old,?_⟩
  ext x
  simp only [Finset.mem_map,Equiv.toEmbedding_apply]
  exact ⟨fun ⟨a,ha,eq⟩ => ⟨a,ha,(old a ha).symm.trans eq⟩,
    fun ⟨a,ha,eq⟩ => ⟨a,ha,(old a ha).trans eq⟩⟩

/-- A strict cut on the entire extension also applies at each partial row.
Here `r` is one plus the number of points still missing afterwards. -/
theorem prefix_power (pd : G.PosDef) (sy : Gᵀ = G) (ht : t ⊆ s) (hp : p ∉ s)
    {r : ℕ} {T : ℤ} (bound : T * vol G s ^ r < vol G (insert p s) ^ (r+1)) :
    T * vol G t ^ (r+1) < vol G s * vol G (insert p t) ^ (r+1) := by
  have le := ratio_mono pd sy ht hp
  have q := pow_le_pow_left₀ (mul_pos (vol_pos pd _) (vol_pos pd _)).le le (r+1)
  have h := (mul_lt_mul_of_pos_right bound (pow_pos (vol_pos pd t) (r+1)))
  rw [mul_pow,mul_pow,mul_comm (vol G t ^ _)] at q
  have z := h.trans_le q
  apply lt_of_mul_lt_mul_left _ (pow_pos (vol_pos pd s) r).le
  rw [pow_succ (vol G s) r] at z
  convert z using 1 <;> ring

end Exact.Tree
