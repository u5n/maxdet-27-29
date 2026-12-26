import Global29.Pins

/-!
# A bound on complementary block mass

The sparse entries may repeat. Their absolute widths always
dominate the absolute value of each combined column.
-/
namespace Global29
open Exact Matrix Upper29

variable {r f n : ℕ} {g : Raw} {X : Sq 29} {R : FSet} {w : Fin r → I}

theorem sparse_mass (v : Sparse) (a : Fin n → ℕ) (inj : Function.Injective a) :
    ∑ k, |value v (a k)| ≤ (Cover.width v:ℤ) := by
  induction v with
  | nil => simp [Cover.width,value,applySparse]
  | cons p v ih =>
    obtain ⟨i,t⟩ := p
    have bonus : (∑ k, if a k=i then |t| else 0) ≤ |t| := by
      by_cases mem : ∃ j, a j=i
      · obtain ⟨j,rfl⟩ := mem
        simp [inj.eq_iff]
      push Not at mem
      simp [mem]
    have point (k) : |value ((i,t)::v) (a k)| ≤
        (if a k=i then |t| else 0) + |value v (a k)| := by
      by_cases eq : a k=i
      · simp [eq,value,applySparse,abs_add_le]
      simp [eq,value,applySparse]
    apply (Finset.sum_le_sum (fun k _ => point k)).trans
    rw [Finset.sum_add_distrib,Cover.width,Nat.cast_add,Int.natCast_natAbs]
    exact add_le_add bonus ih

theorem entry_mass (f : ℕ) (i j : Fin r) (g : Raw) :
    |(28+(f:ℤ)) * g.mat r i j - f| ≤
      28 + 4*(28+(f:ℤ))*|value (g.col j) i| + if i=j then 28*(28+(f:ℤ)) else 0 := by
  let a := 28+(f:ℤ)
  let x := value (g.col j) i
  have ap : 0 ≤ 4*a := by unfold a;positivity
  have lt := mul_le_mul_of_nonneg_left (neg_le_abs x) ap
  have gt := mul_le_mul_of_nonneg_left (le_abs_self x) ap
  change |a*g.mat r i j - f| ≤ 28+4*a*|x| + if i=j then 28*a else 0
  simp only [Raw.mat,Matrix.of_apply,Raw.cell,Fin.val_inj]
  change |a*(1+4*x+if i=j then 28 else 0) - f| ≤ _
  unfold a at *
  split <;> apply abs_le.mpr <;> constructor <;> linarith

theorem tail_mass (place : Place (gram X) R (g.mat r) w) (size : f+n=r) :
    blockCost (gram X) (Finset.univ.image (w ∘ back size)) f ≤ mass g f n := by
  let S := w ∘ back size
  have inj := place.inj.comp (back_inj size)
  have atCol (j : Fin n) :
      (∑ i : Fin n, |(28+(f:ℤ))*gram X (S i) (S j)-f|) ≤
      28*n + 28*(28+(f:ℤ)) + 4*(28+(f:ℤ))*(Cover.width (g.col (f+j)):ℤ) := by
    have point (i : Fin n) : |(28+(f:ℤ))*gram X (S i) (S j)-f| ≤
        28+4*(28+(f:ℤ))*|value (g.col (f+j)) (f+i)| +
          if i=j then 28*(28+(f:ℤ)) else 0 := by
      unfold S
      rw [Function.comp_apply,Function.comp_apply,place.cell]
      have x := entry_mass f (back size i) (back size j) g
      simp only [(back_inj size).eq_iff] at x
      exact x
    have ix : Function.Injective (fun i : Fin n => f+i.val) := fun _ _ h =>
      Fin.ext (Nat.add_left_cancel h)
    have width := sparse_mass (g.col (f+j)) _ ix
    apply (Finset.sum_le_sum (fun i _ => point i)).trans
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      Finset.sum_ite_eq',ite_eq_left (Finset.mem_univ j)]
    linarith only [mul_le_mul_of_nonneg_left width (show 0 ≤ 4*(28+(f:ℤ)) by positivity)]
  rw [blockCost,Finset.sum_comm,Finset.sum_image inj.injOn]
  simp only [Finset.sum_image inj.injOn]
  apply (Finset.sum_le_sum (fun j _ => atCol j)).trans
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← Finset.mul_sum,mass,Upper29.total_fin]
  exact le_of_eq (by ring)

def front (size : f+n=r) (k : Fin f) : Fin r := ⟨k.val,by omega⟩

theorem front_inj (size : f+n=r) : Function.Injective (front size) :=
  fun _ _ h => Fin.ext (congrArg (fun i : Fin r => i.val) h)

theorem ordered (place : Place (gram X) R (g.mat r) w) (size : f+n=r) :
    Finset.univ.image (w ∘ back size) = R \ Finset.univ.image (w ∘ front size) := by
  ext k
  rw [Finset.mem_sdiff,Finset.mem_image,Finset.mem_image,place.range]
  constructor
  · rintro ⟨i,_,rfl⟩
    refine ⟨⟨back size i,rfl⟩,?_⟩
    rintro ⟨j,_,h⟩
    have e : j.val = f+i.val := congrArg Fin.val (place.inj h)
    omega
  rintro ⟨⟨i,rfl⟩,h⟩
  have fi : f ≤ i.val := by
    by_contra! le
    exact h ⟨⟨i.val,le⟩,Finset.mem_univ _,rfl⟩
  let j : Fin n := ⟨i.val-f,by omega⟩
  have e : back size j = i := Fin.ext (Nat.add_sub_of_le fi)
  exact ⟨j,Finset.mem_univ _,congrArg w e⟩

theorem panel (place : Place (gram X) R (g.mat r) w) {d : ℕ}
    (c : Candidate (gram X) d) (empty : blank g f = true) (size : f+n=r) :
    ∃ F M, F ⊆ R ∧ M = R \ F ∧ F.card = f ∧ M.card = n ∧
      Isolated (gram X) R F ∧ blockCost (gram X) M f ≤ mass g f n := by
  let F := Finset.univ.image (w ∘ front size)
  let M := Finset.univ.image (w ∘ back size)
  refine ⟨F,M,?_,ordered place size,?_,?_,?_,tail_mass place size⟩
  · intro x hx
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hx
    exact place.mem _
  · exact (Finset.card_image_of_injective _ (place.inj.comp (front_inj size))).trans
      (by simp)
  · exact (Finset.card_image_of_injective _ (place.inj.comp (back_inj size))).trans
      (by simp)
  intro i hi k hk ne
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨a,rfl⟩ := (place.range _).mp hk
  have neq : a ≠ front size j := fun e => ne (congrArg w e.symm)
  rw [Flat.sym c,Function.comp_apply,place.cell]
  simp [Raw.mat,Raw.cell,anchor empty (front size j) j.isLt,Fin.val_inj,neq,value,applySparse]

#check panel
#print axioms panel
end Global29
