import Upper29.Place

/-!
# The codimension-one lattice

Only one missing row is needed. Replacing it by a suitable unit vector
gives an invertible matrix modulo every prime under consideration.
-/
namespace Global29.Short
open Matrix Exact Upper29
set_option maxHeartbeats 1200000

abbrev V := I → ℤ
abbrev Rows := Matrix (Fin 27) I ℤ

structure Ambient (A : Sq 27) (x : Vec 27) (D E N : ℕ) where
  Y : Rows
  z : V
  U : V
  ys : ∀ i j, Y i j = 1 ∨ Y i j = -1
  zs : ∀ j, z j = 1 ∨ z j = -1
  ag : Y * Yᵀ = A
  xg : Y *ᵥ z = x
  zg : z ⬝ᵥ z = 29
  ad : A.det = D
  ap : 0 < A.det
  bd : (border A x).det = (N:ℤ)^2 * E
  uy : Y *ᵥ U = 0
  uz : z ⬝ᵥ U = 0
  uu : U ⬝ᵥ U = E
  mod_line : ∀ p : ℤ, Prime p → ¬p ∣ (N:ℤ) → ¬p^2 ∣ (E:ℤ) →
    ∀ v : V, Y *ᵥ v = 0 → p ∣ z ⬝ᵥ v →
      ∃ c : ℤ, ∀ j, p ∣ v j - c * U j

variable {X : Sq 29} {R S : Set29} {j k : I} {w : Fin 27 → I}
    {A : Sq 27} {x : Vec 27} {d N : ℕ} {U : V}

private theorem missing (G : Sq 29) (out : k∉S) (full : insert k S=Finset.univ) :
    G.adjugate k k=vol G S := by
  let f : S ⊕ Unit → I := Sum.elim ix (fun _ => k)
  have bij : Function.Bijective f := by
    constructor
    · rintro (a|⟨⟩) (b|⟨⟩) e
      · exact congrArg Sum.inl (Subtype.ext e)
      · exact (out ((show (a:I)=k from e) ▸ a.property)).elim
      · exact (out ((show (b:I)=k from e.symm) ▸ b.property)).elim
      rfl
    intro i
    have mem : i∈insert k S := full.symm ▸ Finset.mem_univ i
    rcases Finset.mem_insert.mp mem with e|h
    · exact ⟨.inr (),e.symm⟩
    exact ⟨.inl ⟨i,h⟩,rfl⟩
  let a := Equiv.ofBijective f bij
  let B := G.submatrix a a
  let z : S ⊕ Unit := Sum.inr ()
  have co : B.adjugate z z = G.adjugate k k := by
    unfold B
    have az : a z=k := rfl
    rw [Matrix.adjugate_submatrix_equiv_self,Matrix.submatrix_apply,az]
  have eq : B.updateRow z (Pi.single z 1) =
      fromBlocks (B.submatrix Sum.inl Sum.inl) (B.submatrix Sum.inl Sum.inr)
        0 (1 : Matrix Unit Unit ℤ) := by
    ext (i|⟨⟩) (j|⟨⟩) <;> simp [Matrix.updateRow_apply,z]
  rw [← co,adjugate_apply,eq,det_fromBlocks_zero₂₁,det_one,mul_one]
  rfl

private theorem volume (out : k∉S) (full : insert k S=Finset.univ)
    (u : ∀ i, X.adjugate i k=(N:ℤ)*U i) :
    vol (gram X) S=(N:ℤ)^2*(U ⬝ᵥ U) := by
  rw [← missing _ out full,gram,adjugate_mul_distrib,← adjugate_transpose,Matrix.mul_apply]
  simp only [transpose_apply,u,dotProduct,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem orthogonal (n : N≠0) (u : ∀ i, X.adjugate i k=(N:ℤ)*U i)
    (i : I) (ne : i≠k) : X i ⬝ᵥ U = 0 := by
  have zero := congrArg (fun B : Sq 29 => B i k) (mul_adjugate X)
  simp only [Matrix.mul_apply,u,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,ne,ite_false,mul_zero] at zero
  apply mul_left_cancel₀ (show (N:ℤ)≠0 by exact_mod_cast n)
  rw [mul_zero,dotProduct,Finset.mul_sum]
  simp_rw [mul_left_comm (N:ℤ)]
  exact zero

theorem recover {M : Sq 29} {p : ℤ} {v : V} (hp : Prime p) (nd : ¬p ∣ M.det)
    (h : ∀ i, p ∣ (M *ᵥ v) i) (j : I) : p ∣ v j := by
  have e : p ∣ (M.adjugate *ᵥ (M *ᵥ v)) j := by
    change p ∣ ∑ i, M.adjugate j i * (M *ᵥ v) i
    exact Finset.dvd_sum fun i _ => dvd_mul_of_dvd_right (h i) (M.adjugate j i)
  rw [mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec,Pi.smul_apply,smul_eq_mul] at e
  exact (hp.dvd_or_dvd e).resolve_left nd

theorem dot_dvd {p : ℤ} {v : V} (h : ∀ i, p ∣ v i) : p^2 ∣ v ⬝ᵥ v :=
  Finset.dvd_sum fun i _ => by rw [sq];exact mul_dvd_mul (h i) (h i)

private theorem residue (n : N≠0) (u : ∀ i, X.adjugate i k=(N:ℤ)*U i)
    {p : ℤ} (hp : Prime p) (pn : ¬p ∣ (N:ℤ)) (pu : ¬p^2 ∣ U ⬝ᵥ U)
    {v : V} (h : ∀ i, i≠k → p ∣ X i ⬝ᵥ v) :
    ∃ c : ℤ, ∀ j, p ∣ v j-c*U j := by
  obtain ⟨j,hj⟩ := not_forall.mp (show ¬∀ j, p ∣ U j from fun h => pu (dot_dvd h))
  obtain ⟨a,b,e⟩ := hp.irreducible.coprime_iff_not_dvd.mpr hj
  let c := b * v j
  let Y := X.updateRow k (Pi.single j 1)
  have nd : ¬p ∣ Y.det := by
    rw [show Y.det=X.adjugate j k from (adjugate_apply _ _ _).symm,u]
    exact fun q => (hp.dvd_or_dvd q).elim pn hj
  refine ⟨c,fun s => recover (v:=v-c • U) hp nd ?_ s⟩
  intro i
  by_cases eq : i=k
  · subst i
    change p ∣ Y k ⬝ᵥ (v-c • U)
    rw [show Y k=Pi.single j 1 from updateRow_self]
    simp only [single_dotProduct,one_mul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    refine ⟨a*v j,?_⟩
    unfold c
    linear_combination -v j * e
  change p ∣ Y i ⬝ᵥ (v-c • U)
  rw [show Y i=X i from updateRow_ne eq,dotProduct_sub,dotProduct_smul,
      orthogonal n u i eq,smul_zero,sub_zero]
  exact h i eq

theorem ambient (s : Signs X) (c : Candidate (gram X) d)
    (place : Place (gram X) R A w) (new : j∉R)
    (out : k∉insert j R) (full : insert k (insert j R)=Finset.univ)
    (n : N ≠ 0) (u : ∀ i, X.adjugate i k=(N:ℤ)*U i) :
    Nonempty (Ambient A (Upper29.row (gram X) w j) (vol (gram X) R).toNat
      ((vol (gram X) (insert j R)).toNat/(N*N)) N) := by
  let Y : Rows := X.submatrix w id
  let z := X j
  let E := (vol (gram X) (insert j R)).toNat/(N*N)
  have h : 0 ≤ U ⬝ᵥ U :=
    Finset.sum_nonneg fun i _ => mul_self_nonneg (U i)
  have sum : U ⬝ᵥ U=(E:ℤ) := by
    have num : (vol (gram X) (insert j R)).toNat = (N*N)*(U ⬝ᵥ U).toNat := by
      apply Nat.cast_injective (R:=ℤ)
      rw [Int.toNat_of_nonneg (vol_pos c.pd _).le,Nat.cast_mul,
        Int.toNat_of_nonneg h,Nat.cast_mul,volume out full u,sq]
    unfold E
    rw [num,Nat.mul_div_cancel_left _ (by positivity),Int.toNat_of_nonneg h]
  have ne : j≠k := fun eq => out (eq ▸ Finset.mem_insert_self _ _)
  refine ⟨⟨Y,z,U,fun i m => s _ _,s _,?_,?_,?_,?_,?_,?_,?_,orthogonal n u j ne,sum,?_⟩⟩
  · ext a b
    rw [← place.cell]
    rfl
  · rfl
  · exact c.diag j
  · rw [Int.toNat_of_nonneg (vol_pos c.pd _).le,place.det]
  · rw [← place.det];exact vol_pos c.pd _
  · rw [← (place.grow c new).det]
    exact (volume out full u).trans (congrArg (fun y => (N:ℤ)^2*y) sum)
  · funext i
    exact orthogonal n u (w i) (fun eq => out
      (Finset.mem_insert_of_mem (show k∈R by rw [← eq];exact place.mem i)))
  intro p hp pn pu v y a
  apply residue n u hp pn (by rw [sum];exact pu)
  intro i nz
  have hi : i∈insert k (insert j R) := full.symm ▸ Finset.mem_univ i
  rcases Finset.mem_insert.mp ((Finset.mem_insert.mp hi).resolve_left nz) with e|e
  · subst i;exact a
  obtain ⟨l,rfl⟩ := (place.range i).mp e
  have h : X (w l) ⬝ᵥ v = 0 := congrFun y l
  rw [h]
  exact dvd_zero _

end Global29.Short
