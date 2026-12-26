import Global29.JacobiTheory
import Upper29.Place

/-!
# Coprime divisor obstruction on a 28-row principal block

Replace the one missing row by each coordinate vector in turn.
The resulting determinants are the cofactors of the missing row,
whose squares sum to the old 28-row principal determinant. No sign,
normalization or maximality assumption is needed.
-/
namespace Global29.Jacobi
open Matrix Exact Upper29

variable {R S : Set29} {i k : I} {G X : Sq 29} {d : ℕ}

private theorem delete (G : Sq 29) (out : k ∉ S) (full : insert k S = Finset.univ) :
    G.adjugate k k = vol G S := by
  let f : S ⊕ Unit → I := Sum.elim ix (fun _ => k)
  have bij : Function.Bijective f := by
    constructor
    · rintro (a|⟨⟩) (b|⟨⟩) e
      · exact congrArg Sum.inl (Subtype.ext e)
      · exact (out ((show (a:I)=k from e) ▸ a.property)).elim
      · exact (out ((show (b:I)=k from e.symm) ▸ b.property)).elim
      rfl
    intro j
    have mem : j ∈ insert k S := full.symm ▸ Finset.mem_univ j
    rcases Finset.mem_insert.mp mem with e|h
    · exact ⟨.inr (),e.symm⟩
    exact ⟨.inl ⟨j,h⟩,rfl⟩
  let a := Equiv.ofBijective f bij
  let A := G.submatrix a a
  let z : S ⊕ Unit := Sum.inr ()
  have co : A.adjugate z z = G.adjugate k k := by
    unfold A
    have az : a z=k := rfl
    rw [Matrix.adjugate_submatrix_equiv_self,Matrix.submatrix_apply,az]
  have eq : A.updateRow z (Pi.single z 1) =
      fromBlocks (A.submatrix Sum.inl Sum.inl) (A.submatrix Sum.inl Sum.inr)
        0 (1 : Matrix Unit Unit ℤ) := by
    ext (i|⟨⟩) (j|⟨⟩) <;> simp [Matrix.updateRow_apply,z]
  rw [← co,adjugate_apply,eq,det_fromBlocks_zero₂₁,det_one,mul_one]
  rfl

private theorem stable (out : k ∉ S) (v : I → ℤ) :
    vol (gram (X.updateRow k v)) S = vol (gram X) S := by
  have e : (gram (X.updateRow k v)).submatrix (ix (s:=S)) (ix (s:=S)) =
      (gram X).submatrix (ix (s:=S)) (ix (s:=S)) := by
    have fresh (i : S) : ix i ≠ k := fun h => out (h ▸ i.property)
    ext a b
    simp [gram,Matrix.mul_apply,Matrix.updateRow_apply,fresh]
  exact congrArg Matrix.det e

private theorem cofactor_sum (out : k ∉ S) (full : insert k S = Finset.univ) :
    vol (gram X) S = ∑ j, (X.adjugate j k)^2 := by
  rw [← delete _ out full,gram,adjugate_mul_distrib,← adjugate_transpose,Matrix.mul_apply]
  simp only [transpose_apply,sq]

private theorem identity (Y : Sq 29) (pd : 0 < vol (gram Y) R)
    (ni : i ∉ R) (nk : k ∉ R) (ne : k ≠ i) (full : insert k (insert i R) = Finset.univ) :
    vol (gram Y) (insert i R) * vol (gram Y) (insert k R) =
      vol (gram Y) R * Y.det^2 + (mixed (gram Y) R k i)^2 := by
  have eq : mixed (gram Y) R i k = mixed (gram Y) R k i := by
    have sym : (gram Y)ᵀ=gram Y := by rw [gram,transpose_mul,transpose_transpose]
    unfold mixed fringe
    rw [← det_transpose,Matrix.transpose_submatrix,sym]
  have h := two_border _ _ pd k i
  rw [double_eq _ _ nk ni ne,full,vol_all,gram_det,single_eq _ _ nk,single_eq _ _ ni,
    eq,← sq] at h
  nlinarith only [h]

theorem frame (c : Candidate G d) (i : I) (hi : i ∉ R) (size : R.card=27) :
    Frame (vol G R).toNat (vol G (insert i R)).toNat := by
  let S := insert i R
  have num : S.card=28 := by
    rw [show S=insert i R from rfl,Finset.card_insert_of_notMem hi,size]
  have pos : 0 < Sᶜ.card := by rw [Finset.card_compl,Fintype.card_fin,num];decide
  obtain ⟨k,hk⟩ := Finset.card_pos.mp pos
  have out := Finset.mem_compl.mp hk
  have all : insert k S = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [Finset.card_insert_of_notMem out,num,Fintype.card_fin])
  have nk : k ∉ R := fun z => out (Finset.mem_insert_of_mem z)
  have ne : k ≠ i := fun e => out (by rw [e];exact Finset.mem_insert_self _ _)
  obtain ⟨X,rfl⟩ := c.integral
  let y (j : I) := X.updateRow k (Pi.single j 1)
  have d (j : I) : (y j).det = X.adjugate j k := (adjugate_apply _ _ _).symm
  refine ⟨fun j => X.adjugate j k,fun j => mixed (gram (y j)) R k i,
    fun j => vol (gram (y j)) (insert k R),?_,?_⟩
  · rw [Int.toNat_of_nonneg (vol_pos c.pd _).le]
    exact cofactor_sum out all
  intro j
  have small : vol (gram (y j)) R = vol (gram X) R := stable nk _
  have big : vol (gram (y j)) (insert i R) = vol (gram X) (insert i R) := stable out _
  have h := identity (y j) (small.symm ▸ vol_pos c.pd R) hi nk ne all
  rw [small,big,d] at h
  rw [Int.toNat_of_nonneg (vol_pos c.pd _).le,Int.toNat_of_nonneg (vol_pos c.pd _).le]
  exact h

theorem alive (c : Candidate G d) (i : I) (hi : i ∉ R) (size : R.card=27) (m : ℕ) :
    drop (vol G R).toNat (vol G (insert i R)).toNat m ≠ true :=
  (frame c i hi size).no_drop m

#check alive
#print axioms alive
end Global29.Jacobi
