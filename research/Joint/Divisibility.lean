import Joint.Universal

/-!
# Testing the power of seven directly

There are exactly three *numerical targets* for a maximum divisible
by 7^13 in normalized units. Excluding the three restricted searches
would settle nondivisibility even without a full proof of the optimum.
No target is assumed impossible.
-/
namespace Joint
open Matrix Exact Fibre Overlap

def Multiple (q : ℕ) : Prop := q = 46 ∨ q = 47 ∨ q = 48

def Possible (q : ℕ) : Prop := ∃ X : Sq 29,
    Order29.Residual X (q*7^13) ∧ Energy.defect X ≤ 64 ∧ 4 ≤ rank29 X ∧
      ∀ F T, Class (gram X) 28 F → Class (gram Xᵀ) 28 T → F.card+T.card ≤ 40

theorem multiple_search {q : ℕ} (lo : 46 ≤ q) :
    Attained 29 (2^28*(q*7^13)) ↔ Multiple q ∧ Possible q := by
  constructor
  · rintro ⟨X,s,e⟩
    have upper := Upper29.strict X s
    have big : 1188957517256767569920 < X.det.natAbs := by omega
    have m : Multiple q := by unfold Multiple;omega
    obtain ⟨Z,sz,d,nz⟩ := normalise ⟨14,rfl⟩ X s
    have oriented : ∃ Y : Sq 29, Signs Y ∧ Normal Y ∧ Y.det.natAbs = X.det.natAbs ∧
        Catalogue29.Smaller (gram Y) (gram Yᵀ) := by
      rcases Catalogue29.total (gram Z) (gram Zᵀ) with h|h
      · exact ⟨Z,sz,nz,d,h⟩
      exact ⟨Zᵀ,trans_sign sz,trans_normal nz,by rwa [det_transpose],by rwa [transpose_transpose]⟩
    obtain ⟨Y,sy,ny,eqY,orient⟩ := oriented
    obtain ⟨k,t⟩ := Order29.reduce sy ny (by rwa [eqY]) orient
    have high : 1188957517256767569920 ≤ Y.det.natAbs := by
      have a := t.exact_value
      have b := t.lower
      omega
    have eq : k = q*7^13 := by
      have a := t.exact_value
      omega
    subst k
    exact ⟨m,Y,t,Energy.budget29 t.signs high,Tetra.at_least_four t.signs high,
      fun _ _ hf ht => (universal t.signs t.normal high hf ht).1⟩
  rintro ⟨_,Y,t,_⟩
  exact ⟨Y,t.signs,t.exact_value⟩

def Nondivisible : Prop := ∀ k : ℕ, Optimal 29 (2^28*k) → ¬ 7^13 ∣ k

theorem nondivisible_iff :
    Nondivisible ↔ ∀ q : ℕ, Multiple q → Possible q → ¬ Upper 29 (2^28*(q*7^13)) := by
  constructor
  · intro h q m p u
    have lo : 46 ≤ q := by unfold Multiple at m;omega
    exact h (q*7^13) ⟨(multiple_search lo).mpr ⟨m,p⟩,u⟩ (dvd_mul_left _ _)
  intro h k opt div
  obtain ⟨q,e⟩ := div
  rw [Nat.mul_comm] at e
  rw [e] at opt
  obtain ⟨X,s,v⟩ := attained29
  have b := opt.2 X s
  have lo : 46 ≤ q := by omega
  obtain ⟨m,p⟩ := (multiple_search lo).mp opt.1
  exact h q m p opt.2

theorem nondivisible_if_empty (empty : ∀ q, Multiple q → ¬ Possible q) :
    Nondivisible := nondivisible_iff.mpr fun q m p => (empty q m p).elim

#print Possible
#print Nondivisible
#check multiple_search
#check nondivisible_iff
#check nondivisible_if_empty
#print axioms multiple_search
#print axioms nondivisible_iff
#print axioms nondivisible_if_empty
end Joint
