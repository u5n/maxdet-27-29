import Order27.BalanceOrder

/-! # The partition of a maximizing matrix maximizes the normalized weight -/
namespace Order27.Balance
open Matrix Exact.Blocks
variable {h : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {G : Mat ι}

theorem represented (hh : 0 < h) (p : Peak (4*h+3) G)
    (s : Fintype.card ι = 4*h+3) :
    ∃ L, fits (4*h+3) L = true ∧ L.sum = 4*h+3 ∧
      (∃ e : Fin L.sum ≃ ι, G.submatrix e e = model h L) ∧
      4*G.det = (4:ℚ)^(4*h+3)*(h:ℚ)^(4*h+3)*index h L ∧ Top h L := by
  obtain ⟨L,v,m,f,t⟩ := clustered_model hh p.toRelax (p.clustered (by omega)) s.le
  rw [s] at v m t
  rw [value_formula hh v m.le,normalized hh v,m] at t
  refine ⟨L,v,m,f,?_,?_⟩
  · rw [t,mul_assoc]
  intro R size
  obtain ⟨M,u,r,e⟩ := sort_any hh R
  have r' := r.trans (size.trans m)
  rw [size,m] at u
  obtain ⟨A,a,z⟩ := block_lower hh le_rfl u r'
  have le := mul_le_mul_of_nonneg_left (p.compare a (s.trans (Fintype.card_fin _).symm))
    (by norm_num : (0:ℚ) ≤ 4)
  rw [z,t,value_formula hh u r'.le,normalized hh u,r',e] at le
  exact le_of_mul_le_mul_left (le_of_mul_le_mul_left le (by positivity)) (by positivity)

theorem top_exists (hh : 0 < h) :
    ∃ L, fits (4*h+3) L = true ∧ L.sum = 4*h+3 ∧ Top h L := by
  obtain ⟨A,r,_⟩ := block_lower (L:=[4*h+3]) hh le_rfl
    (by simp [fits]) (by simp)
  obtain ⟨B,p⟩ := peak_exists r
  obtain ⟨L,v,t,_,_,q⟩ := represented hh p (Fintype.card_fin _)
  exact ⟨L,v,t,q⟩

end Order27.Balance
