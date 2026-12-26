import Order27.Repair

/-! # Cloning directly across every non-minus-one entry

At either exceptional value a copy of the cheaper endpoint is a
strict improvement. In contrast with correcting the entry to −1,
this operation can never create a larger set of mutually −1 entries.
-/

namespace Global27.Hull
open Order27 Order27.Extensions
variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {G H B : Mat ι} {i j : ι} {x y : ι → ℚ}

theorem cheap {A C b z : ℚ} (f : Order27.Frame A C b z) (ac : A ≤ C)
    (far : z = -5 ∨ z = 7) :
    jump (score 27 A C b z) ≤ score 27 A A A 3 := by
  let m := (A+C)/2
  have u : m < 3 := f.mean_lt
  have e := f.envelope (le_refl m)
  have v : (5-m)^2 ≤ (z-b)^2 := by
    have l : -m ≤ b := (abs_le.mp f.cs).1
    have r : b ≤ m := (abs_le.mp f.cs).2
    rcases far with rfl|rfl
    · rw [show (-5-b)^2=(5+b)^2 by ring]
      exact pow_le_pow_left₀ (by linarith only [u]) (by linarith only [l]) _
    exact pow_le_pow_left₀ (by linarith only [u]) (by linarith only [r]) _
  have k : A ≤ m := by unfold m;linarith only [ac]
  have bnd : score 27 A C b z ≤ 704 - 44*m := by
    linarith only [e,v]
  unfold score at bnd
  unfold jump advance score
  linarith only [bnd,k,u]

def Rise (G H : Mat ι) := High H ∧ jump (level G) ≤ level H

theorem Rise.lt (p : High G) (h : Rise G H) : G.det < H.det :=
  det_increases p h.2

theorem expensive (p : High G) (ij : i ≠ j) (far : G i j = -5 ∨ G i j = 7)
    (cheapSide : q (core G i j) (profile G i j i) (profile G i j i) ≤
      q (core G i j) (profile G i j j) (profile G i j j)) :
    Rise G (clone G i j) := by
  let B := core G i j
  let x := profile G i j i
  let y := profile G i j j
  have h := p.pair_view ij
  have r := p.toRelax.core i j
  have f := high_frame r h
  have small : q B x x < 3 := by
    have m : (q B x x+q B y y)/2 < 3 := f.mean_lt
    exact lt_of_le_of_lt (show q B x x ≤ (q B x x+q B y y)/2 by
      change q B x x ≤ q B y y at cheapSide
      linarith only [cheapSide]) m
  have orb : Orbit (clone G i j) (pair B x x 27 3) :=
    ⟨_,clone_block p.toRelax ij (.inl ⟨rfl,rfl⟩)⟩
  have inc : jump (level G) ≤ level (clone G i j) := by
    rw [←level_reindex G (twoEquiv ij),two_block p.pd ij (p.diag i) (p.diag j),
      ←level_reindex (clone G i j) (twoEquiv ij),
      clone_block p.toRelax ij (.inl ⟨rfl,rfl⟩),
      show ((27:ℕ):ℚ)=27 by norm_num,level_pair r.pd,level_pair r.pd]
    exact advance_scaled (level_pos r.pd).le (core_level r h)
      (by norm_num) (by norm_num) (cheap f cheapSide far)
  exact ⟨⟨orb.symm.relax (copy_ok (by decide) r (p.toRelax.column₁ i j) small),
    p.size,p.large.trans ((jump_improves p.large).le.trans inc)⟩,inc⟩

theorem cheaper (p : High G) (ij : i ≠ j) (far : G i j = -5 ∨ G i j = 7) :
    Rise G (clone G i j) ∨ Rise G (clone G j i) := by
  let B := core G i j
  let x := profile G i j i
  let y := profile G i j j
  rcases le_total (q B x x) (q B y y) with a|a
  · exact .inl (expensive p ij far a)
  right
  have h := p.pair_view ij
  have r := p.toRelax.core i j
  have f := high_frame r h
  have small : q B y y < 3 := by
    have m : (q B x x+q B y y)/2 < 3 := f.mean_lt
    linarith only [a,m]
  have orb : Orbit (clone G j i) (pair B y y 27 3) :=
    ⟨_,clone_block p.toRelax ij (.inr ⟨rfl,rfl⟩)⟩
  have swap : Order27.Frame (q B y y) (q B x x) (q B x y) (G i j) := by
    refine ⟨f.c0,f.a0,f.c,f.a,?_,?_⟩
    · rw [add_comm];exact f.cs
    rw [score,mul_comm]
    exact f.large
  have inc : jump (level G) ≤ level (clone G j i) := by
    rw [←level_reindex G (twoEquiv ij),two_block p.pd ij (p.diag i) (p.diag j),
      ←level_reindex (clone G j i) (twoEquiv ij),
      clone_block p.toRelax ij (.inr ⟨rfl,rfl⟩),
      show ((27:ℕ):ℚ)=27 by norm_num,level_pair r.pd,level_pair r.pd]
    have cmp := cheap swap a far
    rw [score,mul_comm] at cmp
    exact advance_scaled (level_pos r.pd).le (core_level r h) (by norm_num) (by norm_num) cmp
  exact ⟨⟨orb.symm.relax (copy_ok (by decide) r (p.toRelax.column₂ i j) small),
    p.size,p.large.trans ((jump_improves p.large).le.trans inc)⟩,inc⟩

theorem equal (p : High G) (ij : i ≠ j) (edge : G i j = 3)
    (same : profile G i j i = profile G i j j) : clone G i j = G := by
  have eq := clone_block p.toRelax ij (a:=i) (b:=j) (.inl ⟨rfl,rfl⟩)
  have q := two_block p.pd ij (p.diag i) (p.diag j)
  rw [edge,show ((27:ℕ):ℚ)=27 by norm_num,←same] at q
  ext a b
  obtain ⟨a,rfl⟩ := (twoEquiv ij).surjective a
  obtain ⟨b,rfl⟩ := (twoEquiv ij).surjective b
  exact Matrix.ext_iff.mpr (eq.trans q.symm) a b

theorem branch (p : High G) (ij : i ≠ j) (edge : G i j ≠ -1) :
    clone G i j = G ∨ Rise G (clone G i j) ∨ Rise G (clone G j i) := by
  rcases p.entries ij with e|e|e|e
  · exact .inr (cheaper p ij (.inl e))
  · exact (edge e).elim
  · by_cases h : profile G i j i = profile G i j j
    · exact .inl (equal p ij e h)
    obtain ⟨a,b,d,q,inc⟩ := better_clone p ij e h
    have u : Rise G (clone G a b) :=
      ⟨⟨q,p.size,p.large.trans ((jump_improves p.large).le.trans inc)⟩,inc⟩
    rcases d with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact .inr (.inl u)
    · exact .inr (.inr u)
  · exact .inr (cheaper p ij (.inr e))

end Global27.Hull
