import Global27.Spacing

/-!
# The number of residue classes per mutual-entry step

For an ordinary block the quotient of 4D by the period divides 42.
For the complete alphabet it divides 840. If all transpositions
are between true twins, the quotient divides 6.
-/
namespace Global27.Spacing
open Matrix Exact

variable {g : Block} {r l : ℕ} {i j : Fin r} {x : Vec}

theorem difference (p : Good g r) (h : Twin g i j) (x : Vec) :
    let f := setup g r
    (27-mat g r i j)*(f.image r x i-f.image r x j) = f.det*(x i-x j) := by
  let A := mat g r
  let y := A.adjugate *ᵥ proj x r
  have eq (i : Fin r) : ∑ k, A i k*y k = A.det*x i := by
    change (A *ᵥ (A.adjugate *ᵥ proj x r)) i = _
    rw [mulVec_mulVec,mul_adjugate,smul_mulVec,one_mulVec]
    rfl
  dsimp only
  rw [(setup_valid p).image,(setup_valid p).image,(setup_valid p).det]
  change (27-A i j)*(y i-y j) = A.det*(x i-x j)
  by_cases ne : i=j
  · simp [ne]
  have sym : A j i = A i j := congrArg (fun a : Sq r => a i j) p.sym
  have dia (k : Fin r) : A k k = 27 := p.diag _ k.isLt
  rw [mul_sub A.det,←eq,←eq,←Finset.sum_sub_distrib]
  calc
    _ = ∑ k : Fin r,
        ((if k=i then (27-A i j)*y k else 0) - (if k=j then (27-A i j)*y k else 0)) := by
          rw [Finset.sum_sub_distrib]
          simp [mul_sub]
    _ = _ := by
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases u : k=i
      · rw [u,dia,sym,ite_eq_left rfl,ite_eq_right ne];ring
      by_cases v : k=j
      · rw [v,dia,ite_eq_left rfl,ite_eq_right (Ne.symm ne)];ring
      have e : A i k = A j k := twin_iff.mp h k u v
      rw [e,ite_eq_right u,ite_eq_right v]
      ring

def Multiple (g : Block) (r l : ℕ) : Prop :=
  ∀ i j : Fin r, i ≠ j → Twin g i j → 27-mat g r i j ∣ 4*(l:ℤ)

theorem times_gcd {d n : ℕ} (L : List ℕ) (a : d ∣ l*n)
    (b : ∀ x ∈ L, d ∣ l*x) : d ∣ l*L.foldr Nat.gcd n := by
  induction L with
  | nil => exact a
  | cons x L ih =>
    rw [List.foldr_cons,←Nat.gcd_mul_left]
    exact Nat.dvd_gcd (b x List.mem_cons_self)
      (ih (fun k e => b k (List.mem_cons_of_mem _ e)))

theorem scale_one (p : Good g r) (b : Band r x) (q : Multiple g r l)
    (h : Twin g i j) :
    let f := setup g r
    (4*f.det:ℤ) ∣ (l:ℤ)*(4*(f.image r x i-f.image r x j)) := by
  by_cases ne : i=j
  · simp [ne]
  have hx : (4:ℤ) ∣ x i-x j := by
    have a := dvd_sub (grid (b.letters i i.isLt)) (grid (b.letters j j.isLt))
    rwa [add_sub_add_right_eq_sub] at a
  obtain ⟨m,hm⟩ := hx
  obtain ⟨t,ht⟩ := q _ _ ne h
  let f := setup g r
  let z := f.image r x i - f.image r x j
  have d : (27-mat g r i j)*z=f.det*(x i-x j) := difference p h x
  refine ⟨t*m,?_⟩
  change (l:ℤ)*(4*z)=4*f.det*(t*m)
  rw [←mul_assoc,mul_comm (l:ℤ),ht,mul_right_comm _ t z,d,hm]
  ring

theorem scale (p : Good g r) (b : Band r x) (q : Multiple g r l) :
    let f := setup g r
    (4*f.det).natAbs ∣ l*period g r f.det (f.image r x) := by
  let f := setup g r
  apply times_gcd _ (dvd_mul_left _ _)
  intro n hn
  obtain ⟨i,mi,t⟩ := List.mem_flatMap.mp hn
  obtain ⟨j,mj,rfl⟩ := List.mem_map.mp t
  obtain ⟨hit,twin⟩ := List.mem_filter.mp mj
  have a := scale_one p b q (i:=⟨i,List.mem_range.mp mi⟩)
    (j:=⟨j,List.mem_range.mp hit⟩) twin
  rw [←Int.natAbs_dvd_natAbs,Int.natAbs_mul (l:ℤ),Int.natAbs_natCast] at a
  exact a

theorem index (p : Good g r) (b : Band r x) (q : Multiple g r l) :
    let f := setup g r
    (4*f.det).natAbs / period g r f.det (f.image r x) ∣ l := by
  let f := setup g r
  let m := period g r f.det (f.image r x)
  have d : 0 < f.det := (setup_valid p).det.symm ▸ p.pos
  have hm : 0 < m := positive _ _ d _
  have divides : m ∣ (4*f.det).natAbs := (divisor _ _).1
  have w : (4*f.det).natAbs ∣ l*m := scale p b q
  obtain ⟨z,hz⟩ := w
  refine ⟨z,?_⟩
  change l = (4*f.det).natAbs / m * z
  apply Nat.eq_of_mul_eq_mul_right hm
  rw [mul_right_comm _ z m,Nat.div_mul_cancel divides,hz]

theorem ordinary (h : ∀ i j : Fin r, i ≠ j → Twin g i j →
    mat g r i j = -1 ∨ mat g r i j = 3) : Multiple g r 42 := by
  intro i j ne t
  rcases h i j ne t with e|e <;> rw [e] <;> decide

theorem all_cases {G : Sq 27} {s : Set27} {f : Fin r → I}
    (h : Place G s (mat g r) f) (p : Sparse G) : Multiple g r 840 := by
  intro i j ne _
  have u : G (f i) (f j) = mat g r i j := h.cell i j
  rw [←u]
  rcases p.letters (f i) (f j) (h.inj.ne ne) with e|e|e|e <;> rw [e] <;> decide

end Global27.Spacing
