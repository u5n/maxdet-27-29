import Cover.Fan
import Cover.Rays

/-!
# Reduced dual row and the representative of the mixed minor
-/
namespace Upper29.Cover.Ends
open Sprint Matrix Exact
open scoped Matrix

variable {a : Bar} {x y : Input} {g : Raw} {D u w : ℕ} {s : Sheet}
  {i j : I} {G : Sq 29} {R : Set29} {d : ℕ}

theorem wide_total (b : Input) (h : Page.Cap g b 27) (j : ℕ) (small : j ≤ 27) :
    wide b j % 1208925819614629174706175 = sumD b j ∧ sumD b j ≤ j*13 := by
  induction j with
  | zero => simp [wide,sumD]
  | succ j ih =>
    obtain ⟨eq,bound⟩ := ih (by omega)
    have digit := (digit_spec h small).2
    rw [wide_step,sumD,Nat.add_mod,Nat.mul_mod,eq,
      show Sprint.R % 1208925819614629174706175 = 1 by decide,mul_one,
      Nat.mod_eq_of_lt (show sumD b j < 1208925819614629174706175 by omega),
      Nat.mod_eq_of_lt (show Sprint.digit b j < 1208925819614629174706175 by omega),
      Nat.mod_eq_of_lt (by omega)]
    omega

theorem Bar.cross_eq (a : Bar) (cy : Page.Cap g y 27)
    (sum : a.sum = total a.row 27) :
    (Sprint.left (expand a.bits 27) 26 (wide y 27) a.sum : ℤ) -
        Sprint.right (sumD y 27) a.sum = (fun i : J => a.row i) ⬝ᵥ values y 27 := by
  have eq : total a.row 27 = total (unpack a.bits) 27 := by
    rw [total_fin,total_fin]
    exact Finset.sum_congr rfl fun i _ => ite_eq_left i.isLt
  have es : applySparse a.row (sparse y 27) = applySparse (unpack a.bits) (sparse y 27) := by
    rw [sparse_total,sparse_total,total_fin,total_fin]
    exact Finset.sum_congr rfl fun i _ => by simp [Bar.row,i.isLt]
  rw [cast_left_right,tap_last cy,convert cy _ _ le_rfl,as_sum,es,sum,eq]
  ring

theorem Bar.vector (sy : (g.mat 27)ᵀ = g.mat 27) (cx : Page.Cap g x 27)
    (guard : a.guard g D (tag x 27) = true) :
    0 < a.q ∧ D/a.q*a.q=D ∧ a.sum=total a.row 27 ∧
    (g.mat 27) *ᵥ (fun i : J => a.row i) = (a.q:ℤ) • values x 27 := by
  simp only [Bar.guard,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,every_iff] at guard
  obtain ⟨⟨⟨pos,m⟩,sum⟩,all⟩ := guard
  refine ⟨pos,Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero m),sum,?_⟩
  rw [← sy,mulVec_transpose]
  funext i
  have lim := i.isLt
  rw [Raw.rule,← sum,all _ lim,read cx (by omega) le_rfl,
    show 27-1-(26-i.val)=i.val by omega,(digit_spec cx lim).1,
    Pi.smul_apply,smul_eq_mul,values]
  · ring
  exact fun j hj => ite_eq_right (not_lt.mpr hj)

private theorem residue (q l h : ℕ) (pos : 0 < q) :
    let z := (7*(q+h)+(4*q-7*l%(4*q)))%(4*q)
    z < 4*q ∧ ∃ t : ℤ, (z : ℤ) = 7*((q:ℤ) - ((l:ℤ)-h)) + 4*q*t := by
  let v := 7*(q+h)+(4*q-7*l%(4*q))
  have m : 0 < 4*q := by omega
  refine ⟨Nat.mod_lt _ m,1+(↑(7*l/(4*q)) : ℤ) - ↑(v/(4*q)),?_⟩
  have hv := congrArg (fun x : ℕ => (x:ℤ)) (Nat.mod_add_div v (4*q))
  have hl := congrArg (fun x : ℕ => (x:ℤ)) (Nat.mod_add_div (7*l) (4*q))
  have eq : (v:ℤ) = 7*((q:ℤ)+h)+(4*q-↑(7*l%(4*q))) := by
    unfold v
    rw [Nat.cast_add,Nat.cast_sub (Nat.mod_lt _ m).le]
    push_cast;rfl
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] at hv hl
  change (↑(v%(4*q)):ℤ) = _
  linear_combination hv - hl + eq

theorem Bar.offset (cx : Page.Cap g x 27) (cy : Page.Cap g y 27)
    (sy : (g.mat 27)ᵀ = g.mat 27) (guard : a.guard g D (tag x 27) = true)
    (pd : 0 < D) (eq : (g.mat 27).det = (D:ℤ)) :
    let r := a.delta (expand a.bits 27) D (tag y 27)
    r < 4*D ∧ ∃ (v : Vec 27) (t : ℤ), Dual g x v ∧
        (r:ℤ)=7*baseMixed g v y+4*(D:ℤ)*t := by
  obtain ⟨pq,e,sum,dual⟩ := a.vector sy cx guard
  let h := D/a.q
  have positive : 0 < h := by
    by_contra! no
    rw [show D/a.q=0 from Nat.eq_zero_of_le_zero no,zero_mul] at e;omega
  let l := Sprint.left (expand a.bits 27) 26 (wide y 27) a.sum
  let b := Sprint.right (sumD y 27) a.sum
  let r := (7*(a.q+b)+(4*a.q-7*l%(4*a.q)))%(4*a.q)
  obtain ⟨lt,t,et⟩ := residue a.q l b pq
  have de : a.delta (expand a.bits 27) D (tag y 27) = h*r := by
    dsimp only [Bar.delta]
    rw [spread_word cy,(wide_total y cy 27 le_rfl).1]
  dsimp only
  rw [de]
  have rel : h*a.q=D := e
  refine ⟨?_,(h:ℤ) • (fun i : J => a.row i),t,?_,?_⟩
  · exact lt_of_lt_of_eq (Nat.mul_lt_mul_of_pos_left lt positive)
      (by rw [mul_left_comm,rel])
  · rw [Dual,mulVec_smul,dual,smul_smul,← Nat.cast_mul,rel,eq]
  rw [baseMixed,eq,smul_dotProduct,smul_eq_mul,← a.cross_eq cy sum,Nat.cast_mul]
  have ec : (h:ℤ)*a.q=D := by exact_mod_cast rel
  have ec' : (r:ℤ) = 7*((a.q:ℤ) - ((l:ℤ)-b)) + 4*a.q*t := et
  rw [ec',← ec]
  unfold l b;ring

theorem Chart.congruence (ch : Chart s G R i j) (c : Candidate G d) (ne : i≠j)
    (h : a.guard s.g D (s.reg.word ch.k) = true) (eq : (D:ℤ) = vol G R) :
    let r := a.delta (expand a.bits 27) D (s.reg.word ch.l)
    r < 4*D ∧ ∃ t : ℤ, 7*mixed G R i j = r + 4*(D:ℤ)*t := by
  rw [ch.wordX] at h
  rw [ch.wordY]
  have p : 0 < D := by have := vol_pos c.pd R;omega
  have eb := ch.place.det.symm.trans eq.symm
  obtain ⟨lt,v,u,dual,z⟩ := a.offset ch.first ch.second (ch.place.sym c) h p eb
  refine ⟨lt,7*letter (G i j)+loss ch.x ch.y ch.π-u,?_⟩
  rw [ch.mixed_eq c ne dual,z,eb];ring

end Upper29.Cover.Ends
