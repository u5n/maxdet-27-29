import Cover.Scan

/-!
# Convert packed arithmetic to the exact Schur energy

The bias of a packed coefficient is 2^63. As d=b+7,
4 u d − 27 u = u(1+4b). This identity applies equally to the
triangular rows and to the selected dual probes.
-/
namespace Upper29.Cover.Sprint

variable {b : Input} {g : Raw} {p : Page} {T : ℤ} {i : ℕ}

theorem input_eq (x i : ℕ) :
    (input x i : ℤ) = unpack x i+9223372036854775808 := by
  rw [unpack,input,sub_add_cancel]

theorem convert (h : Page.Cap g b 26) (x i : ℕ) (hi : i ≤ 26) :
    4*(inner x b i : ℤ) - 36893488147419103232*(sumD b i : ℤ) =
    28*total (unpack x) i + 4*applySparse (unpack x) (sparse b i) := by
  rw [sparse_total]
  induction i with
  | zero => simp [inner,sumD,total]
  | succ i ih =>
    rw [inner,sumD,total,total]
    simp only [Nat.cast_add,Nat.cast_mul,input_eq,(digit_spec h hi).1]
    linarith only [ih (by omega)]

theorem cast_left_right (x k d q s) :
    (left x k d s : ℤ) - right q s =
      4*(tap x d k : ℤ) - 36893488147419103232*(q:ℤ) - 27*s := by
  unfold left right
  push_cast
  omega

theorem line_sum (v : p.Valid g 26 T) (hi : i < 26) :
    (p.row i).sum = total (unpack (p.row i).bits) i + unpack (p.row i).bits i := by
  rw [v.sums ⟨i,hi⟩,← Line.total _ ⟨i,hi⟩]
  change total ((p.row i).coeff i) (i+1) = _
  rw [total]
  have sub : total ((p.row i).coeff i) i = total (unpack (p.row i).bits) i := by
    rw [total_fin,total_fin]
    exact Finset.sum_congr rfl fun j _ => ite_eq_left j.isLt.le
  rw [sub,Line.coeff,ite_eq_left le_rfl]

def cost (a : Line) (b : Input) (i : ℕ) : ℕ :=
  let l := left (expand a.bits i) i (wide b i <<< 80) a.sum
  let m := 4*(unpack a.bits i).toNat
  a.cost.toNat * diff (l+digit b i*m) (right (sumD b i) a.sum)^2

theorem cost_eq (v : p.Valid g 26 T) (h : Page.Cap g b 26) (hi : i < 26) :
    (cost (p.row i) b i : ℤ) = p.price b i := by
  have pp : 0 < (p.row i).cost := v.costs ⟨i,hi⟩
  have pu : 0 < unpack (p.row i).bits i := v.main ⟨i,hi⟩
  unfold cost Page.price
  dsimp only
  rw [Nat.cast_mul,Nat.cast_pow,diff_sq,Int.toNat_of_nonneg pp.le,Nat.cast_add,
    add_sub_right_comm,cast_left_right,tap_wide h _ i hi.le,convert h _ i hi.le,
    Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat, Int.toNat_of_nonneg pu.le,
    (digit_spec h hi).1,line_sum v hi]
  ring

theorem probe_form (a : Probe) (h : Page.Cap g b 26)
    (sum : a.sum = total (a.coeff 26) 26) :
    let y := diff (left (expand a.bits 26) 25 (wide b 26) a.sum)
      (right (sumD b 26) a.sum)
    (y:ℤ)^2 = (a.sum+4*applySparse (a.coeff 26) (sparse b 26))^2 := by
  dsimp only
  have first : total (a.coeff 26) 26 = total (unpack a.bits) 26 := by
    rw [total_fin,total_fin]
    exact Finset.sum_congr rfl fun j _ => ite_eq_left j.isLt
  have second : applySparse (a.coeff 26) (sparse b 26) =
      applySparse (unpack a.bits) (sparse b 26) := by
    rw [sparse_total,sparse_total,total_fin,total_fin]
    exact Finset.sum_congr rfl fun j _ => by simp [Probe.coeff,j.isLt]
  rw [diff_sq,cast_left_right,tap_last h,convert h _ _ le_rfl,second,sum,first]
  ring

theorem check_probe {E : ℤ} {a : Probe}
    (v : p.Valid g 26 T) (h : Page.Cap g b 26)
    (mem : a ∈ p.probes) (ep : 0 ≤ E)
    (pass : a.passes 26 p.W E (sparse b 26) = true) :
    check a p.W.toNat E.toNat (wide b 26) (sumD b 26) = true := by
  have sum := (Probe.dual (v.probes a mem)).2.1
  rw [check,Bool.or_eq_true,decide_eq_true_eq]
  by_cases neg : a.scale * a.coeff 26 a.index < 0
  · exact Or.inl neg
  right
  rw [decide_eq_true_eq,← Int.ofNat_le]
  simp only [Nat.cast_add,Nat.cast_mul,Int.toNat_of_nonneg (not_lt.mp neg),
    Int.toNat_of_nonneg ep,Int.toNat_of_nonneg v.positive.le,
    Int.toNat_of_nonneg (sq_nonneg _)]
  rw [← sq,probe_form a h sum]
  exact of_decide_eq_true pass

end Upper29.Cover.Sprint
