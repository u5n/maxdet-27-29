import Upper29.Algebra

/-!
# Coverage of feasible signed rows

Each coordinate uses two monotone tails. The checker can stop a ray
only after the signed affine form has become nonnegative and its square
alone already consumes the entire remaining budget. Remaining budgets
are strict integer comparisons.
-/
namespace Upper29
open Exact Matrix
variable {u c R hi d t b z : ℤ} {next : ℤ → ℤ → Bool}
variable {n j r : ℕ} {g : Raw} {p : Page} {T : ℤ}

theorem ray_safe (hu : 0 ≤ u) (hc : 0 ≤ c)
    (ok : ray next u c R hi d t b n = true)
    (small : j < n) (cap : t + (j:ℤ)*d ≤ hi)
    (room : 0 < R - c*(b+(j:ℤ)*u)^2) :
    next (t+(j:ℤ)*d) (R-c*(b+(j:ℤ)*u)^2) = true := by
  induction n generalizing j t b with
  | zero => omega
  | succ n ih =>
    rw [ray] at ok
    simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
    rcases ok with ⟨stop,nonneg⟩|⟨now,later⟩
    · have le : b ≤ b+(j:ℤ)*u := le_add_of_nonneg_right (mul_nonneg (by omega) hu)
      have a := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ nonneg le 2) hc
      omega
    cases j with
    | zero =>
      simp only [Nat.cast_zero,zero_mul,add_zero] at cap room ⊢
      exact now.resolve_left fun h => h.elim (not_le.mpr room) (not_lt.mpr cap)
    | succ j =>
      have e (x y : ℤ) : x + (↑(j+1:ℕ):ℤ)*y = x+y+(j:ℤ)*y := by
        rw [Nat.cast_add,Nat.cast_one]; ring
      rw [e] at cap room
      rw [e,e b u]
      exact ih later (by omega) cap room

theorem choose_safe (hu : 0 ≤ u) (hc : 0 ≤ c)
    (ok : choose next u c R hi z = true)
    (lo : -7 ≤ t) (bd : t ≤ 6) (cap : t ≤ hi) (room : 0 < R-c*(z+u*t)^2) :
    next t (R-c*(z+u*t)^2) = true := by
  rw [choose,Bool.and_eq_true] at ok
  obtain ⟨a,f⟩ := ok
  by_cases h : 0 ≤ t
  · have e : z + (t.toNat:ℤ)*u = z+u*t := by rw [Int.toNat_of_nonneg h,mul_comm]
    have w := ray_safe hu hc a (j:=t.toNat) (by omega)
      (by simp only [mul_one,zero_add];omega) (by rw [e];exact room)
    rw [e] at w
    simpa only [mul_one,zero_add,Int.toNat_of_nonneg h] using w
  let k := (-t-1).toNat
  have eq : (k:ℤ) = -t-1 := by unfold k;omega
  have e : (u-z+(k:ℤ)*u)^2 = (z+u*t)^2 := by rw [eq];ring
  have w := ray_safe hu hc f (j:=k) (by omega)
    (by simp only [mul_neg_one];omega) (by rw [e];exact room)
  rw [e,show -1+(k:ℤ)*(-1) = t by rw [mul_neg_one];omega] at w
  exact w

abbrev Input := ℕ → ℤ

def sparse (b : Input) : ℕ → Sparse
  | 0 => []
  | i+1 => update i (b i) (sparse b i)

def previous (b : Input) : ℕ → ℤ
  | 0 => 6
  | i+1 => b i

def values (b : Input) (r : ℕ) : Vec r := fun i => 1+4*b i

theorem update_apply (u : ℕ → ℤ) (v : Sparse) (i : ℕ) (t : ℤ) :
    applySparse u (update i t v) = t * u i + applySparse u v := by
  by_cases h : t=0 <;> simp [update,h,applySparse]

theorem sparse_total (a b : Input) (i : ℕ) :
    applySparse a (sparse b i) = total (fun j => a j * b j) i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [sparse,update_apply,ih,total,mul_comm,add_comm]

theorem sparse_value (b : Input) {i n : ℕ} (hi : i < n) :
    value (sparse b n) i = b i := by
  unfold value
  rw [sparse_total,total_fin]
  let k : Fin n := ⟨i,hi⟩
  have iff (j : Fin n) : i = j.val ↔ k = j := by exact ⟨fun e => Fin.ext e,fun h => congrArg Fin.val h⟩
  simp [iff,ite_mul,k]

theorem as_sum (u b : Input) (r : ℕ) :
    (fun j : Fin r => u j) ⬝ᵥ values b r =
      total u r + 4 * applySparse u (sparse b r) := by
  rw [sparse_total,total_fin,total_fin,Finset.mul_sum,← Finset.sum_add_distrib]
  unfold dotProduct values
  exact Finset.sum_congr rfl fun _ _ => by ring

namespace Page

def price (p : Page) (b : Input) (i : ℕ) : ℤ :=
  let a := p.row i
  let z := a.sum + 4 * applySparse (unpack a.bits) (sparse b i)
  a.cost * (z + 4 * unpack a.bits i * b i)^2

def Cap (g : Raw) (b : Input) (r : ℕ) : Prop :=
  ∀ i < r, -7 ≤ b i ∧ b i ≤ 6 ∧
    (0 < i → g.col (i-1) = g.col i → b i ≤ b (i-1))

theorem Valid.row_value (h : p.Valid g r T) (b : Input) (i : Fin r) :
    (p.L r *ᵥ values b r) i =
      (p.row i).sum + 4*applySparse (unpack (p.row i).bits) (sparse b i) +
      4*unpack (p.row i).bits i * b i := by
  let a := p.row i
  have z : applySparse (a.coeff i) (sparse b r) =
      applySparse (unpack a.bits) (sparse b i) + unpack a.bits i * b i := by
    rw [sparse_total,sparse_total]
    have bound (j : ℕ) (hj : i.val+1 ≤ j) :
        a.coeff i j * b j = 0 := by simp [Line.coeff,show ¬j ≤ i.val by omega]
    rw [← total_extend i.isLt bound,total,total_fin,total_fin]
    simp [Line.coeff,show ∀ j : Fin i.val, j.val ≤ i.val from fun j => j.isLt.le]
  have q := as_sum (a.coeff i) b r
  rw [z] at q
  change ((fun j : Fin r => a.coeff i j) ⬝ᵥ _) = _
  rw [q,h.sums i]
  unfold a
  ring

theorem Valid.total_price (h : p.Valid g r T) (b : Input) :
    Upper29.energy (p.L r) (p.cost r) (values b r) = total (p.price b) r := by
  rw [total_fin]
  unfold Upper29.energy
  exact Finset.sum_congr rfl fun i _ => by rw [h.row_value];rfl

theorem Valid.price_le (h : p.Valid g r T) (b : Input) {i : ℕ} (hi : i ≤ r) :
    total (p.price b) i ≤ total (p.price b) r := by
  have sub (n : ℕ) : i ≤ n → n ≤ r → total (p.price b) i ≤ total (p.price b) n := by
    intro hn
    induction n,hn using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ n hn ih =>
      intro lt
      rw [total]
      exact le_add_of_le_of_nonneg (ih (by omega))
        (mul_nonneg (h.costs ⟨n,lt⟩).le (sq_nonneg _))
  exact sub r hi le_rfl

theorem Valid.traverse {b : Input} (h : p.Valid g r T) (cap : Cap g b r)
    {done : Sparse → ℤ → Bool}
    (ok : Upper29.traverse done 0 [] R 6 p.lines = true)
    (room : total (p.price b) r < R) :
    done (sparse b r) (R-total (p.price b) r) = true := by
  have go (i : ℕ) (hi : i ≤ r) :
      Upper29.traverse done i (sparse b i) (R-total (p.price b) i)
        (previous b i) (p.lines.drop i) = true := by
    induction i with
    | zero => simpa only [sparse,total,sub_zero,previous,List.drop_zero] using ok
    | succ i ih =>
      have old := ih (by omega)
      have lt : i < p.lines.length := by rw [h.rows];omega
      have row : p.row i = p.lines[i] := by rw [Page.row,List.getElem?_eq_getElem lt];rfl
      rw [List.drop_eq_getElem_cons lt,← row,Upper29.traverse] at old
      obtain ⟨lo,bd,twin⟩ := cap i hi
      have step : b i ≤ (if (p.row i).twin then previous b i else 6) := by
        split
        · next e =>
            obtain ⟨pos,same⟩ := h.twins ⟨i,hi⟩ e
            change 0 < i at pos
            have pred : previous b i = b (i-1) := by cases i with
              | zero => omega
              | succ a => rfl
            rw [pred]
            exact twin pos same
        exact bd
      have u0 : 0 < unpack (p.row i).bits i := h.main ⟨i,hi⟩
      have cost : 0 < (p.row i).cost := h.costs ⟨i,hi⟩
      have mp := choose_safe (by positivity) cost.le old lo bd step
      have room' := (h.price_le b hi).trans_lt room
      rw [total] at room' ⊢
      rw [sparse,previous,← sub_sub]
      exact mp (sub_pos.mpr (lt_sub_iff_add_lt'.mpr room'))
  have e := go r le_rfl
  rw [show p.lines.drop r = [] by rw [← h.rows,List.drop_length],Upper29.traverse] at e
  exact e

end Page
end Upper29
