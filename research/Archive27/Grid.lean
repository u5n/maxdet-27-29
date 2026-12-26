import Archive27.Kernel
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# A mixed-radix box encoded by natural numbers

One digit of width w belongs to each point in a product of closed integer
intervals [0,a].  The encoding is used only in ordinary kernel reduction.
The following lemmas justify extraction even for very large products.
-/

namespace Archive27

abbrev Point (s : Shape) := Fin s.length → ℕ
def Box (s : Shape) (x : Point s) : Prop := ∀ i, x i ≤ s[i]

def place : (s : Shape) → Point s → ℕ
  | [], _ => 0
  | _::s, x => x 0 * count s + place s (fun i => x i.succ)

theorem place_lt {s : Shape} {x : Point s} (hx : Box s x) :
    place s x < count s := by
  induction s with
  | nil => simp [place,count]
  | cons c s ih =>
    have h₀ : x 0 ≤ c := hx 0
    have h₁ : Box s (fun i => x i.succ) := fun i => hx i.succ
    rw [place,count]
    have t := Nat.mul_le_mul_right (count s) h₀
    rw [Nat.succ_mul]
    specialize ih h₁
    omega

def prepend {s : Shape} {a : ℕ} (j : ℕ) (x : Point s) : Point (a::s) :=
  Fin.cons (α := fun _ => ℕ) j x

theorem Box.cons {s : Shape} {a j : ℕ} {x : Point s}
    (h : Box s x) (hj : j ≤ a) : Box (a::s) (prepend j x) := by
  intro i
  refine Fin.cases ?_ (fun l => ?_) i
  · exact hj
  · exact h l

def lane (w z i : ℕ) : ℕ := z / 2^(w*i) % 2^w

theorem spread_lt {k : ℕ} {g : ℕ → ℕ} {n : ℕ}
    (h : ∀ j < n, g j < 2^k) : spread k g n < 2^(k*n) := by
  induction n with
  | zero => simp [spread]
  | succ n ih =>
    have low := ih (fun j hj => h j (by omega))
    have hi := Nat.mul_le_mul_right (2^(k*n)) (h n (by omega))
    rw [spread,Nat.shiftLeft_eq,Nat.mul_succ,pow_add,Nat.mul_comm (2^(k*n))]
    rw [Nat.succ_mul] at hi
    omega

theorem lane_spread {k : ℕ} {g : ℕ → ℕ} {n j : ℕ}
    (h : ∀ t < n, g t < 2^k) (hj : j < n) :
    lane k (spread k g n) j = g j := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hh : ∀ t < n, g t < 2^k := fun t ht => h t (by omega)
    rw [spread,Nat.shiftLeft_eq]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with e|lt
    · subst j
      rw [lane, Nat.add_mul_div_right _ _ (by exact Nat.two_pow_pos _),
        Nat.div_eq_of_lt (spread_lt hh),zero_add,Nat.mod_eq_of_lt (h n (by omega))]
    · apply Eq.trans _ (ih hh lt)
      obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt lt)
      rw [lane,lane]
      have e : g n * 2^(k*n) = (g n * 2^(k*l) * 2^k) * 2^(k*j) := by
        have a : k*n = k*l + k + k*j := by rw [hl,Nat.succ_eq_add_one];ring
        rw [a,pow_add,pow_add];ring
      rw [e,Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),Nat.add_mul_mod_self_right]

theorem lane_nested {w z m i j : ℕ} (hi : i < m) :
    lane w (lane (w*m) z j) i = lane w z (j*m+i) := by
  unfold lane
  have eq : 2^(w*m) = 2^(w*i) * 2^(w*(m-i)) := by
    rw [← pow_add, ← Nat.mul_add, Nat.add_sub_of_le hi.le]
  rw [eq,Nat.mod_mul_right_div_self,
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by
      exact Nat.le_mul_of_pos_right _ (by omega))),
    Nat.div_div_eq_div_mul,← pow_add]
  congr 3
  ring

def plot (w : ℕ) : (s : Shape) → (Point s → ℕ) → ℕ
  | [], f => f (fun _ => 0)
  | a::s, f =>
    spread (w*count s) (fun j => plot w s (fun x => f (prepend j x))) (a+1)

theorem plot_lt {w : ℕ} {s : Shape} {f : Point s → ℕ}
    (h : ∀ x, Box s x → f x < 2^w) : plot w s f < 2^(w*count s) := by
  induction s with
  | nil =>
    have b : Box [] (fun _ => 0) := fun i => Fin.elim0 i
    simpa only [plot,count,mul_one] using h _ b
  | cons c s ih =>
    rw [plot,count, Nat.mul_comm (c+1), ← Nat.mul_assoc]
    exact spread_lt (fun j hj => ih (fun x hx => h _ (hx.cons (Nat.le_of_lt_succ hj))))

theorem lane_plot {w : ℕ} {s : Shape} {f : Point s → ℕ}
    (h : ∀ x, Box s x → f x < 2^w) {x : Point s} (hx : Box s x) :
    lane w (plot w s f) (place s x) = f x := by
  induction s with
  | nil =>
    have he : (fun _ : Fin ([] : Shape).length => (0:ℕ)) = x := funext (fun i => Fin.elim0 i)
    simp only [lane,plot,place,he,mul_zero,pow_zero,Nat.div_one,Nat.mod_eq_of_lt (h _ hx)]
  | cons c s ih =>
    have h₀ : x 0 ≤ c := hx 0
    have h₁ : Box s (fun i => x i.succ) := fun i => hx i.succ
    have hs (j : ℕ) (hj : j < c+1) :
        plot w s (fun v => f (prepend j v)) < 2^(w*count s) :=
      plot_lt (fun v hv => h _ (hv.cons (Nat.le_of_lt_succ hj)))
    rw [place,plot,← lane_nested (place_lt h₁),lane_spread hs (Nat.lt_succ_of_le h₀),
      ih (fun v hv => h _ (hv.cons h₀)) h₁]
    exact congrArg f (Fin.cons_self_tail x)

theorem spread_add (k n : ℕ) (g h : ℕ → ℕ) :
    spread k (fun i => g i + h i) n = spread k g n + spread k h n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [spread,ih,Nat.shiftLeft_eq]; ring

theorem spread_mul (k n : ℕ) (g : ℕ → ℕ) (b : ℕ) :
    spread k (fun i => g i * b) n = spread k g n * b := by
  induction n with
  | zero => simp [spread]
  | succ n ih => simp only [spread,ih,Nat.shiftLeft_eq]; ring

theorem plot_add (w : ℕ) (s : Shape) (f g : Point s → ℕ) :
    plot w s (fun v => f v + g v) = plot w s f + plot w s g := by
  induction s with
  | nil => rfl
  | cons c s ih => simp only [plot,ih,spread_add]

theorem plot_mul (w : ℕ) (s : Shape) (f : Point s → ℕ) (b : ℕ) :
    plot w s (fun v => f v * b) = plot w s f * b := by
  induction s with
  | nil => rfl
  | cons c s ih => simp only [plot,ih,spread_mul]

theorem spread_geom (w n : ℕ) :
    spread w (fun _ => 1) n * (2^w-1) + 1 = 2^(w*n) := by
  induction n with
  | zero => simp [spread]
  | succ n ih =>
    rw [spread,Nat.shiftLeft_eq,one_mul,Nat.add_mul,add_assoc,add_comm (_ * (2^w-1)) 1,
        ← add_assoc,ih,Nat.mul_succ,pow_add,← Nat.mul_one (2^(w*n))]
    have h : 2^w > 0 := Nat.two_pow_pos _
    rw [mul_assoc,← mul_add]
    congr 1 <;> simp only [mul_one,one_mul]; omega

theorem plot_ones_aux (w : ℕ) (s : Shape) :
    plot w s (fun _ => 1) * (2^w-1) + 1 = 2^(w*count s) := by
  induction s with
  | nil =>
    have h := Nat.two_pow_pos w
    simp only [plot,count,mul_one,one_mul]
    omega
  | cons c s ih =>
    have eq (q b d : ℕ) (h : q*b + 1 = d) :
        spread (w*count s) (fun _ => q) (c+1) * b + 1 =
        spread (w*count s) (fun _ => 1) (c+1) * (d-1) + 1 := by
      rw [← spread_mul,← spread_mul]
      have e : q*b = 1*(d-1) := by omega
      simp only [e]
    rw [plot,eq _ _ _ ih,spread_geom,count,Nat.mul_comm (c+1),Nat.mul_assoc]

theorem plot_const {w : ℕ} (hw : 0 < w) (s : Shape) (c : ℕ) :
    plot w s (fun _ => c) = ones w (count s) * c := by
  have h := plot_ones_aux w s
  have p : 1 < 2^w := Nat.one_lt_two_pow hw.ne'
  have e : ones w (count s) = plot w s (fun _ => 1) := by
    unfold ones
    rw [Nat.shiftLeft_eq,Nat.shiftLeft_eq,one_mul,one_mul,← h,Nat.add_sub_cancel,
      Nat.mul_div_cancel _ (by omega)]
  rw [e, ← plot_mul]; simp

theorem lane_ones {w : ℕ} (hw : 0 < w) {n i : ℕ} (hi : i < n) :
    lane w (ones w n) i = 1 := by
  have h := spread_geom w n
  have p : 1 < 2^w := Nat.one_lt_two_pow hw.ne'
  have e : ones w n = spread w (fun _ => 1) n := by
    unfold ones
    rw [Nat.shiftLeft_eq,Nat.shiftLeft_eq,one_mul,one_mul,← h,Nat.add_sub_cancel,
      Nat.mul_div_cancel _ (by omega)]
  rw [e]
  exact lane_spread (fun _ _ => p) hi

end Archive27
