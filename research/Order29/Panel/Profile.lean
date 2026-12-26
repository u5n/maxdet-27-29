import Order29.Panel.Plane

/-!
# Six multiplicity profiles

Moments and one distinguished coordinate suffice to determine the
multiplicities up to a six-element list. A profile represents all sums
over the 29 columns simultaneously, including support functions.
-/
namespace Exact.DoublePanel
variable {k : I} {q r : V}

structure Cell where
  a : ℤ
  b : ℤ
  count : ℤ

def total (f : ℤ → ℤ → ℤ) : List Cell → ℤ
  | [] => 0
  | c::t => c.count * f c.a c.b + total f t

def Profile (q r : V) (L : List Cell) : Prop :=
  ∀ f : ℤ → ℤ → ℤ, (∑ i, f (q i) (r i)) = total f L

def hit (a b x y : ℤ) : ℤ := if x = a ∧ y = b then 1 else 0

def count (q r : V) (a b : ℤ) : ℤ := ∑ i, hit a b (q i) (r i)

theorem count_nonneg (q r : V) (a b : ℤ) : 0 ≤ count q r a b := by
  apply Finset.sum_nonneg
  intro i _
  unfold hit
  split <;> decide

theorem Plane.unique (h : Plane q r k) : count q r (-3) 1 = 1 := by
  have e (i) : hit (-3) 1 (q i) (r i) = if i=k then 1 else 0 := by
    by_cases n : i=k
    · subst i;simp [hit,h.pole.1,h.pole.2]
    have u := h.shape i n
    unfold Shape at u
    have v : q i ≠ -3 := by omega
    simp [hit,n,v]
  simp [count,e]

def profiles (a b c d e f g m s : ℤ) : List Cell :=
  [⟨2,-2,a⟩,⟨2,-1,b⟩,⟨2,0,c⟩,⟨2,1,d⟩,⟨2,2,e⟩,⟨2,3,f⟩,⟨-1,-2,g⟩,⟨5,2,m⟩,⟨-3,1,s⟩]

def histogram (q r : V) : List Cell :=
  profiles (count q r 2 (-2)) (count q r 2 (-1)) (count q r 2 0)
    (count q r 2 1) (count q r 2 2) (count q r 2 3)
    (count q r (-1) (-2)) (count q r 5 2) (count q r (-3) 1)

theorem Plane.profile (h : Plane q r k) : Profile q r (histogram q r) := by
  intro f
  simp only [histogram,profiles,total,count,Finset.sum_mul,add_zero,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases n : i=k
  · subst i
    norm_num [hit,h.pole.1,h.pole.2]
  rcases h.shape i n with ⟨a,l,u⟩|⟨a,b⟩|⟨a,b⟩
  · have cases : r i = -2 ∨ r i = -1 ∨ r i = 0 ∨ r i = 1 ∨ r i = 2 ∨ r i = 3 := by omega
    rcases cases with b|b|b|b|b|b <;> norm_num [hit,a,b]
  · norm_num [hit,a,b]
  norm_num [hit,a,b]

def family : List (List Cell) :=
  [profiles 1 0 13 11 0 0 3 0 1,
   profiles 0 0 18 6 0 1 3 0 1,
   profiles 0 3 10 12 0 0 3 0 1,
   profiles 0 2 13 9 1 0 3 0 1,
   profiles 0 1 16 6 2 0 3 0 1,
   profiles 0 0 19 3 3 0 3 0 1]

theorem profile_arithmetic {a b c d e f g m : ℤ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (he : 0 ≤ e) (hf : 0 ≤ f) (_hg : 0 ≤ g) (hm : 0 ≤ m)
    (sz : total (fun _ _ => 1) (profiles a b c d e f g m 1) = 29)
    (qq : total (fun x _ => x*x) (profiles a b c d e f g m 1) = 112)
    (qr : total (fun x y => x*y) (profiles a b c d e f g m 1) = 21)
    (rr : total (fun _ y => y*y) (profiles a b c d e f g m 1) = 28) :
    profiles a b c d e f g m 1 ∈ family := by
  norm_num [profiles,total] at sz qq qr rr
  have m0 : m = 0 := by omega
  have g3 : g = 3 := by omega
  have small : 3*a+b+e+3*f = 3 := by omega
  have cases : (a=1 ∧ f=0) ∨ (a=0 ∧ f=1) ∨
      (a=0 ∧ f=0 ∧ (b=3 ∨ b=2 ∨ b=1 ∨ b=0)) := by omega
  simp only [family,List.mem_cons,List.not_mem_nil,or_false]
  rcases cases with ⟨u,v⟩|⟨u,v⟩|⟨u,v,w|w|w|w⟩
  · left;congr 1 <;> omega
  · right;left;congr 1 <;> omega
  · right;right;left;congr 1 <;> omega
  · right;right;right;left;congr 1 <;> omega
  · right;right;right;right;left;congr 1 <;> omega
  right;right;right;right;right;congr 1 <;> omega

theorem Plane.member (h : Plane q r k) : histogram q r ∈ family := by
  have p := h.profile
  unfold Profile histogram at p
  unfold histogram
  rw [h.unique] at p ⊢
  refine profile_arithmetic (count_nonneg ..) (count_nonneg ..) (count_nonneg ..)
    (count_nonneg ..) (count_nonneg ..) (count_nonneg ..) (count_nonneg ..) (count_nonneg ..)
    ?_ ?_ ?_ ?_
  · rw [← p]
    simp
  · rw [← p]
    exact h.qq
  · rw [← p]
    exact h.qr
  rw [← p]
  exact h.rr

end Exact.DoublePanel
