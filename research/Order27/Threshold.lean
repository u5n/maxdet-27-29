import Order27.Pure

/-! # Integer tests for one and two forced exceptions

These are small partition censuses. A first bound is independent of
the columns. The few surviving partitions must have pure profiles.
Only unions of complete cells need to be tested in the second stage.
-/
namespace Order27.Forced
open Exact.Blocks

def negMax : ℕ := 40420537762168229068800
def posMax : ℕ := 40117198483591004160000
def floor : ℕ := 198087192576^2

def diff (x y : ℕ) := x-y+(y-x)
def d (p w : ℕ) := 4*p-w
def scale (p w : ℕ) := 5*p*d p w
def base (p w : ℕ) := 5*d p w*(1592*p-50*w)

def gate (n p w u : ℕ) : Bool :=
  if n = 25 then decide (55296*(scale p w)^2*negMax ≤ d p w*u^2)
  else decide (55296^2*(scale p w)^4*floor ≤ d p w*u^2*(base p w)^2)

def mixed (p w g : ℕ) := base p w - scale p w*g

def focused (p w b : ℕ) :=
  base p w - 4*(diff (12*b+2*d p w) (3*w))^2

def z (p w : ℕ) := 24*p*d p w
def num (p w b : ℕ) := d p w*(6*w+48*b)+6*(diff (4*b) w)^2
def middle (p w b c : ℕ) := 6*w*d p w+6*(diff (2*b+2*c) w)^2
def cross (p w b c : ℕ) (same : Bool) :=
  if same then 10*z p w+2*num p w b
  else 10*z p w+4*middle p w b c-(num p w b+num p w c)

def den (p w : ℕ) := 4*(z p w)^2

def numerator (p w b c : ℕ) (same : Bool) :=
  4*(27*z p w-num p w b)*(27*z p w-num p w c) - (cross p w b c same)^2

def pairTest (n p w b c : ℕ) (same : Bool) : Bool :=
  let s := numerator p w b c same
  if n = 25 then decide (d p w*s ≤ 16*negMax*den p w)
  else
    decide (239*z p w ≤ 25*cross p w b c same) &&
    decide (num p w b+num p w c ≤ 4*z p w) &&
    decide (6*z p w ≤ 5*num p w b) &&
    decide (d p w*s^2*(184900-169) < 256*floor*184900*(den p w)^2)

def allowed (n p w : ℕ) (L : List ℕ) :=
  (binary L).filter (fun ts => gate n p w (focused p w (Extensions.occupancy p L ts)))

def negTest (n p w : ℕ) (L : List ℕ) : Bool :=
  if gate n p w (base p w) then
    !(gate n p w (mixed p w (gap L))) &&
      (allowed n p w L).all (fun x => (allowed n p w L).all (fun y =>
        pairTest n p w (Extensions.occupancy p L x) (Extensions.occupancy p L y)
          (decide (x=y))))
  else true

def posTest (p w : ℕ) (L : List ℕ) : Bool :=
  let upper := d p w*(2160*p-120*w)
  let lower := 48*p*posMax
  if upper < lower then true else
    decide (upper < lower + 5*d p w*p*gap L) &&
    (binary L).all (fun x => decide
      (680*d p w*z p w ≤ 16*posMax*z p w+40*d p w*num p w (Extensions.occupancy p L x)))

def sharedTest (p w : ℕ) : Bool :=
  decide (d p w*1304*(2242252*p-98280*w)^2 < 64*floor*27*1356*(3051*p)^2)

def check (n : ℕ) (L : List ℕ) :=
  let p := prodPart 6 L
  let w := partSum 6 L
  if n = 24 then sharedTest p w else
  if n = 25 then negTest n p w L && posTest p w L else negTest n p w L

def census (n : ℕ) : ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, _, _ => false
  | f+1, m, r, rev =>
    if m = 0 then check n rev.reverse
    else if r = 0 then true
    else census n f m (r-1) rev &&
      (if r ≤ m then census n f (m-r) r (r::rev) else true)

theorem census_sound {n f m r : ℕ} {rev : List ℕ}
    (h : census n f m r rev = true) (L : List ℕ) (hl : fits r L = true) (hs : L.sum = m) :
    check n (rev.reverse ++ L) = true := by
  induction f generalizing m r rev L with
  | zero => simp [census] at h
  | succ f ih =>
    cases L with
    | nil =>
      simp only [List.sum_nil] at hs
      subst m
      simpa [census] using h
    | cons a L =>
      simp only [fits,Bool.and_eq_true,decide_eq_true_eq] at hl
      simp only [List.sum_cons] at hs
      have hm : m ≠ 0 := by omega
      have hr : r ≠ 0 := by omega
      simp only [census,ite_eq_right hm,ite_eq_right hr,Bool.and_eq_true] at h
      by_cases e : a = r
      · subst a
        rw [ite_eq_left (show r ≤ m by omega)] at h
        simpa only [List.reverse_cons,List.append_assoc,List.singleton_append]
          using ih h.2 L hl.2 (by omega)
      · apply ih h.1 _ _ (List.sum_cons.trans hs)
        simp only [fits,Bool.and_eq_true,decide_eq_true_eq]
        exact ⟨by omega,hl.2⟩

end Order27.Forced
