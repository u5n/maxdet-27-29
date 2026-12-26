import Order27.Weights

/-! # Integer sufficient statistics for ordinary extensions

A block of size r may see any t from 0 to r entries equal to 3. The
remaining entries are −1. The weight p will contain every factor 6+r.
These definitions are independent of any matrix claim or enumeration.
-/
namespace Order27.Extensions

inductive Counts : List ℕ → List ℕ → Prop
  | nil : Counts [] []
  | cons {r t : ℕ} {L ts : List ℕ} (ht : t ≤ r) (rest : Counts L ts) :
      Counts (r::L) (t::ts)

def cost (p r t : ℕ) := p / (6+r) * (16*t*(r+3-t))
def load (p r t : ℕ) := p / (6+r) * t

def energy (p : ℕ) : List ℕ → List ℕ → ℕ
  | r::L, t::ts => cost p r t + energy p L ts
  | _, _ => 0

def occupancy (p : ℕ) : List ℕ → List ℕ → ℕ
  | r::L, t::ts => load p r t + occupancy p L ts
  | _, _ => 0

def vacant (ts : List ℕ) := ts.all (fun t => decide (t = 0))

/-- Either the extension is isolated, or it joins exactly one complete block. -/
def simple : List ℕ → List ℕ → Bool
  | r::L, t::ts => if t = 0 then simple L ts else decide (t = r) && vacant ts
  | _, _ => true

def Denom (p : ℕ) (L : List ℕ) := ∀ r ∈ L, 6+r ∣ p

theorem denom (L : List ℕ) : Denom (prodPart 6 L) L := by
  intro r hr
  induction L with
  | nil => simp at hr
  | cons t L ih =>
    rw [prodPart]
    rcases List.mem_cons.mp hr with e|h
    · subst t
      exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    · exact dvd_mul_of_dvd_right (ih h) _

/-- The nonnegative upper term before the square penalty. -/
def gross (p w a : ℕ) := (4*p-w)*(648*p-6*w-a)

/-- Clearing the absolute value using both natural differences avoids integer casts. -/
def penalty (w b : ℕ) := 6*((4*b-w)+(w-4*b))^2

def net (p w a b : ℕ) := gross p w a - penalty w b

def target (S p : ℕ) := 96*p*S

/-- Normalized determinant of a one-point extension testing against S. -/
def large (S : ℕ) (L ts : List ℕ) : Prop :=
  let p := prodPart 6 L
  target S p ≤ net p (partSum 6 L) (energy p L ts) (occupancy p L ts)

end Order27.Extensions
