import Init

/-!
# An inert factor of a codimension-one determinant

The hint m need not be prime. It may be any odd unitary divisor of e
coprime to D. The negative quadratic character of −D modulo m is the
obstruction. A bounded reciprocal algorithm can return zero on timeout.
-/
namespace Global29.Jacobi

def flip (a b : Nat) : Bool :=
  (a%4 == 3) && (b%4 == 3)

def scan (a b : Nat) : Nat → Int
  | 0 => 0
  | n+1 =>
    if b = 1 then 1 else if a = 0 then 0 else
    let c := if a%2=1 then a else b-a
    let v := scan (b%c) c n
    if flip c b != (a%2 == 0 && b%4 == 3) then -v else v

def drop (D e m : Nat) : Bool :=
  (m%2 == 1) && (e%m == 0) && (Nat.gcd m (e/m) == 1) &&
  (Nat.gcd m D == 1) && (scan ((m-D%m)%m) m 128 == -1)

end Global29.Jacobi
