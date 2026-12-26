import Init

/-!
# Finite local tables and three cost functions

For a coordinate (p,q,h,k), the costs are
hk, h² + (p+q)h + 2hk, and k² + (p+q)k + 2hk.
The first has budget at most three, the other two are even with
budget at most six. Six zero-cost keys are solved by the moments.
-/

namespace Panel26.Counts

structure Key where
  p : Int
  q : Int
  h : Int
  k : Int
  deriving DecidableEq, Repr

structure Param where
  a : Int
  c : Int
  r : Int
  s : Int
  extra : List Key

def free : List Key :=
  [⟨1,0,0,0⟩,⟨0,1,0,0⟩,⟨1,0,-1,0⟩,⟨0,1,-1,0⟩,⟨1,0,0,-1⟩,⟨0,1,0,-1⟩]

def Param.all (M : Param) := M.extra ++ free

def Key.sign (x : Key) : Int :=
  if 0 < x.h*x.k then (if x.k > 0 then 1 else -1)
  else (if x.p+x.q > 0 then 1 else -1)

def canon (x : Key) : Key :=
  ⟨x.sign*x.p,x.sign*x.q,x.sign*x.h,x.sign*x.k⟩

def Key.w (x : Key) := x.h*x.k
def Key.u (x : Key) := x.h*x.h + (x.p+x.q)*x.h + 2*x.h*x.k
def Key.v (x : Key) := x.k*x.k + (x.p+x.q)*x.k + 2*x.h*x.k

def Param.w (M : Param) := M.r*M.s - 7
def Param.u (M : Param) := M.s*M.s - (M.a+M.c)*M.s + 2*M.w
def Param.v (M : Param) := M.r*M.r - (M.a+M.c)*M.r + 2*M.w

def ok (M : Param) (p q h k : Int) : Bool :=
  decide (h.natAbs < M.s.toNat ∧ k.natAbs < M.r.toNat ∧
    p*p+q*q=1+4*h*k ∧ h*k≤M.w ∧
    (M.a*p+M.c*q+2*M.r*h+2*M.s*k).natAbs ≤ 12)

def small : List Int := [-3,-2,-1,0,1,2,3]
def mid : List Int := [-4,-3,-2,-1,0,1,2,3,4]
def tiny : List Int := [-2,-1,0,1,2]

def localTest (M : Param) : Bool :=
  small.all fun p => small.all fun q => mid.all fun h => tiny.all fun k =>
    !(ok M p q h k) || decide (canon ⟨p,q,h,k⟩ ∈ M.all)

def costTest (M : Param) : Bool :=
  M.extra.all fun d => decide (0 ≤ d.w ∧ 0 ≤ d.u ∧ 0 ≤ d.v ∧ (1 ≤ d.w ∨ 2 ≤ d.u ∨ 2 ≤ d.v))

def m8 : Param := ⟨2,1,2,4,[
  ⟨-1,2,1,1⟩,
  ⟨-2,1,1,1⟩,
  ⟨1,-2,1,1⟩,
  ⟨-2,-1,1,1⟩,
  ⟨-1,-2,1,1⟩,
  ⟨0,1,-3,0⟩,
  ⟨0,1,2,0⟩,
  ⟨1,0,-3,0⟩,
  ⟨1,0,2,0⟩,
  ⟨0,1,-2,0⟩,
  ⟨0,1,1,0⟩,
  ⟨1,0,-2,0⟩,
  ⟨1,0,1,0⟩,
  ⟨0,1,0,1⟩,
  ⟨1,0,0,1⟩]⟩

def m9 : Param := ⟨0,3,3,3,[
  ⟨0,-3,1,2⟩,
  ⟨0,-3,2,1⟩,
  ⟨2,-1,1,1⟩,
  ⟨1,-2,1,1⟩,
  ⟨-2,-1,1,1⟩,
  ⟨-1,-2,1,1⟩,
  ⟨1,0,2,0⟩,
  ⟨0,1,-2,0⟩,
  ⟨0,1,1,0⟩,
  ⟨1,0,-2,0⟩,
  ⟨1,0,1,0⟩,
  ⟨1,0,0,2⟩,
  ⟨0,1,0,-2⟩,
  ⟨0,1,0,1⟩,
  ⟨1,0,0,-2⟩,
  ⟨1,0,0,1⟩]⟩

def m10 : Param := ⟨2,3,2,5,[
  ⟨-3,-2,3,1⟩,
  ⟨-2,-3,3,1⟩,
  ⟨-3,0,2,1⟩,
  ⟨0,-3,2,1⟩,
  ⟨1,-2,1,1⟩,
  ⟨-2,-1,1,1⟩,
  ⟨-1,-2,1,1⟩,
  ⟨0,1,-3,0⟩,
  ⟨0,1,2,0⟩,
  ⟨1,0,-3,0⟩,
  ⟨1,0,2,0⟩,
  ⟨0,1,-2,0⟩,
  ⟨0,1,1,0⟩,
  ⟨1,0,-2,0⟩,
  ⟨1,0,1,0⟩,
  ⟨1,0,0,1⟩]⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 12000 in
theorem grid8 : localTest m8 = true ∧ costTest m8 = true ∧ m8.all.Nodup := by
  decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 12000 in
theorem grid9 : localTest m9 = true ∧ costTest m9 = true ∧ m9.all.Nodup := by
  decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 12000 in
theorem grid10 : localTest m10 = true ∧ costTest m10 = true ∧ m10.all.Nodup := by
  decide +kernel

end Panel26.Counts
