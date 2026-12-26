import Global29.BranchKernel
import Global29.JacobiKernel

/-!
# Shrink a registry before testing ordered pairs

Each old slot either maps to an identical word and volume, fails a
checked local necessary condition, or lies below a product bound
using the new ceiling. The ceiling is tested separately on every
represented old slot. Redundant new slots are harmless.
-/
namespace Upper29.Cover.Ends

structure Trim where
  branch : Global29.Branch
  ceiling : Nat
  remap : Nat
  factors : Nat
  size : Nat
  tags : Nat
  dets : Nat

namespace Trim

def reg (a : Trim) : Register := ⟨a.size,1,1,0,0,a.tags,a.dets⟩

def slot (a : Trim) (k : Nat) := (a.remap >>> (16*k)) &&& 65535

def factor (a : Trim) (j : Nat) :=
  (a.factors >>> (144*(j-a.size))) &&& 22300745198530623141535718272648361505980415

def check (a : Trim) (r : Register) (D k : Nat) : Bool :=
  let j := a.slot k
  let e := r.val k
  if j<a.size then
    (a.reg.val j == e) && (a.reg.word j == r.word k) && decide (e ≤ a.ceiling)
  else if j = 65535 then
    decide (e ≤ a.ceiling) && decide (e*a.ceiling ≤ goal.toNat*D)
  else if j = 65534 then !(a.branch.allow (r.word k))
  else Global29.Jacobi.drop D e (a.factor j)

def ok (a : Trim) (s : Sheet) : Bool :=
  a.branch.check s.g && every s.reg.size (a.check s.reg s.page.D.toNat)

def next (a : Trim) (s : Sheet) : Sheet := {s with reg:=a.reg}

end Trim
end Upper29.Cover.Ends
