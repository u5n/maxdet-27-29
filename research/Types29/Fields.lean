import Types29.Basic
import Types29.Kernel

namespace Types29.Scalar
open Exact
def shape (s : J → ℤ) : Shape := ⟨s 0,s 1,s 2,s 3,s 4⟩
def code (C : Sq 5) : Code :=
  ⟨C 0 1,C 0 2,C 1 2,C 0 3,C 1 3,C 2 3,C 0 4,C 1 4,C 2 4,C 3 4⟩

def Shape.expand (s : Shape) : J → ℤ := ![s.a,s.b,s.c,s.d,s.e]
def Code.expand (k : Code) : Sq 5 :=
  !![1,k.x,k.y,k.u,k.p;
     k.x,1,k.z,k.v,k.q;
     k.y,k.z,1,k.w,k.r;
     k.u,k.v,k.w,1,k.l;
     k.p,k.q,k.r,k.l,1]

theorem unpack (s : J → ℤ) : (shape s).expand = s := by
  funext i
  fin_cases i <;> rfl

theorem restore (C : Sq 5) (d : ∀ i, C i i = 1) (symm : ∀ i j, C j i = C i j) :
    (code C).expand = C := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [code,Code.expand,d,symm]
  all_goals exact symm _ _

end Types29.Scalar
