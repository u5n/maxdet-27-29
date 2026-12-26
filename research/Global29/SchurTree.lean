import Global29.SchurKernel

/-!
# Independent subtrees for large kernel evaluations
-/
namespace Global29.Schur
namespace Plan

def branch (p : Plan) (y : Z) (h n : Nat) (x : Int) :=
  decide ((h:Int) < toll x) || p.walk (x::y) (h-(toll x).toNat) n

theorem step (p : Plan) (y : Z) (h n : Nat)
    (a : p.branch y h n (-2) = true)
    (b : p.branch y h n (-1) = true)
    (c : p.branch y h n 0 = true)
    (d : p.branch y h n 1 = true)
    (e : p.branch y h n 2 = true) :
    p.walk y h (n+1) = true := by
  simp only [branch] at a b c d e
  simp only [walk,List.all_cons,List.all_nil,Bool.and_eq_true]
  exact ⟨a,b,c,d,e,True.intro⟩

theorem enter (p : Plan) (y : Z) (h n : Nat) (x : Int)
    (ok : p.walk (x::y) (h-(toll x).toNat) n = true) :
    p.branch y h n x = true := by
  simp only [branch,ok,Bool.or_true]

end Plan
end Global29.Schur
