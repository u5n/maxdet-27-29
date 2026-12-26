import Six29.Kernel
import Six29.Basic

/-!
# Scalar determinant formulas on symmetric blocks

All polynomial expansions are checked using the ring normalizer.
-/
namespace Six29.Scalar
open Exact Matrix
set_option maxHeartbeats 8000000
set_option maxRecDepth 15000

def block2 (a b x : ℤ) : Sq 2 := !![a,x;x,b]

theorem det2 (a b x : ℤ) : (block2 a b x).det = delta2 a b x := by
  rw [Matrix.det_fin_two]
  rfl

def block3 (a b c x y z : ℤ) : Sq 3 :=
  !![a,x,y;
     x,b,z;
     y,z,c]

theorem det3 (a b c x y z : ℤ) :
    (block3 a b c x y z).det = delta3 a b c x y z := by
  rw [Matrix.det_fin_three]
  norm_num [block3]
  unfold delta3 minor3
  ring

def block4 (a b c d x y z u v w : ℤ) : Sq 4 :=
  !![a,x,y,u;
     x,b,z,v;
     y,z,c,w;
     u,v,w,d]

theorem det4 (a b c d x y z u v w : ℤ) :
    (block4 a b c d x y z u v w).det = delta4 a b c d x y z u v w := by
  simp only [Matrix.det_succ_row_zero (n:=3),Fin.sum_univ_four]
  simp only [Matrix.det_fin_three,Matrix.submatrix_apply]
  norm_num [block4,Fin.succAbove,Fin.succ]
  unfold delta4 delta3 minor3
  ring

def block5 (a b c d e x y z u v w p q r l : ℤ) : Sq 5 :=
  !![a,x,y,u,p;
     x,b,z,v,q;
     y,z,c,w,r;
     u,v,w,d,l;
     p,q,r,l,e]

theorem det5 (a b c d e x y z u v w p q r l : ℤ) :
    (block5 a b c d e x y z u v w p q r l).det = delta5 a b c d e x y z u v w p q r l := by
  rw [Matrix.det_succ_row_zero,Fin.sum_univ_five]
  simp only [Matrix.det_succ_row_zero (n:=3),Fin.sum_univ_four]
  simp only [Matrix.det_fin_three,Matrix.submatrix_apply]
  norm_num [block5,Fin.succAbove,Fin.succ]
  unfold delta5 delta4 delta3 minor3
  ring

def mixedBlock (a b c d x y z u v w p q r l g h i j k : ℤ) : Sq 5 :=
  !![a,x,y,u,g;
     x,b,z,v,h;
     y,z,c,w,i;
     u,v,w,d,j;
     p,q,r,l,k]

theorem mixed_det (a b c d x y z u v w p q r l g h i j k : ℤ) :
    (mixedBlock a b c d x y z u v w p q r l g h i j k).det =
      cross a b c d x y z u v w p q r l g h i j k := by
  rw [Matrix.det_succ_row_zero,Fin.sum_univ_five]
  simp only [Matrix.det_succ_row_zero (n:=3),Fin.sum_univ_four]
  simp only [Matrix.det_fin_three,Matrix.submatrix_apply]
  norm_num [mixedBlock,Fin.succAbove,Fin.succ]
  unfold cross delta4 delta3 minor3
  ring

end Six29.Scalar
