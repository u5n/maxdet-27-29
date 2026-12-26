from make_kernel import *
with open(root/"Formulas.lean","w")as f:
 print('''import Types29.Kernel
import Types29.Basic

/-!
# Scalar determinant formulas on symmetric blocks

All polynomial expansions are checked using the ring normalizer.
-/
namespace Types29.Scalar
open Exact Matrix
set_option maxHeartbeats 8000000
set_option maxRecDepth 15000
''',file=f)
 for n in range(3,6):
  print(f'def block{n} ({params(n)} : ℤ) : Sq {n} :=\n  !!['+';\n     '.join(','.join(q(i,j)for j in range(n))for i in range(n))+']\n',file=f)
  print(f'theorem det{n} ({params(n)} : ℤ) :\n    (block{n} {params(n)}).det = delta{n} {params(n)} := by',file=f)
  if n==5:print('  rw [Matrix.det_succ_row_zero,Fin.sum_univ_five]',file=f)
  if n>=4:print('  simp only [Matrix.det_succ_row_zero (n:=3),Fin.sum_univ_four]',file=f)
  print('  simp only [Matrix.det_fin_three,Matrix.submatrix_apply]' if n>3 else '  rw [Matrix.det_fin_three]',file=f)
  print(f'  norm_num [block{n}'+(',Fin.succAbove,Fin.succ' if n>=4 else '')+']',file=f)
  print('  unfold '+' '.join('delta'+str(k)for k in range(n,2,-1))+' minor3\n  ring\n',file=f)
 print('end Types29.Scalar',file=f)
