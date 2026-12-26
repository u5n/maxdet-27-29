from pathlib import Path
root=Path('maxdet-27-29/research/Six29')
src=root.parent/'Types29'
def read(name):
 return (src/(name+'.lean')).read_text().replace('Types29','Six29').replace('Sq 5','Sq 6').replace('SetN 5','SetN 6').replace('five','six').replace('Five','Six')
def write(name,s):
 (root/(name+'.lean')).write_text(s)
s=read('Represent').replace('≤ 5','≤ 6').replace('card = 5','card = 6')
write('Represent',s)
s=read('Compression').replace('28²⁴','28²³').replace('28^24','28^23').replace('28^5','28^6').replace('26214400','734003200')
a=s.index('theorem Model.square')
b=s.index('theorem Model.lower')
s=s[:a]+'''theorem Model.square (h : Model X f s C) :
    ∃ q : ℤ, 28 * (compressed s C).det = q^2 ∧ X.det = 28^11 * q := by
  have e : X.det^2 = ((28:ℤ)^11)^2 * (28 * (compressed s C).det) := by
    rw [h.det]
    ring
  have d : ((28:ℤ)^11)^2 ∣ X.det^2 := by rw [e]; exact dvd_mul_right _ _
  obtain ⟨q,hq⟩ := (Int.pow_dvd_pow_iff (show (2:ℕ) ≠ 0 by decide)).mp d
  rw [hq,mul_pow] at e
  exact ⟨q,mul_left_cancel₀ (show ((28:ℤ)^11)^2 ≠ 0 by decide) e.symm,hq⟩

'''+s[b:]
write('Compression',s)
write('Panels',read('Panels'))
s=read('Fields').replace('s 3,s 4⟩','s 3,s 4,s 5⟩').replace('C 3 4⟩','C 3 4,C 0 5,C 1 5,C 2 5,C 3 5,C 4 5⟩').replace('s.c,s.d,s.e]','s.c,s.d,s.e,s.f]').replace('k.p;','k.p,k.g;').replace('k.q;','k.q,k.h;').replace('k.r;','k.r,k.i;').replace('k.l;','k.l,k.j;').replace('k.l,1]','k.l,1,k.k;\n     k.g,k.h,k.i,k.j,k.k,1]')
write('Fields',s)
s=read('Formulas').replace('Fin.sum_univ_six','Fin.sum_univ_five')
s=s.replace('def block3','''def block2 (a b x : ℤ) : Sq 2 := !![a,x;x,b]

theorem det2 (a b x : ℤ) : (block2 a b x).det = delta2 a b x := by
  rw [Matrix.det_fin_two]
  rfl

def block3''').replace('block5 (a b c d e x y z u v w p q r l : ℤ) : Sq 6','block5 (a b c d e x y z u v w p q r l : ℤ) : Sq 5')
s=s.replace('end Six29.Scalar','''def mixedBlock (a b c d x y z u v w p q r l g h i j k : ℤ) : Sq 5 :=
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

end Six29.Scalar''')
write('Formulas',s)
