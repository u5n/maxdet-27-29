from pathlib import Path
d=Path('maxdet-27-29/research/Six29')
s=(d.parent/'Types29'/'Fischer.lean').read_text().replace('Types29','Six29').replace('Sq 5','Sq 6').replace('SetN 5','SetN 6').replace('five','six')
s=s.replace('theorem Frame.pair','''theorem finish_three (p : M.PosDef) (sy : Mᵀ = M)
    {S : SetN 6} {i j k : J} (hi : i ∉ S) (hj : j ∉ insert i S)
    (hk : k ∉ insert j (insert i S))
    (eq : insert k (insert j (insert i S)) = Finset.univ) :
    M.det ≤ vol M S * M i i * M j j * M k k := by
  have dj : 0 < M j j := by rw [← vol_one M j]; exact vol_pos p _
  have dk : 0 < M k k := by rw [← vol_one M k]; exact vol_pos p _
  exact (finish_two p sy hj hk eq).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (one_more p sy hi) dj.le) dk.le)

theorem Frame.pair''').replace('(a b c d e : J)','(a b c d e g : J)').replace('(all : ({e,d,c,a,b} : SetN 6)', '(hg : g ∉ ({e,d,c,a,b} : SetN 6))\n    (all : ({g,e,d,c,a,b} : SetN 6)').replace('(sizes f e) := by','(sizes f e) (sizes f g) := by')
s=s.replace('finish_two p sy hd he all','finish_three p sy hd he hg all').replace('(mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (one_more p sy hc) (dd d)) (dd e)))','(mul_le_mul_of_nonneg_right\n      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (one_more p sy hc) (dd d)) (dd e)) (dd g)))')
(d/'Fischer.lean').write_text(s)
