import Panel25.Cells
import Panel25.Rotate

/-!
# Endpoint reduction in the fourth coordinate
-/

namespace Panel25.Box
variable {m : ℤ} {x y z w : V}

private theorem after_two (hm : m ∈ modes)
    (hz : Corner m z) (hw : Corner m w) (h : High (X m) (Y m) z w) : False := by
  rcases h.third with k|k
  · exact hw.last hm (hz.third hm k) h
  · exact hz.last hm (hw.third hm k) h.s34

private theorem next_second (hm : m ∈ modes)
    (hy : Corner m y) (hz : Corner m z) (hw : Corner m w) (h : High (X m) y z w)
    (k : 26*1484*(X m).N < area (X m) y) : False := by
  rcases hy.next hm k with rfl|rfl
  · exact after_two hm hz hw h
  · exact after_two hm hz.swap hw.swap h.swap

theorem corners (hm : m ∈ modes)
    (hy : Corner m y) (hz : Corner m z) (hw : Corner m w) : ¬ High (X m) y z w := by
  intro h
  rcases h.second (first_bound hm) with k|k|k
  · exact next_second hm hy hz hw h k
  · exact next_second hm hz hy hw h.s23 k
  · exact next_second hm hw hy hz h.s34.s23 k

def Half (m : ℤ) (w : V) : Prop :=
  allowed w.a w.b w.c = true ∧ small w.a w.b w.c = true ∧
    w.d ≤ cap m w.a w.b w.c

def Admissible (m : ℤ) (w : V) : Prop := Half m w ∧ Half m w.neg

private theorem fourth (h : High x y z w) (hw : Admissible m w) :
    ∃ v, Corner m v ∧ High x y z v := by
  let u := corner m w.a w.b w.c
  let v := corner m (-w.a) (-w.b) (-w.c)
  have hu : Corner m u := ⟨_,_,_,hw.1.1,hw.1.2.1,rfl⟩
  have hv : Corner m v := ⟨_,_,_,hw.2.1,hw.2.2.1,rfl⟩
  have hi : w.d ≤ u.d := hw.1.2.2
  have lo : -w.d ≤ v.d := hw.2.2.2
  have up : vol4 x y z u = vol4 x y z w + det3 x y z * (u.d-w.d) := by
    simp only [u,corner,vol4,det3]
    ring
  have dn : vol4 x y z v = -vol4 x y z w + det3 x y z * (v.d+w.d) := by
    simp only [v,corner,vol4,det3]
    ring
  have a := mul_nonneg (a:=det3 x y z) (b:=u.d-w.d)
  have b := mul_nonneg (a:=det3 x y z) (b:=v.d+w.d)
  have strong : limit ≤ |vol4 x y z u| ∨ limit ≤ |vol4 x y z v| := by
    unfold High at h
    rw [abs_eq_max_neg,le_max_iff] at h
    rw [abs_eq_max_neg,abs_eq_max_neg,le_max_iff,le_max_iff]
    rcases le_total 0 (det3 x y z) with le|le
    · have p := a le (by omega)
      have q := b le (by omega)
      omega
    · have p := mul_nonpos_of_nonpos_of_nonneg le (show 0 ≤ u.d-w.d by omega)
      have q := mul_nonpos_of_nonpos_of_nonneg le (show 0 ≤ v.d+w.d by omega)
      omega
  rcases strong with k|k
  · exact ⟨u,hu,k⟩
  · exact ⟨v,hv,k⟩

theorem endpoints (hm : m ∈ modes)
    (hy : Admissible m y) (hz : Admissible m z) (hw : Admissible m w) :
    ¬ High (X m) y z w := by
  intro h
  obtain ⟨u,hu,h⟩ := fourth h hw
  obtain ⟨v,hv,h⟩ := fourth h.s34 hz
  obtain ⟨t,ht,h⟩ := fourth h.s23.s34 hy
  exact corners hm hu hv ht h

end Panel25.Box
