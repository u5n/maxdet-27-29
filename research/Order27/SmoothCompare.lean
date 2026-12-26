import Order27.BalanceFinal

/-! # Comparing the discrete maximum to the equal-size expression

The continuous expression for seven parts is represented by scaling
all sizes by seven, so the equal parts remain integral. Six residue
classes require a strict comparison. -/
namespace Order27.Balance
open Poly (Line atNat)
variable {h b : ℕ}

def equalIndex (h : ℕ) := index (7*h) (List.replicate 7 (4*h+3))

theorem scale_index (hh : 0 < h) (L : List ℕ) :
    index (7*h) (L.map (7*·)) = index h L := by
  have g : gain (7*h) ∘ (7*·) = gain h := by
    funext r
    simp only [gain,Function.comp_apply,Nat.cast_mul,Nat.cast_ofNat]
    field_simp
  have d : load (7*h) ∘ (7*·) = load h := by
    funext r
    simp only [load,Function.comp_apply,Nat.cast_mul,Nat.cast_ofNat]
    field_simp
  simp only [index,volume,total,List.map_map,g,d]

def sevenfold (f : Line) : Line := (7*f.1,7*f.2)

theorem at_sevenfold (t : ℕ) (L : List Line) :
    (L.map sevenfold).map (atNat t) = (L.map (atNat t)).map (7*·) := by
  have eq : atNat t ∘ sevenfold = (7*·) ∘ atNat t := by
    funext x
    simp only [atNat,sevenfold,Function.comp_apply]
    ring
  rw [List.map_map,List.map_map,eq]

def strictTest (b : ℕ) :=
  Poly.compare (7*b,49) ((family b 7 4).map sevenfold) (List.replicate 7 (4*b+3,28))

set_option maxHeartbeats 10000000 in
theorem strictCert : (List.range 6).all (fun r => strictTest (16+r)) = true := by
  decide +kernel

theorem strictClass (hb : 0 < b) (cert : strictTest b = true) (t : ℕ) :
    let h := b+7*t
    index h (shape (4*h+3) 7) < equalIndex h := by
  let h := b+7*t
  have hh : 0 < h := by unfold h;positivity
  have len : ((family b 7 4).map sevenfold).length =
      (List.replicate 7 ((4*b+3,28):ℕ × ℕ)).length := by
    rw [List.length_map,List.length_replicate,family_length _ _ (by decide) le_rfl]
  have pos : 0 < atNat t (7*b,49) := by simp only [atNat];positivity
  have u := Poly.sound_compare cert len t pos
  have eh : atNat t (7*b,49) = 7*h := by simp only [atNat,h];ring
  have en : atNat t (4*b+3,28) = 4*h+3 := by simp only [atNat,h];ring
  rw [eh,at_sevenfold,scale_index hh,List.map_replicate,en,
    family_value hh (by decide : 0 < 7) 4 t (by unfold h;ring)] at u
  exact u

theorem discrete_le (large : 15 ≤ h) :
    index h (winner h) ≤ equalIndex h ∧ (index h (winner h) = equalIndex h ↔ 7 ∣ 4*h+3) := by
  have hh : 0 < h := by omega
  have n : count h = 7 := by unfold count;split_ifs <;> omega
  rw [winner,n]
  by_cases div : 7 ∣ 4*h+3
  · have e : index h (shape (4*h+3) 7) = equalIndex h := by
      rw [← scale_index hh,shape,Nat.mod_eq_zero_of_dvd div,List.replicate_zero,
        List.nil_append,Nat.sub_zero,List.map_replicate,Nat.mul_div_cancel' div]
      rfl
    exact ⟨e.le,iff_of_true e div⟩
  · let r := (h-16)%7
    let t := (h-16)/7
    have eq : h = 16+r+7*t := by unfold r t;omega
    have cert := List.all_eq_true.mp strictCert r (List.mem_range.mpr (by unfold r;omega))
    have lt := strictClass (by omega : 0 < 16+r) cert t
    have gt : index h (shape (4*h+3) 7) < equalIndex h := by rwa [eq]
    exact ⟨gt.le,iff_of_false gt.ne div⟩

end Order27.Balance
