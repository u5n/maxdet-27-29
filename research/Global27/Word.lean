import Global27.Burst

/-! # Packed twin and exceptional-edge checks -/
namespace Global27.Packed.Box
open Archive27 (lane lane_xor)

def partner (p : Box) (j i : ℕ) :=
  let x := p.row j ^^^ p.row i
  x == ((lane 6 x i <<< (6*i)) ^^^ (lane 6 x j <<< (6*j)))

def prior (p : Box) (i : ℕ) :=
  ((List.range i).filter (fun j => p.partner j i)).getLast?

def cap (p : Box) (i w : ℕ) :=
  match p.prior i with
  | none => 39
  | some j => lane p.w w j

def unusual (p : Box) :=
  (List.range p.r).any fun i => (List.range i).any fun j =>
    let t := lane 6 p.small (i*p.r+j)
    t==27 || t==39

variable {p : Box} {i j k x : ℕ}

theorem bump (lim : x < 2^6) (ne : i ≠ k) :
    lane 6 (x <<< (6*i)) k = 0 := by
  rw [Archive27.lane,Nat.shiftLeft_eq]
  rcases lt_or_gt_of_ne ne with lt|gt
  · have m : x*2^(6*i) < 2^(6*k) := by
      have u := Nat.mul_lt_mul_of_pos_right lim (Nat.two_pow_pos (6*i))
      rw [←pow_add] at u
      exact u.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.div_eq_of_lt m,Nat.zero_mod]
  have e : 6*i=6*(i-k)+6*k := by omega
  rw [e,pow_add,←mul_assoc,Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
  exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right
    (Nat.pow_dvd_pow 2 (by omega : 6 ≤ 6*(i-k))) x)

theorem correct_partner (hi : i < p.r) (hj : j < p.r) (ok : p.partner j i=true) :
    interchangeable p.g p.r j i = true := by
  simp only [partner,beq_iff_eq] at ok
  rw [interchangeable,all_true]
  intro k hk
  by_cases ki : i=k
  · simp [ki]
  by_cases kj : j=k
  · simp [kj]
  have a := congrArg (fun u => lane 6 u k) ok
  rw [lane_xor,lane_xor,bump (Archive27.lane_lt _ _ _) ki,
    bump (Archive27.lane_lt _ _ _) kj,Nat.xor_self] at a
  have b : lane 6 (p.row j) k = lane 6 (p.row i) k := by
    have u := congrArg (· ^^^ lane 6 (p.row i) k) a
    rwa [Nat.xor_assoc,Nat.xor_self,Nat.xor_zero,Nat.zero_xor] at u
  rw [p.get hj hk,p.get hi hk,col,col,v,v,b]
  simp

theorem correct_unusual (p : Box) : p.unusual = used p.g p.r := by
  apply Bool.eq_iff_iff.mpr
  simp only [unusual,used,List.any_eq_true,List.mem_range]
  have step (i) (hi : i < p.r) (j) (hj : j < i) :
      (lane 6 p.small (i*p.r+j) == 27 || lane 6 p.small (i*p.r+j) == 39) = true ↔
        exceptional (cell p.g i j) = true := by
    have t := hj.trans hi
    rw [p.get hi t,col,row,v,Archive27.lane_nested t]
    simp only [exceptional,Bool.or_eq_true,beq_iff_eq]
    omega
  constructor
  · rintro ⟨i,hi,j,hj,h⟩
    exact ⟨i,hi,j,hj,(step i hi j hj).mp h⟩
  rintro ⟨i,hi,j,hj,h⟩
  exact ⟨i,hi,j,hj,(step i hi j hj).mpr h⟩

theorem under_cap {y : Vec} (b : Band p.r y) (s : Sorted p.g p.r zero y)
    (hi : i < p.r) : payload y i ≤ p.cap i (p.packed y i) := by
  unfold cap
  cases h : p.prior i with
  | none => exact payload_bound b hi
  | some j =>
    have a : j ∈ (List.range i).filter (fun k => p.partner k i) :=
      List.mem_of_getLast? h
    simp only [List.mem_filter,List.mem_range] at a
    have le := s j i a.1 hi rfl (correct_partner hi (a.1.trans hi) a.2)
    have small (k) (hk : k < i) : payload y k < 2^p.w := by
      have t : (2:ℕ)^6 ≤ 2^p.w := Nat.pow_le_pow_right (by decide) (by unfold w;omega)
      have := payload_bound b (hk.trans hi)
      omega
    change payload y i ≤ lane p.w (p.packed y i) j
    rw [packed,Archive27.lane_spread small a.1]
    unfold payload
    omega

end Global27.Packed.Box
