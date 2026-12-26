import Global29.BranchKernel
import Cover.Fan

/-!
# Counting the selected zero coordinates by bit arithmetic
-/
namespace Global29.Fence
open Upper29 Upper29.Cover Upper29.Cover.Ends Upper29.Cover.Sprint Finset
set_option exponentiation.threshold 3000
set_option maxRecDepth 6000
set_option maxHeartbeats 600000

variable {a : Fence} {g : Raw} {b : Input} {k j w : ℕ}

private theorem low_word (w j : ℕ) : nibble w j = w / 16^j % 16 := by
  rw [nibble,Nat.and_two_pow_sub_one_eq_mod _ 4,Nat.shiftRight_eq_div_pow,pow_mul]
  rfl

private theorem total_lanes (v : ℕ) (n : ℕ) (up : v<R^n) :
    v % (R-1) = (∑ i ∈ range n, v/R^i%R) % (R-1) := by
  induction n generalizing v with
  | zero =>
    simp only [pow_zero] at up
    simp [show v=0 by omega]
  | succ n ih =>
    have pos : 0 < R := by decide
    rw [pow_succ] at up
    have lt : v/R < R^n := (Nat.div_lt_iff_lt_mul pos).mpr up
    rw [Finset.sum_range_succ']
    simp only [pow_succ' R,← Nat.div_div_eq_div_mul,pow_zero,Nat.div_one]
    have e : v=v/R + v%R+(R-1)*(v/R) := by
      have := Nat.mod_add_div v R
      unfold R at *;omega
    conv_lhs => rw [e,Nat.add_mul_mod_self_left]
    rw [Nat.add_mod (v/R),ih _ lt,← Nat.add_mod]

private theorem fan_bound (word : ℕ) : Ends.fan word < R^16 :=
  lt_of_le_of_lt Nat.and_le_right (by decide)

private theorem spread_bound (w : ℕ) : spreadWord w < R^32 := by
  have h := fan_bound w
  have k := fan_bound (w >>> 64)
  change Ends.fan w + (Ends.fan (w >>> 64) <<< 1280) < R^32
  rw [Nat.shiftLeft_eq]
  unfold R at *;omega

private theorem spread_count (w : ℕ) :
    spreadWord w % 1208925819614629174706175 = ∑ i ∈ range 32, nibble w i := by
  have cut := spread_bound w
  have h : (∑ i ∈ range 32, spreadWord w/R^i%R) =
      ∑ i ∈ range 32, nibble w i := by
    refine sum_congr rfl fun i hi => ?_
    rw [spread_lane w (mem_range.mp hi),low_word]
  have up : (∑ i ∈ range 32, nibble w i) ≤ ∑ _i ∈ range 32, 15 :=
    sum_le_sum fun _ _ => Nat.and_le_right
  change spreadWord w % (R-1) = _
  rw [total_lanes _ _ cut,h,Nat.mod_eq_of_lt]
  exact up.trans_lt (by simp [R])

private theorem laneZero {x : ℕ} :
    ((x ||| (x >>> 1) ||| ((x ||| (x >>> 1)) >>> 2)) % 2 = 1) ↔ x%16 ≠ 0 := by
  rw [Nat.shiftRight_or_distrib,Nat.or_mod_two_eq_one,Nat.or_mod_two_eq_one,
    Nat.or_mod_two_eq_one]
  simp only [Nat.shiftRight_eq_div_pow,show 2^1=2 by decide,show 2^2=4 by decide]
  omega

private theorem bit_eq (hj : j<27) (w : ℕ) :
    ((cleared w >>> (4*j)) % 2 = 1) ↔ nibble w j = 7 := by
  let v := w ^^^ 0x777777777777777777777777777
  have known : ∀ j : Fin 27, nibble 0x777777777777777777777777777 j = 7 ∧
      (0x111111111111111111111111111:ℕ) >>> (4*j.val) % 2 = 1 := by decide +kernel
  have hj0 := known ⟨j,hj⟩
  have xor7 : ∀ k : Fin 16, (k.val ^^^ 7)=0 ↔ k.val=7 := by decide +kernel
  have value : (v >>> (4*j))%16 = 0 ↔ nibble w j=7 := by
    change (v >>> (4*j))%2^4 = 0 ↔ _
    unfold v
    rw [← Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_xor_distrib,
      Nat.and_xor_distrib_right]
    change (nibble w j ^^^ nibble 0x777777777777777777777777777 j)=0 ↔ _
    rw [hj0.1]
    exact xor7 ⟨nibble w j, Nat.lt_succ_of_le Nat.and_le_right⟩
  have swap (x a : ℕ) : x >>> a >>> (4*j) = x >>> (4*j) >>> a := by
    rw [← Nat.shiftRight_add,← Nat.shiftRight_add,Nat.add_comm a]
  rw [cleared,Nat.shiftRight_xor_distrib,Nat.xor_mod_two_eq_one]
  rw [Nat.shiftRight_or_distrib,swap,Nat.shiftRight_or_distrib,swap]
  rw [laneZero,hj0.2]
  simp only [ne_eq,iff_true,not_not]
  exact value

def chosen (a : Fence) (b : Input) :=
  ((List.range 27).filter fun i => nibble a.mask (26-i) == 1 && b i == 0).toFinset

theorem chosen_mem {i : ℕ} : i ∈ chosen a b ↔ i ∈ a.items ∧ b i = 0 := by
  simp [chosen,items,and_assoc]

theorem items_lt {i : ℕ} (h : i ∈ a.items) : i<27 :=
  List.mem_range.mp (List.mem_filter.mp h).1

theorem counted (ok : a.check g k = true) (h : Page.Cap g b 27) :
    a.count (tag b 27) = (a.chosen b).card := by
  let z := a.mask &&& cleared (tag b 27)
  have mask := every_iff.mp (Bool.and_eq_true_iff.mp ok).1
  have lane (i : ℕ) : nibble z i =
      nibble a.mask i &&& (cleared (tag b 27) >>> (4*i)) := by
    unfold z
    rw [nibble,Nat.shiftRight_and_distrib,Nat.and_assoc,Nat.and_comm _ 15,← Nat.and_assoc]
    rfl
  have high : ∑ i ∈ range 32, nibble z i = ∑ i ∈ range 27, nibble z i := by
    symm
    refine sum_subset (range_mono (by decide)) fun i hi low => ?_
    have h := of_decide_eq_true (mask i (mem_range.mp hi))
    rw [ite_eq_right (mt mem_range.mpr low)] at h
    rw [lane,Nat.eq_zero_of_le_zero h,Nat.zero_and]
  change spreadWord z % _ = _
  rw [spread_count,high,← Finset.sum_range_reflect]
  have e : ∑ i ∈ range 27, nibble z (27-1-i) =
      ∑ i ∈ range 27, if i ∈ a.chosen b then 1 else 0 := by
    refine sum_congr rfl fun i hi => ?_
    have lt := mem_range.mp hi
    have m := of_decide_eq_true (mask (26-i) (by omega))
    rw [ite_eq_left (show 26-i<27 by omega)] at m
    have digit := bit_eq (show 26-i<27 by omega) (tag b 27)
    rw [Ends.read h (by omega) le_rfl,show 27-1-(26-i)=i by omega] at digit
    have v := (digit_spec h lt).1
    have eq : Sprint.digit b i=7 ↔ b i=0 := by omega
    rw [eq] at digit
    simp only [chosen_mem,items,List.mem_filter,List.mem_range,lt,true_and,beq_iff_eq]
    change nibble z (26-i) = if nibble a.mask (26-i) = 1 ∧ b i = 0 then 1 else 0
    rw [lane]
    rcases (show nibble a.mask (26-i) = 0 ∨ nibble a.mask (26-i) = 1 by omega) with u|u
    · simp [u]
    rw [u,Nat.one_and_eq_mod_two]
    split <;> omega
  rw [e,← sum_filter]
  have sub : a.chosen b ⊆ range 27 :=
    fun _ hi => mem_range.mpr (items_lt (chosen_mem.mp hi).1)
  have y : (range 27).filter (fun i => i ∈ a.chosen b) = a.chosen b := by
    ext i
    simp only [mem_filter,and_iff_right_iff_imp]
    exact fun hi => sub hi
  rw [y]
  simp

#print axioms counted
end Global29.Fence
