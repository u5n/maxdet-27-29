import Cover.Packed

/-!
# Correctness of the natural-number scan

The root of the signed affine form splits each interval of allowed
digits into two rays. Their squared costs increase monotonically, so
the first non-positive remainder closes one whole ray.
-/
namespace Upper29.Cover.Sprint

variable {f : ℕ → ℕ → Bool} {n j d c m v y t L H hi : ℕ} {up : Bool}

def place (up : Bool) (d j : ℕ) := if up then d+j else d-j

theorem ray_safe (ok : ray f up c v m d y n = true)
    (small : j < n) (room : c*(y+j*m)^2 < v) :
    f (place up d j) (v-c*(y+j*m)^2) = true := by
  induction n generalizing d j y with
  | zero => omega
  | succ n ih =>
    have before : 0 < v - c*(y*y) := by
      apply Nat.sub_pos_of_lt
      rw [← sq]
      exact lt_of_le_of_lt (Nat.mul_le_mul_left c
        (Nat.pow_le_pow_left (Nat.le_add_right _ (j*m)) 2)) room
    rw [ray,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at ok
    obtain ⟨current,later⟩ := ok.resolve_left (by omega)
    cases j with
    | zero => simpa [place,sq] using current
    | succ j =>
      have here : y+(j+1)*m = y+m+j*m := by ring
      have eq : place up d (j+1) = place up (if up then d+1 else d-1) j := by
        cases up <;> simp [place] <;> omega
      rw [here] at room
      rw [here,eq]
      exact ih later (by omega) room

theorem diff_sq (x y : ℕ) :
    ((diff x y : ℕ) : ℤ)^2 = ((x:ℤ)-y)^2 := by
  unfold diff
  rcases le_total x y with z|z
  · rw [Nat.sub_eq_zero_of_le z,zero_add,Nat.cast_sub z]
    ring
  rw [Nat.sub_eq_zero_of_le z,add_zero,Nat.cast_sub z]

theorem choose_safe (ok : choose f c v m hi L H = true)
    (pos : 0 < m) (bound : t ≤ hi)
    (room : c*(diff (L+t*m) H)^2 < v) :
    f t (v-c*(diff (L+t*m) H)^2) = true := by
  let k := min hi ((H-L)/m)
  have balance : k*m ≤ H-L := (Nat.mul_le_mul_right _ (min_le_right _ _)).trans
    (Nat.div_mul_le_self _ _)
  rw [choose,Bool.and_eq_true] at ok
  rcases le_or_gt t k with low|high
  · have eq : diff (L+t*m) H = diff (L+k*m) H + (k-t)*m := by
      rw [Nat.sub_mul]
      unfold diff
      have a := Nat.mul_le_mul_right m low
      by_cases b : L ≤ H
      · omega
      have z : k*m = 0 := by omega
      omega
    have h := ray_safe ok.1 (j:=k-t) (by change k-t < k+1;omega)
      (by rw [eq] at room;exact room)
    have e : place false k (k-t) = t := by unfold place;simp;omega
    rw [eq]
    change f (place false k (k-t)) _ = true at h
    rw [e] at h
    exact h
  have kmin : k = (H-L)/m := min_eq_right (by
    have u : min hi ((H-L)/m) < hi := high.trans_le bound
    omega)
  have big : H-L < (k+1)*m := by
    rw [kmin];exact Nat.lt_mul_div_succ _ pos |>.trans_eq (by ring)
  have eq : diff (L+t*m) H = L+(k+1)*m-H+(t-(k+1))*m := by
    rw [Nat.sub_mul]
    have z : (k+1)*m ≤ t*m := Nat.mul_le_mul_right m high
    unfold diff
    omega
  have h := ray_safe ok.2 (j:=t-(k+1)) (by change t-(k+1)<hi-k;omega)
    (by rw [eq] at room;exact room)
  have e : place true (k+1) (t-(k+1)) = t := by unfold place;simp;omega
  rw [eq]
  change f (place true (k+1) (t-(k+1))) _ = true at h
  rw [e] at h
  exact h

end Upper29.Cover.Sprint
