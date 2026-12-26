import Order27.MeanForm

/-! # Discrete penalty for a split block -/
namespace Order27.Forced
open Extensions (Ordinary Counts Denom digits head tail energy occupancy)
variable {L ts : List ℕ} {p g r t : ℕ} {x y : Fin L.sum → ℚ}

def binary : List ℕ → List (List ℕ)
  | [] => [[]]
  | r::L => (binary L).flatMap (fun ts => [0::ts,r::ts])

theorem binary_cons : t::ts ∈ binary (r::L) ↔ (t = 0 ∨ t = r) ∧ ts ∈ binary L := by
  simp only [binary,List.mem_flatMap,List.mem_cons,List.cons.injEq,List.not_mem_nil,or_false]
  constructor
  · rintro ⟨z,h,⟨e,rfl⟩|⟨e,rfl⟩⟩
    · exact ⟨.inl e,h⟩
    · exact ⟨.inr e,h⟩
  · rintro ⟨e|e,h⟩
    · exact ⟨_,h,.inl ⟨e,rfl⟩⟩
    · exact ⟨_,h,.inr ⟨e,rfl⟩⟩

theorem binary_unique (hx : Ordinary x) (hy : Ordinary y)
    (full : digits L x ∈ binary L) (eq : digits L x = digits L y) : x = y := by
  induction L with
  | nil => exact funext (fun i => Fin.elim0 i)
  | cons r L ih =>
    rw [digits,binary_cons] at full
    rw [digits,digits,List.cons.injEq] at eq
    funext i
    obtain ⟨i,rfl⟩ := (divide r L).symm.surjective i
    rcases i with i|i
    · rcases full.1 with e|e
      · exact (Extensions.count_empty hx.head e i).trans
          (Extensions.count_empty hy.head (eq.1.symm.trans e) i).symm
      · exact (Extensions.count_full e i).trans
          (Extensions.count_full (eq.1.symm.trans e) i).symm
    · exact congrFun (ih hx.tail hy.tail full.2 eq.2) i

def gap (L : List ℕ) := if L.all (fun r => decide (3 ≤ r)) then 3 else 2

def Qualifies (g : ℕ) (L : List ℕ) := g = 2 ∨ g = 3 ∧ ∀ r ∈ L, 3 ≤ r

theorem gap_qualifies (L : List ℕ) : Qualifies (gap L) L := by
  unfold gap
  split
  next h => exact .inr ⟨rfl,fun r hr => of_decide_eq_true (List.all_eq_true.mp h r hr)⟩
  next => exact .inl rfl

theorem block_gap (ht : t ≤ r) (nz : t ≠ 0) (part : t ≠ r)
    (large : g = 2 ∨ g = 3 ∧ 3 ≤ r) : g*(6+r) ≤ 16*t*(r-t) := by
  have m : r ≤ t*(r-t)+1 := by
    let u := t-1
    let v := r-t-1
    have a : t = u+1 := by unfold u;omega
    have b : r-t = v+1 := by unfold v;omega
    have eq : t*(r-t)+1 = r + u*v := by
      calc
        _ = (u+1)*(v+1)+1 := by rw [← b,← a]
        _ = u+1+(v+1)+u*v := by ring
        _ = _ := by omega
    omega
  rw [Nat.mul_assoc]
  rcases large with rfl|⟨rfl,hr⟩ <;> omega

theorem energy_step (ht : t ≤ r) (den : 6+r ∣ p) (large : g = 2 ∨ g = 3 ∧ 3 ≤ r) :
    ((t=0 ∨ t=r) ∧ Extensions.cost p r t = 48*Extensions.load p r t) ∨
    48*Extensions.load p r t + g*p ≤ Extensions.cost p r t := by
  have eq : Extensions.cost p r t = 48*Extensions.load p r t + p/(6+r)*(16*t*(r-t)) := by
    rw [Extensions.cost,Extensions.load,show r+3-t=r-t+3 by omega]
    ring
  by_cases empty : t = 0
  · exact .inl ⟨.inl empty,by rw [eq];simp [empty]⟩
  by_cases full : t = r
  · exact .inl ⟨.inr full,by rw [eq];simp [full]⟩
  right
  rw [eq]
  apply Nat.add_le_add_left
  calc
    _ = p/(6+r)*(g*(6+r)) := by rw [Nat.mul_left_comm,Nat.div_mul_cancel den]
    _ ≤ _ := Nat.mul_le_mul_left _ (block_gap ht empty full large)

theorem discrete (counts : Counts L ts) (den : Denom p L) (good : Qualifies g L) :
    (ts ∈ binary L ∧ energy p L ts = 48*occupancy p L ts) ∨
      48*occupancy p L ts + g*p ≤ energy p L ts := by
  induction counts with
  | nil => exact .inl ⟨by simp [binary],rfl⟩
  | @cons r t L ts h _ ih =>
    have first : g=2 ∨ g=3 ∧ 3≤r := good.imp id
      (fun a => ⟨a.1,a.2 r List.mem_cons_self⟩)
    have sub : Qualifies g L := good.imp id
      (fun a => ⟨a.1,fun j hj => a.2 j (List.mem_cons_of_mem _ hj)⟩)
    have top := energy_step h (den r List.mem_cons_self) first
    have rest := ih (fun j hj => den j (List.mem_cons_of_mem _ hj)) sub
    rw [energy,occupancy,Nat.mul_add]
    rcases top with ⟨t0,e⟩|t1 <;> rcases rest with ⟨s,e'⟩|f
    · exact .inl ⟨binary_cons.mpr ⟨t0,s⟩,by omega⟩
    · exact .inr (by omega)
    · exact .inr (by omega)
    · exact .inr (by omega)

theorem robust (x : Fin L.sum → ℚ) :
    (digits L x ∈ binary L ∧ extra L x = 0) ∨ (gap L:ℚ) ≤ extra L x := by
  have hit := discrete (Extensions.digits_valid L x) (Extensions.denom L) (gap_qualifies L)
  rcases hit with ⟨h,e⟩|h
  · left
    refine ⟨h,?_⟩
    rw [extra,massOf,e,Nat.cast_mul,Nat.cast_ofNat,mul_div_assoc,sub_self]
  · right
    rw [extra,massOf,← mul_div_assoc,← sub_div,le_div_iff₀ (pp L),le_sub_iff_add_le,add_comm]
    exact_mod_cast h

theorem extra_nonnegative (x : Fin L.sum → ℚ) : 0 ≤ extra L x := by
  rcases robust x with ⟨_,e⟩|le
  · exact e.ge
  · exact (Nat.cast_nonneg _).trans le

end Order27.Forced
