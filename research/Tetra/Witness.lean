import Tetra.Reverse

/-!
# Both pairs occur

A bit of value one encodes a negative entry. See witnesses.py for the
order-28 Williamson and Paley inputs that give these two sign matrices.
-/
namespace Tetra

def fromMasks (l : List Nat) (i j : Order) : Int :=
  if (l[i.val]?.getD 0 / 2^j.val) % 2 = 0 then 1 else -1

theorem signs (l : List Nat) (i j : Order) :
    fromMasks l i j = 1 ∨ fromMasks l i j = -1 := by
  unfold fromMasks
  split <;> simp

def williamson : Array2 Order := fromMasks
  [450746598,125810102,465267478,500017560,165664603,301706989,502485409,
   248594389,459734976,394885098,383181711,462830779,451474749,262838735,
   256866861,459604991,393345115,525897507,531994124,518988867,526009564,
   264037105,499298934,385751928,394775925,234122606,367812247,249810618,
   62914560]

def paley : Array2 Order := fromMasks
  [500508175,520046721,531234943,58683135,368333817,231991667,432905461,
   249334718,382164334,452063454,434846634,524535480,465422178,262092248,
   234544716,527445476,397916724,367977878,525105746,258446279,383432419,
   262470827,250181429,462577559,459206957,451325785,394914765,393846043,
   62914560]

def firstRows (i : Order) : Slot :=
  let a₁ : List Slot :=
    [.a,.c,.a,.b,.c,.c,.b,.a,.a,.a,.a,.a,.a,.a,.a,.a,.a,.b,.b,.b,.b,.a,.b,.a,.a,.a,.a,.a,.d]
  a₁[i.val]?.getD .e

def secondRows (i : Order) : Slot :=
  let a₂ : List Slot :=
    [.b,.b,.b,.d,.a,.a,.a,.a,.a,.a,.a,.b,.a,.a,.a,.b,.a,.a,.b,.a,.a,.a,.a,.a,.a,.a,.a,.a,.c]
  a₂[i.val]?.getD .e

def columns (j : Order) : Slot := if j.val < 22 then .a else if j.val < 26 then .b else .c

def matchesTest (g : Input) (p : Order → Slot) (X : Array2 Order) : Bool :=
  decide (collect indices p (fun _ => 1) = g.w) &&
  (indices.all fun i =>
    decide (total indices (X i) % 4 = 1) &&
    decide (expanded g p i i = 1) &&
    (indices.all fun j =>
      decide (product indices (X i) (X j) = expanded g p i j + shift i j)))

theorem of_test {g : Input} {p : Order → Slot} {X : Array2 Order}
    (u : matchesTest g p X = true) : Matches indices g p X := by
  simp only [matchesTest,Bool.and_eq_true_iff,decide_eq_true_eq,List.all_eq_true] at u
  have r (i) := u.2 i (List.mem_finRange i)
  exact ⟨u.1,⟨fun i j => (r i).2 j (List.mem_finRange j),fun i => (r i).1.2⟩,fun i => (r i).1.1⟩

set_option maxHeartbeats 30000000
set_option maxRecDepth 10000

theorem williamson_left : Matches indices g10 firstRows williamson := by
  apply of_test
  decide +kernel

theorem williamson_right : Matches indices g24 columns (trans williamson) := by
  apply of_test
  decide +kernel

theorem paley_left : Matches indices g21 secondRows paley := by
  apply of_test
  decide +kernel

theorem paley_right : Matches indices g24 columns (trans paley) := by
  apply of_test
  decide +kernel

def Realized (g h : Input) : Prop :=
  ∃ (X : Array2 Order) (p q : Order → Slot),
    (∀ i j, X i j = 1 ∨ X i j = -1) ∧ Matches indices g p X ∧ Matches indices h q (trans X)

theorem first : Realized g10 g24 :=
  ⟨williamson,firstRows,columns,signs _,williamson_left,williamson_right⟩

theorem second : Realized g21 g24 :=
  ⟨paley,secondRows,columns,signs _,paley_left,paley_right⟩

theorem Realized.symm {g h : Input} (a : Realized g h) : Realized h g := by
  obtain ⟨X,p,q,s,x,y⟩ := a
  exact ⟨trans X,q,p,fun i j => s j i,y,x⟩

theorem exact_pairs {g h : Input} (hg : g ∈ inputs) (hh : h ∈ inputs) :
    Realized g h ↔
      ((g = g10 ∨ g = g21) ∧ h = g24) ∨ ((h = g10 ∨ h = g21) ∧ g = g24) := by
  constructor
  · rintro ⟨_,_,_,s,x,y⟩
    exact order29 hg hh s x y
  rintro (⟨rfl|rfl,rfl⟩ | ⟨rfl|rfl,rfl⟩)
  · exact first
  · exact second
  · exact first.symm
  exact second.symm

#print Matches
#print Gram
#print Realized
#check exact_pairs
#print axioms exact_pairs
end Tetra
