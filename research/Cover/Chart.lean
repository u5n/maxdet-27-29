import Cover.Arrange

/-!
# A common placement and two independently verified addresses
-/
namespace Upper29.Cover.Ends
open Exact Matrix Global29 Sprint

structure Chart (s : Sheet) (G : Sq 29) (R : FSet) (i j : I) where
  w : J → I
  x : Input
  y : Input
  k : ℕ
  l : ℕ
  π : Equiv.Perm J
  place : Place G R (s.g.mat 27) w
  first : Page.Cap s.g x 27
  second : Page.Cap s.g y 27
  descX : Desc s.g x
  descY : Desc s.g y
  align : Align s.g x y π
  rowX : row G w i = values x 27
  rowY : row G w j = values y 27 ∘ π
  leftBound : k < s.reg.size
  rightBound : l < s.reg.size
  wordX : s.reg.word k = tag x 27
  wordY : s.reg.word l = tag y 27
  determinantX : (s.reg.val k:ℤ) = vol G (insert i R)
  determinantY : (s.reg.val l:ℤ) = vol G (insert j R)

variable {s : Sheet} {X : Sq 29} {R : FSet} {i j : I}
    {w : J → I} {b : Input} {d : ℕ}

theorem Certified.word (cert : Certified s) (c : Candidate (gram X) d) (fit : Fits X)
    (place : Place (gram X) R (s.g.mat 27) w) (gr : Greedy (gram X) R i)
    (cap : Page.Cap s.g b 27) (x : row (gram X) w i = values b 27)
    (big : Large s.peak (vol (gram X) R) (vol (gram X) (insert i R))) :
    vol (gram X) (insert i R) ≤ s.peak ∧
      Stored s.reg (tag b 27) (vol (gram X) (insert i R)) := by
  have top := place.top c gr
  have grown := place.grow c gr.1
  rw [x] at top grown
  have pd := vol_pos c.pd R
  rw [place.det] at pd big
  exact record cert.valid cap cert.shape (bound cert.shape fit gr.1 place cap x)
    cert.run (place.sym c) pd top grown.det (vol_pos c.pd _) (cert.accept c place gr.1) big

theorem Certified.chart (cert : Certified s) (c : Candidate (gram X) d) (fit : Fits X)
    (place : Place (gram X) R (s.g.mat 27) w) (left : Greedy (gram X) R i)
    (right : Greedy (gram X) R j)
    (hi : goal * vol (gram X) R < vol (gram X) (insert i R)^2)
    (both : goal * vol (gram X) R <
      vol (gram X) (insert i R) * vol (gram X) (insert j R)) :
    Nonempty (Chart s (gram X) R i j) := by
  obtain ⟨u,old,ordX,rel⟩ := first_order place c i j
  obtain ⟨x,cx,dx,rx⟩ := in_order old c left.1 ordX
  obtain ⟨up,k,hk,wx,ex⟩ := cert.word c fit old left cx rx (.inl hi)
  obtain ⟨ρ,kept,other,ordY⟩ := second_order old c j
  obtain ⟨y,cy,dy,ry⟩ := in_order other c right.1 ordY
  obtain ⟨_,l,hl,wy,ey⟩ := cert.word c fit other right cy ry
    (.inr (both.trans_le (mul_le_mul_of_nonneg_right up (vol_pos c.pd _).le)))
  have rwY : row (gram X) u j = values y 27 ∘ ρ.symm := by
    funext t
    simpa only [row,Function.comp_apply,Equiv.apply_symm_apply] using congrFun ry (ρ.symm t)
  have align : Align s.g x y ρ.symm := by
    refine ⟨fun t => by simpa only [Equiv.apply_symm_apply] using (kept (ρ.symm t)).symm,?_⟩
    intro a b lt same fixed
    have atx (v : J) : gram X (u v) i=1+4*x v := congrFun rx v
    have aty (v : J) : gram X (u v) j=1+4*y (ρ.symm v) := congrFun rwY v
    have le := rel a b lt same (by rw [atx,atx,fixed])
    rw [aty,aty] at le
    omega
  exact ⟨⟨u,x,y,k,l,ρ.symm,old,cx,cy,dx,dy,align,rx,rwY,hk,hl,wx,wy,ex,ey⟩⟩

def Window (s : Sheet) (G : Sq 29) (R : FSet) (i j : I) : Prop :=
  i ≠ j ∧ i ∉ R ∧ j ∉ R ∧ insert i (insert j R) = Finset.univ ∧
  vol G (insert j R) ≤ vol G (insert i R) ∧
  goal * vol G R < vol G (insert i R)*vol G (insert j R) ∧
  vol G R * G.det = vol G (insert i R)*vol G (insert j R)-mixed G R i j^2 ∧
  Nonempty (Chart s G R i j)

theorem Certified.either (cert : Certified s) (c : Candidate (gram X) d) (fit : Fits X)
    (place : Place (gram X) R (s.g.mat 27) w) (pair : Joined (gram X) goal R i j) :
    Window s (gram X) R i j ∨ Window s (gram X) R j i := by
  have hi := pair.large
  rcases le_total (vol (gram X) (insert j R)) (vol (gram X) (insert i R)) with h|h
  · rw [max_eq_left h] at hi
    exact Or.inl ⟨pair.different,pair.left.1,pair.right.1,pair.complete,h,pair.pair,
      pair.identity,cert.chart c fit place pair.left pair.right hi pair.pair⟩
  rw [max_eq_right h] at hi
  have both := pair.pair
  rw [mul_comm (vol (gram X) (insert i R))] at both
  have z : mixed (gram X) R i j=mixed (gram X) R j i := by
    unfold mixed fringe
    rw [← Matrix.det_transpose,transpose_submatrix,c.sym]
  refine Or.inr ⟨pair.different.symm,pair.right.1,pair.left.1,?_,h,both,?_,
    cert.chart c fit place pair.right pair.left hi both⟩
  · rw [Finset.insert_comm,pair.complete]
  rw [pair.identity,z,mul_comm (vol (gram X) (insert i R))]

end Upper29.Cover.Ends
