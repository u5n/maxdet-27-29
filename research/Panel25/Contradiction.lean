import Panel25.FirstRow

/-!
# The projected determinant cannot reach the record

All row and column operations here act on the four-dimensional
coordinates. In particular the other three rows retain their actual
coefficients until the final endpoint reduction.
-/
namespace Panel25
open Exact Matrix Panel26
variable {X : Sq 29} {T : SetN 29} {j l : I} {p q r x y v w : Row}

structure Large (X : Sq 29) (T : SetN 29) (j : I) (p q r x y v w : Row) : Prop where
  h : Full X T j
  f : Finish X T j p q r
  tx : Tail X T x
  ty : Tail X T y
  tv : Tail X T v
  tw : Tail X T w
  high : High (proj X T j p q r x) (proj X T j p q r y) (proj X T j p q r v) (proj X T j p q r w)
  big : 39326 < (proj X T j p q r x).N

namespace Large
variable (t : Large X T j p q r x y v w)
include t

theorem exchange : Large X T j q p r x y v w :=
  ⟨t.h,t.f.exchange,t.tx,t.ty,t.tv,t.tw,t.high.exchange,
    (show 39326 < (proj X T j p q r x).exchange.N by rw [V.exchange_N];exact t.big)⟩

theorem swap : Large X T j p r q x y v w :=
  ⟨t.h,t.f.swap,t.tx,t.ty,t.tv,t.tw,t.high.swap,
    (show 39326 < (proj X T j p q r x).swap.N by rw [V.swap_N];exact t.big)⟩

theorem flip : Large X T j (-p) q r x y v w := by
  refine ⟨t.h,t.f.neg,t.tx,t.ty,t.tv,t.tw,?_,?_⟩
  · rw [t.f.flip t.tx.signed,t.f.flip t.ty.signed,t.f.flip t.tv.signed,t.f.flip t.tw.signed]
    exact t.high.flip
  rw [t.f.flip t.tx.signed,V.flip_N]
  exact t.big

theorem neg : Large X T j p q r (-x) y v w := by
  refine ⟨t.h,t.f,t.tx.neg,t.ty,t.tv,t.tw,?_,?_⟩
  · rw [t.f.neg_proj t.h t.tx.signed]
    exact t.high.neg
  rw [t.f.neg_proj t.h t.tx.signed,V.neg_N]
  exact t.big

theorem final_step (sx : x j = -1) (a : coeff p x = 13)
    (u : Flip j l p x) (ql : q l = p l) (rl : r l = p l) : False := by
  have g : Aligned X T j p q r l := ⟨t.h,t.f,u.fresh,ql,rl⟩
  have h := t.high
  rw [g.canonical t.tx u sx a] at h
  exact Box.endpoints (g.mode t.tx u sx a t.big) (g.valid t.ty) (g.valid t.tv) (g.valid t.tw) h

theorem second (sx : x j = -1) (a : coeff p x = 13)
    (u : Flip j l p x) (ql : q l = p l) : False := by
  by_cases e : r l = p l
  · exact t.final_step sx a u ql e
  have d : (-r) l = p l := by
    simp only [Pi.neg_apply]
    rcases t.f.sr l u.fresh with k|k <;> rcases t.f.sp l u.fresh with s|s <;> omega
  exact t.swap.exchange.flip.exchange.swap.final_step sx a u ql d

theorem first (sx : x j = -1) (a : coeff p x = 13) : False := by
  obtain ⟨l,u⟩ := t.f.ap.flip t.tx.signed a
  by_cases e : q l = p l
  · exact t.second sx a u e
  have d : (-q) l = p l := by
    simp only [Pi.neg_apply]
    rcases t.f.sq l u.fresh with k|k <;> rcases t.f.sp l u.fresh with s|s <;> omega
  exact t.exchange.flip.exchange.second sx a u d

theorem oriented (sx : x j = -1) (a : (coeff p x).natAbs = 13) : False := by
  by_cases e : coeff p x = 13
  · exact t.first sx e
  exact t.flip.first sx (by rw [t.f.ap.neg_left t.tx.signed];omega)

theorem normal (sx : x j = -1) : False := by
  rcases t.f.near t.h t.tx t.big with a|a|a
  · exact t.oriented sx a
  · exact t.exchange.oriented sx a
  · exact t.swap.exchange.oriented sx a

theorem impossible : False := by
  rcases t.tx.signed j with a|a
  · exact t.neg.normal (by simp [a])
  exact t.normal a

end Large

theorem no_large (h : Full X T j) (f : Finish X T j p q r)
    (tx : Tail X T x) (ty : Tail X T y) (tv : Tail X T v) (tw : Tail X T w) :
    ¬ High (proj X T j p q r x) (proj X T j p q r y) (proj X T j p q r v) (proj X T j p q r w) := by
  intro e
  rcases e.first with a|a|a|a
  · exact (Large.mk h f tx ty tv tw e a).impossible
  · exact (Large.mk h f ty tx tv tw e.s12 a).impossible
  · exact (Large.mk h f tv tx ty tw e.s23.s12 a).impossible
  · exact (Large.mk h f tw tx ty tv e.s34.s23.s12 a).impossible

end Panel25
