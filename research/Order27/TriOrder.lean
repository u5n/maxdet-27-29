import Order27.TriTest
import Mathlib.Tactic.FinCases

/-! # Reordering the three vertices before the search

The enumeration order is arbitrary and can contain repeated columns.
Three indices are placed in weakly increasing order of their positions
in this list. Equal columns can always be taken from the same position.
-/
namespace Order27.Tri

def Lead (H : List Column) (x y : Column) :=
  ∃ A S, H = A ++ x::S ∧ y ∈ x::S

def Ordered (H : List Column) (x y u : Column) :=
  ∃ A S B T, H = A ++ x::S ∧ x::S = B ++ y::T ∧ u ∈ y::T

variable {H : List Column} {x y u : Column}

theorem lead (a : x ∈ H) (b : y ∈ H) : Lead H x y ∨ Lead H y x := by
  induction H with
  | nil => simp at a
  | cons v H ih =>
    rcases List.mem_cons.mp a with rfl|a
    · exact .inl ⟨[],H,rfl,b⟩
    rcases List.mem_cons.mp b with rfl|b
    · exact .inr ⟨[],H,rfl,a⟩
    rcases ih a b with ⟨A,S,h,m⟩|⟨A,S,h,m⟩
    · exact .inl ⟨v::A,S,congrArg (v::·) h,m⟩
    · exact .inr ⟨v::A,S,congrArg (v::·) h,m⟩

theorem head_first (a : y ∈ x::H) (b : u ∈ x::H) :
    Ordered (x::H) x y u ∨ Ordered (x::H) x u y := by
  rcases lead a b with ⟨A,S,h,m⟩|⟨A,S,h,m⟩
  · exact .inl ⟨[],H,A,S,rfl,h,m⟩
  · exact .inr ⟨[],H,A,S,rfl,h,m⟩

theorem Ordered.push (v : Column) (a : Ordered H x y u) : Ordered (v::H) x y u := by
  obtain ⟨A,S,B,T,h,k,m⟩ := a
  exact ⟨v::A,S,B,T,congrArg (v::·) h,k,m⟩

theorem arrange (a : x ∈ H) (b : y ∈ H) (c : u ∈ H) :
    Ordered H x y u ∨ Ordered H x u y ∨ Ordered H y x u ∨ Ordered H y u x ∨
    Ordered H u x y ∨ Ordered H u y x := by
  induction H with
  | nil => simp at a
  | cons v H ih =>
    have ax := a
    have by' := b
    rcases List.mem_cons.mp ax with rfl|ax
    · rcases head_first b c with l|r
      · exact .inl l
      · exact .inr (.inl r)
    rcases List.mem_cons.mp by' with rfl|by'
    · rcases head_first a c with l|r
      · exact .inr (.inr (.inl l))
      · exact .inr (.inr (.inr (.inl r)))
    rcases List.mem_cons.mp c with rfl|cu
    · exact .inr (.inr (.inr (.inr (head_first a b))))
    rcases ih ax by' cu with l|l|l|l|l|l
    · exact .inl (l.push v)
    · exact .inr (.inl (l.push v))
    · exact .inr (.inr (.inl (l.push v)))
    · exact .inr (.inr (.inr (.inl (l.push v))))
    · exact .inr (.inr (.inr (.inr (.inl (l.push v)))))
    · exact .inr (.inr (.inr (.inr (.inr (l.push v)))))

theorem after_sound {f : Column → List Column → Bool} (h : after H f = true)
    {A S : List Column} (eq : H = A ++ x::S) : f x (x::S) = true := by
  subst H
  induction A with
  | nil =>
    rw [List.nil_append,after,Bool.and_eq_true] at h
    exact h.1
  | cons y A ih =>
    rw [List.cons_append,after,Bool.and_eq_true] at h
    exact ih h.2

end Order27.Tri
