import Cover.DriveKernel
import Cover.Ledger

/-!
# Turning a subset of the one-point tables into a new principal layer

The source subset is independent of the assumption used to discover
it. The one-point table is valid for any placement of its full key.
The order of the entries of a Book is the hash slot order.
-/
namespace Upper29.Cover.Sprint

open Exact Matrix

variable {g : Raw} {a : Book} {src dst : Layer} {e : Entry} {x : ℤ}
    {s : Set29} {u : I} {G : Sq 29} {d i j k m n z : ℕ}

theorem readSparse_eq (word n : ℕ) : readSparse word n = sparse (decode word) n := by
  induction n with
  | zero => rfl
  | succ i ih => rw [readSparse,sparse,ih];rfl

def Moves (dst : Layer) (e : Entry) (i n : ℕ) : Prop :=
  ∀ k, i ≤ k → k < i+n → ∀ {G : Sq 29} {d : ℕ} {s : Set29} {u : I},
    Candidate G d → u ∉ s → e.Realized G s u k → In dst 27 G (insert u s)

theorem batch_ok (ok : batch dst g a i n z = true) : Moves dst ⟨g,a⟩ i n := by
  intro k lo hi G d s u c fresh h
  obtain ⟨f,old,new⟩ := h
  have profile : row G f u = values (decode (a.get k)) 26 := funext fun l =>
    new.cell (.inl l) last
  have good := every_iff.mp ok (k-i) (by omega)
  rw [Nat.add_sub_of_le lo,drive,readSparse_eq] at good
  exact move old c fresh profile good

theorem Moves.merge (l : Moves dst e i m) (h : Moves dst e (i+m) n) :
    Moves dst e i (m+n) := by
  intro k lo hi
  rcases lt_or_ge k (i+m) with a|a
  · exact @l k lo a
  exact @h k a (by omega)

def Flows (src dst : Layer) (i j : ℕ) : Prop :=
  ∀ k, i ≤ k → k < j → ∀ {G : Sq 29} {d : ℕ} {s : Set29} {u : I} {f : Fin 26 → I},
    Candidate G d → Presented G s (src.get k) f → Greedy G s u →
    goal * vol G s ^ 2 < vol G (insert u s) ^ 3 → In dst 27 G (insert u s)

theorem Flows.one (ready : Ready (src.get i) e) (step : Moves dst e 0 e.words.size) :
    Flows src dst i (i+1) := by
  intro k lo hi G d s u f c pr gr big
  rw [show k=i by omega] at pr
  obtain ⟨j,lt,hit⟩ := ready c pr gr big
  exact step j (Nat.zero_le _) (by omega) c gr.1 hit

theorem Flows.merge (l : Flows src dst i j) (h : Flows src dst j k) :
    Flows src dst i k := by
  intro a lo hi
  rcases lt_or_ge a j with b|b
  · exact @l a lo b
  exact @h a b hi

theorem Flows.in_layer (flow : Flows src dst 0 src.size)
    (c : Candidate G d) (given : In src 26 G s) (gr : Greedy G s u)
    (big : goal * vol G s ^ 2 < vol G (insert u s)^3) : In dst 27 G (insert u s) := by
  obtain ⟨i,lt,f,pr⟩ := given
  exact flow i (Nat.zero_le _) lt c pr gr big

end Upper29.Cover.Sprint
