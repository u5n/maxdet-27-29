import Cover.Pass

/-!
# Recover a placed 27-point core from the two finite indices

The first index chooses the old matrix. The second chooses a packed
border word. Every coordinate of the word is decoded with an ordinary
base-sixteen division, independently of the hash table used to find it.
-/
namespace Upper29.Cover.Sprint
open Exact Matrix

variable {g : Raw} {b : Input} {a : Book} {p : Page} {src dst : Layer}
    {i j k r d : ℕ} {G : Sq 29} {s : Set29} {u : I} {z : ℤ}

theorem digit_at (h : Page.Cap g b 26) (hi : i < r) (hr : r ≤ 26) :
    (tag b r / 16^(r-1-i))%16 = digit b i := by
  induction r with
  | zero => omega
  | succ r ih =>
    have eq : tag b (r+1) = tag b r*16 + digit b r := by
      rw [tag,Nat.shiftLeft_eq]
    rw [eq,Nat.add_sub_cancel]
    have lt := (digit_spec h hr).2
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with same|lt'
    · rw [same,Nat.sub_self,pow_zero,Nat.div_one,mul_comm,Nat.mul_add_mod,
        Nat.mod_eq_of_lt (by omega)]
    rw [show r-i = r-1-i+1 by omega,pow_succ,mul_comm (16^_),← Nat.div_div_eq_div_mul,
      add_comm,Nat.add_mul_div_right _ _ (by decide),Nat.div_eq_of_lt (show digit b r < 16 by omega),zero_add]
    exact ih lt' (by omega)

def decode (word : ℕ) (i : ℕ) : ℤ :=
  ((word / 16^(25-i)%16:ℕ) : ℤ) - 7

theorem decode_ok (h : Page.Cap g b 26) : values (decode (tag b 26)) 26 = values b 26 := by
  funext i
  have eq : decode (tag b 26) i = b i := by
    unfold decode
    rw [digit_at h (r:=26) i.isLt le_rfl,(digit_spec h i.isLt).1,add_sub_cancel_right]
  unfold values
  rw [eq]

structure Entry where
  raw : Raw
  words : Book

def Entry.matrix (e : Entry) (k : ℕ) :=
  border (e.raw.mat 26) (values (decode (e.words.get k)) 26)

def Entry.Realized (e : Entry) (G : Sq 29) (s : Set29) (u : I) (k : ℕ) : Prop :=
  ∃ f : Fin 26 → I, Place G s (e.raw.mat 26) f ∧
    Place G (insert u s) (e.matrix k) (spread f u)

def Ready (z : ℤ) (e : Entry) : Prop :=
  ∀ {G : Sq 29} {s : Set29} {d : ℕ} {u : I} {f : Fin 26 → I},
    Candidate G d → Presented G s z f → Greedy G s u →
    goal * vol G s ^ 2 < vol G (insert u s) ^ 3 →
    ∃ k < e.words.size, e.Realized G s u k

theorem ready (check : valid a src i g p = true) (eq : src.get i = z) :
    Ready z ⟨g,a⟩ := by
  subst z
  intro G s d u f c pose gr test
  obtain ⟨w,b,old,cap,profile,k,idx,word⟩ := locate check c pose gr test
  refine ⟨k,idx,w,old,?_⟩
  have grown := old.grow c gr.1
  rw [profile] at grown
  change Place G (insert u s) (border (g.mat 26) (values (decode (a.get k)) 26)) (spread w u)
  rw [word,decode_ok cap]
  exact grown

inductive Ledger
| one (e : Entry)
| pair (middle : ℕ) (lo hi : Ledger)

def Ledger.find : Ledger → ℕ → Entry
| .one e, _ => e
| .pair m a b, k => if k < m then a.find k else b.find k

def Checked (src : Layer) (t : Ledger) (i j : ℕ) : Prop :=
  ∀ k, i ≤ k → k < j → Ready (src.get k) (t.find k)

variable {t t' : Ledger} {e : Entry}

theorem Checked.one (h : Ready (src.get i) e) : Checked src (.one e) i (i+1) := by
  intro k hk lt
  rw [show k=i by omega,Ledger.find]
  exact h

theorem Checked.merge (x : Checked src t i j) (y : Checked src t' j k) :
    Checked src (.pair j t t') i k := by
  intro l lo hi
  rw [Ledger.find]
  split
  next b => exact x _ lo b
  next b => exact y _ (by omega) hi

theorem Checked.locate (h : Checked src t 0 src.size)
    (c : Candidate G d) (placed : In src 26 G s)
    (gr : Greedy G s u) (test : goal * vol G s ^ 2 < vol G (insert u s) ^ 3) :
    ∃ i < src.size, ∃ k < (t.find i).words.size, (t.find i).Realized G s u k := by
  obtain ⟨j,lt,f,pres⟩ := placed
  exact ⟨j,lt,h j (Nat.zero_le _) lt c pres gr test⟩

end Upper29.Cover.Sprint
