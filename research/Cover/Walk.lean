import Cover.Change
import Cover.Maximum

/-!
# Correctness of the links between two exact tables

The one-point energy and all selected deletion inequalities are necessary
conditions. The table lookup below only occurs for a profile that passes
both tests. A proposed address must pass the full relabeling check.
-/
namespace Upper29.Cover
open Matrix Exact
variable {r i d m n : ℕ} {g : Raw} {p : Page} {b : Input} {a : Atlas} {src dst : Layer}
    {G : Sq 29} {s : Set29} {f : Fin r → I} {j : I}

theorem linked (algebra : p.algebra g r goal = true) (link : links dst r g p a = true)
    (sy : (g.mat r)ᵀ = g.mat r) (pd : 0 < (g.mat r).det)
    (cap : Page.Cap g b r)
    (top : Top (g.mat r) (values b r))
    (pos : 0 < (border (g.mat r) (values b r)).det)
    (big : goal * (g.mat r).det^(28-r) < (border (g.mat r) (values b r)).det^(28-r+1)) :
    validate dst r g (sparse b r) (a.code (sparse b r)) = true := by
  have v := Page.verified algebra
  have eq := v.energy sy pd.ne' (values b r)
  rw [v.total_price] at eq
  have limit := v.threshold
  rw [← v.det] at limit
  have less := floor_safe pd v.positive pos limit eq big
  unfold links at link
  have seen := v.traverse cap link (by omega)
  rw [sub_right_comm,finish,sub_add_cancel,Bool.or_eq_true,Bool.not_eq_true'] at seen
  rcases seen with no|yes
  · let E := 29*p.W-total (p.price b) r
    have all : p.probes.all (fun q => q.passes r p.W E (sparse b r)) = true := by
      refine List.all_eq_true.mpr fun q member => ?_
      obtain ⟨lt,sum,ok⟩ := Probe.dual (v.probes q member)
      let k : Fin r := ⟨q.index,lt⟩
      have le := test_deletion sy _ _ k _ (ok k rfl) pd (top k) v.positive eq
      rw [as_sum,← sum] at le
      exact decide_eq_true le
    rw [all] at no
    contradiction
  exact yes

def RowStep (src dst : Layer) (r i : ℕ) : Prop :=
  ∀ {G : Sq 29} {d : ℕ} {s : Set29} {j : I} {f : Fin r → I},
    Candidate G d → Presented G s (src.get i) f → Greedy G s j →
    goal * vol G s ^ (29 - (insert j s).card) <
      vol G (insert j s) ^ (29 - (insert j s).card+1) →
    In dst (r+1) G (insert j s)

theorem step (check : valid src dst r i g p a = true) : RowStep src dst r i := by
  intro G d s j f c placed gr big
  simp only [valid,Bool.and_eq_true,beq_iff_eq] at check
  obtain ⟨⟨⟨small,code⟩,algebra⟩,link⟩ := check
  have h := placed.place c small code
  obtain ⟨w,old,b,cap,roweq⟩ := h.capped c gr.1
  have grown := old.grow c gr.1
  have top := old.top c gr
  rw [roweq] at grown top
  have size : s.card = r := by simpa using h.card
  have count := Finset.card_insert_of_notMem gr.1
  have sub : 29-(insert j s).card = 28-r := by omega
  have pos := vol_pos c.pd (insert j s)
  have pd := vol_pos c.pd s
  rw [old.det] at pd
  rw [grown.det] at pos
  rw [old.det,grown.det,sub] at big
  exact move old c gr.1 roweq (linked algebra link (h.sym c) pd cap top pos big)

def Segment (src dst : Layer) (r i n : ℕ) : Prop :=
  ∀ k, i ≤ k → k < i+n → RowStep src dst r k

theorem Segment.one (h : RowStep src dst r i) : Segment src dst r i 1 := by
  intro k l r
  rwa [show k = i by omega]

theorem Segment.merge (h : Segment src dst r i m) (t : Segment src dst r (i+m) n) :
    Segment src dst r i (m+n) := by
  intro k l u
  rcases lt_or_ge k (i+m) with z|z
  · exact h k l z
  exact t k z (by omega)

def Covers (r : ℕ) (src : Layer) : Prop :=
  ∀ {G : Sq 29} {d : ℕ} {s : Set29}, Candidate G d →
    Reach G goal s → s.card = r → In src r G s

theorem advance (start : Covers r src) (links : Segment src dst r 0 src.size) :
    Covers (r+1) dst := by
  intro G d s c chain size
  cases chain with
  | start => simp at size
  | grow s j before gr test =>
    rw [Finset.card_insert_of_notMem gr.1,Nat.add_right_cancel_iff] at size
    obtain ⟨i,lt,f,present⟩ := start c before size
    exact links i (Nat.zero_le _) (by simpa) c present gr test

theorem Covers.maximum (all : Covers r src) (c : Candidate G d)
    (hi : cut < d) (size : s.card = r) (mx : Maximum G s) :
    In src r G s := by
  have high : goal < G.det := by
    rw [c.square,goal]
    exact pow_lt_pow_left₀ (by exact_mod_cast hi) (by positivity) (by decide)
  exact all c (mx.reach c high) size

end Upper29.Cover
