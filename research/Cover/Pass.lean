import Cover.Prices
import Cover.Nest

/-!
# Completeness of one checked table of profiles
-/
namespace Upper29.Cover.Sprint
open Exact Matrix

variable {g : Raw} {b : Input} {p : Page} {a : Book} {src : Layer}
  {i : ℕ} {G : Sq 29} {s : Set29} {d : ℕ} {u : I}

def prev (b : Input) : ℕ → ℕ
| 0 => 13
| i+1 => digit b i

theorem walk_safe (v : p.Valid g 26 goal) (cap : Page.Cap g b 26)
    (ok : span a p = true) (room : total (p.price b) 26 < 29*p.W-p.floor) :
    finish a p (wide b 26) (sumD b 26) (tag b 26)
      (29*p.W-p.floor-total (p.price b) 26).toNat = true := by
  let budget := 29*p.W-p.floor
  have go (i : ℕ) (hi : i ≤ 26) :
      walk (finish a p) i (wide b i) (sumD b i) (tag b i)
        (budget-total (p.price b) i).toNat (prev b i) (p.lines.drop i) = true := by
    induction i with
    | zero =>
      rw [span,Bool.and_eq_true] at ok
      simpa only [wide,sumD,tag,total,sub_zero,prev,List.drop_zero] using ok.2
    | succ i ih =>
      have old := ih (by omega)
      have lt : i < p.lines.length := by rw [v.rows];omega
      have row : p.row i = p.lines[i] := by rw [Page.row,List.getElem?_eq_getElem lt];rfl
      rw [List.drop_eq_getElem_cons lt,← row,walk] at old
      have bound : digit b i ≤ (if (p.row i).twin then prev b i else 13) := by
        split
        next t =>
          obtain ⟨pos,same⟩ := v.twins ⟨i,hi⟩ t
          change 0 < i at pos
          have step := (cap i hi).2.2 pos same
          have e : prev b i = digit b (i-1) := by cases i with
            | zero => omega
            | succ j => rfl
          rw [e];unfold digit;omega
        exact (digit_spec cap hi).2
      have positive : 0 < unpack (p.row i).bits i := v.main ⟨i,hi⟩
      have pay := cost_eq v cap hi
      have space : total (p.price b) (i+1) < budget := (v.price_le b hi).trans_lt room
      rw [total] at space
      have small : cost (p.row i) b i < (budget-total (p.price b) i).toNat := by omega
      have use := choose_safe old (by omega) bound small
      have change : (budget-total (p.price b) (i+1)).toNat =
          (budget-total (p.price b) i).toNat - cost (p.row i) b i := by rw [total];omega
      rw [change]
      exact use
  have e := go 26 le_rfl
  rw [show p.lines.drop 26 = [] by rw [← v.rows,List.drop_length],walk] at e
  exact e

def Present (a : Book) (z : ℕ) : Prop := ∃ k < a.size, a.get k = z

theorem accepted (alg : p.algebra g 26 goal = true) (run : span a p = true)
    (sy : (g.mat 26)ᵀ = g.mat 26) (pd : 0 < (g.mat 26).det)
    (cap : Page.Cap g b 26)
    (top : Top (g.mat 26) (values b 26))
    (pos : 0 < (border (g.mat 26) (values b 26)).det)
    (big : goal * (g.mat 26).det ^ 2 < (border (g.mat 26) (values b 26)).det ^ 3) :
    Present a (tag b 26) := by
  have v := Page.verified alg
  have eq := v.energy sy pd.ne' (values b 26)
  rw [v.total_price] at eq
  have limit := v.threshold
  rw [← v.det] at limit
  have less := floor_safe pd v.positive pos limit eq big
  have seen := walk_safe v cap run (by omega)
  rw [finish,Bool.or_eq_true,Bool.not_eq_true'] at seen
  rcases seen with no|yes
  · let E := 29*p.W-total (p.price b) 26
    have pe : 0 ≤ E := v.floor_nonneg.trans less.le
    have all : p.probes.all (fun q => check q p.W.toNat E.toNat (wide b 26) (sumD b 26)) =
        true := by
      refine List.all_eq_true.mpr fun q member => check_probe v cap member pe ?_
      obtain ⟨lt,sum,ok⟩ := Probe.dual (v.probes q member)
      let i : Fin 26 := ⟨q.index,lt⟩
      have le := test_deletion sy _ _ i _ (ok i rfl) pd (top i) v.positive eq
      rw [as_sum,← sum] at le
      exact decide_eq_true le
    rw [show (29*p.W-p.floor-total (p.price b) 26).toNat+p.floor.toNat = E.toNat by
      unfold E;have := v.floor_nonneg;omega,all] at no
    contradiction
  rw [Book.hit,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at yes
  exact ⟨_,Nat.mod_lt _ yes.1,yes.2⟩

/-- The explicit matrix attached to a sorted profile, before permutation. -/
def Located (g : Raw) (a : Book) (G : Sq 29) (s : Set29) (u : I) : Prop :=
  ∃ (f : Fin 26 → I) (b : Input), Place G s (g.mat 26) f ∧ Page.Cap g b 26 ∧
    row G f u = values b 26 ∧ Present a (tag b 26)

theorem locate {f : Fin 26 → I} (check : valid a src i g p = true)
    (c : Candidate G d) (placed : Presented G s (src.get i) f)
    (gr : Greedy G s u)
    (big : goal * vol G s ^ 2 < vol G (insert u s) ^ 3) :
    Located g a G s u := by
  simp only [valid,Bool.and_eq_true,beq_iff_eq] at check
  obtain ⟨⟨⟨small,code⟩,algebra⟩,run⟩ := check
  have h := placed.place c small code
  obtain ⟨w,old,b,cap,profile⟩ := h.capped c gr.1
  have grown := old.grow c gr.1
  have top := old.top c gr
  rw [profile] at grown top
  have pos := vol_pos c.pd (insert u s)
  have pd := vol_pos c.pd s
  rw [old.det] at pd
  rw [grown.det] at pos
  rw [old.det,grown.det] at big
  exact ⟨w,b,old,cap,profile,accepted algebra run (h.sym c) pd cap top pos big⟩

end Upper29.Cover.Sprint
