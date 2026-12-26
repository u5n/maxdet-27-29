import Global27.Place
import Order27.OneException

/-! # Alphabet and exclusion flags at the original cutoff -/
namespace Global27
open Matrix Exact

variable {r d k : ℕ} {G : Sq 27} {s : Set27} {f : Fin r → I} {g : Block} {i j : I}

structure Sparse (G : Sq 27) : Prop where
  letters : ∀ i j, i ≠ j → G i j = -1 ∨ G i j = 3 ∨ G i j = -5 ∨ G i j = 7
  only : ∀ i j k l, exceptional (G i j) = true → exceptional (G k l) = true →
    (i = k ∧ j = l) ∨ (i = l ∧ j = k)

theorem rare (c : Candidate G (2^26*k)) (hk : 198087192576 ≤ k) : Sparse G := by
  have p := Order27.candidate_high c hk
  have odd (a b : I) (e : exceptional (G a b) = true) :
      Order27.Forced.Unusual (Order27.liftQ G) a b := by
    simp only [exceptional,Bool.or_eq_true_iff,beq_iff_eq] at e
    rw [Order27.Forced.Unusual,Order27.liftQ_apply]
    exact_mod_cast e
  have pin (a b : I) (lt : a < b) (e : Order27.Forced.Unusual (Order27.liftQ G) a b) :
      ∀ i j, exceptional (G i j) = true → (i=a ∧ j=b) ∨ (i=b ∧ j=a) := by
    have mem : (a,b) ∈ Order27.exceptional (Order27.liftQ G) :=
      Order27.exceptional_iff.mpr ⟨lt,e⟩
    have sub : Order27.exceptional (Order27.liftQ G) ⊆ {(a,b),(a,b)} := by
      intro u m
      have eq := Finset.card_le_one.mp p.at_most_one _ m _ mem
      simp [eq]
    intro i j h
    exact (Order27.Forced.confined_of_list p sub i j (odd i j h)).elim id id
  constructor
  · intro i j ne
    have e := (Order27.candidate_exceptions c hk).1 i j ne
    tauto
  intro i j a b e z
  rcases lt_trichotomy a b with lt|rfl|gt
  · exact pin a b lt (odd a b z) i j e
  · rw [c.diag] at z
    contradiction
  · have sym : G a b = G b a := congrArg (fun M : Sq 27 => M b a) c.sym
    rw [sym] at z
    exact (pin b a gt (odd b a z) i j e).symm

theorem Place.old (h : Place G s (mat g r) f) (busy : used g r = true) :
    ∃ a ∈ s, ∃ b ∈ s, exceptional (G a b) = true := by
  simp only [used,List.any_eq_true,List.mem_range] at busy
  obtain ⟨a,ha,b,hb,e⟩ := busy
  let x : Fin r := ⟨a,ha⟩
  let y : Fin r := ⟨b,hb.trans ha⟩
  refine ⟨_,h.mem x,_,h.mem y,?_⟩
  rw [h.cell]
  exact e

theorem Place.incident (h : Place G s (mat g r) f) (e : Hot r (column G f j)) :
    ∃ a ∈ s, exceptional (G a j) = true := by
  obtain ⟨a,ha,eq⟩ := e
  let x : Fin r := ⟨a,ha⟩
  refine ⟨_,h.mem x,?_⟩
  rw [←column_apply G f]
  exact eq

theorem Place.other (h : Place G s (mat g r) f) (fresh : j ∉ s) (a : Fin r) :
    f a ≠ j := fun e => fresh (e ▸ h.mem a)

theorem Place.band (h : Place G s (mat g r) f) (p : Sparse G) (fresh : j ∉ s) :
    Band r (column G f j) := by
  constructor
  · intro i hi
    let a : Fin r := ⟨i,hi⟩
    rw [show column _ _ _ i = _ from column_apply G f j a]
    exact p.letters _ _ (h.other fresh a)
  intro i l lt hr e
  apply Bool.eq_false_iff.mpr
  intro z
  let a : Fin r := ⟨i,lt.trans hr⟩
  let b : Fin r := ⟨l,hr⟩
  rw [show column _ _ _ i = _ from column_apply G f j a] at e
  rw [show column _ _ _ l = _ from column_apply G f j b] at z
  rcases p.only _ _ _ _ e z with ab|aj
  · exact lt.ne (congrArg Fin.val (h.inj ab.1))
  exact h.other fresh _ aj.1

theorem Place.free (h : Place G s (mat g r) f) (p : Sparse G) (fresh : j ∉ s)
    (busy : used g r = true) : ¬Hot r (column G f j) := by
  obtain ⟨a,ha,b,hb,e⟩ := h.old busy
  intro z
  obtain ⟨t,_,et⟩ := h.incident z
  rcases p.only _ _ _ _ e et with bad|bad
  · exact fresh (bad.2 ▸ hb)
  exact fresh (bad.1 ▸ ha)

theorem Place.different (h : Place G s (mat g r) f) (p : Sparse G) (fresh : j ∉ s)
    (ne : i ≠ j) (e : Hot r (column G f i)) : ¬Hot r (column G f j) := by
  obtain ⟨a,ha,ea⟩ := h.incident e
  intro z
  obtain ⟨b,_,eb⟩ := h.incident z
  rcases p.only _ _ _ _ ea eb with bad|bad
  · exact ne bad.2
  exact fresh (bad.1 ▸ ha)

theorem Place.mutual (h : Place G s (mat g r) f) (p : Sparse G) (hi : i ∉ s)
    (hj : j ∉ s) (ne : i ≠ j) {a b : Choice}
    (x : Fits g r (column G f i) (used g r) a)
    (y : Fits g r (column G f j) a.busy b) : G i j ∈ digits b.busy := by
  apply digit_mem (p.letters i j ne)
  intro busy
  apply Bool.eq_false_iff.mpr
  intro z
  have no (k l) (hk : k ∈ s) (e : exceptional (G k l) = true) : False := by
    rcases p.only _ _ _ _ e z with bad|bad
    · exact hi (bad.1 ▸ hk)
    exact hj (bad.1 ▸ hk)
  rcases y.busyOr busy with hit|hit
  · rcases x.busyOr hit with u|u
    · obtain ⟨k,hk,l,_,e⟩ := h.old u
      exact no _ _ hk e
    obtain ⟨k,hk,e⟩ := h.incident u
    exact no _ _ hk e
  obtain ⟨k,hk,e⟩ := h.incident hit
  exact no _ _ hk e

end Global27
