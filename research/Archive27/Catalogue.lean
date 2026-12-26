import Archive27.Witness

/-!
# Using a finite catalogue

This part is independent of the actual checked data modules.  A catalogue
contains the excluded rows and one copy of the surviving Gram matrix at
zero-based position 2761.  The conclusions cover simultaneous relabellings.
-/

namespace Archive27

open Matrix
open Exact (Sq Signs gram)

abbrev Catalogue := List (ℕ × Sq 27)

def makeCatalogue (rows : List Checked) : Catalogue :=
  (rows.map (fun c => (c.val.index,c.val.G))).insertIdx 2761 (2761,winner)

def Realized (G : Sq 27) : Prop := ∃ X : Sq 27, Signs X ∧ gram X = G

def Listed (L : Catalogue) (G : Sq 27) : Prop :=
  ∃ i H, (i,H) ∈ L ∧ ∃ σ : Equiv.Perm (Fin 27), G = H.submatrix σ σ

theorem mem_catalogue {rows : List Checked} (hlen : 2761 ≤ rows.length)
    {i : ℕ} {G : Sq 27} :
    (i,G) ∈ makeCatalogue rows ↔
      (i = 2761 ∧ G = winner) ∨
      ∃ c ∈ rows, c.val.index = i ∧ c.val.G = G := by
  have b : 2761 ≤ (rows.map (fun c => (c.val.index,c.val.G))).length := by
    rwa [List.length_map]
  rw [makeCatalogue,List.mem_insertIdx b,List.mem_map]
  simp only [Prod.mk.injEq]

theorem realize_permuted {G : Sq 27} (σ : Equiv.Perm (Fin 27)) :
    Realized (G.submatrix σ σ) ↔ Realized G := by
  constructor
  · rintro ⟨X,s,hg⟩
    obtain ⟨Y,t,e,_⟩ := permuted s σ.symm
    refine ⟨Y,t,?_⟩
    rw [e,hg]
    ext i j
    simp
  · rintro ⟨X,s,hg⟩
    obtain ⟨Y,t,e,_⟩ := permuted s σ
    exact ⟨Y,t,by rw [e,hg]⟩

theorem unique_catalogue {rows : List Checked} (hlen : 2761 ≤ rows.length)
    {i : ℕ} {G : Sq 27} (hm : (i,G) ∈ makeCatalogue rows) (hg : Realized G) :
    i = 2761 ∧ G = winner := by
  rcases (mem_catalogue hlen).mp hm with h | ⟨c,_,_,e⟩
  · exact h
  · obtain ⟨X,s,hX⟩ := hg
    exact False.elim (c.val.exclude c.property s (hX.trans e.symm))

theorem classify_catalogue {rows : List Checked} (hlen : 2761 ≤ rows.length)
    (avoid : ∀ c ∈ rows, c.val.index ≠ 2761)
    {i : ℕ} {G : Sq 27} (hm : (i,G) ∈ makeCatalogue rows) :
    Realized G ↔ i = 2761 := by
  constructor
  · exact fun h => (unique_catalogue hlen hm h).1
  · rintro rfl
    rcases (mem_catalogue hlen).mp hm with ⟨_,e⟩ | ⟨c,hc,e,_⟩
    · exact ⟨witness,witness_signs,witness_gram.trans e.symm⟩
    · exact False.elim (avoid c hc e)

theorem listed_catalogue {rows : List Checked} (hlen : 2761 ≤ rows.length)
    {X : Sq 27} (s : Signs X) (h : Listed (makeCatalogue rows) (gram X)) :
    X.det.natAbs = 13293406466724593664 ∧
    ∃ σ : Equiv.Perm (Fin 27), gram X = winner.submatrix σ σ := by
  obtain ⟨i,G,hm,σ,e⟩ := h
  have hg : Realized G := (realize_permuted σ).mp ⟨X,s,e⟩
  rw [(unique_catalogue hlen hm hg).2] at e
  obtain ⟨Y,_,hY,hd⟩ := permuted witness_signs σ
  rw [witness_gram] at hY
  exact ⟨(same_det (e.trans hY.symm)).trans (hd.trans witness_det),σ,e⟩

end Archive27
