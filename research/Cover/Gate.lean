import Cover.SmallEnd
import Cover.OddCheck
import Cover.Odd.Mixed

/-!
# The terminal list and the meaning of its determinant label

A label k = 0 imposes no determinant equality. A positive label
requires the sign determinant magnitude to be exactly 2^28 k.
The orientation hypothesis enters only through the punctured records.
-/
namespace Upper29.Cover.OddLift
open Exact Matrix Global29

abbrev Tag := ℕ × ℤ × Sq 29

def pick (j : ℕ) : ℕ × Sq 29 :=
  Archive29.combined.get ⟨j%1994, by rw [Archive29.combined_length];exact Nat.mod_lt _ (by decide)⟩

noncomputable def freeList (B : List Archive29.Checked) (old : List ℕ) :=
  B.map (fun a => (a.val.index,a.val.G)) ++ old.map pick ++
    inequalities.map (fun a => (a.index,a.G)) ++
    compact.map (fun a => (a.number,a.mat)) ++ holes.map (fun a => (a.number,a.mat))

noncomputable def list (W : List Trial) (B : List Archive29.Checked) (old : List ℕ) : List Tag :=
  W.map Trial.item ++ (freeList B old).map fun r => (r.1,0,r.2)

def InList (L : List Tag) (G : Sq 29) (d : ℕ) :=
  ∃ (e : Equiv.Perm I) (i : ℕ) (k : ℤ), (i,k,G.submatrix e e) ∈ L ∧
    (k = 0 ∨ (d:ℤ) = 2^28*k)

def Rejects (L : List Tag) :=
  ∀ {X : Sq 29}, Signs X → Normal X → Fits X → cut < X.det.natAbs →
    ¬ InList L (gram X) X.det.natAbs

variable {W : List Trial} {B : List Archive29.Checked} {old : List ℕ}
    {X : Sq 29} {e : Equiv.Perm I} {i : ℕ} {k : ℤ}

theorem free_bad (s : Signs X) (n : Normal X) (fit : Fits X) (hi : cut < X.det.natAbs) :
    (i,(gram X).submatrix e e) ∉ freeList B old := by
  intro h
  let Y := X.submatrix e (Equiv.refl _)
  have g : gram Y = (gram X).submatrix e e := (reorder X e (Equiv.refl _)).1
  have sy : Signs Y := fun i j => s _ _
  simp only [freeList,List.mem_append,List.mem_map,Prod.mk.injEq] at h
  rcases h with (((⟨a,_,_,eq⟩|⟨j,_,x⟩)|⟨a,ha,_,eq⟩)|⟨a,_,_,eq⟩)|⟨a,ha,_,eq⟩
  · exact a.val.exclude a.property sy (g.trans eq.symm)
  · have mem : pick j ∈ Archive29.combined := List.get_mem _ _
    rw [x] at mem
    exact Archive29.combined_refuted mem sy g
  · exact a.inequality_excludes (List.all_eq_true.mp inequalities_ok _ ha) sy (g.trans eq.symm)
  · exact a.reject s n hi eq.symm
  exact a.reject (List.all_eq_true.mp holes_ok _ ha) fit eq.symm

theorem labelled_bad (h : W.all Trial.test = true) (s : Signs X)
    (mem : (i,k,(gram X).submatrix e e) ∈ W.map Trial.item)
    (label : k=0 ∨ (X.det.natAbs:ℤ) = 2^28*k) : False := by
  obtain ⟨t,ht,eq⟩ := List.mem_map.mp mem
  have test := List.all_eq_true.mp h _ ht
  simp only [Trial.item,Prod.mk.injEq] at eq
  have pos : 0 < t.k := by
    simp only [Trial.test,Bool.and_eq_true,decide_eq_true_eq] at test
    exact test.1.1.1
  have label := label.resolve_left (by rw [← eq.2.1];exact pos.ne')
  let Y := X.submatrix e (Equiv.refl _)
  have g := reorder X e (Equiv.refl _)
  have hy : |Y.det| = 2^28*t.k := by
    rw [← Int.natCast_natAbs,show Y.det.natAbs=X.det.natAbs from g.2.2,label,eq.2.1]
  exact Trial.reject test (show Signs Y from fun i j => s _ _) hy (g.1.trans eq.2.2.symm)

theorem rejects_all (h : W.all Trial.test = true) : Rejects (list W B old) := by
  rintro X s n fit hi ⟨e,i,k,mem,l⟩
  rcases List.mem_append.mp mem with trial|free
  · exact labelled_bad h s trial l
  obtain ⟨⟨j,G⟩,p,eq⟩ := List.mem_map.mp free
  simp only [Prod.mk.injEq] at eq
  rw [eq.1,eq.2.2] at p
  exact free_bad s n fit hi p

theorem length (W : List Trial) (B : List Archive29.Checked) (old : List ℕ) :
    (list W B old).length = W.length + B.length + old.length + 22 := by
  simp only [list,freeList,List.length_map,List.length_append,
    show inequalities.length=8 by rfl,show compact.length=3 by rfl,show holes.length=11 by rfl]
  omega

end Upper29.Cover.OddLift
