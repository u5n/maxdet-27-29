import Global27.Profiles

/-! # A correct filter on profile pairs before multi-set restoration -/
namespace Global27.Spacing
open Exact Matrix

def test (g : Block) (a b : Choice) :=
  let f := setup g 25
  let u := f.image 25 a.x
  scan f.det (a.val*b.val) (cross 25 f.det u b.x (-1)) (period g 25 f.det u)

def compatible (g : Block) (a b : Choice) :=
  if b.val ≤ a.val ∧ cut*(setup g 25).det < a.val*b.val then
    if test g a b then (restore g 25 a b).flatMap (merge g a) else []
  else []

def run (g : Block) (v : Faces) :=
  v.heads.flatMap fun a => v.tails.flatMap (compatible g a)

variable {g : Block} {x : Vec} {v : Faces} {G : Sq 27}
    {d : ℕ} {s : Set27} {i j : I} {a b w : Choice} {f : Fin 25 → I}

theorem permitted (good : Good g 25) (band : Band 25 x)
    (u : Equiv.Perm (Fin 25)) (within : Within g u)
    (order : ∀ k : Fin 25, b.x k = x (u k)) (fit : Fits g 25 x a.busy w)
    (e : w.val=b.val) {t : ℤ} (s : Grid t) (h : possible (result g 25 a w t) = true) :
    test g a b = true := by
  let v := (setup g 25).image 25 a.x
  have yes : (0:ℤ) < (setup g 25).det := by rw [(setup_valid good).det];exact good.pos
  have same : total (fun k => v k*w.x k) 25 = total (fun k => v k*x k) 25 := by
    rw [total_fin,total_fin]
    exact Finset.sum_congr rfl fun k _ => congrArg (v k * ·) (fit.same k k.isLt)
  have exactValue : result g 25 a w t = trial (setup g 25).det (a.val*b.val)
      (cross 25 (setup g 25).det v x t) := by
    rw [trial,cross,←same,←e]
    rfl
  rw [exactValue] at h
  exact tested yes (congruent within order band s _ v) h

theorem captures (ok : Complete g v) (h : Place G s (mat g 25) f)
    (c : Candidate G d) (p : Sparse G) (high : cut < G.det)
    (gi : Greedy G s i) (gj : Greedy G s j) (ne : i ≠ j)
    (full : insert j (insert i s) = Finset.univ)
    (pair : cut * vol G s < vol G (insert i s) * vol G (insert j s))
    (ord : vol G (insert j s) ≤ vol G (insert i s))
    (large : cut * vol G s < vol G (insert i s)^2) : Covers (run g v) G := by
  obtain ⟨f',pos,one,two⟩ := h.sorted c i j
  obtain ⟨a,left,t⟩ := main_profile ok pos c p gi gj ne full one large
  obtain ⟨b,right,u,within,other,vb⟩ := other_profile ok pos c p gi gj ne full pair left t
  have q := within.stock_of (pos.good c) other
  have va := t.val.trans (pos.value_col c gi.1)
  have free : a.busy = true → ¬ Hot 25 (column G f' j) := by
    intro busy
    rcases t.busyOr busy with e|e
    · exact pos.free p gj.1 e
    exact pos.different p gj.1 ne e
  have band := pos.band p gj.1
  obtain ⟨w,rest,fw⟩ := restore_complete q band (two.replace t.same)
    free (vb.trans (pos.value_col c gj.1).symm)
  obtain ⟨⟨_,last⟩,eq⟩ := pos.last_two c gi.1 gj.1 ne full t fw
  have hi : possible (result g 25 a w (G i j)) = true := eq.symm ▸ possible_true c high
  have letter := pos.mutual p gi.1 gj.1 ne t fw
  have eligible : b.val ≤ a.val ∧ cut*(setup g 25).det < a.val*b.val := by
    rw [vb,va,pos.determinant c]
    exact ⟨ord,pair⟩
  have good : test g a b = true := by
    apply permitted (pos.good c) band u within _ fw _ (grid (p.letters i j ne)) hi
    · intro k
      rw [other.same k k.isLt,column_apply,column_apply]
      rfl
    rw [fw.val,pos.value_col c gj.1,vb]
  obtain ⟨v',done⟩ := last.tidy
  refine ⟨tidy (finish g 25 a w (G i j)) 27,?_,done.full⟩
  refine List.mem_flatMap.mpr ⟨a,left,List.mem_flatMap.mpr ⟨b,right,?_⟩⟩
  rw [compatible,ite_eq_left eligible,ite_eq_left good]
  refine List.mem_flatMap.mpr ⟨w,rest,List.mem_filterMap.mpr ⟨G i j,letter,?_⟩⟩
  rw [ite_eq_left hi]

end Global27.Spacing
