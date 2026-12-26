import Cover.TrimKernel
import Cover.Finish

/-!
# Preservation of paired volume windows by checked registry contraction
-/
namespace Upper29.Cover.Ends
open Sprint Matrix Exact

variable {s : Sheet} {a : Trim} {r : Register} {k D : ℕ}
  {R : Set29} {i j : I} {G X : Sq 29} {d : ℕ}

theorem Chart.independent (ch : Chart s G R i j) (c : Candidate G d) :
    Place G R (s.g.mat 27) (ch.w ∘ ch.π.symm) ∧
    row G (ch.w ∘ ch.π.symm) j = values ch.y 27 := by
  refine ⟨ch.place.rename ch.π.symm ?_,?_⟩
  · let v (a b : J) := 1+4*value (s.g.col b) a
    have rep (a b : J) : s.g.mat 27 a b = v a b + if a=b then 28 else 0 := by
      simp only [Raw.mat,Matrix.of_apply,Raw.cell,Fin.val_inj,v]
    have sym (a b : J) : v a b = v b a := by
      have h : s.g.mat 27 a b = s.g.mat 27 b a :=
        congrArg (fun A : Sq 27 => A b a) (ch.place.sym c)
      rw [rep,rep] at h
      by_cases e : a=b
      · rw [e]
      simpa [e,Ne.symm e] using h
    have fixed (a b : J) : v a (ch.π.symm b) = v a b := by
      have col := ch.align.1 (ch.π.symm b)
      rw [Equiv.apply_symm_apply] at col
      unfold v;rw [col]
    intro a b
    rw [rep,rep,fixed,sym,fixed,sym b a]
    simp
  funext k
  simpa only [row,Function.comp_apply,Equiv.apply_symm_apply] using congrFun ch.rowY (ch.π.symm k)

def Trim.Safe (a : Trim) (r : Register) (D k : ℕ) : Prop :=
  a.branch.allow (r.word k) = true ∧
  ∀ m, Global29.Jacobi.drop D (r.val k) m ≠ true

def Trim.Kept (a : Trim) (r : Register) (k : ℕ) : Prop :=
  a.slot k < a.reg.size ∧ a.reg.val (a.slot k) = r.val k ∧
    a.reg.word (a.slot k) = r.word k

theorem Trim.result (h : a.check r D k = true) (safe : a.Safe r D k) :
    r.val k ≤ a.ceiling ∧
      (a.Kept r k ∨ r.val k*a.ceiling ≤ goal.toNat*D) := by
  dsimp only [Trim.check] at h
  split at h
  · rename_i lt
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
    exact ⟨h.2,.inl ⟨lt,h.1⟩⟩
  split at h
  · simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    exact ⟨h.1,.inr h.2⟩
  split at h
  · simp [safe.1] at h
  exact (safe.2 _ h).elim

theorem Chart.transfer (ch : Chart s G R i j)
    (l : a.Kept s.reg ch.k) (r : a.Kept s.reg ch.l) :
    Nonempty (Chart (a.next s) G R i j) := by
  refine ⟨⟨ch.w,ch.x,ch.y,a.slot ch.k,a.slot ch.l,ch.π,ch.place,ch.first,ch.second,
    ch.descX,ch.descY,ch.align,ch.rowX,ch.rowY,l.1,r.1,l.2.2.trans ch.wordX,r.2.2.trans ch.wordY,
    ?_,?_⟩⟩
  · exact (congrArg Nat.cast l.2.1).trans ch.determinantX
  exact (congrArg Nat.cast r.2.1).trans ch.determinantY

theorem Trim.transfer (ok : a.ok s = true)
    (win : Window s G R i j) (e : (s.page.D.toNat:ℤ) = vol G R)
    (ch : Chart s G R i j)
    (sx : a.Safe s.reg s.page.D.toNat ch.k) (sy : a.Safe s.reg s.page.D.toNat ch.l) :
    Window (a.next s) G R i j := by
  have checked := every_iff.mp (Bool.and_eq_true_iff.mp ok).2
  obtain ⟨px,x⟩ := Trim.result (checked ch.k ch.leftBound) sx
  obtain ⟨py,y⟩ := Trim.result (checked ch.l ch.rightBound) sy
  have big := (ch.order win e).2
  have l := x.resolve_right (big.trans_le (Nat.mul_le_mul_left _ py)).not_ge
  rw [mul_comm (s.reg.val ch.k)] at big
  have r := y.resolve_right (big.trans_le (Nat.mul_le_mul_left _ px)).not_ge
  obtain ⟨u,v,w,t,o,b,m,_⟩ := win
  exact ⟨u,v,w,t,o,b,m,ch.transfer l r⟩

theorem Trim.empty (none : a.size=0) (w : Window (a.next s) G R i j) : False := by
  obtain ⟨ch⟩ := w.2.2.2.2.2.2.2
  have h : ch.k<a.size := ch.leftBound
  omega

end Upper29.Cover.Ends
