import Cover.Deck
import Cover.Bank27
import Cover.Drive
import Global29.Reduce26

/-!
# From arbitrary signs to two registered borders at the Solomon cut

There is only one orientation choice. Neither a comparison of shifted
multiplicities nor membership in a pre-existing archive is assumed.
-/
namespace Upper29.Cover.Ends
open Global29 Exact Matrix

structure Pass : Prop where
  first : Covers 26 bank26
  next : Sprint.Flows fit26 bank27 0 fit26.size
  final : Retain bank27 fit27 27 0 bank27.size

structure Potential (X : Sq 29) : Prop where
  signs : Signs X
  normal : Normal X
  fit : Fits X
  strict : cut < X.det.natAbs

variable {X : Sq 29} {R : FSet}

theorem orientation (s : Signs X) (high : cut < X.det.natAbs) :
    ∃ Y : Sq 29, Y.det.natAbs = X.det.natAbs ∧ Potential Y := by
  obtain ⟨Y,t,eq,n⟩ := normalise (by decide) X s
  rw [← eq] at high
  rcases Global29.orient t with a|b
  · exact ⟨Y,eq,t,n,a,high⟩
  exact ⟨Yᵀ,by rw [det_transpose,eq],trans_sign t,⟨n.2,n.1⟩,b,by rw [det_transpose];exact high⟩

theorem Potential.cand (p : Potential X) : Candidate (gram X) X.det.natAbs := by
  apply candidate p.signs p.normal
  intro e
  have h := p.strict
  simp [e] at h

theorem Potential.high (p : Potential X) : goal < (gram X).det := by
  rw [p.cand.square,goal]
  exact pow_lt_pow_left₀ (by exact_mod_cast p.strict) (by positivity) (by decide)

theorem Pass.twentySix (t : Pass) (p : Potential X) (sz : R.card=26)
    (path : Reach (gram X) goal R) : In fit26 26 (gram X) R :=
  reduce26 p.signs p.cand p.fit (t.first p.cand path sz)

theorem Pass.twentySeven (t : Pass) (p : Potential X) (sz : R.card=27)
    (path : Reach (gram X) goal R) : In fit27 27 (gram X) R := by
  cases path with
  | start => simp at sz
  | grow s j before gr test =>
    rw [Finset.card_insert_of_notMem gr.1] at sz
    have eq : s.card=26 := by omega
    rw [show 29-(insert j s).card=2 by rw [Finset.card_insert_of_notMem gr.1];omega] at test
    exact t.final.full p.cand p.fit
      (t.next.in_layer p.cand (t.twentySix p eq before) gr test)

theorem Pass.reduction (t : Pass) (p : Potential X) :
    ∃ R i j, Maximum (gram X) R ∧ In fit27 27 (gram X) R ∧ Joined (gram X) goal R i j := by
  obtain ⟨s,u,i,j,n⟩ := nested (by decide) p.cand p.high
  have sz : (insert u s).card = 27 := by have := n.pair.size;omega
  exact ⟨_,i,j,n.top,t.twentySeven p sz n.pair.route,n.pair⟩

theorem Pass.inspection (t : Pass) (deck : Deck 0 fit27.size) (p : Potential X) :
    ∃ a ∈ deck.rows, Inspect X a := by
  obtain ⟨R,i,j,mx,mem,pair⟩ := t.reduction p
  exact deck.inspect p.signs p.fit p.cand p.high mx mem pair

def Closed (a : Work) : Prop := ∀ {Y : Sq 29}, Potential Y → Inspect Y a → False

theorem Pass.optimal (t : Pass) (deck : Deck 0 fit27.size)
    (last : ∀ w ∈ deck.rows, Closed w) : Optimal 29 1188957517256767569920 := by
  refine ⟨attained29,?_⟩
  intro X s
  by_contra! high
  obtain ⟨Y,_,p⟩ := orientation s high
  obtain ⟨a,ha,mark⟩ := t.inspection deck p
  exact last a ha p mark

end Upper29.Cover.Ends

