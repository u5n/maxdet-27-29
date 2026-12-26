import Cover.Coarse
import Cover.Trim

/-!
# End-to-end Boolean sufficient condition for eliminating a core

A task can be checked in one invocation of warrant, or in disjoint
intervals of high addresses. Each address checks its inclusive span,
including every tie. The theorem consumes the real placement and all
three necessary arithmetic conditions supplied by a volume window.
-/
namespace Upper29.Cover.Ends.Fast
open Matrix Exact Sprint

variable {s : Sheet} {a : Trim} {k l m h : ℕ} {pool : List Raw}
    {X : Sq 29} {R : Set29} {i j : I} {z : Band} {list : List Band}

set_option maxHeartbeats 750000 in
theorem Band.reject (auth : Cleared pool) (ord : sorted s.reg = true)
    (p : Potential X) (e : (s.page.D.toNat:ℤ) = vol (gram X) R)
    (win : Window s (gram X) R i j) (ch : Chart s (gram X) R i j)
    (ok : z.check pool s ch.k = true) : False := by
  simp only [Band.check,Bool.and_eq_true,inspect_eq,beq_iff_eq] at ok
  obtain ⟨⟨row,masks⟩,all⟩ := ok
  simp only [Bar.ok,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at row
  obtain ⟨⟨⟨⟨start,before⟩,after⟩,guard⟩,scan⟩ := row
  obtain ⟨le,lt⟩ := ch.order win e
  have lo : z.bar.start ≤ ch.l := by
    by_contra! no
    have h0 := before.resolve_left (by omega)
    have lim : z.bar.start-1 < s.reg.size := by have := ch.leftBound;omega
    exact h0.not_ge ((sorted_mono ord (show ch.l ≤ z.bar.start-1 by omega) lim).trans le)
  have hi : ch.l < z.bar.start+z.bar.count := by
    by_contra! no
    have h1 := after.resolve_left (by have := ch.rightBound;omega)
    have le' := sorted_mono ord no ch.rightBound
    exact lt.not_ge ((Nat.mul_le_mul_left _ le').trans h1)
  have flag := (Bool.or_eq_true_iff.mp (Bar.scan_hits scan lo hi)).resolve_right
    (ch.must p.cand win p.high (sign_factor p.signs) guard e)
  rw [masks] at flag
  obtain ⟨answers,mem⟩ := flagged flag
  have pass := List.all_eq_true.mp all (ch.l,answers) mem
  exact ch.at_callback (a:=z.bar) (visit:=tickets pool answers) p win e guard pass
    (tickets_valid auth answers)

def Eliminated (s : Sheet) (l h : ℕ) : Prop :=
  sorted s.reg = true →
  ∀ {X : Sq 29} {R : Set29} {i j : I},
    Potential X → (s.page.D.toNat:ℤ) = vol (gram X) R →
    Window s (gram X) R i j → ∀ ch : Chart s (gram X) R i j, l ≤ ch.k → ch.k<h → False

theorem Eliminated.merge (left : Eliminated s l m) (right : Eliminated s m h) :
    Eliminated s l h := by
  intro ord X R i j p e win ch lo hi
  rcases lt_or_ge ch.k m with a|a
  · exact left ord p e win ch lo a
  exact right ord p e win ch a hi

theorem interval (auth : Cleared pool) (ok : bands pool s l list = true) :
    Eliminated s l (l+list.length) := by
  induction list generalizing l with
  | nil =>
    intro ord X R i j p e win ch lo hi
    simp at hi
    omega
  | cons a u ih =>
    obtain ⟨row,tail⟩ := Bool.and_eq_true_iff.mp ok
    intro ord X R i j p e win ch lo hi
    rcases eq_or_lt_of_le lo with rfl|lt
    · exact a.reject auth ord p e win ch row
    apply ih tail ord p e win ch (by omega)
    rw [List.length_cons] at hi
    omega

theorem blocked (trim : a.ok s = true) (en : bounds (a.next s) h = true)
    (done : Eliminated (a.next s) 0 h) : Closed (k,s) := by
  rintro X p ⟨cert,R,i,j,_,win⟩
  obtain ⟨e,w⟩ := Trim.window trim p cert win
  obtain ⟨ch⟩ := w.2.2.2.2.2.2.2
  obtain ⟨ord,enough⟩ := Bool.and_eq_true_iff.mp en
  obtain ⟨le,lt⟩ := ch.order w e
  exact done ord p e w ch (Nat.zero_le _) (enough_bound ord enough ch.leftBound
    (lt.trans_le (Nat.mul_le_mul_left _ le)))

theorem warrant_correct (auth : Cleared pool) (ok : warrant pool s a list = true) :
    Closed (k,s) := by
  simp only [warrant,Bool.and_eq_true] at ok
  exact blocked ok.1.1 ok.1.2 (by simpa only [zero_add] using interval auth ok.2)

end Upper29.Cover.Ends.Fast
