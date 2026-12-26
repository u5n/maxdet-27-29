import Cover.PruneKernel
import Cover.Manifest

/-!
# Soundness of the shared address masks

This assembly takes the result on one 28-row placement as an argument.
The separate integration module supplies that result when the pruning
rule is used. All indices here address the compressed register.
-/
namespace Upper29.Cover.Ends.Fast
open Exact Matrix Sprint

variable {p : Packet} {s : Sheet} {k n h m bits : ℕ} {r : Register} {D : ℕ}
    {X : Sq 29} {R : Set29} {i j : I} {list : List Band} {z : Band}
    {ts : List Hint}

def ShortRule : Prop :=
  ∀ {X : Sq 29} {g : Raw} {R : Set29} {w : J → I} {b : Input} {j : I},
    Potential X → j ∉ R → Place (gram X) R (g.mat 27) w → Page.Cap g b 27 →
    row (gram X) w j = values b 27 → ∀ t,
    Global29.Short.drop g (vol (gram X) R).toNat
      (vol (gram X) (insert j R)).toNat (tag b 27) t ≠ true

def Absent (s : Sheet) (bits : ℕ) : Prop :=
  ∀ {X : Sq 29} {R : Set29} {i j : I},
    Potential X → (s.page.D.toNat:ℤ) = vol (gram X) R →
    Window s (gram X) R i j → ∀ ch : Chart s (gram X) R i j,
      evenFlag bits ch.k ≠ true ∧ evenFlag bits ch.l ≠ true

private theorem bit {k bits : ℕ} : evenFlag bits k = true ↔ bits.testBit k = true := by
  rw [evenFlag,beq_iff_eq,Nat.testBit,Nat.and_comm,bne_iff_ne]
  have : (1 &&& (bits >>> k)) ≤ 1 := Nat.and_le_left
  omega

private theorem found (hit : (shadow ts).testBit k = true) : ∃ t ∈ ts, addr t = k := by
  induction ts with
  | nil => simp [shadow] at hit
  | cons t ts ih =>
    rw [shadow,Nat.testBit_or,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow,
      Bool.or_eq_true,decide_eq_true_eq] at hit
    rcases hit with e|h
    · exact ⟨t,List.mem_cons_self,e⟩
    obtain ⟨w,mem,p⟩ := ih h
    exact ⟨w,List.mem_cons_of_mem _ mem,p⟩

theorem safe (rule : ShortRule) (valid : inspectHints s bits ts = true) : Absent s bits := by
  obtain ⟨eq,all⟩ := Bool.and_eq_true_iff.mp valid
  rw [← beq_iff_eq.mp eq]
  intro X R i j pot e win ch
  have D : s.page.D.toNat=(vol (gram X) R).toNat := by rw [← e,Int.toNat_natCast]
  constructor
  · intro bad
    obtain ⟨t,mem,addr⟩ := found (bit.mp bad)
    have out := List.all_eq_true.mp all t mem
    have val : s.reg.val ch.k=(vol (gram X) (insert i R)).toNat := by
      rw [← ch.determinantX,Int.toNat_natCast]
    rw [fits,addr,ch.wordX,val,D] at out
    exact rule pot win.2.1 ch.place ch.first ch.rowX _ out
  intro bad
  obtain ⟨t,mem,addr⟩ := found (bit.mp bad)
  have out := List.all_eq_true.mp all t mem
  have val : s.reg.val ch.l=(vol (gram X) (insert j R)).toNat := by
    rw [← ch.determinantY,Int.toNat_natCast]
  obtain ⟨place,row⟩ := ch.independent pot.cand
  rw [fits,addr,ch.wordY,val,D] at out
  exact rule pot win.2.2.1 place ch.second row _ out

set_option maxHeartbeats 750000 in
theorem tick_reject (auth : Cleared pool) (ord : sorted s.reg = true)
    (absent : Absent s bits) (p : Potential X)
    (e : (s.page.D.toNat:ℤ) = vol (gram X) R)
    (win : Window s (gram X) R i j) (ch : Chart s (gram X) R i j)
    (ok : tick bits pool s ch.k z = true) : False := by
  obtain ⟨x,y⟩ := absent p e win ch
  obtain ⟨row,all⟩ := Bool.and_eq_true_iff.mp ((Bool.or_eq_true_iff.mp ok).resolve_left x)
  let a := mark z bits
  rw [inspect_eq] at row
  change a.ok s.g s.reg s.page.D.toNat ch.k = true at row
  simp only [Bar.ok,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at row
  obtain ⟨⟨⟨⟨start,before⟩,after⟩,guard⟩,scan⟩ := row
  obtain ⟨le,lt⟩ := ch.order win e
  have lo : a.start ≤ ch.l := by
    by_contra! no
    have h0 := before.resolve_left (by omega)
    have lim : a.start-1 < s.reg.size := by have := ch.leftBound;omega
    exact h0.not_ge ((sorted_mono ord (show ch.l ≤ a.start-1 by omega) lim).trans le)
  have hi : ch.l < a.start+a.count := by
    by_contra! no
    have h1 := after.resolve_left (by have := ch.rightBound;omega)
    have le' := sorted_mono ord no ch.rightBound
    exact lt.not_ge ((Nat.mul_le_mul_left _ le').trans h1)
  have flag := bit.mp ((Bool.or_eq_true_iff.mp (Bar.scan_hits scan lo hi)).resolve_right
    (ch.must p.cand win p.high (sign_factor p.signs) guard e))
  change (flags z.slots ||| bits).testBit ch.l = true at flag
  rw [Nat.testBit_or] at flag
  obtain ⟨answers,mem⟩ := flagged (bit.mpr ((Bool.or_eq_true_iff.mp flag).resolve_right
    (fun h => y (bit.mpr h))))
  have pass := List.all_eq_true.mp all (ch.l,answers) mem
  exact ch.at_callback (a:=a) (visit:=tickets pool answers) p win e guard
    ((Bool.or_eq_true_iff.mp pass).resolve_left y) (tickets_valid auth answers)

theorem tick_interval (auth : Cleared pool) (absent : Absent s bits)
    (ok : ticks bits pool s k list = true) : Eliminated s k (k+list.length) := by
  induction list generalizing k with
  | nil =>
    intro ord X R i j p e win ch lo hi
    simp at hi
    omega
  | cons a u ih =>
    obtain ⟨row,tail⟩ := Bool.and_eq_true_iff.mp ok
    intro ord X R i j p e win ch lo hi
    rcases eq_or_lt_of_le lo with rfl|lt
    · exact tick_reject auth ord absent p e win ch row
    apply ih tail ord p e win ch (by omega)
    rw [List.length_cons] at hi
    omega

theorem Packet.pruned (rule : ShortRule) (auth : Cleared pool)
    (pre : p.census s n h m = true) (hs : p.checkHints s bits ts = true)
    (ok : p.ticks s bits = true) : Closed (k,s) := by
  obtain ⟨head,bd⟩ := Bool.and_eq_true_iff.mp (Packet.head_of_census pre)
  apply blocked head bd
  have cut := tick_interval auth (safe rule hs) ok
  simpa only [zero_add,Packet.rows,List.length_map] using cut

end Upper29.Cover.Ends.Fast
