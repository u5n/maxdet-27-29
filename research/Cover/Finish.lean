import Cover.FinishKernel
import Cover.Assemble
import Cover.Chain

/-!
# Soundness of the terminal callback

The mixed minor is evaluated on the restored word, without any
approximations. A valid completion gives an event to be rejected
at a specific place in the callback.
-/
namespace Upper29.Cover.Ends
open Sprint Exact Matrix
open scoped Matrix
variable {s : Sheet} {R : Set29} {i j : I} {G X : Sq 29}
  {a : Bar} {D d : ℕ} {visit : Callback}

theorem Chart.restored (ch : Chart s G R i j) :
    row G ch.w j = values (placed ch.π ch.y) 27 := by
  rw [ch.rowY]
  funext k
  simp only [Function.comp_apply,values,placed_eq]

theorem Chart.exact_minor (ch : Chart s G R i j) (c : Candidate G d) (ne : i ≠ j)
    (guard : a.guard s.g D (s.reg.word ch.k) = true) (e : (D:ℤ) = vol G R) :
    mixed G R i j =
      (D:ℤ)*(1+4*letter (G i j)) - a.product D (tag (placed ch.π ch.y) 27) := by
  rw [ch.wordX] at guard
  have eq := ch.place.det.symm.trans e.symm
  obtain ⟨_,rel,sum,dual⟩ := a.vector (ch.place.sym c) ch.first guard
  let v : Vec 27 := ((D/a.q:ℕ):ℤ) • (fun i : J => a.row i)
  have valid : Dual s.g ch.x v := by
    rw [Dual,mulVec_smul,dual,smul_smul,← Nat.cast_mul,rel,eq]
  have ps := vol_pos c.pd R
  rw [ch.place.det] at ps
  have cy := placed_cap ch.second ch.π
  rw [placed_mixed ch.place c,ch.rowX,ch.restored,varied_eval _ _ _ ps valid,
    eq,(encode c i j ne).2.2,Bar.product]
  dsimp only [v]
  rw [smul_dotProduct,smul_eq_mul,spread_word cy,(wide_total _ cy 27 le_rfl).1,
    a.cross_eq cy sum]

theorem Chart.exact_end (ch : Chart s G R i j) (c : Candidate G d)
    (w : Window s G R i j) (guard : a.guard s.g D (s.reg.word ch.k) = true)
    (e : (D:ℤ) = vol G R) :
    atEnd D (s.reg.val ch.k) (s.reg.val ch.l)
      (a.product D (tag (placed ch.π ch.y) 27)) (letter (G i j)) = G.det.toNat := by
  have pos := vol_pos c.pd R
  have pd : 0 < D := by omega
  have step := w.2.2.2.2.2.2.1
  have eq : s.reg.val ch.k*s.reg.val ch.l =
      D*G.det.toNat+(mixed G R i j).natAbs*(mixed G R i j).natAbs := by
    have nn : 0 ≤ G.det := by rw [c.square];positivity
    zify
    rw [ch.determinantX,ch.determinantY,e,Int.toNat_of_nonneg nn,
      ← sq,sq_abs]
    linarith only [step]
  rw [atEnd,← ch.exact_minor c w.1 guard e,eq,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ pd]

theorem cannot_skip (c : Candidate G d) (factor : ∃ k, d = 2^28*k) :
    skip ((49*G.det.toNat) >>> 56) = false := by
  obtain ⟨k,rfl⟩ := factor
  have e : G.det.toNat = 2^56*(k*k) := by
    rw [c.square,← Nat.cast_pow,Int.toNat_natCast];ring
  rw [e,Nat.shiftRight_eq_div_pow,mul_left_comm,Nat.mul_div_cancel_left _ (by decide),skip_square]

def Accepts (visit : Callback) : Prop :=
  ∀ {Y : Sq 29} {w : I → I} {g : Raw} {y : ℕ} {t : ℤ},
    Potential Y → Place (gram Y) Finset.univ (g.mat 29) w →
    visit y t g (gram Y).det.toNat ≠ true

theorem Chart.at_callback (ch : Chart s (gram X) R i j)
    (p : Potential X) (w : Window s (gram X) R i j) (e : (s.page.D.toNat:ℤ) = vol (gram X) R)
    (guard : a.guard s.g s.page.D.toNat (s.reg.word ch.k) = true)
    (test : pair s a ch.k ch.l visit = true) (valid : Accepts visit) : False := by
  rw [pair,ch.wordX,ch.wordY] at test
  have run := placeBoth_ok ch.first ch.second ch.align test
  rw [finish] at run

  let t := letter ((gram X) i j)
  have ⟨lo,hi,_⟩ := encode p.cand i j w.1
  have range : (t+7).toNat<14 := by unfold t;omega
  have center : ((t+7).toNat:ℤ)-7 = letter ((gram X) i j) := by unfold t;omega
  have tail := every_iff.mp run _ range
  dsimp only at tail

  rw [center,ch.exact_end p.cand w guard e,cannot_skip p.cand (sign_factor p.signs)] at tail
  have large := p.high
  have nt := goal_nat
  have strict : goal.toNat < (gram X).det.toNat := by omega
  simp only [Bool.or_false,Bool.or_eq_true,decide_eq_true_eq] at tail
  rw [← ch.wordX] at tail
  exact valid p (ch.joined p.cand w) (tail.resolve_left strict.not_ge)

end Upper29.Cover.Ends
