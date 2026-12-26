import Global27.Burst
import Global27.Profiles

/-! # Extracting face values and pivot marks from checked words -/
namespace Global27.Packed.Box
open Exact Matrix
open Archive27 (lane)

def vectorAt (p : Box) (x : Vec) : Vec :=
  let u := p.big * p.packed x p.r
  let v := p.center * weight (payload x) p.r
  fun i => (↑(lane p.w u (p.off (p.r+i))+p.bias0):ℤ) - ↑(p.quota (p.r+i)+v)

def score (p : Box) (x : Vec) :=
  let y := p.vectorAt x
  27*p.det-total (fun i => x i*y i) p.r

def points (p : Box) (C : Witt) : ℕ → Fin 4
  | 0 => 0
  | i+1 => p.points C i + C.eval ((p.d (i+1)).natAbs*(p.d i).natAbs)

def localOK (p : Box) (e : ℤ) :=
  primes.all fun C => p.points C p.r + C.eval (e.natAbs*p.det.natAbs) + C.eval e.natAbs == 0

def sample (p : Box) (a : ℕ) : Choice :=
  ⟨v a,p.score (v a),used p.g p.r || hot p.r (v a)⟩

def samples (p : Box) (lo : ℕ) :=
  ((p.call lo).map p.sample).filter (fun a => p.localOK a.val)

variable {p : Box} {x y : Vec} {i r lo : ℕ} {q : Gate}

theorem cost_score (h : p.ready=true) (g : Good p.g p.r)
    (b : Band p.r x) : p.score x = value p.g p.r x := by
  rw [score,value,borderedValue,final_det h g,total_fin,dotProduct]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  exact congrArg (x k * ·) (complete_dot h g b k)

theorem markers (h : p.ready=true) (g : Good p.g p.r) (C : Witt) (hi : i ≤ p.r) :
    p.points C i = C.total (setup p.g p.r) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [points,Witt.total,Witt.charge,setup_row hi,ih (by omega),
      determinant h g hi,determinant h g (by omega : i ≤ p.r)]
    dsimp only
    rw [(setup_valid (g.down hi)).det,(setup_valid (g.down (by omega : i ≤ p.r))).det]

theorem local_pass (h : p.ready=true) (g : Good p.g p.r) {e : ℤ}
    (ok : front primes (setup p.g p.r) p.r e=true) : p.localOK e=true := by
  rw [localOK,List.all_eq_true]
  intro C m
  rw [markers h g C le_rfl,final_det h g,←(setup_valid g).det]
  exact List.all_eq_true.mp ok C m

theorem band_replace (b : Band r x) (same : ∀ i < r, y i = x i) : Band r y := by
  constructor
  · intro i hi
    rw [same i hi]
    exact b.letters i hi
  intro i j lt hj
  rw [same i (lt.trans hj),same j hj]
  exact b.unique i j lt hj

theorem sample_fit (h : p.ready=true) (g : Good p.g p.r) (b : Band p.r x) :
    Fits p.g p.r x (used p.g p.r) (p.sample (encode x p.r)) := by
  let y := v (encode x p.r)
  have same (i) (hi : i < p.r) : y i = x i := encoded b le_rfl hi
  refine ⟨same,?_,?_⟩
  · change p.score y = _
    have eq : proj y p.r = proj x p.r := funext fun i => same i i.isLt
    rw [cost_score h g (band_replace b same),value,value,eq]
  intro t
  rcases Bool.or_eq_true_iff.mp t with he|he
  · exact Or.inl he
  right
  change hot p.r y = true at he
  simp only [hot,List.any_eq_true,List.mem_range] at he
  obtain ⟨i,hi,m⟩ := he
  exact ⟨i,hi,by rwa [←same i hi]⟩

def gateOk (q : Gate) (lo : ℕ) := decide (0 ≤ q.a ∧ q.a*(lo:ℤ)^q.m ≤ q.b)

theorem gated (loOk : gateOk q lo = true) {e : ℤ}
    (pos : 0 < e) (ok : q.test e = true) : (lo:ℤ)<e := by
  rw [gateOk,decide_eq_true_eq] at loOk
  rw [Gate.test,decide_eq_true_eq] at ok
  by_contra! comp
  exact ok.not_ge ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pos.le comp _) loOk.1).trans loOk.2)

theorem sampled (h : p.ready=true) (g : Good p.g p.r) (loOk : gateOk q lo=true)
    (b : Band p.r x) (s : Sorted p.g p.r zero x) (t : Top p.g p.r x)
    (yes : q.test (value p.g p.r x)=true) (pos : 0 < value p.g p.r x)
    (w : front primes (setup p.g p.r) p.r (value p.g p.r x)=true)
    (free : used p.g p.r = true → ¬Hot p.r x) :
    ∃ a ∈ p.samples lo, Fits p.g p.r x (used p.g p.r) a := by
  have hit := burst_hit h g b s t (gated loOk pos yes) (Nat.zero_add p.r)
    (fun hb k _ hk => Bool.eq_false_iff.mpr (fun v => free hb ⟨k,hk,v⟩))
  have found : encode x p.r ∈ p.call lo := by
    simpa [call,encode,packed,Archive27.spread,weight,value_zero] using hit
  have fit := sample_fit h g b
  exact ⟨_,List.mem_filter.mpr ⟨List.mem_map.mpr ⟨_,found,rfl⟩,
    by rw [fit.val];exact local_pass h g w⟩,fit⟩

theorem filled (r : p.r=25) (h : p.ready=true) (g : Good p.g p.r)
    (loOk : gateOk q lo=true) : Spacing.CompleteAt p.g q (p.samples lo) := by
  unfold Spacing.CompleteAt
  rw [←r]
  intro x
  exact sampled h g loOk

end Global27.Packed.Box
