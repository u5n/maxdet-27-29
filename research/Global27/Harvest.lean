import Global27.Join
import Global27.Terminal

/-! # The optimized complete generator and a batchable decision target -/
namespace Global27
open Matrix Exact
open Archive27 (Listed archive winner)

variable {d k : ℕ} {G X : Sq 27} {s : Set27} {i j : I}
    {L : List Block}

def Reps (G : Sq 27) (s : Set27) (r : ℕ) (L : List Block) :=
  ∃ g ∈ L, ∃ f, Place G s (mat g r) f

def Roots (r : ℕ) (L : List Block) : Prop :=
  ∀ {d} {G : Sq 27} {s}, Candidate G d → Sparse G →
    Reach G cut s → s.card = r → Reps G s r L

theorem roots (r : ℕ) : Roots r (layer r) := by
  rintro d G s c p path rfl
  exact route c p path

theorem oriented (c : Candidate G d) (p : Sparse G) (high : cut < G.det)
    (rep : Reps G s 25 L)
    (ne : i ≠ j) (full : insert j (insert i s) = Finset.univ)
    (gi : Greedy G s i) (gj : Greedy G s j)
    (pair : cut * vol G s < vol G (insert i s) * vol G (insert j s))
    (ord : vol G (insert j s) ≤ vol G (insert i s))
    (large : cut * vol G s < vol G (insert i s)^2) :
    ∃ g ∈ L, Covers (pairs g) G := by
  obtain ⟨g,mg,f,pf⟩ := rep
  obtain ⟨w,pos,sort,hold⟩ := pf.sorted c i j
  obtain ⟨a,ma,ok⟩ := pos.pick c p gi sort (by simpa using large)
  refine ⟨g,mg,candidate_pair pos c p high gi gj ne full pair ord (a:=a) ?_ ok hold⟩
  refine List.mem_filter.mpr ⟨ma,?_⟩
  rw [ok.val,pos.value_col c gi.1]
  exact pos.precheck c gi.1 gj.1 ne full primes

theorem gather (R : Roots 25 L) (c : Candidate G d) (p : Sparse G) (high : cut < G.det) :
    ∃ g ∈ L, Covers (pairs g) G := by
  obtain ⟨s,i,j,t⟩ := Exact.coverage (by decide) c.pd c.sym high
  have rep := R c p t.route (by have := t.size;omega)
  have large := t.large
  rcases le_total (vol G (insert j s)) (vol G (insert i s)) with hi|hj
  · rw [max_eq_left hi] at large
    exact oriented c p high rep t.different ((Finset.insert_comm j i s).trans t.complete)
      t.left t.right t.pair hi large
  rw [max_eq_right hj] at large
  have pair := t.pair
  rw [mul_comm (vol G (insert i s))] at pair
  exact oriented c p high rep t.different.symm t.complete t.right t.left pair hj large

theorem over (c : Candidate G (2^26*k)) (hk : 198087192576 ≤ k) : cut < G.det := by
  rw [c.square,cut]
  exact pow_lt_pow_left₀ (by push_cast;omega) (by norm_num) (by decide)

def harvest (L : List Block) := distinct (L.flatMap pairs)

theorem harvest_complete (c : Candidate G (2^26*k)) (hk : 198087192576 ≤ k) :
    Covers (harvest (layer 25)) G := by
  obtain ⟨g,m,h,n,r⟩ := gather (roots 25) c (rare c hk) (over c hk)
  exact ⟨h,mem_distinct.mpr (List.mem_flatMap.mpr ⟨g,m,n⟩),r⟩

theorem harvest_row (s : Signs X) (n : Normal X)
    (big : 13293406466724593664 ≤ X.det.natAbs) :
    Covers (harvest (layer 25)) (gram X) := by
  obtain ⟨k,hk,eq⟩ := step_above s 198087192575 (by omega)
  have c := candidate s n (fun e => by rw [e] at big;omega)
  rw [eq] at c
  exact harvest_complete c hk

theorem harvest_both (s : Signs X) (n : Normal X)
    (big : 13293406466724593664 ≤ X.det.natAbs) :
    Covers (harvest (layer 25)) (gram X) ∧ Covers (harvest (layer 25)) (gram Xᵀ) :=
  ⟨harvest_row s n big,harvest_row (trans_sign s) (trans_normal n)
    (by rw [det_transpose];exact big)⟩

def audit25 (L : List Block) :=
  let pool := Std.TreeSet.ofList targets
  L.all fun g => (pairs g).all (accepts pool)

theorem audit25_split (A B : List Block) :
    audit25 (A++B) = (audit25 A && audit25 B) := List.all_append

theorem listed25 (R : Roots 25 L) (check : audit25 L = true)
    (c : Candidate G (2^26*k)) (hk : 198087192576 ≤ k) : Listed archive G := by
  obtain ⟨g,m,h⟩ := gather R c (rare c hk) (over c hk)
  exact listed_of_subset (List.all_eq_true.mp check g m) h

theorem optimal25 (R : Roots 25 L) (check : audit25 L = true) :
    Exact.Optimal 27 13293406466724593664 :=
  Archive27.optimal_of_coverage (fun _ hk _ c => listed25 R check c hk.le)

theorem fast_optimal (check : audit25 (layer 25) = true) :
    Exact.Optimal 27 13293406466724593664 :=
  optimal25 (roots 25) check

theorem fast_rigidity (check : audit25 (layer 25) = true)
    (s : Signs X) (n : Normal X) (big : 13293406466724593664 ≤ X.det.natAbs) :
    X.det.natAbs = 13293406466724593664 ∧
    (∃ e : Equiv.Perm I, gram X = winner.submatrix e e) ∧
    (∃ e : Equiv.Perm I, gram Xᵀ = winner.submatrix e e) := by
  have ok : subset (harvest (layer 25)) targets = true := by
    apply List.all_eq_true.mpr
    intro g m
    obtain ⟨b,mb,hit⟩ := List.mem_flatMap.mp (mem_distinct.mp m)
    exact List.all_eq_true.mp (List.all_eq_true.mp check b mb) g hit
  obtain ⟨r,c⟩ := harvest_both s n big
  have q := Archive27.listed s (listed_of_subset ok r)
  exact ⟨q.1,q.2,(Archive27.listed (trans_sign s) (listed_of_subset ok c)).2⟩

end Global27
