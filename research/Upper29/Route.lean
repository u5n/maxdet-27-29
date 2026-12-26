import Upper29.Sorted
import Catalogue29.Smaller

/-!
# From verified local steps to an unconditional determinant bound

We argue backwards from terminal rejections through the finite graph of
representatives. An excluded representative cannot occur on a greedy path
that still reaches all 29 points. Its earlier history is irrelevant.
-/
namespace Upper29
open Exact Matrix Catalogue29

def bound : ℕ := 2^28 * (7^15-1)
def threshold : ℤ := (bound:ℤ)^2

variable {r d : ℕ} {s : Set29} {G : Sq 29} {g : Raw} {X : Sq 29}
    {p : Page} {es : List Edge} {f : Fin r → I} {j : I}

inductive Completes (G : Sq 29) : Set29 → Prop
| done : Completes G Finset.univ
| add (s : Set29) (j : I) (greedy : Greedy G s j)
    (big : threshold * vol G s ^ (29 - (insert j s).card) <
      vol G (insert j s) ^ (29 - (insert j s).card+1))
    (rest : Completes G (insert j s)) : Completes G s

theorem completes (c : Candidate G d) (hi : bound < d) : Completes G ∅ := by
  have above : threshold < G.det := by
    rw [c.square,threshold]
    exact pow_lt_pow_left₀ (by exact_mod_cast hi) (by positivity) (by decide)
  have full : Admissible G threshold Finset.univ := by
    intro i _
    simpa [vol_all] using above
  have backwards (s : Set29) (chain : Reach G threshold s) :
      Completes G s → Completes G ∅ := by
    induction chain with
    | start => exact id
    | grow s j _ gr big ih => exact fun tail => ih (.add s j gr big tail)
  exact backwards _ (Exact.path c.pd c.sym full) .done

theorem next_step (c : Candidate G d) (h : Place G s (g.mat r) f)
    (checked : p.checked es g r threshold = true)
    (gr : Greedy G s j)
    (big : threshold * vol G s ^ (29 - (insert j s).card) <
      vol G (insert j s) ^ (29 - (insert j s).card+1)) :
    ∃ e ∈ es, ∃ w, Place G (insert j s) (e.target.mat (r+1)) w := by
  obtain ⟨w,old,b,cap,roweq⟩ := h.capped c gr.1
  have grown := old.grow c gr.1
  have top := old.top c gr
  rw [roweq] at grown top
  have size : s.card = r := by simpa using h.card
  have count := Finset.card_insert_of_notMem gr.1
  have sub : 29-(insert j s).card = 28-r := by omega
  have pos := vol_pos c.pd (insert j s)
  have pd := vol_pos c.pd s
  rw [old.det] at pd
  rw [grown.det] at pos
  rw [old.det,grown.det,sub] at big
  have sq : SquareEnd r (border (g.mat r) (values b r)).det := by
    intro atEnd
    have all : insert j s = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [count,size,atEnd,Fintype.card_fin])
    refine ⟨d,?_⟩
    rw [← grown.det,all,vol_all,c.square]
  obtain ⟨e,mem,ok,eq⟩ := Page.certified checked (h.sym c) pd cap top sq pos big
  exact ⟨e,mem,Edge.transport ok eq c grown⟩

structure Improving (X : Sq 29) : Prop where
  signs : Signs X
  normal : Normal X
  smaller : Smaller (gram X) (gram Xᵀ)
  above : bound < X.det.natAbs

theorem Improving.candidate (h : Improving X) : Candidate (gram X) X.det.natAbs := by
  apply Exact.candidate h.signs h.normal
  intro eq
  have big := h.above
  simp [eq] at big

def Dead (r : ℕ) (g : Raw) : Prop :=
  ∀ X : Sq 29, Improving X → ∀ (s : Set29) (w : Fin r → I),
    Place (gram X) s (g.mat r) w → Completes (gram X) s → False

def Closed (r : ℕ) (es : List Edge) : Prop :=
  ∀ e ∈ es, Dead (r+1) e.target

theorem Closed.nil (r : ℕ) : Closed r [] := by simp [Closed]

theorem Closed.cons {e : Edge} (hd : Dead (r+1) e.target) (tl : Closed r es) :
    Closed r (e::es) := by
  intro a mem
  rcases List.mem_cons.mp mem with rfl|q
  · exact hd
  exact tl _ q

theorem Closed.append {a b : List Edge} (x : Closed r a) (y : Closed r b) :
    Closed r (a++b) := by
  intro e mem
  exact (List.mem_append.mp mem).elim (x e) (y e)

theorem parent (checked : p.checked es g r threshold = true) (children : Closed r es) :
    Dead r g := by
  intro X high s w place up
  cases up with
  | done =>
    have h := place.card
    have lt : r < 29 := by
      rw [Page.checked,Bool.and_eq_true,Bool.and_eq_true] at checked
      exact (Page.verified checked.1.1).size
    simp only [Finset.card_univ,Fintype.card_fin] at h
    exact lt.ne' h
  | add _ j gr test rest =>
    obtain ⟨e,mem,f',place'⟩ := next_step high.candidate place checked gr test
    exact children e mem X high _ f' place' rest

theorem terminal (stop : ∀ X : Sq 29, Signs X → Smaller (gram X) (gram Xᵀ) →
    bound < X.det.natAbs → gram X ≠ g.mat 29) : Dead 29 g := by
  intro X high _ w place _
  let e : Equiv.Perm I := Equiv.ofBijective w
    ((Fintype.bijective_iff_injective_and_card w).mpr ⟨place.inj,rfl⟩)
  let Y := X.submatrix e (Equiv.refl _)
  obtain ⟨gX,gT,det⟩ := reorder X e (Equiv.refl _)
  have smaller : Smaller (gram Y) (gram Yᵀ) := by
    unfold Y
    rw [gX,gT]
    exact high.smaller.perm _
  apply stop Y (fun _ _ => high.signs _ _) smaller (det ▸ high.above)
  rw [show gram Y = _ from gX]
  exact Matrix.ext (fun i k => place.cell i k)

def first : Raw := ⟨[[]]⟩

theorem single (c : Candidate G d) (j : I) :
    Place G (insert j ∅) (first.mat 1) (fun _ => j) := by
  refine ⟨fun _ _ _ => Subsingleton.elim _ _,?_,?_⟩
  · intro k
    simp [eq_comm]
  intro i k
  fin_cases i
  fin_cases k
  exact c.diag j

theorem closed (root : Dead 1 first) : Upper 29 bound := by
  have stop (X) (h : Improving X) : False := by
    have chain := completes h.candidate h.above
    generalize hx : (∅ : Set29) = s at chain
    cases chain with
    | done =>
      have hc := congrArg Finset.card hx
      simp at hc
    | add s j _ _ rest =>
      subst s
      exact root X h _ _ (single h.candidate j) rest
  intro X sx
  by_contra! hi
  obtain ⟨Y,sy,eq,norm⟩ := normalise ⟨14,rfl⟩ X sx
  rw [← eq] at hi
  rcases Catalogue29.total (gram Y) (gram Yᵀ) with sm|sm
  · exact stop Y ⟨sy,norm,sm,hi⟩
  exact stop Yᵀ ⟨trans_sign sy,trans_normal norm,by rw [transpose_transpose];exact sm,
    by rw [det_transpose];exact hi⟩

end Upper29
