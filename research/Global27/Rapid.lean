import Global27.Sprint
import Global27.FastLink

/-! # Transfer using the nonnegative profile engine -/
namespace Global27.Packed
open Exact Matrix

def Page.rapid (r : ℕ) (q : Page) :=
  q.box.r == r && q.box.ready && q.box.lowOK q.lo &&
    q.links.all (Link.fast q.box) &&
    (q.box.entriesFrom q.lo.toNat).all (fun x => (q.links.map Link.code).contains x)

def rapidCheck (r : ℕ) (V : List Page) (A B : List ℕ) :=
  V.map Page.source == A && V.flatMap Page.out == B && V.all (Page.rapid r)

variable {r d : ℕ} {q : Page} {G : Sq 27} {s : Set27} {j : I}
    {A B : List ℕ} {V : List Page}

theorem rapidSend (h : Page.rapid r q = true) (c : Candidate G d) (a : Sparse G)
    (gr : Greedy G s j)
    (test : cut * vol G s ^ (26-r) < vol G (insert j s) ^ (27-r))
    (rep : ∃ f, Place G s (mat (unpack r q.source) r) f) :
    Held G (insert j s) (r+1) q.out := by
  simp only [Page.rapid,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨rfl,ok⟩,low⟩,map⟩,every⟩ := h
  obtain ⟨f,pos⟩ := rep
  change Place G s (mat q.box.g q.box.r) f at pos
  obtain ⟨w,b,sort,_⟩ := pos.sorted c j j
  have good := b.good c
  let x := column G w j
  have band := b.band a gr.1
  have hit : Box.encode x q.box.r ∈ q.box.entriesFrom q.lo.toNat := by
    refine Box.includedFrom ok good band sort (b.top c gr) low ?_ ?_ (b.free a gr.1)
    · rw [←b.det,b.value_col c gr.1]
      exact test
    rw [b.value_col c gr.1]
    exact vol_pos c.pd _
  have mem := List.all_eq_true.mp every _ hit
  obtain ⟨link,hl,code⟩ := List.mem_map.mp (List.contains_iff_mem.mp mem)
  refine ⟨_,List.mem_map.mpr ⟨link,hl,rfl⟩,?_⟩
  apply linked (fastLink (List.all_eq_true.mp map _ hl))
  rw [code]
  refine b.extend c gr.1 ?_
  rw [←proj_col]
  exact funext fun k => Box.encoded band le_rfl k.isLt

theorem rapid (h : rapidCheck r V A B = true) : Transfer r A B := by
  simp only [rapidCheck,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨rfl,rfl⟩,h⟩ := h
  rintro d G s j c p gr t ⟨b,m,f,pos⟩
  obtain ⟨q,n,rfl⟩ := List.mem_map.mp m
  obtain ⟨b,hb,w,pw⟩ := rapidSend (List.all_eq_true.mp h q n) c p gr t ⟨f,pos⟩
  exact ⟨b,List.mem_flatMap.mpr ⟨q,n,hb⟩,w,pw⟩

end Global27.Packed
