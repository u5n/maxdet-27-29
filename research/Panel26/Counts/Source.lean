import Panel26.Counts.Frequency
import Panel26.Shapes

/-!
# Every actual coordinate is covered by a local table

The anchors provide one copy of each pure unit key. The norm bounds
and the mixed budget force both integral anchor entries into [-3,3].
-/

namespace Panel26.Counts

open Exact Anchor Anchor.Frame
variable {X : Sq 29} {T : SetN 29} {F : Frame X T} {H K : Row} {r s : ℤ}

def raw (F : Frame X T) (H K : Row) (i : I) : Key := ⟨F.p i,F.q i,H i,K i⟩

theorem vanish (h : Split F r s H K) (i : I)
    (norm : F.p i^2 + F.q i^2 = 1) (z : F.d i = 0) :
    H i = 0 ∧ K i = 0 := by
  have a := h.sum i
  rw [z] at a
  have b : H i*K i = 0 := by linarith only [h.localEq i,norm]
  rcases mul_eq_zero.mp b with u|u
  · rw [u,mul_zero,zero_add] at a
    exact ⟨u,(mul_eq_zero.mp a.symm).resolve_left h.first.pos.ne'⟩
  rw [u,mul_zero,add_zero] at a
  exact ⟨(mul_eq_zero.mp a.symm).resolve_left h.second.pos.ne',u⟩

theorem left (h : Split F r s H K) : 0 < freq (raw F H K) ⟨1,0,0,0⟩ := by
  have p : F.p F.i = F.A := by rw [F.pe,F.toData.diag,mul_one]
  have q : F.q F.i = 0 := by rw [F.qe,symmetric,F.ac,mul_zero]
  have z := F.two_d F.i
  rw [p,q,← F.va] at z
  have u : F.d F.i = 0 := by
    rcases F.sa with a|a <;> rw [a] at z <;> linarith only [z]
  obtain ⟨m,n⟩ := vanish h F.i (by rw [p,q,sq,pm_sq F.sa];decide) u
  apply freq_pos _ F.i
  unfold raw
  rw [p,q,m,n]
  rcases F.sa with a|a <;> rw [a] <;> rfl

theorem right (h : Split F r s H K) : 0 < freq (raw F H K) ⟨0,1,0,0⟩ := by
  have p : F.p F.j = 0 := by rw [F.pe,F.ac,mul_zero]
  have q : F.q F.j = F.C := by rw [F.qe,F.toData.diag,mul_one]
  have z := F.two_d F.j
  rw [p,q,← F.vc] at z
  have u : F.d F.j = 0 := by
    rcases F.sc with a|a <;> rw [a] at z <;> linarith only [z]
  obtain ⟨m,n⟩ := vanish h F.j (by rw [p,q,sq F.C,pm_sq F.sc];decide) u
  apply freq_pos _ F.j
  unfold raw
  rw [p,q,m,n]
  rcases F.sc with a|a <;> rw [a] <;> rfl

structure Fits (F : Frame X T) (H K : Row) (M : Param) : Prop where
  split : Split F M.r M.s H K
  short : Short X T
  a : M.a = F.a
  c : M.c = F.c
  pass : localTest M = true
  nodup : M.all.Nodup
  r : M.r ≤ 3
  s : M.s ≤ 5
  w : M.w ≤ 3

variable {M : Param}

theorem Fits.local_mem (z : Fits F H K M) (i : I) : canon (raw F H K i) ∈ M.all := by
  have e := z.split.localEq i
  have cap : H i*K i ≤ 3 := (z.split.cap i).trans z.w
  have le (t : ℤ) (b : t^2 ≤ 13) : |t| ≤ 3 := by
    rw [abs_le]
    constructor <;> nlinarith only [b]
  exact covers z.pass (by simpa only [sq] using e) (z.split.cap i)
    (le _ (by nlinarith only [e,cap,sq_nonneg (F.q i)]))
    (le _ (by nlinarith only [e,cap,sq_nonneg (F.p i)]))
    (z.split.first.strict z.short i) (z.split.second.strict z.short i)
    z.r z.s (by rw [z.a,z.c,← z.split.entry i];exact z.short i)

end Panel26.Counts
