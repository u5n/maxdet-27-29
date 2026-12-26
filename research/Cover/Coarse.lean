import Cover.CoarseKernel
import Cover.Receipt
import Cover.Transition

/-! Equivalence of the fast arithmetic and the two certified rays. -/
namespace Upper29.Cover.Ends.Fast
open Sprint

theorem ble (x y : ℕ) : Nat.ble x y = decide (x ≤ y) := by
  exact Bool.eq_iff_iff.mpr (by simp)

theorem run_eq (D N T z n : ℕ) : run D N T z n = climb D N T z n := by
  induction n generalizing z with
  | zero => exact ble _ _
  | succ n ih =>
    rw [run,climb]
    rw [ble,ih]
    rfl

theorem chase_eq (D N T z : ℕ) : chase D N T z = rays D N T z := by
  rw [chase,run_eq,run_eq]
  rfl

theorem residual_eq (a : Bar) (u D word : ℕ) :
    residual u (D/a.q) (4*a.q) (7*(a.q+(27*a.sum).toNat)) (7*(-27*a.sum).toNat) word =
      a.delta u D word := by
  let y := spreadWord word
  let v := tap u y 26
  let s := y%1208925819614629174706175
  have low : 7*(-27*a.sum).toNat + 28*v = 7*Sprint.left u 26 y a.sum := by
    unfold Sprint.left v
    ring
  have high : 7*(a.q+(27*a.sum).toNat) + 258254417031933722624*s =
      7*(a.q+Sprint.right s a.sum) := by
    unfold Sprint.right
    ring
  change D/a.q * ((7*(a.q+(27*a.sum).toNat) + 258254417031933722624*s +
    (4*a.q - (7*(-27*a.sum).toNat + 28*v)%(4*a.q)))%(4*a.q)) = _
  rw [low,high]
  rfl

theorem plain_eq (a : Bar) (r : Register) (u D e l : ℕ) :
    plain u (D/a.q) (4*a.q) (7*(a.q+(27*a.sum).toNat)) (7*(-27*a.sum).toNat)
      D e r.tags r.dets a.keep l = a.reject r D u e l := by
  rw [plain]
  rw [chase_eq,residual_eq]
  rfl

theorem single_eq (a : Bar) (r : Register) (u D e n : ℕ) :
    single u (D/a.q) (4*a.q) (7*(a.q+(27*a.sum).toNat)) (7*(-27*a.sum).toNat)
      D e r.tags r.dets a.keep a.start n = a.scan r D u e n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [single,plain_eq a r,ih]
    rfl

theorem inspect_eq (g : Raw) (r : Register) (a : Bar) (D k : ℕ) :
    inspect g r a D k = a.ok g r D k := by
  rw [inspect]
  dsimp only [cycle]
  rw [single_eq]
  rfl

theorem flagged {slots : List Slot} {i : ℕ} (yes : evenFlag (flags slots) i = true) :
    ∃ list, (i,list) ∈ slots := by
  have hit : (flags slots).testBit i = true := by
    rw [evenFlag,beq_iff_eq] at yes
    rw [Nat.testBit,Nat.and_comm,yes]
    rfl
  clear yes
  induction slots with
  | nil => simp [flags] at hit
  | cons z zs ih =>
    rw [flags,Nat.testBit_or,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow,
      Bool.or_eq_true,decide_eq_true_eq] at hit
    rcases hit with h|h
    · exact ⟨z.2,List.mem_cons.mpr (.inl (by rw [← h]))⟩
    obtain ⟨l,mem⟩ := ih h
    exact ⟨l,List.mem_cons_of_mem _ mem⟩

end Upper29.Cover.Ends.Fast
