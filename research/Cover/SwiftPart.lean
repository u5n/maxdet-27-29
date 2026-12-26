import Cover.SwiftCorrect
import Cover.Partition

/-! Use direct recursion below each intermediate tag cut. -/
namespace Upper29.Cover.Ends.Swift

noncomputable def portion (p : Bucket) (a : Gate) (halt : Nat → Nat → Nat → Nat → Bool)
    (depth i d q z R prev : Nat) (hold : Bool) : List Line → Bool
| [] => halt d q z R
| b :: rest =>
  if depth == 0 then
    !Bucket.owns p z || crawl a halt i d q z R prev hold (b::rest)
  else
    let lock := (i == a.f) && a.force z
    let freeze := hold || lock
    let x := d <<< 80
    let l := Sprint.left (Sprint.expand b.bits i) i x b.sum
    let h := Sprint.right q b.sum
    let m := 4*(unpack b.bits i).toNat
    let c := b.cost.toNat
    let next := fun t rem => portion p a halt (depth-1) (i+1)
      (x+t) (q+t) ((z <<< 4)+t) rem t freeze rest
    (lock && !a.same z) ||
    if freeze && b.twin then
      let u := Sprint.diff (l+prev*m) h
      let rem := R-c*(u*u)
      (rem == 0) || next prev rem
    else
      Sprint.choose next c R m (if b.twin then prev else 13) l h


theorem portion_eq (p : Bucket) (a : Gate) (halt : End)
    (depth i d q z R prev : Nat) (hold : Bool) (lines : List Line) :
    portion p a halt depth i d q z R prev hold lines =
      fragment p a halt depth i d q z R prev hold lines := by
  induction lines generalizing depth i d q z R prev hold with
  | nil => rfl
  | cons b rest ih =>
    rw [portion,fragment]
    simp only [crawl_eq,Rapid.walk_eq,ih]

noncomputable def part (s : Sheet) (depth : Nat) (p : Bucket) : Bool :=
  portion p s.a (finish s.reg s.page s.screen s.peak)
    depth 0 0 0 0 (29*s.page.W-s.page.floor).toNat 13 false s.page.lines

theorem partial_ok {s : Sheet} {depth : Nat} {p : Bucket}
    (yes : part s depth p = true) : s.part depth p = true := by
  rw [part,portion_eq,finish_eq,Rapid.finish_eq] at yes
  exact yes

end Upper29.Cover.Ends.Swift
