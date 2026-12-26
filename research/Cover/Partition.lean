import Cover.Front

/-!
# Splitting a deep continuation by the tag of an intermediate state

The cut points are arbitrary. An empty last interval is interpreted
as an unbounded upper endpoint. A successful family of jobs yields
the original unpartitioned assertion, without modifying its alphabet,
ordering, acceptance rule or budget.
-/
namespace Upper29.Cover.Ends
abbrev Bucket := Nat × Nat

def buckets (lo : Nat) : List Nat → List Bucket
  | [] => [(lo,0)]
  | h :: t => (lo,h) :: buckets h t

def Bucket.owns (p : Bucket) (z : Nat) : Bool :=
  decide (p.1 ≤ z) && ((p.2 == 0) || decide (z < p.2))

def fragment (p : Bucket) (a : Gate) (halt : Nat → Nat → Nat → Nat → Bool)
    (depth i d q z R prev : Nat) (hold : Bool) : List Line → Bool
| [] => halt d q z R
| b :: rest =>
  if depth == 0 then
    !Bucket.owns p z || walk a halt i d q z R prev hold (b::rest)
  else
    let lock := (i == a.f) && a.force z
    let freeze := hold || lock
    let x := d <<< 80
    let l := Sprint.left (Sprint.expand b.bits i) i x b.sum
    let h := Sprint.right q b.sum
    let m := 4*(unpack b.bits i).toNat
    let c := b.cost.toNat
    let next := fun t rem => fragment p a halt (depth-1) (i+1)
      (x+t) (q+t) ((z <<< 4)+t) rem t freeze rest
    (lock && !a.same z) ||
    if freeze && b.twin then
      let u := Sprint.diff (l+prev*m) h
      let rem := R-c*(u*u)
      (rem == 0) || next prev rem
    else
      Sprint.choose next c R m (if b.twin then prev else 13) l h

def Sheet.init (s : Sheet) (layer : Layer) (i : Nat) : Bool :=
  suitable s.g 27 && (key 27 s.g == layer.get i) &&
    s.page.algebra s.g 27 goal && s.a.check s.g && s.screen.check s.page &&
    decide (s.page.floor*s.peak ≤ goal*s.page.W)

def Sheet.part (s : Sheet) (depth : Nat) (p : Bucket) : Bool :=
  fragment p s.a (checkEnd s.reg s.page s.screen.allow s.peak)
    depth 0 0 0 0 (29*s.page.W-s.page.floor).toNat 13 false s.page.lines

variable {ys : List Bucket} {f : Bucket → Nat → Nat → Bool} {g : Nat → Nat → Bool}

theorem buckets_cover (cuts : List Nat) (lo z : Nat) (h : lo ≤ z) :
    ∃ p ∈ buckets lo cuts, Bucket.owns p z = true := by
  induction cuts generalizing lo with
  | nil => exact ⟨(lo,0),by simp [buckets],by simp [Bucket.owns,h]⟩
  | cons k t ih =>
    by_cases high : z < k
    · exact ⟨(lo,k),by simp [buckets],by simp [Bucket.owns,h,high]⟩
    obtain ⟨p,hp,e⟩ := ih k (Nat.le_of_not_lt high)
    exact ⟨p,List.mem_cons_of_mem _ hp,e⟩

theorem ray_all (up : Bool) (cost R m d y n : Nat)
    (step : ∀ a b, (∀ p ∈ ys, f p a b = true) → g a b = true)
    (ok : ∀ p ∈ ys, Sprint.ray (f p) up cost R m d y n = true) :
    Sprint.ray g up cost R m d y n = true := by
  induction n generalizing d y with
  | zero => rfl
  | succ n ih =>
    simp only [Sprint.ray,Bool.or_eq_true,Bool.and_eq_true] at ok ⊢
    by_cases zero : R-cost*(y*y) == 0
    · exact Or.inl zero
    have h := fun p hp => (ok p hp).resolve_left zero
    exact Or.inr ⟨step _ _ (fun p hp => (h p hp).1),ih _ _ (fun p hp => (h p hp).2)⟩

theorem choose_all (c R m hi l h : Nat)
    (step : ∀ a b, (∀ p ∈ ys, f p a b = true) → g a b = true)
    (ok : ∀ p ∈ ys, Sprint.choose (f p) c R m hi l h = true) :
    Sprint.choose g c R m hi l h = true := by
  simp only [Sprint.choose,Bool.and_eq_true] at ok ⊢
  exact ⟨ray_all _ _ _ _ _ _ _ step (fun p hp => (ok p hp).1),
    ray_all _ _ _ _ _ _ _ step (fun p hp => (ok p hp).2)⟩

theorem fragment_all (cover : ∀ z, ∃ p ∈ ys, Bucket.owns p z=true)
    (a : Gate) (halt : Nat → Nat → Nat → Nat → Bool)
    (depth i d q z R prev : Nat) (hold : Bool) (lines : List Line)
    (ok : ∀ p ∈ ys, fragment p a halt depth i d q z R prev hold lines = true) :
    walk a halt i d q z R prev hold lines = true := by
  induction lines generalizing depth i d q z R prev hold with
  | nil =>
    obtain ⟨p,hp,_⟩ := cover z
    exact ok p hp
  | cons b rest ih =>
    by_cases last : depth == 0
    · obtain ⟨p,hp,owns⟩ := cover z
      have h := ok p hp
      simpa only [fragment,ite_eq_left last,owns,Bool.not_true,Bool.false_or] using h
    let lock := (i == a.f) && a.force z
    let freeze := hold || lock
    let x := d <<< 80
    let l := Sprint.left (Sprint.expand b.bits i) i x b.sum
    let h := Sprint.right q b.sum
    let m := 4*(unpack b.bits i).toNat
    let c := b.cost.toNat
    let arg (p : Bucket) (t rem : Nat) :=
      fragment p a halt (depth-1) (i+1) (x+t) (q+t) ((z <<< 4)+t) rem t freeze rest
    let next (t rem : Nat) :=
      walk a halt (i+1) (x+t) (q+t) ((z <<< 4)+t) rem t freeze rest
    have safe (t rem) (all : ∀ p ∈ ys, arg p t rem=true) : next t rem=true :=
      ih _ _ _ _ _ _ _ _ all
    simp only [fragment,ite_eq_right last,Bool.or_eq_true] at ok
    rw [walk,Bool.or_eq_true]
    by_cases skip : (lock && !a.same z)=true
    · exact Or.inl skip
    have one := fun p hp => (ok p hp).resolve_left skip
    right
    split
    next cond =>
      rw [Bool.or_eq_true]
      let u := Sprint.diff (l+prev*m) h
      let rem := R-c*(u*u)
      by_cases stop : (rem == 0)=true
      · exact Or.inl stop
      right
      apply safe prev rem
      intro p hp
      have z := one p hp
      rw [ite_eq_left cond,Bool.or_eq_true] at z
      exact z.resolve_left stop
    next cond =>
      apply choose_all c R m (if b.twin then prev else 13) l h safe
      intro p hp
      have z := one p hp
      rw [ite_eq_right cond] at z
      exact z

theorem Sheet.combine {s : Sheet} {layer : Layer} {i : Nat} (depth : Nat) (cuts : List Nat)
    (ok : s.init layer i=true)
    (checked : ∀ p ∈ buckets 0 cuts, s.part depth p=true) : s.ok layer i=true := by
  have full := fragment_all (fun z => buckets_cover cuts 0 z (Nat.zero_le _)) _ _ _ _ _ _ _ _ _ _ _ checked
  simp only [Sheet.init,Sheet.ok,span,Bool.and_eq_true] at ok ⊢
  exact ⟨ok.1,ok.2,full⟩

theorem Sheet.pieces {s : Sheet} {layer : Layer} {i : Nat} (depth : Nat) (cuts : List Nat)
    (ok : s.init layer i=true)
    (checked : (buckets 0 cuts).all (s.part depth) = true) : s.ok layer i=true :=
  Sheet.combine depth cuts ok (List.all_eq_true.mp checked)

end Upper29.Cover.Ends
