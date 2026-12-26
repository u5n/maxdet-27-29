import Panel26.Hull.Sound
import Panel26.Hull.Batch00
import Panel26.Hull.Batch01
import Panel26.Hull.Batch02
import Panel26.Hull.Batch03
import Panel26.Hull.Batch04
import Panel26.Hull.Batch05
import Panel26.Hull.Batch06
import Panel26.Hull.Batch07
import Panel26.Hull.Batch08
import Panel26.Hull.Batch09
import Panel26.Hull.Batch10
import Panel26.Hull.Batch11
import Panel26.Hull.Batch12
import Panel26.Hull.Batch13
import Panel26.Hull.Batch14
import Panel26.Hull.Batch15
import Panel26.Hull.Batch16

/-!
# The uniform three-dimensional bound for 102 signed profiles

The two lists below attach exact certificates to the profiles and retain
the order of the independently defined families. The projection checks
are definitional equalities.
-/
namespace Panel26.Hull
open Exact
set_option maxRecDepth 8000

private def checked2 : List {L : List Cell // Certified L 2} :=
  [⟨L000,testL000⟩,
   ⟨L001,testL001⟩,
   ⟨L002,testL002⟩,
   ⟨L003,testL003⟩,
   ⟨L004,testL004⟩,
   ⟨L005,testL005⟩,
   ⟨L006,testL006⟩,
   ⟨L007,testL007⟩,
   ⟨L008,testL008⟩,
   ⟨L009,testL009⟩,
   ⟨L010,testL010⟩,
   ⟨L011,testL011⟩,
   ⟨L012,testL012⟩,
   ⟨L013,testL013⟩,
   ⟨L014,testL014⟩,
   ⟨L015,testL015⟩,
   ⟨L016,testL016⟩,
   ⟨L017,testL017⟩,
   ⟨L018,testL018⟩,
   ⟨L019,testL019⟩,
   ⟨L020,testL020⟩,
   ⟨L021,testL021⟩,
   ⟨L022,testL022⟩,
   ⟨L023,testL023⟩,
   ⟨L024,testL024⟩,
   ⟨L025,testL025⟩,
   ⟨L026,testL026⟩,
   ⟨L027,testL027⟩,
   ⟨L028,testL028⟩,
   ⟨L029,testL029⟩,
   ⟨L030,testL030⟩,
   ⟨L031,testL031⟩,
   ⟨L032,testL032⟩,
   ⟨L033,testL033⟩,
   ⟨L034,testL034⟩,
   ⟨L035,testL035⟩,
   ⟨L036,testL036⟩,
   ⟨L037,testL037⟩,
   ⟨L038,testL038⟩,
   ⟨L068,testL068⟩,
   ⟨L069,testL069⟩,
   ⟨L070,testL070⟩,
   ⟨L071,testL071⟩,
   ⟨L072,testL072⟩,
   ⟨L073,testL073⟩,
   ⟨L074,testL074⟩,
   ⟨L075,testL075⟩,
   ⟨L076,testL076⟩,
   ⟨L077,testL077⟩,
   ⟨L078,testL078⟩,
   ⟨L079,testL079⟩,
   ⟨L080,testL080⟩,
   ⟨L081,testL081⟩,
   ⟨L082,testL082⟩,
   ⟨L083,testL083⟩,
   ⟨L084,testL084⟩,
   ⟨L085,testL085⟩,
   ⟨L086,testL086⟩,
   ⟨L087,testL087⟩,
   ⟨L088,testL088⟩,
   ⟨L089,testL089⟩,
   ⟨L090,testL090⟩,
   ⟨L091,testL091⟩,
   ⟨L092,testL092⟩,
   ⟨L093,testL093⟩,
   ⟨L094,testL094⟩,
   ⟨L095,testL095⟩,
   ⟨L096,testL096⟩,
   ⟨L097,testL097⟩,
   ⟨L098,testL098⟩,
   ⟨L099,testL099⟩,
   ⟨L100,testL100⟩,
   ⟨L101,testL101⟩]

private theorem order2 : checked2.map Subtype.val = family2 := by rfl

private def checked3 : List {L : List Cell // Certified L 3} :=
  [⟨L039,testL039⟩,
   ⟨L040,testL040⟩,
   ⟨L041,testL041⟩,
   ⟨L042,testL042⟩,
   ⟨L043,testL043⟩,
   ⟨L044,testL044⟩,
   ⟨L045,testL045⟩,
   ⟨L046,testL046⟩,
   ⟨L047,testL047⟩,
   ⟨L048,testL048⟩,
   ⟨L049,testL049⟩,
   ⟨L050,testL050⟩,
   ⟨L051,testL051⟩,
   ⟨L052,testL052⟩,
   ⟨L053,testL053⟩,
   ⟨L054,testL054⟩,
   ⟨L055,testL055⟩,
   ⟨L056,testL056⟩,
   ⟨L057,testL057⟩,
   ⟨L058,testL058⟩,
   ⟨L059,testL059⟩,
   ⟨L060,testL060⟩,
   ⟨L061,testL061⟩,
   ⟨L062,testL062⟩,
   ⟨L063,testL063⟩,
   ⟨L064,testL064⟩,
   ⟨L065,testL065⟩,
   ⟨L066,testL066⟩,
   ⟨L067,testL067⟩]

private theorem order3 : checked3.map Subtype.val = family3 := by rfl

theorem all_certified {r : ℤ} {L : List Cell} (mem : L ∈ family r) : Certified L r := by
  unfold family at mem
  split at mem
  · subst r
    rw [← order2] at mem
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp mem
    exact v.property
  split at mem
  · subst r
    rw [← order3] at mem
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp mem
    exact v.property
  simp at mem

theorem bound {P Q R : Row} {L : List Cell} {r : ℤ} (prof : Profile P Q R L)
    (mem : L ∈ family r) (x y z : Row)
    (sx : ∀ i, PM (x i)) (sy : ∀ i, PM (y i)) (sz : ∀ i, PM (z i)) :
    |triple P Q R x y z| ≤ 315*224*r^3 :=
  from_certificate prof (all_certified mem) x y z sx sy sz

#print axioms all_certified
#print axioms bound

end Panel26.Hull
