import Exact.Layer27
import Exact.Layer29
import Exact.Search

/-! Join all checked batches and remove them from the residual search.
Indices in the archive do not enter the mathematical statements. -/
namespace Exact
open Matrix
variable {n : ℕ}

theorem appendRefuted {a b : List Item} (ha : Refuted n a) (hb : Refuted n b) :
    Refuted n (a ++ b) := by
  intro v hv
  exact (List.mem_append.mp hv).elim (ha v) (hb v)

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def removed27 : List Item :=
  (((((((cases27i0 ++ cases27i4) ++ (cases27i8 ++ cases27i12)) ++
  ((cases27i16 ++ cases27i20) ++
  (cases27i24 ++ (cases27i28 ++ cases27i32)))) ++
  (((cases27i36 ++ cases27i40) ++
  (cases27i44 ++ (cases27i48 ++ cases27i52))) ++
  ((cases27i56 ++ cases27i60) ++
  (cases27i64 ++ (cases27i68 ++ cases27i72))))) ++
  ((((cases27i76 ++ cases27i80) ++ (cases27i84 ++ cases27i88)) ++
  ((cases27i92 ++ cases27i96) ++
  (cases27i100 ++ (cases27i104 ++ cases27i108)))) ++
  (((cases27i112 ++ cases27i116) ++
  (cases27i120 ++ (cases27i124 ++ cases27i128))) ++
  ((cases27i132 ++ cases27i136) ++
  (cases27i140 ++ (cases27i144 ++ cases27i148)))))) ++
  (((((cases27i152 ++ cases27i156) ++ (cases27i160 ++ cases27i164)) ++
  ((cases27i168 ++ cases27i172) ++
  (cases27i176 ++ (cases27i180 ++ cases27i184)))) ++
  (((cases27i188 ++ cases27i192) ++
  (cases27i196 ++ (cases27i200 ++ cases27i204))) ++
  ((cases27i208 ++ cases27i212) ++
  (cases27i216 ++ (cases27i220 ++ cases27i224))))) ++
  ((((cases27i228 ++ cases27i232) ++
  (cases27i236 ++ (cases27i240 ++ cases27i244))) ++
  ((cases27i248 ++ cases27i252) ++
  (cases27i256 ++ (cases27i260 ++ cases27i264)))) ++
  (((cases27i268 ++ cases27i272) ++
  (cases27i276 ++ (cases27i280 ++ cases27i284))) ++
  ((cases27i288 ++ cases27i292) ++
  (cases27i296 ++ (cases27i300 ++ cases27i304))))))) ++
  ((((((cases27i308 ++ cases27i312) ++ (cases27i316 ++ cases27i320)) ++
  ((cases27i324 ++ cases27i328) ++
  (cases27i332 ++ (cases27i336 ++ cases27i340)))) ++
  (((cases27i344 ++ cases27i348) ++
  (cases27i352 ++ (cases27i356 ++ cases27i360))) ++
  ((cases27i364 ++ cases27i368) ++
  (cases27i372 ++ (cases27i376 ++ cases27i380))))) ++
  ((((cases27i384 ++ cases27i388) ++
  (cases27i392 ++ (cases27i396 ++ cases27i400))) ++
  ((cases27i404 ++ cases27i408) ++
  (cases27i412 ++ (cases27i416 ++ cases27i420)))) ++
  (((cases27i424 ++ cases27i428) ++
  (cases27i432 ++ (cases27i436 ++ cases27i440))) ++
  ((cases27i444 ++ cases27i448) ++
  (cases27i452 ++ (cases27i456 ++ cases27i460)))))) ++
  (((((cases27i464 ++ cases27i468) ++ (cases27i472 ++ cases27i476)) ++
  ((cases27i480 ++ cases27i484) ++
  (cases27i488 ++ (cases27i492 ++ cases27i496)))) ++
  (((cases27i500 ++ cases27i504) ++
  (cases27i508 ++ (cases27i512 ++ cases27i516))) ++
  ((cases27i520 ++ cases27i524) ++
  (cases27i528 ++ (cases27i532 ++ cases27i536))))) ++
  ((((cases27i540 ++ cases27i544) ++
  (cases27i548 ++ (cases27i552 ++ cases27i556))) ++
  ((cases27i560 ++ cases27i564) ++
  (cases27i568 ++ (cases27i572 ++ cases27i576)))) ++
  (((cases27i580 ++ cases27i584) ++
  (cases27i588 ++ (cases27i592 ++ cases27i596))) ++
  ((cases27i600 ++ cases27i604) ++
  (cases27i608 ++ (cases27i612 ++ cases27i616))))))))

theorem refuted27 : Refuted 27 removed27 :=
  (appendRefuted (appendRefuted (appendRefuted (appendRefuted (appendRefuted (appendRefuted (appendRefuted checked27i0 checked27i4) (appendRefuted checked27i8 checked27i12))
  (appendRefuted (appendRefuted checked27i16 checked27i20)
  (appendRefuted checked27i24 (appendRefuted checked27i28 checked27i32))))
  (appendRefuted (appendRefuted (appendRefuted checked27i36 checked27i40)
  (appendRefuted checked27i44 (appendRefuted checked27i48 checked27i52)))
  (appendRefuted (appendRefuted checked27i56 checked27i60)
  (appendRefuted checked27i64 (appendRefuted checked27i68 checked27i72)))))
  (appendRefuted (appendRefuted (appendRefuted (appendRefuted checked27i76 checked27i80) (appendRefuted checked27i84 checked27i88))
  (appendRefuted (appendRefuted checked27i92 checked27i96)
  (appendRefuted checked27i100 (appendRefuted checked27i104 checked27i108))))
  (appendRefuted (appendRefuted (appendRefuted checked27i112 checked27i116)
  (appendRefuted checked27i120 (appendRefuted checked27i124 checked27i128)))
  (appendRefuted (appendRefuted checked27i132 checked27i136)
  (appendRefuted checked27i140 (appendRefuted checked27i144 checked27i148))))))
  (appendRefuted (appendRefuted (appendRefuted (appendRefuted (appendRefuted checked27i152 checked27i156) (appendRefuted checked27i160 checked27i164))
  (appendRefuted (appendRefuted checked27i168 checked27i172)
  (appendRefuted checked27i176 (appendRefuted checked27i180 checked27i184))))
  (appendRefuted (appendRefuted (appendRefuted checked27i188 checked27i192)
  (appendRefuted checked27i196 (appendRefuted checked27i200 checked27i204)))
  (appendRefuted (appendRefuted checked27i208 checked27i212)
  (appendRefuted checked27i216 (appendRefuted checked27i220 checked27i224)))))
  (appendRefuted (appendRefuted (appendRefuted (appendRefuted checked27i228 checked27i232)
  (appendRefuted checked27i236 (appendRefuted checked27i240 checked27i244)))
  (appendRefuted (appendRefuted checked27i248 checked27i252)
  (appendRefuted checked27i256 (appendRefuted checked27i260 checked27i264))))
  (appendRefuted (appendRefuted (appendRefuted checked27i268 checked27i272)
  (appendRefuted checked27i276 (appendRefuted checked27i280 checked27i284)))
  (appendRefuted (appendRefuted checked27i288 checked27i292)
  (appendRefuted checked27i296 (appendRefuted checked27i300 checked27i304)))))))
  (appendRefuted (appendRefuted (appendRefuted (appendRefuted (appendRefuted (appendRefuted checked27i308 checked27i312) (appendRefuted checked27i316 checked27i320))
  (appendRefuted (appendRefuted checked27i324 checked27i328)
  (appendRefuted checked27i332 (appendRefuted checked27i336 checked27i340))))
  (appendRefuted (appendRefuted (appendRefuted checked27i344 checked27i348)
  (appendRefuted checked27i352 (appendRefuted checked27i356 checked27i360)))
  (appendRefuted (appendRefuted checked27i364 checked27i368)
  (appendRefuted checked27i372 (appendRefuted checked27i376 checked27i380)))))
  (appendRefuted (appendRefuted (appendRefuted (appendRefuted checked27i384 checked27i388)
  (appendRefuted checked27i392 (appendRefuted checked27i396 checked27i400)))
  (appendRefuted (appendRefuted checked27i404 checked27i408)
  (appendRefuted checked27i412 (appendRefuted checked27i416 checked27i420))))
  (appendRefuted (appendRefuted (appendRefuted checked27i424 checked27i428)
  (appendRefuted checked27i432 (appendRefuted checked27i436 checked27i440)))
  (appendRefuted (appendRefuted checked27i444 checked27i448)
  (appendRefuted checked27i452 (appendRefuted checked27i456 checked27i460))))))
  (appendRefuted (appendRefuted (appendRefuted (appendRefuted (appendRefuted checked27i464 checked27i468) (appendRefuted checked27i472 checked27i476))
  (appendRefuted (appendRefuted checked27i480 checked27i484)
  (appendRefuted checked27i488 (appendRefuted checked27i492 checked27i496))))
  (appendRefuted (appendRefuted (appendRefuted checked27i500 checked27i504)
  (appendRefuted checked27i508 (appendRefuted checked27i512 checked27i516)))
  (appendRefuted (appendRefuted checked27i520 checked27i524)
  (appendRefuted checked27i528 (appendRefuted checked27i532 checked27i536)))))
  (appendRefuted (appendRefuted (appendRefuted (appendRefuted checked27i540 checked27i544)
  (appendRefuted checked27i548 (appendRefuted checked27i552 checked27i556)))
  (appendRefuted (appendRefuted checked27i560 checked27i564)
  (appendRefuted checked27i568 (appendRefuted checked27i572 checked27i576))))
  (appendRefuted (appendRefuted (appendRefuted checked27i580 checked27i584)
  (appendRefuted checked27i588 (appendRefuted checked27i592 checked27i596)))
  (appendRefuted (appendRefuted checked27i600 checked27i604)
  (appendRefuted checked27i608 (appendRefuted checked27i612 checked27i616))))))))

theorem count27 : removed27.length = 619 := by decide +kernel

def removed29 : List Item :=
  (((((((cases29i0 ++ cases29i4) ++ (cases29i8 ++ cases29i12)) ++
  ((cases29i16 ++ cases29i20) ++ (cases29i24 ++ cases29i28))) ++
  (((cases29i32 ++ cases29i36) ++ (cases29i40 ++ cases29i44)) ++
  ((cases29i48 ++ cases29i52) ++ (cases29i56 ++ cases29i60)))) ++
  ((((cases29i64 ++ cases29i68) ++ (cases29i72 ++ cases29i76)) ++
  ((cases29i80 ++ cases29i84) ++ (cases29i88 ++ cases29i92))) ++
  (((cases29i96 ++ cases29i100) ++ (cases29i104 ++ cases29i108)) ++
  ((cases29i112 ++ cases29i116) ++ (cases29i120 ++ cases29i124))))) ++
  (((((cases29i128 ++ cases29i132) ++ (cases29i136 ++ cases29i140)) ++
  ((cases29i144 ++ cases29i148) ++ (cases29i152 ++ cases29i156))) ++
  (((cases29i160 ++ cases29i164) ++ (cases29i168 ++ cases29i172)) ++
  ((cases29i176 ++ cases29i180) ++ (cases29i184 ++ cases29i188)))) ++
  ((((cases29i192 ++ cases29i196) ++ (cases29i200 ++ cases29i204)) ++
  ((cases29i208 ++ cases29i212) ++ (cases29i216 ++ cases29i220))) ++
  (((cases29i224 ++ cases29i228) ++ (cases29i232 ++ cases29i236)) ++
  ((cases29i240 ++ cases29i244) ++ (cases29i248 ++ cases29i252)))))) ++
  ((((((cases29i256 ++ cases29i260) ++ (cases29i264 ++ cases29i268)) ++
  ((cases29i272 ++ cases29i276) ++ (cases29i280 ++ cases29i284))) ++
  (((cases29i288 ++ cases29i292) ++ (cases29i296 ++ cases29i300)) ++
  ((cases29i304 ++ cases29i308) ++ (cases29i312 ++ cases29i316)))) ++
  ((((cases29i320 ++ cases29i324) ++ (cases29i328 ++ cases29i332)) ++
  ((cases29i336 ++ cases29i340) ++ (cases29i344 ++ cases29i348))) ++
  (((cases29i352 ++ cases29i356) ++ (cases29i360 ++ cases29i364)) ++
  ((cases29i368 ++ cases29i372) ++ (cases29i376 ++ cases29i380))))) ++
  (((((cases29i384 ++ cases29i388) ++ (cases29i392 ++ cases29i396)) ++
  ((cases29i400 ++ cases29i404) ++ (cases29i408 ++ cases29i412))) ++
  (((cases29i416 ++ cases29i420) ++ (cases29i424 ++ cases29i428)) ++
  ((cases29i432 ++ cases29i436) ++ (cases29i440 ++ cases29i444)))) ++
  ((((cases29i448 ++ cases29i452) ++ (cases29i456 ++ cases29i460)) ++
  ((cases29i464 ++ cases29i468) ++ (cases29i472 ++ cases29i476))) ++
  (((cases29i480 ++ cases29i484) ++ (cases29i488 ++ cases29i492)) ++
  ((cases29i496 ++ cases29i500) ++ (cases29i504 ++ cases29i508)))))))

theorem refuted29 : Refuted 29 removed29 :=
  (appendRefuted (appendRefuted (appendRefuted (appendRefuted (appendRefuted (appendRefuted (appendRefuted checked29i0 checked29i4) (appendRefuted checked29i8 checked29i12))
  (appendRefuted (appendRefuted checked29i16 checked29i20) (appendRefuted checked29i24 checked29i28)))
  (appendRefuted (appendRefuted (appendRefuted checked29i32 checked29i36) (appendRefuted checked29i40 checked29i44))
  (appendRefuted (appendRefuted checked29i48 checked29i52) (appendRefuted checked29i56 checked29i60))))
  (appendRefuted (appendRefuted (appendRefuted (appendRefuted checked29i64 checked29i68) (appendRefuted checked29i72 checked29i76))
  (appendRefuted (appendRefuted checked29i80 checked29i84) (appendRefuted checked29i88 checked29i92)))
  (appendRefuted (appendRefuted (appendRefuted checked29i96 checked29i100) (appendRefuted checked29i104 checked29i108))
  (appendRefuted (appendRefuted checked29i112 checked29i116) (appendRefuted checked29i120 checked29i124)))))
  (appendRefuted (appendRefuted (appendRefuted (appendRefuted (appendRefuted checked29i128 checked29i132) (appendRefuted checked29i136 checked29i140))
  (appendRefuted (appendRefuted checked29i144 checked29i148) (appendRefuted checked29i152 checked29i156)))
  (appendRefuted (appendRefuted (appendRefuted checked29i160 checked29i164) (appendRefuted checked29i168 checked29i172))
  (appendRefuted (appendRefuted checked29i176 checked29i180) (appendRefuted checked29i184 checked29i188))))
  (appendRefuted (appendRefuted (appendRefuted (appendRefuted checked29i192 checked29i196) (appendRefuted checked29i200 checked29i204))
  (appendRefuted (appendRefuted checked29i208 checked29i212) (appendRefuted checked29i216 checked29i220)))
  (appendRefuted (appendRefuted (appendRefuted checked29i224 checked29i228) (appendRefuted checked29i232 checked29i236))
  (appendRefuted (appendRefuted checked29i240 checked29i244) (appendRefuted checked29i248 checked29i252))))))
  (appendRefuted (appendRefuted (appendRefuted (appendRefuted (appendRefuted (appendRefuted checked29i256 checked29i260) (appendRefuted checked29i264 checked29i268))
  (appendRefuted (appendRefuted checked29i272 checked29i276) (appendRefuted checked29i280 checked29i284)))
  (appendRefuted (appendRefuted (appendRefuted checked29i288 checked29i292) (appendRefuted checked29i296 checked29i300))
  (appendRefuted (appendRefuted checked29i304 checked29i308) (appendRefuted checked29i312 checked29i316))))
  (appendRefuted (appendRefuted (appendRefuted (appendRefuted checked29i320 checked29i324) (appendRefuted checked29i328 checked29i332))
  (appendRefuted (appendRefuted checked29i336 checked29i340) (appendRefuted checked29i344 checked29i348)))
  (appendRefuted (appendRefuted (appendRefuted checked29i352 checked29i356) (appendRefuted checked29i360 checked29i364))
  (appendRefuted (appendRefuted checked29i368 checked29i372) (appendRefuted checked29i376 checked29i380)))))
  (appendRefuted (appendRefuted (appendRefuted (appendRefuted (appendRefuted checked29i384 checked29i388) (appendRefuted checked29i392 checked29i396))
  (appendRefuted (appendRefuted checked29i400 checked29i404) (appendRefuted checked29i408 checked29i412)))
  (appendRefuted (appendRefuted (appendRefuted checked29i416 checked29i420) (appendRefuted checked29i424 checked29i428))
  (appendRefuted (appendRefuted checked29i432 checked29i436) (appendRefuted checked29i440 checked29i444))))
  (appendRefuted (appendRefuted (appendRefuted (appendRefuted checked29i448 checked29i452) (appendRefuted checked29i456 checked29i460))
  (appendRefuted (appendRefuted checked29i464 checked29i468) (appendRefuted checked29i472 checked29i476)))
  (appendRefuted (appendRefuted (appendRefuted checked29i480 checked29i484) (appendRefuted checked29i488 checked29i492))
  (appendRefuted (appendRefuted checked29i496 checked29i500) (appendRefuted checked29i504 checked29i508)))))))

theorem count29 : removed29.length = 512 := by decide +kernel

/-- No sign matrix can produce any checked item, in any coordinate order. -/
theorem avoids {bad : List Item} (done : Refuted n bad) {Y : Sq n} (s : Signs Y)
    (e : Equiv.Perm (Fin n)) :
    ¬ ∃ a ∈ bad, Y.det.natAbs = a.d ∧ (gram Y).submatrix e e = a.matrix n := by
  rintro ⟨a,mem,d,g⟩
  have r := reorder Y e (Equiv.refl _)
  exact done a mem ⟨_,(fun i j => s (e i) j),r.2.2.trans d,r.1.trans g⟩

def Split (n r u : ℕ) (bad : List Item) (L : Catalogue n) : Prop :=
  ∀ k, r < k → k ≤ u → ∀ G : Sq n, Candidate G (2^(n-1)*k) →
    ∀ s i j, Joined G (cut n r) s i j →
      ∃ e : Equiv.Perm (Fin n), (k,G.submatrix e e) ∈ L ∨
        ∃ a ∈ bad, 2^(n-1)*k = a.d ∧ G.submatrix e e = a.matrix n

theorem findLive {r u k : ℕ} {bad : List Item} {L : Catalogue n}
    (hn : 2 ≤ n) (done : Refuted n bad) (full : Split n r u bad L)
    (above : r < k) (small : k ≤ u) {Y : Sq n} (s : Signs Y) (nm : Normal Y)
    (d : Y.det.natAbs = 2^(n-1)*k) (nz : Y.det ≠ 0) :
    ∃ e : Equiv.Perm (Fin n), (k,(gram Y).submatrix e e) ∈ L := by
  have c := candidate s nm nz
  rw [d] at c
  obtain ⟨a,i,j,h⟩ := route_actual hn above c
  obtain ⟨e,h'⟩ := full k above small _ c a i j h
  refine ⟨e,h'.resolve_right ?_⟩
  rw [← d]
  exact avoids done s e

theorem reduce {r u : ℕ} {bad : List Item} {L : Catalogue (n+1)}
    (hn : Odd (n+1)) (size : 2 ≤ n+1) (coarse : Upper (n+1) (2^n*u))
    (done : Refuted (n+1) bad) (covered : Split (n+1) r u bad L)
    (excluded : Excluded (n+1) L) :
    Upper (n+1) (2^n*r) := by
  intro X s
  by_contra! big
  obtain ⟨Y,hY,de,normal⟩ := normalise hn X s
  rw [← de] at big
  obtain ⟨k,better,eq⟩ := step_above hY r big
  have small : k ≤ u := le_of_mul_le_mul_left (eq ▸ coarse Y hY : 2^n*k ≤ 2^n*u) (by positivity)
  have p : Y.det ≠ 0 := by intro e; rw [e] at big; omega
  have p' : Yᵀ.det ≠ 0 := by rwa [det_transpose]
  obtain ⟨e,he⟩ := findLive size done covered better small hY normal eq p
  obtain ⟨f,hf⟩ := findLive size done covered better small (trans_sign hY)
    (trans_normal normal) (by rw [det_transpose];exact eq) p'
  have per := reorder Y e f
  have sw : Signs (Y.submatrix e f) := fun i j => hY _ _
  have nz : (Y.submatrix e f).det ≠ 0 := by
    intro zero
    have h := per.2.2
    rw [zero] at h
    omega
  have nz' : (Y.submatrix e f)ᵀ.det ≠ 0 := by rwa [det_transpose]
  have a := actual_safe sw nz
  have b := actual_safe (trans_sign sw) nz'
  have both := match_actual sw
  rw [per.1,per.2.2,eq] at a
  rw [per.2.1,det_transpose,per.2.2,eq] at b
  rw [per.1,per.2.1,per.2.2,eq] at both
  exact excluded k _ _ he hf a b both

/-- Only the residual catalogue and its two obligations are left as arguments. -/
theorem reduced27 (L : Catalogue 27)
    (hl : Split 27 198087192576 308234319090 removed27 L)
    (hx : Excluded 27 L) : Optimal 27 13293406466724593664 :=
  ⟨attained27,reduce (n:=26) ⟨13,rfl⟩ (by decide) interval27.2 refuted27 hl hx⟩

theorem reduced29 (L : Catalogue 29)
    (hl : Split 29 4429211904320 5870798230210 removed29 L)
    (hx : Excluded 29 L) : Optimal 29 1188957517256767569920 :=
  ⟨attained29,reduce (n:=28) ⟨14,rfl⟩ (by decide) interval29.2 refuted29 hl hx⟩

end Exact
