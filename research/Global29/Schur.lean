import Global29.SchurSummary
import Global29.SchurScalar
import Global29.Local
import Cover.Encoding

/-!
# Certified paired-border rejection at order 29

The old principal determinant is maximal among all 27-row principal
determinants. The checker uses this assumption only through the
single-exchange inequalities. It reads an entire placed matrix via
its lossless code. No assumption about enumerated completions enters
the theorem.
-/
namespace Global29.Schur
open Matrix Exact Upper29 Upper29.Cover

variable {p : Plan} {G : Sq 29} {R : Set29} {i j : I} {d : ℕ}
  {w : Fin 27 → I} {z v : Vec 27} {key0 : ℤ}

structure Context (p : Plan) (G : Sq 29) (R : Set29) (w : Fin 27 → I) (d : ℕ) : Prop where
  h : Data p
  alg : p.page.Valid p.g 27 goal
  screen : p.screen.check p.page = true
  done : p.done = true
  c : Candidate G d
  mx : Maximum G R
  place : Place G R (p.g.mat 27) w

namespace Context

theorem pos (s : Context p G R w d) : 0 < p.D := by
  have e : vol G R = p.D := s.place.det.trans s.alg.det
  rw [← e];exact vol_pos s.c.pd R

theorem inverse (s : Context p G R w d) : p.g.mat 27 * p.mat = p.W • (1 : Sq 27) :=
  s.h.inv (s.place.sym s.c)

theorem placedPD (s : Context p G R w d) : (p.g.mat 27).PosDef := by
  have eq : p.g.mat 27 = G.submatrix w w :=
    Matrix.ext (fun i j => (s.place.cell i j).symm)
  rw [eq]
  exact s.c.pd.submatrix s.place.inj

theorem pass (s : Context p G R w d) (new : i ∉ R) :
    p.screen.allow (vol G (insert i R)).toNat = true := by
  obtain ⟨X,rfl⟩ := s.c.integral
  exact Screen.safe s.screen s.alg s.c s.place new

theorem single (s : Context p G R w d) (new : i ∉ R) (zi : Upper29.row G w i = line z) :
    0 < (p.summary z).E ∧ 1000*(p.summary z).E ≤ 28076*p.W ∧
    (p.lo*p.W < 1000*(p.summary z).E → p.approve (p.summary z) = true) := by
  have eq : p.W * vol G (insert i R) = p.D*(p.summary z).E := by
    rw [schur_one s.place s.c s.inverse new,zi,s.h.diagonal,s.alg.det]
    rfl
  have pv := vol_pos s.c.pd (insert i R)
  have pos : 0 < (p.summary z).E := pos_of_mul_pos_right
    (eq ▸ mul_pos s.h.scale pv : 0 < p.D*(p.summary z).E) s.pos.le
  have cut (k : Fin 27) :
      p.mat k k * (p.summary z).E + ((p.mat *ᵥ line z) k)^2 ≤ p.W^2 := by
    have a := schur_delete s.place s.c s.mx s.inverse s.h.sym s.h.scale new k
    rw [zi,s.h.diagonal] at a
    exact a
  have top : 1000*(p.summary z).E ≤ 28076*p.W := by
    let k : Fin 27 := ⟨p.q,by have := s.h.q;have := s.h.m;omega⟩
    exact s.h.upper pos (le_trans (le_add_of_nonneg_right (sq_nonneg _)) (cut k))
  refine ⟨pos,top,fun big => s.h.accept s.done z ?_ big top ?_⟩
  · exact budget (s.place.sym s.c) s.placedPD s.h.narrow s.h.scale s.inverse
      s.h.low s.h.cap z (by rw [show (fun i => 1+4*z i) = line z from rfl,s.h.diagonal];exact big)
  rw [Plan.viable,Bool.and_eq_true,every_iff]
  constructor
  · have scale : 0 < p.W.toNat := by have := s.h.scale;omega
    rw [← eq,Int.toNat_mul s.h.scale.le pv.le,Nat.mul_div_cancel_left _ scale]
    exact s.pass new
  intro j hj
  let k : Fin p.n := ⟨j,hj⟩
  have a := cut (p.H k)
  rw [s.h.out] at a
  have idx : (p.H k).val = p.ex k := Nat.mod_eq_of_lt (by
    have := s.h.size
    unfold Plan.ex
    split <;> omega)
  rw [Plan.mat,Matrix.of_apply,idx,sq,sq] at a
  exact decide_eq_true a

theorem paired (s : Context p G R w d) (high : goal < G.det)
    (ni : i ∉ R) (nj : j ∉ R) (ne : i ≠ j)
    (zi : Upper29.row G w i = line z) (vj : Upper29.row G w j = line v)
    (le : (p.summary z).E ≤ (p.summary v).E) : False := by
  obtain ⟨xp,_,x⟩ := s.single ni zi
  obtain ⟨yp,_,y⟩ := s.single nj vj
  let F := edge p.mat p.W G w i j
  have e : p.W^2 * (d:ℤ)^2 = p.D * ((p.summary z).E*(p.summary v).E - F^2) := by
    rw [← s.c.square,schur_two s.place s.c s.inverse ni nj ne,s.alg.det,zi,vj,
      s.h.diagonal,s.h.diagonal]
    rfl
  rw [s.c.square] at high
  have low : p.target < p.D*((p.summary z).E*(p.summary v).E-F^2) := by
    rw [Plan.target,← e,mul_comm goal]
    exact mul_lt_mul_of_pos_left high (sq_pos_of_pos s.h.scale)
  have acceptedY := y (s.h.higher s.pos yp low le)
  have peak : (p.summary v).E ≤ p.peak :=
    of_decide_eq_true (Bool.and_eq_true _ _ |>.mp acceptedY).1
  have acceptedX := x (s.h.lower s.pos xp low peak)
  exact pair_elim s.h.scale s.pos high e acceptedX acceptedY
    xp le (s.h.residue w zi vj)

end Context

theorem reject (legal : p.legal key0 = true) (done : p.done = true)
    (c : Candidate G d) (mx : Maximum G R)
    (place : Presented G R key0 w) (high : goal < G.det) : False := by
  simp only [Plan.legal,Bool.and_eq_true,beq_iff_eq] at legal
  obtain ⟨⟨⟨⟨suitable,key⟩,alg⟩,screen⟩,data⟩ := legal
  have h : Context p G R w d := ⟨Data.from_checked data,Page.verified alg,screen,done,c,mx,
    place.place c suitable key⟩
  obtain ⟨i,j,ne,ni,nj,_⟩ := last_two (show R.card+2=29 by rw [h.place.card,Fintype.card_fin])
  obtain ⟨z,zi⟩ := row_line c w i
  obtain ⟨v,vj⟩ := row_line c w j
  rcases le_total (p.summary z).E (p.summary v).E with a|a
  · exact h.paired high ni nj ne zi vj a
  exact h.paired high nj ni ne.symm vj zi a

#check reject
#print axioms reject
end Global29.Schur
