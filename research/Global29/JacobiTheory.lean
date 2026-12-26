import Global29.JacobiKernel
import Exact.Basics
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat

/-!
# A quadratic character on the lower half of an odd residue system

For units modulo an odd m, multiplication permutes the nonzero
residues up to sign. The product of the signs is multiplicative. Only
this elementary version is needed, with no assumption of primality.
-/
namespace Global29.Jacobi
open Finset

def half (m : ℕ) := Icc 1 (m/2)
def fold (m x : ℕ) := if x%m ≤ m/2 then x%m else m-x%m
def tag (m x : ℕ) : ℤ := if x%m ≤ m/2 then 1 else -1
def char (a m : ℕ) : ℤ := ∏ i ∈ half m, tag m (a*i)

variable {a b i j m x y : ℕ}

theorem half_mem : i ∈ half m ↔ 1 ≤ i ∧ i ≤ m/2 := mem_Icc

theorem half_card (m : ℕ) : (half m).card = m/2 := by
  simp [half,Nat.card_Icc]

theorem tag_eq (eq : x ≡ y [MOD m]) : tag m x = tag m y := by
  rw [tag,tag,eq]

theorem char_eq (eq : x ≡ y [MOD m]) : char x m = char y m :=
  prod_congr rfl fun i _ => tag_eq (eq.mul_right i)

theorem char_square (a m : ℕ) : char a m * char a m = 1 := by
  rw [char,← prod_mul_distrib]
  refine prod_eq_one fun i _ => ?_
  unfold tag
  split <;> norm_num

private theorem no_zero (co : Nat.Coprime m a) (hi : i ∈ half m) : 0 < a*i%m := by
  have h := half_mem.mp hi
  by_contra! bad
  have dvd := co.dvd_mul_left.mp (Nat.dvd_of_mod_eq_zero (by omega : a*i%m=0))
  have e := Nat.le_of_dvd (by omega : 0 < i) dvd
  omega

private theorem sum_residue (eq : m ∣ x+y) (hx : 0 < x%m) :
    x%m + y%m = m := by
  have hm : 0 < m := by
    by_contra! bad
    rw [Nat.eq_zero_of_le_zero bad, zero_dvd_iff] at eq
    rw [Nat.eq_zero_of_le_zero bad,Nat.mod_zero] at hx
    omega
  have a := Nat.mod_lt x hm
  have b := Nat.mod_lt y hm
  have d : m ∣ x%m + y%m := by
    rw [Nat.dvd_iff_mod_eq_zero,← Nat.add_mod,Nat.mod_eq_zero_of_dvd eq]
  obtain ⟨k,e⟩ := d
  by_cases z : 2 ≤ k
  · have t := Nat.mul_le_mul_left m z
    omega
  rcases (show k=0 ∨ k=1 by omega) with rfl|rfl <;> simp only [Nat.mul_zero,Nat.mul_one] at e <;> omega

theorem tag_neg (odd : m%2=1) (eq : m ∣ x+y) (hx : 0 < x%m) :
    tag m x = -tag m y := by
  have eq := sum_residue eq hx
  unfold tag
  split_ifs <;> omega

theorem fold_in (co : Nat.Coprime m a) (hi : i ∈ half m) :
    fold m (a*i) ∈ half m := by
  have h := half_mem.mp hi
  have u := no_zero co hi
  have b := Nat.mod_lt (a*i) (show 0 < m by omega)
  rw [half_mem,fold]
  split <;> omega

private theorem residue_inj (co : Nat.Coprime m a) (hi : i ∈ half m) (hj : j ∈ half m)
    (e : a*i%m = a*j%m) : i=j := by
  have vi := half_mem.mp hi
  have vj := half_mem.mp hj
  exact (Nat.ModEq.cancel_left_of_coprime co e).eq_of_lt_of_lt (by omega) (by omega)

private theorem residue_diff (odd : m%2=1) (co : Nat.Coprime m a)
    (hi : i ∈ half m) (hj : j ∈ half m) (e : a*i%m+a*j%m=m) : False := by
  have vi := half_mem.mp hi
  have vj := half_mem.mp hj
  have z : m ∣ a*(i+j) := by
    rw [Nat.dvd_iff_mod_eq_zero,mul_add,Nat.add_mod,e,Nat.mod_self]
  have l := Nat.le_of_dvd (show 0 < i+j by omega) (co.dvd_mul_left.mp z)
  omega

theorem fold_inj (odd : m%2=1) (co : Nat.Coprime m a)
    (hi : i ∈ half m) (hj : j ∈ half m)
    (eq : fold m (a*i) = fold m (a*j)) : i=j := by
  have ai := Nat.mod_lt (a*i) (show 0 < m by omega)
  have aj := Nat.mod_lt (a*j) (show 0 < m by omega)
  unfold fold at eq
  split_ifs at eq <;> first
    | exact residue_inj co hi hj (by omega)
    | exact (residue_diff odd co hi hj (by omega)).elim

theorem fold_surj (odd : m%2=1) (co : Nat.Coprime m a) :
    ∀ j ∈ half m, ∃ i, ∃ _ : i ∈ half m, fold m (a*i) = j := by
  intro j hj
  obtain ⟨i,hi,e⟩ := surjOn_of_injOn_of_card_le (fun i => fold m (a*i))
    (s:=half m) (t:=half m) (fun _ hi => fold_in co hi)
    (fun _ hi _ hk e => fold_inj odd co hi hk e) le_rfl hj
  exact ⟨i,hi,e⟩

theorem tag_mul (odd : m%2=1) (ca : Nat.Coprime m a) (cb : Nat.Coprime m b)
    (hi : i ∈ half m) :
    tag m (a*b*i) = tag m (b*i) * tag m (a*fold m (b*i)) := by
  rw [mul_assoc]
  by_cases h : b*i%m ≤ m/2
  · rw [show tag m (b*i)=1 from ite_eq_left h,one_mul,fold,ite_eq_left h]
    exact tag_eq ((Nat.mod_modEq (b*i) m).symm.mul_left _)
  have z : m ∣ (b*i)+fold m (b*i) := by
    have hm : 0 < m := by omega
    rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,fold,ite_eq_right h,
      Nat.mod_eq_of_lt (show m-b*i%m < m by omega),
      Nat.add_sub_of_le (Nat.mod_lt (b*i) hm).le,Nat.mod_self]
  rw [show tag m (b*i) = -1 from ite_eq_right h,neg_one_mul]
  apply tag_neg odd
  · rw [← mul_add];exact dvd_mul_of_dvd_right z _
  rw [← mul_assoc]
  exact no_zero (ca.mul_right cb) hi

theorem char_mul (odd : m%2=1) (ca : Nat.Coprime m a) (cb : Nat.Coprime m b) :
    char (a*b) m = char a m * char b m := by
  unfold char
  rw [mul_comm (∏ i ∈ half m, tag m (a*i))]
  have perm : (∏ i ∈ half m, tag m (a*fold m (b*i))) = ∏ i ∈ half m, tag m (a*i) :=
    prod_bij (fun i _ => fold m (b*i)) (fun _ hi => fold_in cb hi)
      (fun _ hi _ hj e => fold_inj odd cb hi hj e) (fold_surj odd cb) (fun _ _ => rfl)
  rw [← perm,← prod_mul_distrib]
  exact prod_congr rfl fun _ hi => tag_mul odd ca cb hi

theorem char_neg (odd : m%2=1) (co : Nat.Coprime m a) (lt : a < m) :
    char (m-a) m = (-1:ℤ)^(m/2)*char a m := by
  unfold char
  rw [← half_card m,← prod_const,← prod_mul_distrib]
  refine prod_congr rfl fun i hi => ?_
  rw [neg_one_mul]
  have e : m ∣ (a*i)+((m-a)*i) := by
    rw [← add_mul,Nat.add_sub_of_le lt.le]
    exact dvd_mul_right _ _
  rw [tag_neg odd e (no_zero co hi),neg_neg]

#print axioms char_mul
#print axioms char_neg
end Global29.Jacobi


/-!
# Reciprocity by counting lattice points in a rectangle

This direct proof works with odd coprime moduli, including composites.
It avoids both primality tests and a table of primes in the checker.
-/
namespace Global29.Jacobi
open Finset
variable {a b c m : ℕ}

private theorem sign_pow (m : ℕ) : (-1:ℤ)^(2*m) = 1 := by
  rw [pow_mul]
  norm_num

private theorem parity (odd : m%2=1) (x : ℕ) :
    tag m x = (-1:ℤ)^(x+fold m x+x/m) := by
  have h := Nat.mod_add_div x m
  have e := congrArg (fun t => t*(x/m)) (show m=2*(m/2)+1 by omega)
  unfold tag fold
  split
  · rw [show x+x%m+x/m=2*(x%m+(m/2+1)*(x/m)) by nlinarith only [h,e],sign_pow]
  have v := Nat.sub_add_cancel (Nat.mod_lt x (show 0<m by omega)).le
  rw [show x+(m-x%m)+x/m=2*(m/2+(m/2+1)*(x/m))+1 by
      nlinarith only [h,e,v,show m=2*(m/2)+1 by omega],pow_succ,sign_pow,one_mul]

def below (a m : ℕ) := ∑ i ∈ half m, a*i/m

theorem eisenstein (odd : m%2=1) (oa : a%2=1) (co : Nat.Coprime m a) :
    char a m = (-1:ℤ)^(below a m) := by
  have perm : (∑ i ∈ half m, fold m (a*i)) = ∑ i ∈ half m, i :=
    sum_bij (fun i _ => fold m (a*i)) (fun _ hi => fold_in co hi)
      (fun _ hi _ hj e => fold_inj odd co hi hj e) (fold_surj odd co) (fun _ _ => rfl)
  have even : (a+1)*(∑ i ∈ half m, i) = 2*((a/2+1)*(∑ i ∈ half m, i)) := by
    rw [← mul_assoc,show 2*(a/2+1)=a+1 by omega]
  simp only [char,parity odd,prod_pow_eq_pow_sum,sum_add_distrib,perm]
  rw [← Finset.mul_sum,← add_one_mul,even,pow_add,sign_pow,one_mul]
  rfl

private theorem below_row (a : ℕ) {i : ℕ} (hi : i ∈ half b) :
    a*i/b = ∑ j ∈ half a, if b*j ≤ a*i then (1:ℕ) else 0 := by
  have info := half_mem.mp hi
  have pos : 0<b := by omega
  have bound : a*i/b ≤ a/2 := by
    rw [Nat.le_div_iff_mul_le (by decide : 0 < 2)]
    apply le_of_mul_le_mul_left _ pos
    nlinarith only [Nat.div_mul_le_self (a*i) b,
      Nat.mul_le_mul_left a (show 2*i ≤ b by omega)]
  have filt : (half a).filter (fun j => b*j ≤ a*i) = Icc 1 (a*i/b) := by
    ext j
    rw [mem_filter,half_mem,mem_Icc,mul_comm b j,← Nat.le_div_iff_mul_le pos]
    omega
  rw [← sum_filter,filt,sum_const,Nat.card_Icc]
  simp

theorem rectangle (co : Nat.Coprime b a) : below a b + below b a = a/2*(b/2) := by
  have rows (x y : ℕ) : below x y =
      ∑ i ∈ half y, ∑ j ∈ half x, if y*j ≤ x*i then (1:ℕ) else 0 :=
    sum_congr rfl fun _ hi => below_row _ hi
  rw [rows,rows b a,sum_comm (s:=half b) (t:=half a),← sum_add_distrib]
  calc
    _ = ∑ j ∈ half a, ∑ _i ∈ half b, (1:ℕ) := by
      refine sum_congr rfl fun j _ => ?_
      rw [← sum_add_distrib]
      refine sum_congr rfl fun i hi => ?_
      have ne : b*j ≠ a*i := by
        intro e
        have l := half_mem.mp hi
        have dv := co.dvd_mul_left.mp (show b ∣ a*i from ⟨j,e.symm⟩)
        have := Nat.le_of_dvd (show 0 < i by omega) dv
        omega
      split_ifs <;> omega
    _ = _ := by simp [half_card]

theorem reciprocity (ob : b%2=1) (oa : a%2=1) (co : Nat.Coprime b a) :
    char a b = (-1:ℤ)^(a/2*(b/2))*char b a := by
  have h : char a b * char b a = (-1:ℤ)^(a/2*(b/2)) := by
    rw [eisenstein ob oa co,eisenstein oa ob co.symm,← pow_add,rectangle co]
  rw [← h,mul_assoc,char_square,mul_one]

private theorem sign_mul (ob : b%2=1) (oc : c%2=1) (a : ℕ) :
    (-1:ℤ)^(a*(b*c/2)) = (-1:ℤ)^(a*(b/2)) * (-1:ℤ)^(a*(c/2)) := by
  have e : b*c/2 = 2*(b/2)*(c/2)+b/2+c/2 := by
    have p : b*c = 2*(2*(b/2)*(c/2)+b/2+c/2)+1 := by
      conv_lhs =>
        rw [show b=2*(b/2)+1 by omega,show c=2*(c/2)+1 by omega]
      ring
    omega
  rw [show a*(b*c/2)=2*(a*(b/2)*(c/2))+a*(b/2)+a*(c/2) by rw [e];ring,
    pow_add,pow_add,sign_pow,one_mul]

theorem right_mul_odd (oa : a%2=1) (ob : b%2=1) (oc : c%2=1)
    (co : Nat.Coprime (b*c) a) : char a (b*c) = char a b * char a c := by
  have u := Nat.coprime_mul_iff_left.mp co
  have bc : b*c%2=1 := by rw [Nat.mul_mod,ob,oc]
  rw [reciprocity bc oa co,char_mul oa u.1.symm u.2.symm,
    reciprocity ob oa u.1,reciprocity oc oa u.2,sign_mul ob oc]
  ring

theorem right_mul (ob : b%2=1) (oc : c%2=1)
    (co : Nat.Coprime (b*c) a) : char a (b*c) = char a b * char a c := by
  by_cases oa : a%2=1
  · exact right_mul_odd oa ob oc co
  have bc : b*c%2=1 := by rw [Nat.mul_mod,ob,oc]
  have oa' : (b*c+a)%2=1 := by rw [Nat.add_mod,bc];omega
  have co' : Nat.Coprime (b*c) (b*c+a) := by simpa using co
  have f := right_mul_odd oa' ob oc co'
  have e : b*c+a ≡ a [MOD b*c] := by simp
  rwa [char_eq e,char_eq (e.of_dvd (dvd_mul_right b c)),char_eq
    (e.of_dvd (dvd_mul_left c b))] at f

#print axioms reciprocity
#print axioms right_mul
end Global29.Jacobi


/-!
# Soundness of the bounded reciprocal computation
-/
namespace Global29.Jacobi

variable {a b m : ℕ}

private theorem half_sign (ob : b%2=1) :
    (-1:ℤ)^(b/2) = if b%4 = 3 then -1 else 1 := by
  split
  · rw [show b/2=2*(b/4)+1 by omega,pow_succ,pow_mul]
    norm_num
  rw [show b/2=2*(b/4) by omega,pow_mul]
  norm_num

theorem reciprocal (ob : b%2=1) (oa : a%2=1) (co : Nat.Coprime b a) :
    char a b = if flip a b then -char (b%a) a else char (b%a) a := by
  rw [reciprocity ob oa co,← char_eq (Nat.mod_modEq b a),pow_mul,half_sign oa]
  by_cases z : a%4=3
  · rw [ite_eq_left z,half_sign ob]
    by_cases w : b%4=3 <;> simp [flip,z,w]
  simp [flip,z]

theorem return_sign (ob : b%2=1) (co : Nat.Coprime b a) (lt : a<b) :
    let c := if a%2=1 then a else b-a
    let u := char (b%c) c
    char a b = if flip c b != (a%2 == 0 && b%4 == 3) then -u else u := by
  dsimp only
  by_cases oa : a%2=1
  · simpa [oa] using reciprocal ob oa co
  have ox : (b-a)%2=1 := by omega
  have h := reciprocal ob ox (show Nat.Coprime b (b-a) from
    (Nat.gcd_self_sub_right lt.le).trans co)
  rw [char_neg ob co lt,half_sign ob] at h
  rw [ite_eq_right oa]
  have z : a%2=0 := by omega
  cases f : flip (b-a) b <;> by_cases w : b%4=3 <;> simp [z,w,f] at h ⊢ <;> omega

theorem correct (ob : b%2=1) (co : Nat.Coprime b a) (lt : a<b) (n : ℕ) :
    scan a b n ≠ 0 → char a b = scan a b n := by
  induction n generalizing a b with
  | zero => simp [scan]
  | succ n ih =>
    intro live
    rw [scan] at live ⊢
    by_cases h : b=1
    · subst b
      simp [char,half]
    rw [ite_eq_right h] at live ⊢
    by_cases ha : a=0
    · rw [ite_eq_left ha] at live
      contradiction
    rw [ite_eq_right ha] at live ⊢
    let c := if a%2=1 then a else b-a
    have oc : c%2=1 := by unfold c;split <;> omega
    have cg : Nat.Coprime b c := by
      unfold c
      split
      · exact co
      exact (Nat.gcd_self_sub_right lt.le).trans co
    have u : Nat.Coprime c (b%c) := by
      change Nat.gcd c (b%c)=1
      rw [Nat.gcd_comm,← Nat.gcd_rec]
      exact cg.symm
    have z : scan (b%c) c n ≠ 0 := by
      intro zero
      apply live
      change (if flip c b != (a%2 == 0 && b%4 == 3) then
        -scan (b%c) c n else scan (b%c) c n) = 0
      rw [zero,neg_zero,ite_self]
    have given := ih oc u (Nat.mod_lt _ (by omega)) z
    rw [return_sign ob co lt]
    dsimp only
    rw [show char (b%c) c = scan (b%c) c n from given]

theorem dropped {D e m : ℕ} (ok : drop D e m = true) :
    m%2=1 ∧ e%m=0 ∧ Nat.Coprime m (e/m) ∧
    ∃ a : ℕ, m ∣ D+a ∧ Nat.Coprime m a ∧ char a m = -1 := by
  simp only [drop,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨om,div⟩,cp⟩,co⟩,neg⟩ := ok
  let a := m-D%m
  have z := Nat.mod_lt D (show 0<m by omega)
  have ca : Nat.Coprime m a := by
    change Nat.gcd m (m-D%m)=1
    rw [Nat.gcd_self_sub_right z.le,Nat.gcd_comm,← Nat.gcd_rec]
    exact co
  have c : Nat.Coprime m (a%m) := by
    change Nat.gcd m (a%m)=1
    rw [Nat.gcd_comm,← Nat.gcd_rec]
    exact ca
  refine ⟨om,div,cp,a,?_,ca,?_⟩
  · have h := Nat.mod_add_div D m
    exact ⟨1+D/m,by unfold a;rw [mul_add,mul_one];omega⟩
  rw [← char_eq (Nat.mod_modEq a m),correct om c (Nat.mod_lt _ (by omega)) 128]
  · exact neg
  rw [show scan (a%m) m 128 = -1 from neg]
  decide

#print axioms dropped
end Global29.Jacobi


/-!
# Negative character on a coprime factor of a sum of squares

If e is a sum of squares dⱼ² and each e vⱼ has form D dⱼ² + hⱼ²,
then no unitary odd divisor m of e coprime to D can carry negative
character on −D. A prime with negative character must divide every
dⱼ and hⱼ. Removing its square preserves the hypothesis.
-/
namespace Global29.Jacobi

variable {a b m k D : ℕ}

theorem odd_divisor (om : m%2=1) (dv : k ∣ m) : k%2=1 := by
  obtain ⟨u,rfl⟩ := dv
  rw [Nat.mul_mod] at om
  by_contra! z
  rw [show k%2=0 by omega,zero_mul] at om
  omega

theorem negative_prime (om : m%2=1) (co : Nat.Coprime m a) (neg : char a m = -1) :
    ∃ p : ℕ, Nat.Prime p ∧ p ∣ m ∧ char a p = -1 := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    have one : m ≠ 1 := by
      rintro rfl
      norm_num [char,half] at neg
    obtain ⟨p,prime,dv⟩ := Nat.exists_prime_and_dvd one
    by_cases bad : char a p = -1
    · exact ⟨p,prime,dv,bad⟩
    have pos : char a p = 1 := by
      rcases sq_eq_one_iff.mp (show char a p ^2 = 1 by rw [sq,char_square]) with e|e
      · exact e
      contradiction
    obtain ⟨q,rfl⟩ := dv
    have qp : p ∣ p*q := dvd_mul_right _ _
    have qq : q ∣ p*q := dvd_mul_left _ _
    have lt : q < p*q := by
      have nz : 0 < q := by by_contra! h;rw [Nat.eq_zero_of_le_zero h,mul_zero] at om;omega
      nlinarith only [Nat.mul_le_mul_right q prime.two_le,nz]
    rw [right_mul (odd_divisor om qp) (odd_divisor om qq) co,pos,one_mul] at neg
    obtain ⟨r,pr,dv,hr⟩ := ih q lt (odd_divisor om qq) (co.coprime_dvd_left qq) neg
    exact ⟨r,pr,dv.trans qq,hr⟩

theorem inert_mod (p : ℕ) (pr : p.Prime) (op : p%2=1) (co : Nat.Coprime p a)
    (bad : char a p = -1) {u v : ℕ} (eq : a*(u*u) ≡ v*v [MOD p]) :
    p ∣ u ∧ p ∣ v := by
  by_cases hu : p ∣ u
  · have h := eq.symm.trans (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hu _) _).modEq_zero_nat
    exact ⟨hu,pr.dvd_of_dvd_pow (n:=2) (by rw [sq];exact Nat.modEq_zero_iff_dvd.mp h)⟩
  have cu := pr.coprime_iff_not_dvd.mpr hu
  have cv : Nat.Coprime p v := by
    apply pr.coprime_iff_not_dvd.mpr
    intro hv
    have h := eq.trans (dvd_mul_of_dvd_left hv _).modEq_zero_nat
    have ca := co.mul_right (cu.mul_right cu)
    exact pr.coprime_iff_not_dvd.mp ca (Nat.modEq_zero_iff_dvd.mp h)
  have h := char_eq eq
  rw [char_mul op co (cu.mul_right cu),char_mul op cu cu,char_mul op cv cv,char_square,
    char_square,bad] at h
  norm_num at h

theorem inert (p : ℕ) (pr : p.Prime) (op : p%2=1) (co : Nat.Coprime p a)
    (bad : char a p = -1) (cong : p ∣ D+a) {u v : ℤ}
    (h : (p:ℤ) ∣ (D:ℤ)*u^2+v^2) :
    (p:ℤ) ∣ u ∧ (p:ℤ) ∣ v := by
  have e : (p:ℤ) ∣ v^2-(a:ℤ)*u^2 := by
    have dvd : (p:ℤ) ∣ (D:ℤ)+a := by exact_mod_cast cong
    convert dvd_sub h (dvd_mul_of_dvd_left dvd (u^2)) using 1
    ring
  have eq : a*(u.natAbs*u.natAbs) ≡ v.natAbs*v.natAbs [MOD p] := by
    rw [Nat.modEq_iff_dvd]
    simpa only [Int.natCast_mul,Int.natCast_pow,← sq,Int.natCast_natAbs,sq_abs] using e
  obtain ⟨x,y⟩ := inert_mod p pr op co bad eq
  exact ⟨Int.ofNat_dvd_left.mpr x,Int.ofNat_dvd_left.mpr y⟩

def Frame (D e : ℕ) : Prop :=
  ∃ u v w : Fin 29 → ℤ, (e:ℤ) = ∑ i, (u i)^2 ∧
    ∀ i, (e:ℤ)*w i = (D:ℤ)*(u i)^2 + (v i)^2

theorem no_frame (om : m%2=1) (co : Nat.Coprime m a) (bad : char a m = -1)
    (cong : m ∣ D+a) (unit : Nat.Coprime m k) (h : Frame D (m*k)) : False := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    obtain ⟨p,pr,pm,neg⟩ := negative_prime om co bad
    obtain ⟨u,v,w,sum,eq⟩ := h
    have pp : (p:ℤ) ∣ ((m*k:ℕ):ℤ) := by exact_mod_cast dvd_mul_of_dvd_left pm k
    have div (i : Fin 29) : (p:ℤ) ∣ u i ∧ (p:ℤ) ∣ v i := by
      apply inert p pr (odd_divisor om pm) (co.coprime_dvd_left pm) neg (pm.trans cong)
      rw [← eq i]
      exact dvd_mul_of_dvd_left pp _
    choose x ux using fun i => (div i).1
    choose y vy using fun i => (div i).2
    have sqr : p^2 ∣ m*k := by
      have z : (p:ℤ)^2 ∣ ((m*k:ℕ):ℤ) := by
        rw [sum]
        exact Finset.dvd_sum fun i _ => pow_dvd_pow_of_dvd (div i).1 _
      exact_mod_cast z
    have dv : p^2 ∣ m := ((unit.coprime_dvd_left pm).pow_left 2).dvd_mul_right.mp sqr
    obtain ⟨n,rfl⟩ := dv
    have sn : n ∣ p^2*n := dvd_mul_left _ _
    have small : n < p^2*n := by
      have nz : 0 < n := by by_contra! h;rw [Nat.eq_zero_of_le_zero h,mul_zero] at om;omega
      nlinarith only [Nat.mul_le_mul_right n (show 2 ≤ p^2 by nlinarith [pr.two_le]),nz]
    have on' := odd_divisor om sn
    have cp := co.coprime_dvd_left pm
    have op := odd_divisor om pm
    rw [right_mul (odd_divisor om (dvd_mul_right _ _)) on' co,sq,
      right_mul op op (cp.mul_left cp),char_square,one_mul] at bad
    apply ih n small on' (co.coprime_dvd_left sn) bad (sn.trans cong) (unit.coprime_dvd_left sn)
    have pn : (p:ℤ)^2 ≠ 0 := by have := pr.pos;positivity
    refine ⟨x,y,w,?_,?_⟩
    · apply mul_left_cancel₀ pn
      rw [Finset.mul_sum]
      simpa only [ux,mul_pow,Nat.cast_mul,Nat.cast_pow,mul_assoc] using sum
    intro i
    apply mul_left_cancel₀ pn
    specialize eq i
    rw [ux i,vy i] at eq
    push_cast at eq ⊢
    linear_combination eq

theorem Frame.no_drop {e : ℕ} (h : Frame D e) (m : ℕ) : drop D e m ≠ true := by
  intro yes
  obtain ⟨om,dv,unit,a,cong,co,bad⟩ := dropped yes
  exact no_frame om co bad cong unit (by rw [Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero dv)];exact h)

#print axioms Frame.no_drop
end Global29.Jacobi
