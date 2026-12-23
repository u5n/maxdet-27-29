import Closure.Layout
namespace Exact.Flat
open Matrix
variable {n k r d : ℕ} {G : Sq n} {s : SetN n} {a : ℤ}

def sharp (n r m : ℕ) (a v : ℤ) : Bool :=
  let p := P n a
  let b := B n a m
  let l := p*b
  let u := l*n - v
  decide (0 < p ∧ 0 < b ∧ 0 ≤ u ∧
    b*p^m * u^(n-m) < p*(l^(n-m) * cut n (r+1)))

theorem sharp_bound (c : Candidate G (2^(n-1)*k)) (pl : Plain G s a)
    {v : ℤ} (lower : ∀ i ∉ s,
      v ≤ B n a s.card * energy G s i - a * (weight G s i)^2)
    (test : sharp n r s.card a v = true) : k ≤ r := by
  simp only [sharp,decide_eq_true_eq] at test
  obtain ⟨hp,hb,hu,cmp⟩ := test
  have pos := mul_pos hp hb
  have ext := extend_all (s:=s) c pos hu (fun i miss => by
    rw [step c pl i miss]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left (lower i miss) _) (vol_pos c.pd _).le)
  have h := mul_le_mul_of_nonneg_left ext hp.le
  rw [← mul_assoc (P n a) (vol G s),exact_volume c pl hp] at h
  have e := lt_of_mul_lt_mul_left (h.trans_lt cmp) hp.le
  have lt := lt_of_mul_lt_mul_left e (pow_pos pos _).le
  rw [c.square] at lt
  by_contra! big
  exact lt.not_ge (pow_le_pow_left₀ (by positivity : (0:ℤ) ≤ ↑(2^(n-1)*(r+1) : ℕ))
    (by exact_mod_cast Nat.mul_le_mul_left (2^(n-1)) big) 2)

def cost27 (m : ℕ) : ℤ :=
  let b := B 27 (-1) m
  let t := min ((m:ℤ) - 4) b
  b*(m+8) + 2*t*((m:ℤ)-4)-t^2

def cost29 (m : ℕ) : ℤ := 28*((m:ℤ)+8) + 16*((m:ℤ)-1)

theorem quadratic27 {x b t : ℤ} (lo : -b ≤ t) (hi : t ≤ b)
    (m : 4 ∣ x-27) (ne : x ≠ -1) :
    b+2*t+8*(b-t) ≤ b*x^2-2*t*x := by
  have bp : 0 ≤ b := by omega
  rcases show x ≤ -5 ∨ 3 ≤ x by omega with l|r
  · have e : b*(x+3)-2*t ≤ 0 := by nlinarith
    nlinarith only [mul_nonneg_of_nonpos_of_nonpos (show x-3 ≤ 0 by omega) e]
  · have e : 0 ≤ b*(x+3)-2*t := by nlinarith
    nlinarith only [mul_nonneg (show 0 ≤ x-3 by omega) e]

theorem save27 {A : Sq 27} {t : SetN 27} (c : Candidate A d)
    (i : Fin 27) (miss : ∃ j ∈ t, A i j ≠ -1) :
    cost27 t.card ≤ B 27 (-1) t.card * energy A t i - (-1) * weight A t i ^ 2 := by
  let b := B 27 (-1) t.card
  let u := min ((t.card:ℤ)-4) b
  have small : t.card ≤ 27 := by simpa using Finset.card_le_univ t
  have lo : -b ≤ u := by unfold u b B P;omega
  have hi : u ≤ b := min_le_right _ _
  obtain ⟨j,hj,h⟩ := miss
  have one (x : Fin 27) : b+2*u+(if x=j then 8*(b-u) else 0) ≤
      b*A i x^2-2*u*A i x := by
    by_cases e : A i x = -1
    · have no : x ≠ j := by rintro rfl; contradiction
      rw [e,ite_eq_right no]
      linarith
    have l := quadratic27 lo hi (c.residue i x) e
    split <;> linarith
  have e := Finset.sum_le_sum (s:=t) (fun x _ => one x)
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,
    nsmul_eq_mul, Finset.sum_ite_eq',hj,↓reduceIte,← Finset.mul_sum] at e
  change (t.card:ℤ)*b+t.card*(2*u)+8*(b-u) ≤ b*energy A t i-2*u*weight A t i at e
  change b*(t.card+8) + 2*u*((t.card:ℤ)-4)-u^2 ≤ b*energy A t i - (-1)*weight A t i ^ 2
  linarith only [e,sq_nonneg (weight A t i + u)]

theorem save29 {A : Sq 29} {t : SetN 29} (c : Candidate A d)
    (i : Fin 29) (miss : ∃ j ∈ t, A i j ≠ 1) :
    cost29 t.card ≤ B 29 1 t.card * energy A t i - 1 * weight A t i ^ 2 := by
  obtain ⟨j,hj,h⟩ := miss
  have hv := (digits c (a:=1) (.inr rfl) (by decide) i j).2 h
  have one (x : Fin 29) : 44 ≤ 28*(A i x)^2 + (A i x - A i j)^2 := by
    by_cases y : A i x = 1
    · have := c.residue i j
      rcases show A i j ≤ -3 ∨ 5 ≤ A i j by omega with l|r <;> rw [y] <;> nlinarith
    have yy := (digits c (a:=1) (.inr rfl) (by decide) i x).2 y
    linarith only [yy,sq_nonneg (A i x - A i j)]
  let u := t.erase j
  have e := Finset.sum_le_sum (s:=u) (fun x _ => one x)
  simp only [sub_sq,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,
    nsmul_eq_mul,← Finset.sum_mul,← Finset.mul_sum] at e
  have card : (t.card:ℤ) = (u.card:ℤ)+1 := by
    exact_mod_cast (Finset.card_erase_add_one hj).symm
  have es : energy A t i = energy A u i + A i j ^ 2 :=
    (Finset.sum_erase_add t (fun x => A i x ^ 2) hj).symm
  have ws : weight A t i = weight A u i + A i j :=
    (Finset.sum_erase_add t (fun x => A i x) hj).symm
  unfold cost29 B P
  rw [card,es,ws]
  push_cast
  have var := cs A u i
  unfold energy weight at var ⊢
  linarith only [e,hv,var]

theorem endpoint {A : Sq 29} {t : SetN 29} (c : Candidate A d) (sz : t.card = 28)
    (i : Fin 29) : 56 * energy A t i - weight A t i^2 ≠ 2208 := by
  have lo (j) : 3 ≤ A i j^2+2*A i j := by
    have := c.residue i j
    rcases show A i j ≤ -3 ∨ 1 ≤ A i j by omega with l|r <;> nlinarith
  have up (j) : 6*A i j ≤ A i j^2+5 := by
    have := c.residue i j
    rcases show A i j ≤ 1 ∨ 5 ≤ A i j by omega with l|r <;> nlinarith
  have p := Finset.sum_le_sum (s:=t) (fun j _ => lo j)
  have q := Finset.sum_le_sum (s:=t) (fun j _ => up j)
  have u := cs A t i
  simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum,sz] at p q u
  push_cast at p q u
  intro bad
  let x := weight A t i
  let v := energy A t i
  change 28*3 ≤ v + 2*x at p
  change 6*x ≤ v + 28*5 at q
  change x^2 ≤ 28*v at u
  change 56*v-x^2 = 2208 at bad
  have le : v ≤ 78 := by omega
  have low : 19 ≤ x := by
    by_contra! lt
    nlinarith [show 0 ≤ x by omega]
  have high : x < 37 := by omega
  have chk : (List.range 37).all (fun y => decide (y < 19 ∨ ¬ (56:ℤ) ∣ (y:ℤ)^2+2208)) =
      true := by decide +kernel
  have e := decide_eq_true_eq.mp (List.all_eq_true.mp chk x.toNat (List.mem_range.mpr (by omega)))
  rw [Int.toNat_of_nonneg (by omega)] at e
  exact (e.resolve_left (by omega)) ⟨v,by omega⟩

theorem border28 {A : Sq 29} {t : SetN 29} (c : Candidate A (2^28*k))
    (sz : t.card = 28) (pl : Plain A t 1) :
    (7:ℕ)^13 ∣ k ∧ k ≤ 4941339530757 := by
  have h : tᶜ.card = 1 := by simp [Finset.card_compl,sz]
  obtain ⟨i,eq⟩ := Finset.card_eq_one.mp h
  have hi : i ∉ t := Finset.mem_compl.mp (eq.symm ▸ Finset.mem_singleton_self i)
  have all : insert i t = Finset.univ := (Finset.card_eq_iff_eq_univ _).mp
    (by rw [Finset.card_insert_of_notMem hi,sz,Fintype.card_fin])
  have v := exact_volume c pl (by decide)
  have e := step c pl i hi
  rw [all,vol_all,c.square,sz] at e
  rw [sz] at v
  let cost := 56 * energy A t i - weight A t i ^ 2
  have eqn : 16*(k:ℤ)^2 = (7^13:ℤ)^2 * (45472 - cost) := by
    have v' : vol A t = (28:ℤ)^27 * 56 := by norm_num [B,P] at v ⊢;omega
    rw [v'] at e
    unfold cost
    norm_num [B,P,mul_pow] at e ⊢
    linarith only [e]
  have dv : ((7^13:ℕ)^2) ∣ (16*k^2) := by
    have a : ((7^13:ℤ)^2) ∣ (16*(k:ℤ)^2) := ⟨_,eqn⟩
    exact_mod_cast a
  have fact : (7:ℕ)^13 ∣ k := (Nat.pow_dvd_pow_iff (n:=2) (by decide)).mp
    ((show Nat.Coprime ((7^13)^2) 16 by decide).dvd_of_dvd_mul_left dv)
  refine ⟨fact,?_⟩
  have cap := cap29 c
  have ne := endpoint c sz i
  by_contra! big
  have kk : k = 5038228541164 := by
    obtain ⟨z,hz⟩ := fact
    clear * - hz cap big
    norm_num at hz
    omega
  apply ne
  rw [kk] at eqn
  unfold cost at eqn
  norm_num at eqn
  linarith only [eqn]

theorem layout27 {A : Sq 27} (c : Candidate A (2^26*k))
    (high : 198087192576 < k) :
    k ≤ 264804945698 ∧ ∀ t : SetN 27, Plain A t (-1) → t.card ≤ 18 := by
  by_cases hit : ∃ i j : Fin 27, i ≠ j ∧ A i j = -1
  · obtain ⟨i,j,ne,e⟩ := hit
    classical
    let family := Finset.univ.filter (fun s : SetN 27 => Plain A s (-1))
    have mem : {i,j} ∈ family := Finset.mem_filter.mpr ⟨Finset.mem_univ _,e ▸ two c i j ne⟩
    obtain ⟨s,m,h⟩ := family.exists_max_image Finset.card ⟨_,mem⟩
    have pl := (Finset.mem_filter.mp m).2
    have start : 2 ≤ s.card := by simpa [ne] using h _ mem
    have ext (u) (hu : u ∉ s) : ∃ x ∈ s, A u x ≠ -1 := by
      by_contra! only
      have le := h (insert u s) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,add c pl u only⟩)
      rw [Finset.card_insert_of_notMem hu] at le
      omega
    have small : s.card ≤ 27 := by simpa using Finset.card_le_univ s
    have bound := sharp_bound c pl (fun u hu => save27 c u (ext u hu)) (r:=264804945698)
    have chk : (List.range 28).all (fun z => decide (z<2) ||
        sharp 27 264804945698 z (-1) (cost27 z) &&
        (decide (z<19) || sharp 27 198087192576 z (-1) (cost27 z))) = true := by
      decide +kernel
    have ok := List.all_eq_true.mp chk s.card (List.mem_range.mpr (by omega))
    simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨top,mid⟩ := ok.resolve_left (by omega)
    refine ⟨bound top,fun t pt => ?_⟩
    have sub := h t (Finset.mem_filter.mpr ⟨Finset.mem_univ _,pt⟩)
    rcases mid with left|right
    · omega
    exact (high.not_ge (sharp_bound c pl (fun u hu => save27 c u (ext u hu)) right)).elim
  refine ⟨missing c (by decide) (a:=-1) (.inl rfl) (by decide) hit (by decide +kernel),?_⟩
  intro t pt
  by_contra! many
  obtain ⟨i,j,hi,hj,ne⟩ := Finset.one_lt_card_iff.mp (show 1 < t.card by omega)
  exact hit ⟨i,j,ne,pt i hi j hj ne⟩

theorem smaller27 {A : Sq 27} (c : Candidate A (2^26*k)) : k ≤ 264804945698 := by
  rcases lt_or_ge 198087192576 k with high|low
  · exact (layout27 c high).1
  omega

theorem smaller29 {A : Sq 29} (c : Candidate A (2^28*k)) : k ≤ 5058187894931 := by
  by_cases hit : ∃ i j : Fin 29, i ≠ j ∧ A i j = 1
  · obtain ⟨i,j,ne,e⟩ := hit
    obtain ⟨s,h,pl,ext⟩ := largest c i j ne e
    have small : s.card ≤ 29 := by simpa using Finset.card_le_univ s
    by_cases top : s.card = 29
    · have v := exact_volume c pl (by decide)
      rw [top,show s = Finset.univ from (Finset.card_eq_iff_eq_univ s).mp (by simpa using top),
        vol_all,c.square] at v
      exact (full29 (k:=k) v).elim
    by_cases last : s.card = 28
    · exact (border28 c last pl).2.trans (by decide)
    have chk : (List.range 28).all (fun z =>
      decide (z<2) || sharp 29 5058187894931 z 1 (cost29 z)) = true := by decide +kernel
    have ok := List.all_eq_true.mp chk s.card (List.mem_range.mpr (by omega))
    rw [Bool.or_eq_true,decide_eq_true_eq] at ok
    exact sharp_bound c pl (fun u hu => save29 c u (ext u hu)) (ok.resolve_left (by omega))
  exact missing c (by decide) (a:=1) (.inr rfl) (by decide) hit (by decide +kernel)

theorem interval27 : Attained 27 13293406466724593664 ∧ Upper 27 (2^26 * 264804945698) :=
  ⟨attained27,unconditional ⟨13,rfl⟩ smaller27⟩
theorem interval29 : Attained 29 1188957517256767569920 ∧ Upper 29 (2^28 * 5058187894931) :=
  ⟨attained29,unconditional ⟨14,rfl⟩ smaller29⟩
end Exact.Flat
