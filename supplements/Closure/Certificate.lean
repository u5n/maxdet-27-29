import Closure.Quadratic
namespace Exact.Quadratic
open Matrix
variable {n : ℕ}

/-- The matrix, the exact triangular left multiplier, a partition, and
the diagonal plus block-constant expansion of A² + bA. -/
structure Input where
  raw : Coeff
  L : Coeff
  first : ℕ
  rest : List ℕ
  label : List ℕ
  cells : Coeff
  offset : Vec
  pivot : ℕ

namespace Input
def dim (t : Input) := t.rest.length+1
def sizes (t : Input) := t.first::t.rest
def A (t : Input) (n : ℕ) := table n t.raw
def rawAt (t : Input) (i j : ℕ) := get (t.raw[i]?.getD []) j
def cellAt (t : Input) (i j : ℕ) := get (t.cells[i]?.getD []) j
def idx (t : Input) (i : ℕ) := (t.label[i]?.getD 0) % t.dim
def f (t : Input) (i : Fin n) : Fin t.sizes.length :=
  ⟨t.idx i.val,Nat.mod_lt _ (Nat.succ_pos _)⟩
def mulAt (t : Input) (n i j : ℕ) :=
  total (fun k => lval t.L i k * t.rawAt k j) n
def triangle (t : Input) (n k : ℕ) : Bool :=
  let l := prod (fun i => lval t.L i i) n
  let r := prod (fun i => t.mulAt n i i) n
  decide (l ≠ 0) && decide (r = l * cut n k) &&
    (List.range n).all (fun i => (List.range i).all (fun j => decide (t.mulAt n i j = 0)))
def squareAt (t : Input) (n : ℕ) (b : ℤ) (i j : ℕ) :=
  total (fun x => t.rawAt i x * t.rawAt x j) n + b * t.rawAt i j
def model (t : Input) (i j : ℕ) :=
  t.cellAt (t.idx i) (t.idx j) + if i = j then get t.offset i else 0
def entries (t : Input) (n : ℕ) (b : ℤ) :=
  (List.range n).all fun i => (List.range n).all fun j =>
    decide (4 ∣ t.rawAt i j - n) && decide (t.squareAt n b i j = t.model i j)

def count (f : ℕ → ℕ) (j : ℕ) : ℕ → ℕ
  | 0 => 0
  | l+1 => count f j l + if f l = j then 1 else 0

theorem count_fin (f : ℕ → ℕ) (j n : ℕ) :
    count f j n = ∑ i : Fin n, if f i.val = j then 1 else (0:ℕ) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if f i = j then 1 else (0:ℕ))]
  induction n with
  | zero => simp [count]
  | succ n ih => rw [count,ih,Finset.sum_range_succ]

def boxes (t : Input) (n : ℕ) :=
  (List.finRange t.sizes.length).all fun a => decide (count t.idx a.val n = t.sizes[a])

def diag (t : Input) (n : ℕ) (target : ℤ) :=
  decide (t.pivot < n) &&
  decide (total (fun l => t.model t.pivot l * t.rawAt l t.pivot) n = target)

def omitted (t : Input) (n : ℕ) (target : ℤ) :=
  clear t.sizes t.cellAt (fun _ => 0) (target - total (get t.offset) n)

theorem det {t : Input} {k : ℕ} (h : t.triangle n k = true) :
    (t.A n).det = cut n k := by
  let L := lower n t.L
  have hv (i j : Fin n) : (L * t.A n) i j = t.mulAt n i.val j.val := by
    rw [Matrix.mul_apply,mulAt,total_fin]
    rfl
  simp only [triangle,Bool.and_eq_true,decide_eq_true_eq,prod_eq,
    List.all_eq_true,List.mem_range] at h
  obtain ⟨⟨nz,eq⟩,zeros⟩ := h
  have lo : L.IsLowerTriangular := by
    intro i j lt
    change lval t.L i.val j.val = 0
    exact ite_eq_right (Nat.not_le.mpr lt)
  have up : (L * t.A n).IsUpperTriangular := by
    intro i j lt
    rw [hv]
    exact zeros i.val i.isLt j.val lt
  have dl : L.det = ∏ i : Fin n, lval t.L i.val i.val := L.det_of_isLowerTriangular lo
  have du : (L * t.A n).det = ∏ i : Fin n, t.mulAt n i.val i.val := by
    rw [Matrix.det_of_isUpperTriangular up]
    simp only [hv]
  rw [← dl] at nz
  rw [← du,← dl, Matrix.det_mul] at eq
  exact mul_left_cancel₀ nz eq

def poly (A : Sq n) (b : ℤ) := A^2 + b • A

theorem expand_model {t : Input} {b : ℤ} (h : t.entries n b = true) :
    (∀ i j, 4 ∣ t.A n i j - n) ∧
    ∀ i j, poly (t.A n) b i j = t.model i.val j.val := by
  simp only [entries,List.all_eq_true,List.mem_range,Bool.and_eq_true,decide_eq_true_eq] at h
  refine ⟨fun i j => (h _ i.isLt _ j.isLt).1,fun i j => ?_⟩
  rw [poly,sq,Matrix.add_apply,Matrix.mul_apply,Matrix.smul_apply,smul_eq_mul,
    ← (h _ i.isLt _ j.isLt).2,squareAt,total_fin]
  rfl

theorem missed {t : Input} {b target : ℤ} (h : t.entries n b = true)
    (sizesOk : t.boxes n = true) (skip : t.omitted n target = true)
    {v : Fin n → ℤ} (sg : ∀ i, PM (v i)) : form (poly (t.A n) b) v ≠ target := by
  have e (i j : Fin n) : poly (t.A n) b i j =
      t.cellAt (t.f i).val (t.f j).val + if i = j then get t.offset i.val else 0 := by
    simp only [(expand_model h).2,model,Fin.val_inj]
    rfl
  have per (a : Fin t.sizes.length) : amount (n:=n) t.f a = t.sizes[a] := by
    have p := (List.all_eq_true.mp sizesOk) a (List.mem_finRange _)
    rw [decide_eq_true_eq,count_fin] at p
    simp only [amount,← Fin.val_inj]
    exact p
  have range (a : Fin t.sizes.length) : sumPart t.f v a ∈ digits t.sizes[a] :=
    per a ▸ sumPart_box t.f sg a
  unfold omitted at skip
  rw [total_fin] at skip
  have chk := clear_sound skip (sumPart t.f v) range
  rw [decompose t.f sg t.cellAt (fun i => get t.offset i.val) _ e]
  omega
end Input

def Verified (k : ℕ) (b z : ℤ) (G : Sq n) : Prop :=
  G.det = cut n k ∧ (∀ i j, 4 ∣ G i j - n) ∧
  (∃ j, (G^3) j j + b*(G^2) j j = z) ∧
  ∀ v : Fin n → ℤ, (∀ i, PM (v i)) → form (Input.poly G b) v ≠ z

def Input.ok (t : Input) (n k : ℕ) (b z : ℤ) :=
  t.triangle n k && t.entries n b && t.boxes n && t.diag n z && t.omitted n z

theorem verified {k : ℕ} {b z : ℤ} {t : Input}
    (h : t.ok n k b z = true) : Verified k b z (t.A n) := by
  simp only [Input.ok,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨tri,m⟩,box⟩,di⟩,om⟩ := h
  refine ⟨Input.det tri,(Input.expand_model m).1,?_,fun _ sg => Input.missed m box om sg⟩
  simp only [Input.diag,Bool.and_eq_true,decide_eq_true_eq,total_fin] at di
  let j : Fin n := ⟨t.pivot,di.1⟩
  have hx : (Input.poly (t.A n) b * t.A n) j j = z := by
    rw [Matrix.mul_apply]
    simp only [(Input.expand_model m).2]
    exact di.2
  refine ⟨j,?_⟩
  rw [Input.poly,Matrix.add_mul,Matrix.smul_mul,← pow_succ,← sq, Matrix.add_apply,
    Matrix.smul_apply,smul_eq_mul] at hx
  exact hx

theorem block {G H K : Sq n} {k : ℕ} {b z : ℤ}
    (g : Verified k b z G) (h : Verified k b z H) : ¬ Passed G H K k := by
  rintro ⟨_,_,_,existsCol⟩
  obtain ⟨j,need⟩ := h.2.2.1
  obtain ⟨v,sg,_,_,x,y,_⟩ := existsCol j
  apply g.2.2.2 v sg
  rw [← need,← y,← x,Input.poly]
  simp only [form,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
    add_mul,mul_add,Finset.sum_add_distrib,mul_assoc,← Finset.mul_sum]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem replay {k : ℕ} {b z : ℤ} {ts : List Input} (hk : 0 < k)
    (check : ∀ t ∈ ts, t.ok (n+2) k b z = true) :
    Replay (n+2) (ts.map (fun t => (k,t.A (n+2)))) := by
  intro a G mem
  obtain ⟨t,ht,eq⟩ := List.mem_map.mp mem
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  have v := verified (check t ht)
  refine ⟨hk,v.1,_,Tree.scale_product v.2.1 v.1,?_⟩
  intro H mh
  obtain ⟨u,hu,he⟩ := List.mem_map.mp mh
  rw [← (Prod.mk.inj he).2]
  exact block v (verified (check u hu))
end Exact.Quadratic
