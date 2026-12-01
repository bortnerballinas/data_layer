module

public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Data.Nat.Size
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Tactic

@[expose] public section


open scoped BigOperators

namespace KWInput

def suffix {m p n : ℕ} {K : Type*} [Semiring K]
    (T : Sum (Fin m) (Fin p) → Fin n → Fin n → K) (b : Fin n → K)
    (w : List (Sum (Fin m) (Fin p))) : Fin n → K :=
  w.foldr (fun x next q => ∑ z, T x q z * next z) b

theorem suffix_nil {m p n : ℕ} {K : Type*} [Semiring K]
    (T : Sum (Fin m) (Fin p) → Fin n → Fin n → K) (b : Fin n → K) (q : Fin n) :
    suffix T b [] q = b q := rfl

theorem suffix_cons {m p n : ℕ} {K : Type*} [Semiring K]
    (T : Sum (Fin m) (Fin p) → Fin n → Fin n → K) (b : Fin n → K)
    (x : Sum (Fin m) (Fin p)) (w : List (Sum (Fin m) (Fin p))) (q : Fin n) :
    suffix T b (List.cons x w) q = ∑ z, T x q z * suffix T b w z := rfl

def accept {m p n : ℕ} {K : Type*} [Semiring K] (a b : Fin n → K)
    (T : Sum (Fin m) (Fin p) → Fin n → Fin n → K) (w : List (Sum (Fin m) (Fin p))) : K :=
  ∑ q, a q * suffix T b w q

def wordValue {m p : ℕ} {K : Type*} [Zero K] (P : Fin m → Fin p → K) :
    List (Sum (Fin m) (Fin p)) → K
  | [Sum.inl i, Sum.inr j] => P i j
  | _ => 0

def start (m : ℕ) {K : Type*} [Zero K] [One K] (q : Fin (m+2)) : K :=
  if q = 0 then 1 else 0

def stop (m : ℕ) {K : Type*} [Zero K] [One K] (q : Fin (m+2)) : K :=
  if q = Fin.succ 0 then 1 else 0

def middle {m : ℕ} {K : Type*} [Zero K] (v : Fin m → K) : Fin (m+2) → K :=
  Fin.cases 0 (Fin.cases 0 v)

def step {m p : ℕ} {K : Type*} [Zero K] [One K] (P : Fin m → Fin p → K) :
    Sum (Fin m) (Fin p) → Fin (m+2) → Fin (m+2) → K
  | Sum.inl i, q, z => if q = 0 then (if z = i.succ.succ then 1 else 0) else 0
  | Sum.inr j, q, z => if z = Fin.succ 0 then middle (fun i => P i j) q else 0

theorem explicit_response {m p : ℕ} {K : Type*} [Semiring K]
    (P : Fin m → Fin p → K) (w : List (Sum (Fin m) (Fin p))) :
    accept (start m) (stop m) (step P) w = wordValue P w := by
  classical
  have term (w : List (Sum (Fin m) (Fin p))) : suffix (step P) (stop m) w (Fin.succ 0) =
      match w with
      | [] => 1
      | List.cons _ _ => 0 := by
    cases w with
    | nil => simp [suffix_nil,stop]
    | cons x w =>
      cases x with
      | inl i => simp [suffix_cons,step]
      | inr j => simp only [suffix_cons,step,middle,Fin.cases_succ,Fin.cases_zero,ite_self,zero_mul,Finset.sum_const_zero]
  have inner (i : Fin m) (w : List (Sum (Fin m) (Fin p))) :
      suffix (step P) (stop m) w i.succ.succ =
      match w with
      | [Sum.inr j] => P i j
      | _ => 0 := by
    cases w with
    | nil => simp only [suffix_nil,stop,Fin.succ_inj,Fin.succ_ne_zero,ite_false]
    | cons x w =>
      cases x with
      | inl i' => simp [suffix_cons,step]
      | inr j =>
        simp only [suffix_cons,step,middle,Fin.cases_succ,ite_mul,zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        rw [term]
        cases w <;> simp
  simp only [accept,start,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  cases w with
  | nil => simp [suffix_nil, stop,wordValue]
  | cons x xs =>
    cases x with
    | inr j => simp only [suffix_cons,step,middle,Fin.cases_zero,ite_self,zero_mul,Finset.sum_const_zero,wordValue]
    | inl i =>
      simp only [suffix_cons,step,ite_true,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',
        Finset.mem_univ,inner]
      cases xs with
      | nil => rfl
      | cons y ys =>
        cases y with
        | inl t => rfl
        | inr j => cases ys <;> rfl

theorem accept_explicit {m p : ℕ} {K : Type*} [Semiring K]
    (P : Fin m → Fin p → K) (w : List (Sum (Fin m) (Fin p))) :
    accept (start m) (stop m) (step P) w = wordValue P w := explicit_response P w

/-- The dense input has a rational initial vector, rational accepting weights, and one
substochastic rational transition matrix for each actual symbol. -/
theorem explicit_machine {m p : ℕ} (P : Fin m → Fin p → ℚ)
    (hp : ∀ i j, 0 ≤ P i j ∧ P i j ≤ 1) :
    (∀ q, 0 ≤ (start m q : ℚ)) ∧ (∑ q, (start m q : ℚ)) = 1 ∧
    (∀ q, 0 ≤ (stop m q : ℚ) ∧ (stop m q : ℚ) ≤ 1) ∧
    (∀ x q z, 0 ≤ step P x q z) ∧ (∀ x q, (∑ z, step P x q z) ≤ 1) ∧
    ∀ w, accept (start m) (stop m) (step P) w = wordValue P w := by
  classical
  refine ⟨?_,?_,?_,?_,?_,explicit_response P⟩
  · intro q
    by_cases h : q = 0 <;> simp [start,h]
  · simp [start]
  · intro q
    by_cases h : q = Fin.succ 0 <;> simp only [stop,h,ite_true,ite_false,zero_le_one,le_rfl,and_self]
  · intro x q z
    cases x with
    | inl i => by_cases h : q = 0 <;> by_cases h' : z = i.succ.succ <;> simp [step,h,h']
    | inr j =>
      by_cases h : z = Fin.succ 0
      · simp only [step,ite_eq_left h]
        refine Fin.cases ?_ (fun y => Fin.cases ?_ (fun i => ?_) y) q
        · exact le_refl 0
        · exact le_refl 0
        · exact (hp i j).1
      · simp only [step,ite_eq_right h,le_refl]
  · intro x q
    cases x with
    | inl i => by_cases h : q = 0 <;> simp [step,h]
    | inr j =>
      simp only [step,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
      refine Fin.cases ?_ (fun y => Fin.cases ?_ (fun i => ?_) y) q
      · exact zero_le_one
      · exact zero_le_one
      · exact (hp i j).2

/-- No arithmetic on the table is needed to form any entry of the explicit input PA. -/
theorem transition_entry {m p : ℕ} {K : Type*} [Zero K] [One K]
    (P : Fin m → Fin p → K) (x : Sum (Fin m) (Fin p)) (q z : Fin (m+2)) :
    step P x q z = 0 ∨ step P x q z = 1 ∨ ∃ i j, step P x q z = P i j := by
  cases x with
  | inl i =>
    by_cases h : q = 0 <;> by_cases h' : z = i.succ.succ <;> simp [step,h,h']
  | inr j =>
    by_cases h : z = Fin.succ 0
    · simp only [step,ite_eq_left h]
      refine Fin.cases ?_ (fun y => Fin.cases ?_ (fun i => ?_) y) q
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨i,j,rfl⟩)
    · exact Or.inl (ite_eq_right h)

/-- Two vectors of length m+2 and m+p full matrices of size (m+2) squared. -/
theorem dense_size (m p : ℕ) :
    2*(m+2)+(m+p)*(m+2)^2 ≤ (m+p+3)^3 := by
  nlinarith only [Nat.zero_le m, Nat.zero_le p, Nat.zero_le (m^2),
    Nat.zero_le (p^2), Nat.zero_le (p^3), Nat.zero_le (m*p), Nat.zero_le (m*p^2),
    Nat.zero_le (m^2*p)]

#print axioms explicit_machine
#print axioms transition_entry
#print axioms dense_size

end KWInput


namespace KWStorage

/-- The scalar locations in the dense input contain the two vectors and the
matrix for each distinct input symbol. -/
abbrev Slots (m p : ℕ) := Sum (Fin (m+2))
  (Sum (Fin (m+2)) (Prod (Sum (Fin m) (Fin p)) (Prod (Fin (m+2)) (Fin (m+2)))))

def entry {m p : ℕ} (P : Fin m → Fin p → ℚ) : Slots m p → ℚ
  | Sum.inl s => KWInput.start m s
  | Sum.inr (Sum.inl s) => KWInput.stop m s
  | Sum.inr (Sum.inr u) => KWInput.step P u.1 u.2.1 u.2.2

theorem slots_exact (m p : ℕ) : Fintype.card (Slots m p) =
    2*(m+2)+(m+p)*(m+2)^2 := by
  simp only [Slots,Fintype.card_sum,Fintype.card_fin,Fintype.card_prod,pow_two]
  ring

theorem source_entry {m p : ℕ} (P : Fin m → Fin p → ℚ) (s : Slots m p) :
    entry P s = 0 ∨ entry P s = 1 ∨ ∃ i j, entry P s = P i j := by
  cases s with
  | inl s =>
    by_cases hs : s = 0 <;> simp [entry,KWInput.start,hs]
  | inr t =>
    cases t with
    | inl s =>
      by_cases hs : s = Fin.succ 0
      · exact Or.inr (Or.inl (ite_eq_left hs))
      · exact Or.inl (ite_eq_right hs)
    | inr u => exact KWInput.transition_entry P u.1 u.2.1 u.2.2

/-- Coding all rational scalars with a specified length function costs at most
the cubic number of locations times an upper bound for one scalar code. -/
theorem dense_payload_bound {m p : ℕ} (P : Fin m → Fin p → ℚ) (cost : ℚ → ℕ) (L : ℕ)
    (h0 : cost 0 ≤ L) (h1 : cost 1 ≤ L) (hP : ∀ i j, cost (P i j) ≤ L) :
    (∑ s : Slots m p, cost (entry P s)) ≤ (m+p+3)^3 * L := by
  have hentry (s : Slots m p) : cost (entry P s) ≤ L := by
    rcases source_entry P s with h | h | h
    · rw [h]; exact h0
    · rw [h]; exact h1
    · obtain ⟨i,j,h⟩ := h
      rw [h]; exact hP i j
  calc
    _ ≤ ∑ _s : Slots m p, L := Finset.sum_le_sum (fun s _ => hentry s)
    _ = Fintype.card (Slots m p) * L := by simp
    _ ≤ (m+p+3)^3 * L := by rw [slots_exact]; exact Nat.mul_le_mul_right L (KWInput.dense_size m p)

#print axioms slots_exact
#print axioms dense_payload_bound
end KWStorage



namespace PfaBits

/-- The maximum of the binary lengths of the input numerator magnitudes. -/
def maxNumBits {m p : ℕ} (A : Fin m → Fin p → ℚ) : ℕ :=
  Finset.univ.sup (fun i => Finset.univ.sup (fun j => (A i j).num.natAbs.size))

/-- A positive dyadic common divisor computed from the input dimensions
and numerators; computing optimal factors plays no role in its definition. -/
def dyadicScale {m p : ℕ} (A : Fin m → Fin p → ℚ) : ℕ :=
  2 ^ (p.size + maxNumBits A)

theorem dyadicScale_pos {m p : ℕ} (A : Fin m → Fin p → ℚ) :
    0 < (dyadicScale A : ℚ) := by
  unfold dyadicScale
  positivity

theorem row_sum_le_scale {m p : ℕ} (A : Fin m → Fin p → ℚ)
    (h : ∀ i j, 0 ≤ A i j) (i : Fin m) : ∑ j, A i j ≤ (dyadicScale A : ℚ) := by
  have small (j : Fin p) : (A i j).num.natAbs.size ≤ maxNumBits A := by
    let bits : Fin p → ℕ := fun t => (A i t).num.natAbs.size
    change bits j ≤ _
    apply Finset.le_sup_of_le (Finset.mem_univ i)
    exact Finset.le_sup (Finset.mem_univ j)
  have hentry (j : Fin p) : A i j ≤ (2 : ℚ) ^ maxNumBits A := by
    have hn : 0 ≤ (A i j).num := Rat.num_nonneg.mpr (h i j)
    have hden : (1 : ℚ) ≤ (A i j).den := by exact_mod_cast (A i j).den_pos
    have hcast : ((A i j).num : ℚ) = ((A i j).num.natAbs : ℚ) := by
      simp [Nat.cast_natAbs,abs_of_nonneg hn]
    have hpow : (A i j).num.natAbs ≤ 2 ^ maxNumBits A := (Nat.size_le.mp (small j)).le
    calc
      A i j = ((A i j).num : ℚ) / (A i j).den := (Rat.num_div_den _).symm
      _ ≤ (A i j).num := div_le_self (by exact_mod_cast hn) hden
      _ = ((A i j).num.natAbs : ℚ) := hcast
      _ ≤ (2 : ℚ) ^ maxNumBits A := by exact_mod_cast hpow
  have hp : (p : ℚ) ≤ (2 : ℚ) ^ p.size := by exact_mod_cast (Nat.lt_size_self p).le
  calc
    ∑ j, A i j ≤ ∑ _ : Fin p, (2 : ℚ) ^ maxNumBits A := Finset.sum_le_sum fun j _ => hentry j
    _ = (p : ℚ) * (2 : ℚ) ^ maxNumBits A := by simp
    _ ≤ ((2 : ℚ) ^ p.size) * (2 : ℚ) ^ maxNumBits A := mul_le_mul_of_nonneg_right hp (by positivity)
    _ = (dyadicScale A : ℚ) := by simp [dyadicScale, pow_add]

private theorem reduced_div_bounds (q : ℚ) (D : ℕ) (hD : 0 < D) :
    (q / (D : ℚ)).num.natAbs ≤ q.num.natAbs ∧ (q / (D : ℚ)).den ≤ q.den * D := by
  let d := q.den * D
  have hdn : 0 < d := Nat.mul_pos q.den_pos hD
  have hd : (d : ℤ) ≠ 0 := by exact_mod_cast hdn.ne'
  have he : q / (D : ℚ) = Rat.divInt q.num (d : ℤ) := by
    rw [Rat.divInt_eq_div]
    change q / (D : ℚ) = (q.num : ℚ) / ((q.den * D : ℕ) : ℚ)
    rw [Nat.cast_mul, ← div_div, Rat.num_div_den]
  obtain ⟨t, ht, ht'⟩ := Rat.num_den_mk hd he
  have ht0 : t ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at ht'
    exact hd ht'
  have hm := congrArg Int.natAbs ht
  have hm' := congrArg Int.natAbs ht'
  simp only [Int.natAbs_mul, Int.natAbs_natCast] at hm hm'
  constructor
  · rw [hm]
    exact Nat.le_mul_of_pos_left _ (Int.natAbs_pos.mpr ht0)
  · change (q / (D : ℚ)).den ≤ d
    rw [hm']
    exact Nat.le_mul_of_pos_left _ (Int.natAbs_pos.mpr ht0)

/-- All rows become substochastic under a single input-computed dyadic scale.
Each reduced numerator needs no additional binary digit, and each denominator
needs at most the explicitly displayed number of additional digits. -/
theorem normalized_binary_budget {m p : ℕ} (A : Fin m → Fin p → ℚ)
    (hA : ∀ i j, 0 ≤ A i j) :
    0 < dyadicScale A ∧ (dyadicScale A).size = p.size + maxNumBits A + 1 ∧
    (∀ i, ∑ j, A i j / (dyadicScale A : ℚ) ≤ 1) ∧
    (∀ i j, 0 ≤ A i j / (dyadicScale A : ℚ) ∧
      (A i j / (dyadicScale A : ℚ)).num.natAbs.size ≤ (A i j).num.natAbs.size ∧
      (A i j / (dyadicScale A : ℚ)).den.size ≤ (A i j).den.size + p.size + maxNumBits A) := by
  have hd : 0 < dyadicScale A := by exact_mod_cast dyadicScale_pos A
  refine ⟨hd, Nat.size_pow, ?_, ?_⟩
  · intro i
    rw [← Finset.sum_div]
    exact (div_le_one (dyadicScale_pos A)).mpr (row_sum_le_scale A hA i)
  · intro i j
    have hb := reduced_div_bounds (A i j) (dyadicScale A) hd
    refine ⟨div_nonneg (hA i j) (dyadicScale_pos A).le, Nat.size_le_size hb.1, Nat.size_le.mpr ?_⟩
    have ht := Nat.mul_lt_mul_of_pos_right (Nat.lt_size_self (A i j).den) hd
    rw [Nat.add_assoc, pow_add ((2 : ℕ)) (A i j).den.size]
    exact hb.2.trans_lt ht

#print axioms normalized_binary_budget
end PfaBits


namespace PfaBits

/-- Unary digit count with one terminator, then the binary digits. -/
def natRecord (n : ℕ) : List Bool :=
  HAppend.hAppend (List.replicate n.bits.length true) (List.cons false n.bits)

/-- A sign bit and two independently delimited binary records. -/
def ratRecord (q : ℚ) : List Bool :=
  List.cons (decide (q < 0)) (HAppend.hAppend (natRecord q.num.natAbs) (natRecord q.den))

def inputPayload {m p : ℕ} (A : Fin m → Fin p → ℚ) : ℕ :=
  ∑ i, ∑ j, (ratRecord (A i j)).length

theorem record_length (q : ℚ) :
    (ratRecord q).length = 2 * (q.num.natAbs.size + q.den.size) + 3 := by
  simp only [ratRecord, natRecord, List.length_cons, List.length_append,
    List.length_replicate, ← Nat.size_eq_bits_len]
  omega

/-- On a nonempty explicitly listed table, the aggregate bit count of every
rational scalar of the dense automaton is polynomial in the actual input-table
payload. Empty shapes can be sent to a fixed trivial instance. -/
theorem dense_binary_budget {m p : ℕ} (A : Fin m → Fin p → ℚ) (hm : 0 < m) (hp : 0 < p)
    (hA : ∀ i j, 0 ≤ A i j) :
    (∑ s : KWStorage.Slots m p,
      (ratRecord (KWStorage.entry (fun i j => A i j / (dyadicScale A : ℚ)) s)).length) ≤
      (2 * inputPayload A + 3)^3 * (8 * inputPayload A + 7) := by
  let S := inputPayload A
  have cell (i : Fin m) (j : Fin p) : (ratRecord (A i j)).length ≤ S := by
    calc
      _ ≤ ∑ b : Fin p, (ratRecord (A i b)).length :=
        Finset.single_le_sum (fun b _ => Nat.zero_le (ratRecord (A i b)).length) (Finset.mem_univ j)
      _ ≤ S :=
        Finset.single_le_sum (fun a _ => Nat.zero_le (∑ b, (ratRecord (A a b)).length)) (Finset.mem_univ i)
  have hdims : m * p ≤ S := by
    calc
      m * p = ∑ i : Fin m, ∑ j : Fin p, (1 : ℕ) := by simp
      _ ≤ S := by
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro j _
        rw [record_length]
        omega
  have hm' : m ≤ S := (Nat.le_mul_of_pos_right m hp).trans hdims
  have hp' : p ≤ S := (Nat.le_mul_of_pos_left p hm).trans hdims
  have hb : maxNumBits A ≤ S := by
    apply Finset.sup_le
    intro i _
    apply Finset.sup_le
    intro j _
    have hc := cell i j
    rw [record_length] at hc
    omega
  have hps : p.size ≤ S := (Nat.size_le.mpr (Nat.lt_two_pow_self : p < 2 ^ p)).trans hp'
  have bound (i : Fin m) (j : Fin p) :
      (ratRecord (A i j / (dyadicScale A : ℚ))).length ≤ 8 * S + 7 := by
    obtain ⟨hpos, hn, hd⟩ := (normalized_binary_budget A hA).2.2.2 i j
    have h := cell i j
    rw [record_length] at h
    rw [record_length]
    omega
  have zeroLen : (ratRecord 0).length = 5 := by decide
  have oneLen : (ratRecord 1).length = 7 := by decide
  apply (KWStorage.dense_payload_bound _ (fun q => (ratRecord q).length) (8 * S + 7)
    (by rw [zeroLen]; omega) (by rw [oneLen]; omega) bound).trans
  apply Nat.mul_le_mul_right
  exact Nat.pow_le_pow_left (by omega : m + p + 3 ≤ 2 * S + 3) 3

#print axioms dense_binary_budget
end PfaBits


namespace PfaBits

/-- Concatenation enumerated in increasing index order, with no padding. -/
def concatBits {n : ℕ} (v : Fin n → List Bool) : List Bool := (List.ofFn v).flatten

theorem concat_length {n : ℕ} (v : Fin n → List Bool) :
    (concatBits v).length = ∑ j, (v j).length := by simp [List.sum_ofFn,concatBits]

def dataBits {m p : ℕ} (M : Fin m → Fin p → ℚ) : List Bool :=
  concatBits (fun i => concatBits (fun j => ratRecord (M i j)))

def matrixInput {m p : ℕ} (M : Fin m → Fin p → ℚ) (k : ℕ) : List Bool :=
  HAppend.hAppend (HAppend.hAppend (HAppend.hAppend (natRecord m) (natRecord p)) (natRecord k)) (dataBits M)

def transBits {m p : ℕ} (P : Fin m → Fin p → ℚ) (x : Sum (Fin m) (Fin p)) : List Bool :=
  concatBits (fun s => concatBits (fun t => ratRecord (KWInput.step P x s t)))

def machineBits {m p : ℕ} (P : Fin m → Fin p → ℚ) : List Bool :=
  HAppend.hAppend (HAppend.hAppend (HAppend.hAppend
    (concatBits (fun s => ratRecord (KWInput.start m s)))
    (concatBits (fun s => ratRecord (KWInput.stop m s))))
    (concatBits (fun i => transBits P (Sum.inl i))))
    (concatBits (fun j => transBits P (Sum.inr j)))

/-- Standard machine ordering: cardinality of alphabet, number of states,
requested state budget, initial and final vectors, then one dense matrix
for each letter. The split into left and right symbols specifies their order. -/
def machineOutput {m p : ℕ} (M : Fin m → Fin p → ℚ) (k : ℕ) : List Bool :=
  HAppend.hAppend
    (HAppend.hAppend (HAppend.hAppend (natRecord (m+p)) (natRecord (m+2))) (natRecord (k+2)))
    (machineBits (fun i j => M i j / (dyadicScale M : ℚ)))

theorem machine_length {m p : ℕ} (P : Fin m → Fin p → ℚ) :
    (machineBits P).length =
      ∑ s : KWStorage.Slots m p, (ratRecord (KWStorage.entry P s)).length := by
  simp only [machineBits,transBits,List.length_append,concat_length,KWStorage.Slots,
    Fintype.sum_sum_type,Fintype.sum_prod_type,KWStorage.entry]
  simp only [add_assoc]

private theorem size_of_sum (a b : ℕ) : (a+b).size ≤ a.size+b.size+1 := by
  apply Nat.size_le.mpr
  have ha := Nat.lt_size_self a
  have hb := Nat.lt_size_self b
  have hpa : 0 < 2^a.size := Nat.pow_pos (by decide)
  have hpb : 0 < 2^b.size := Nat.pow_pos (by decide)
  have h₁ := Nat.le_mul_of_pos_right (2^a.size) hpb
  have h₂ := Nat.le_mul_of_pos_left (2^b.size) hpa
  rw [pow_succ,pow_add]
  omega

private theorem natural_length (n : ℕ) : (natRecord n).length = 2*n.size+1 := by
  simp only [natRecord,List.length_append,List.length_replicate,List.length_cons,
    ← Nat.size_eq_bits_len]
  omega

private theorem header_bound (m p k : ℕ) :
    (natRecord (m+p)).length + (natRecord (m+2)).length + (natRecord (k+2)).length ≤
      2*((natRecord m).length+(natRecord p).length+(natRecord k).length)+15 := by
  have h₁ := size_of_sum m p
  have h₂ := size_of_sum m 2
  have h₃ := size_of_sum k 2
  have ht : Nat.size 2 = 2 := by decide
  simp only [natural_length]
  omega

/-- Length bound for the actual serialized output including the shifted decision
budget and both machine dimensions, in the length of the actual serialized input. -/
theorem complete_binary_size {m p : ℕ} (M : Fin m → Fin p → ℚ) (k : ℕ)
    (hm : 0 < m) (hp : 0 < p) (hn : ∀ i j, 0 ≤ M i j) :
    (machineOutput M k).length ≤
      (2*(matrixInput M k).length+3)^3 * (8*(matrixInput M k).length+7) +
        2*(matrixInput M k).length+15 := by
  let S := inputPayload M
  let B := (matrixInput M k).length
  have input_eq : B = (natRecord m).length + (natRecord p).length + (natRecord k).length + S := by
    simp only [B,matrixInput,List.length_append,S,inputPayload,dataBits,concat_length]
  have small : S ≤ B := by omega
  have hp₁ : (2*S+3)^3 ≤ (2*B+3)^3 := Nat.pow_le_pow_left (by omega) 3
  have hp₂ : 8*S+7 ≤ 8*B+7 := by omega
  have payload := (dense_binary_budget M hm hp hn).trans (Nat.mul_le_mul hp₁ hp₂)
  have hh := header_bound m p k
  change (machineOutput M k).length ≤ (2*B+3)^3 * (8*B+7) + 2*B + 15
  simp only [machineOutput,List.length_append,machine_length]
  omega

#print axioms complete_binary_size
end PfaBits
