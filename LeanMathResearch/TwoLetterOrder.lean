module

public import LeanMathResearch.PositiveRealization

@[expose] public section


/-! The memory-zero case of the state count from volume VIII, section IV.
The full word language takes its specified matrix entry on [left i, right j]
and vanishes on every other word, including every word containing a tick. -/

namespace TwoLetterOrder
noncomputable section
open _root_.MarkedPositive

def language {m p : ℕ} (P : Fin m → Fin p → NNReal) : List (Mark m p) → NNReal
  | List.cons (Mark.left i) (List.cons (Mark.right j) List.nil) => P i j
  | _ => 0

/-- Nonnegative factorization through at most k factors. -/
def FactorLE {m p : ℕ} (P : Fin m → Fin p → NNReal) (k : ℕ) :=
  ∃ d : ℕ, d ≤ k ∧ ∃ U : Fin m → Fin d → NNReal, ∃ V : Fin d → Fin p → NNReal,
    ∀ i j, P i j = ∑ z, U i z * V z j

/-- The finite substochastic probabilistic automaton model: the initial mass
and every transition row have sum at most one, each final weight is in [0,1]. -/
def AutomatonLE {m p : ℕ} (P : Fin m → Fin p → NNReal) (N : ℕ) :=
  ∃ n : ℕ, n ≤ N ∧ ∃ a b : Fin n → NNReal, ∃ A : Fin n → Fin n → NNReal,
    ∃ L : Fin m → Fin n → Fin n → NNReal, ∃ R : Fin p → Fin n → Fin n → NNReal,
    (∑ q, a q) ≤ 1 ∧ (∀ q, b q ≤ 1) ∧
    (∀ x q, (∑ z, symbolStep A L R x q z) ≤ 1) ∧
    ∀ w, accept a b (symbolStep A L R) w = language P w

private def mid {k : ℕ} (u : Fin k → NNReal) : Fin (k+2) → NNReal :=
  Fin.cases 0 (Fin.cases 0 u)

private def atState {h : ℕ} (s : Fin h) (q : Fin h) : NNReal :=
  if q = s then 1 else 0

private def into {m k : ℕ} (U : Fin m → Fin k → NNReal) (i : Fin m)
    (q z : Fin (k+2)) : NNReal := if q = 0 then mid (U i) z else 0

private def outOf {p k : ℕ} (V : Fin k → Fin p → NNReal) (j : Fin p)
    (q z : Fin (k+2)) : NNReal :=
  if z = Fin.succ 0 then mid (fun x => V x j) q else 0

private theorem mid_zero {k : ℕ} (u : Fin k → NNReal) : mid u 0 = 0 := rfl

private theorem mid_one {k : ℕ} (u : Fin k → NNReal) : mid u (1 : Fin (k+2)) = 0 := by
  rw [← Fin.succ_zero_eq_one]
  rfl

private theorem mid_succ {k : ℕ} (u : Fin k → NNReal) (q : Fin k) :
    mid u q.succ.succ = u q := rfl

private theorem one_position {k : ℕ} (q : Fin k) (v : NNReal) :
    (∑ z, if z = q then v else 0) = v := by
  exact (Finset.sum_ite_eq' Finset.univ q (fun _ => v)).trans (by simp)

private theorem sum_mid {k : ℕ} (u : Fin k → NNReal) :
    (∑ z, mid u z) = ∑ z, u z := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp [mid_zero, mid_one, mid_succ]

private theorem sum_from_start {k : ℕ} (u : Fin k → NNReal) (z : Fin (k+2) → NNReal) :
    (∑ q, mid u q * z q) = ∑ x, u x * z x.succ.succ := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp [mid_zero, mid_one, mid_succ]

private theorem normal_upper {m p k : ℕ}
    (P : Fin m → Fin p → NNReal) (U : Fin m → Fin k → NNReal) (V : Fin k → Fin p → NNReal)
    (hU : ∀ i, (∑ q, U i q) ≤ 1) (hV : ∀ q j, V q j ≤ 1)
    (hP : ∀ i j, P i j = ∑ q, U i q * V q j) :
    AutomatonLE P (k+2) := by
  classical
  let A := fun (_ _ : Fin (k+2)) => (0 : NNReal)
  let T := symbolStep A (into U) (outOf V)
  let b := atState (Fin.succ (0 : Fin (k+1)))
  have finEnd : ∀ (w : List (Mark m p)), suffixValue T b w (Fin.succ 0) =
      match w with
      | List.nil => 1
      | List.cons _ _ => 0 := by
    intro w
    cases w with
    | nil => simp [b, atState, suffix_nil]
    | cons x xs =>
      cases x <;> simp [T, A, into, outOf, mid_one, symbolStep, suffix_cons, ite_self]
  have finCore : ∀ (w : List (Mark m p)) (q : Fin k), suffixValue T b w q.succ.succ =
      match w with
      | List.cons (Mark.right j) List.nil => V q j
      | _ => 0 := by
    intro w q
    cases w with
    | nil => simp only [suffix_nil, b, atState, Fin.succ_inj, Fin.succ_ne_zero, ite_false]
    | cons x xs =>
      cases x with
      | left i => simp [T, into, symbolStep, suffix_cons]
      | tick => simp [T, A, symbolStep, suffix_cons]
      | right j =>
        simp only [T, suffix_cons, symbolStep, outOf, mid, Fin.cases_succ]
        simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        change V q j * suffixValue T b xs (Fin.succ 0) = _
        rw [finEnd]
        cases xs <;> simp
  refine ⟨k+2, le_rfl, atState 0, b, A, into U, outOf V, ?_, ?_, ?_, ?_⟩
  · simp [atState]
  · intro q; by_cases h : q = Fin.succ 0 <;> simp only [b, atState, h, ite_true, ite_false, zero_le, le_rfl]
  · intro x q
    cases x with
    | tick => simp [symbolStep, A]
    | left i => by_cases h : q = 0 <;> simp [symbolStep, into, h, sum_mid, hU]
    | right j =>
      simp only [symbolStep, outOf, one_position]
      refine Fin.cases ?_ (fun q' => Fin.cases ?_ (fun z => ?_) q') q
      · exact zero_le
      · exact zero_le
      · exact hV z j
  · intro w
    change accept (atState 0) b T w = language P w
    simp only [accept, atState, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    cases w with
    | nil => simp [suffix_nil, b, atState, language]
    | cons x xs =>
      cases x with
      | tick => simp [suffix_cons, T, A, symbolStep, language]
      | right j =>
        have hz : ∀ q, outOf V j 0 q = 0 := by
          intro q
          by_cases h : q = Fin.succ 0 <;> simp only [outOf, h, ite_true, ite_false, mid_zero]
        simp [suffix_cons, T, symbolStep, hz, language]
      | left i =>
        change (∑ q, into U i 0 q * suffixValue T b xs q) = _
        simp only [into, ite_true, sum_from_start, finCore]
        cases xs with
        | nil => simp [language]
        | cons y ys =>
          cases y with
          | left i' => simp [language]
          | tick => simp [language]
          | right j => cases ys <;> simp [language, hP]

private theorem support_shape {m p : ℕ} (P : Fin m → Fin p → NNReal)
    (w : List (Mark m p)) (h : language P w ≠ 0) :
    ∃ i j t, w = markedWord i j t := by
  cases w with
  | nil => simp [language] at h
  | cons x xs =>
    cases x with
    | right j => simp [language] at h
    | tick => simp [language] at h
    | left i =>
      cases xs with
      | nil => simp [language] at h
      | cons y ys =>
        cases y with
        | tick => simp [language] at h
        | left i' => simp [language] at h
        | right j =>
          cases ys with
          | nil => exact ⟨i,j,0,rfl⟩
          | cons z zs => simp [language] at h

/-- A nonzero normalized two-letter matrix language is recognized by a substochastic
automaton with at most k+2 states exactly when the matrix has nonnegative rank at most k. -/
theorem normalized_two_letter_order {m p : ℕ} (P : Fin m → Fin p → NNReal)
    (hpos : ∃ i j, P i j ≠ 0) (hrow : ∀ i, (∑ j, P i j) ≤ 1) (k : ℕ) :
    AutomatonLE P (k+2) ↔ FactorLE P k := by
  classical
  constructor
  · rintro ⟨n, hN, a, b, A, L, R, _mass, _final, _steps, hlang⟩
    obtain ⟨i, j, hnon⟩ := hpos
    have hsupport : ∀ w, accept a b (symbolStep A L R) w ≠ 0 → ∃ i j t, w = markedWord i j t := by
      intro w hw
      exact support_shape P w (by rw [hlang] at hw; exact hw)
    have hn : ∃ w, accept a b (symbolStep A L R) w ≠ 0 := by
      refine ⟨markedWord i j 0, ?_⟩
      rw [hlang]
      exact hnon
    obtain ⟨S, hcard, keep⟩ := marked_language_lower_bound a b A L R hsupport hn
    let e := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
    refine ⟨S.card, by omega, (fun i z => afterLeft a L i (e z)), (fun z j => beforeRight b R j (e z)), ?_⟩
    intro x y
    let f := fun q => afterLeft a L x q * beforeRight b R y q
    have hr := keep x y 0
    rw [hlang] at hr
    calc
      P x y = ∑ q ∈ S, f q := hr.symm
      _ = ∑ q : S, f q := (Finset.sum_coe_sort S f).symm
      _ = _ := (e.sum_comp (fun q => f q)).symm
  · rintro ⟨d, hd,U,V, hUV⟩
    let w := fun z => ∑ j, V z j
    let u := fun i z => U i z * w z
    let v := fun z j => V z j / w z
    have hvle : ∀ z j, V z j ≤ w z := by
      intro z j
      exact Finset.single_le_sum (fun l _ => (zero_le : 0 ≤ V z l)) (Finset.mem_univ j)
    have hU : ∀ i, (∑ z, u i z) ≤ 1 := by
      intro i
      calc
        _ = ∑ z, ∑ j, U i z * V z j := by simp [u, w, Finset.mul_sum]
        _ = ∑ j, P i j := by rw [Finset.sum_comm]; simp only [hUV]
        _ ≤ 1 := hrow i
    have hV : ∀ z j, v z j ≤ 1 := fun z j => div_le_one_of_le₀ (hvle z j) zero_le
    have hP : ∀ i j, P i j = ∑ z, u i z * v z j := by
      intro i j
      rw [hUV]
      apply Finset.sum_congr rfl
      intro z _
      by_cases h : w z = 0
      · have hv0 := hvle z j
        rw [h] at hv0
        have hz := le_antisymm hv0 zero_le
        simp [u, v, hz, h]
      · dsimp [u, v]
        field_simp
    obtain ⟨n, hn, machine⟩ := normal_upper P u v hU hV hP
    exact ⟨n, by omega, machine⟩

/-- Divide all entries by the common positive scale used in the marked language. -/
def scaled {m p : ℕ} (M : Fin m → Fin p → NNReal) (c : NNReal) (i : Fin m) (j : Fin p) :
    NNReal := M i j / c

private theorem factor_scaled {m p : ℕ} (M : Fin m → Fin p → NNReal) (c : NNReal)
    (hc : c ≠ 0) (k : ℕ) : FactorLE (scaled M c) k ↔ FactorLE M k := by
  constructor
  · rintro ⟨d,hd,U,V,h⟩
    refine ⟨d,hd,U, fun z j => V z j * c, ?_⟩
    intro i j
    calc
      M i j = scaled M c i j * c := (div_mul_cancel₀ (M i j) hc).symm
      _ = _ := by rw [h, Finset.sum_mul]; simp only [mul_assoc]
  · rintro ⟨d,hd,U,V,h⟩
    refine ⟨d,hd,U, fun z j => V z j / c, ?_⟩
    intro i j
    simp only [scaled, h, Finset.sum_div, mul_div_assoc]

/-- For an arbitrary nonzero matrix, a sufficiently large scale gives precisely the
nonnegative rank threshold plus the two boundary states. The scale may in particular
be any positive rational satisfying the displayed bound. -/
theorem scaled_two_letter_order {m p : ℕ} (M : Fin m → Fin p → NNReal)
    (c : NNReal) (hc : c ≠ 0) (hr : ∀ i, (∑ j, M i j) ≤ c)
    (hpos : ∃ i j, M i j ≠ 0) (k : ℕ) :
    AutomatonLE (scaled M c) (k+2) ↔ FactorLE M k := by
  obtain ⟨i,j,h⟩ := hpos
  have hn : ∃ i j, scaled M c i j ≠ 0 := ⟨i,j,div_ne_zero h hc⟩
  have hrow : ∀ x, (∑ y, scaled M c x y) ≤ 1 := by
    intro x
    simp only [scaled, ← Finset.sum_div]
    exact div_le_one_of_le₀ (hr x) zero_le
  exact (normalized_two_letter_order (scaled M c) hn hrow k).trans (factor_scaled M c hc k)

def nonnegativeRank {m p : ℕ} (M : Fin m → Fin p → NNReal) : ℕ :=
  sInf {k | FactorLE M k}

def minimumStates {m p : ℕ} (P : Fin m → Fin p → NNReal) : ℕ :=
  sInf {n | AutomatonLE P n}

private theorem factor_exists {m p : ℕ} (M : Fin m → Fin p → NNReal) :
    ∃ d, FactorLE M d := by
  refine ⟨p,p,le_rfl,M,fun z j => if z = j then 1 else 0,?_⟩
  intro i j
  simp [mul_ite]

/-- The exact minimum number of substochastic probabilistic automaton states for
the complete scaled two-letter language of any nonzero finite nonnegative matrix. -/
theorem two_letter_minimum_states {m p : ℕ} (M : Fin m → Fin p → NNReal)
    (c : NNReal) (hc : c ≠ 0) (hr : ∀ i, (∑ j, M i j) ≤ c)
    (hpos : ∃ i j, M i j ≠ 0) :
    minimumStates (scaled M c) = nonnegativeRank M + 2 := by
  let P := scaled M c
  have hF : Set.Nonempty {k | FactorLE M k} := factor_exists M
  have fact : FactorLE M (nonnegativeRank M) := Nat.sInf_mem hF
  have ha := (scaled_two_letter_order M c hc hr hpos (nonnegativeRank M)).2 fact
  have hA : Set.Nonempty {n | AutomatonLE P n} := ⟨_,ha⟩
  have hmin : AutomatonLE P (minimumStates P) := Nat.sInf_mem hA
  have hmA : nonnegativeRank M + 2 ∈ {n | AutomatonLE P n} := ha
  have upper : minimumStates P ≤ nonnegativeRank M + 2 := Nat.sInf_le hmA
  have lower : 2 ≤ minimumStates P := by
    by_contra! h
    obtain ⟨n,hn,aut⟩ := hmin
    have htwo : AutomatonLE P (0+2) := ⟨n, by omega, aut⟩
    obtain ⟨d,hd,U,V,hUV⟩ := (scaled_two_letter_order M c hc hr hpos 0).1 htwo
    have hd0 : d = 0 := by omega
    subst d
    obtain ⟨i,j,hp⟩ := hpos
    exact hp (by simpa only [Fin.sum_univ_zero] using hUV i j)
  have hsub : minimumStates P - 2 + 2 = minimumStates P := by omega
  have hf := (scaled_two_letter_order M c hc hr hpos (minimumStates P-2)).1 (by rw [hsub]; exact hmin)
  have hmF : minimumStates P-2 ∈ {k | FactorLE M k} := hf
  have hle : nonnegativeRank M ≤ minimumStates P - 2 := Nat.sInf_le hmF
  change minimumStates P = nonnegativeRank M + 2
  omega

#print axioms normalized_two_letter_order
#print axioms scaled_two_letter_order
#print axioms two_letter_minimum_states
end
end TwoLetterOrder
