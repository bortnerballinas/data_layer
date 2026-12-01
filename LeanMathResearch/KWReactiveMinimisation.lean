module

public import LeanMathResearch.KWReactiveEncoding
public import LeanMathResearch.TwoLetterOrder

@[expose] public section


open scoped BigOperators

namespace KWBudget
open _root_.MarkedPositive

def suffix {σ : Type*} {n : ℕ} (T : σ → Fin n → Fin n → NNReal) (b : Fin n → NNReal)
    (w : List σ) : Fin n → NNReal := w.foldr (fun x v q => ∑ z, T x q z * v z) b

def value {σ : Type*} {n : ℕ} (a b : Fin n → NNReal) (T : σ → Fin n → Fin n → NNReal)
    (w : List σ) : NNReal := ∑ q, a q * suffix T b w q

/-- Finite reactive PAs on the specified alphabet, with arbitrary real nonnegative
weights and a state budget. The empty word is included in language equivalence. -/
def realizesAtMost {σ : Type*} (f : List σ → ℝ) (N : ℕ) :=
  ∃ n : ℕ, n ≤ N ∧ ∃ a b : Fin n → NNReal, ∃ T : σ → Fin n → Fin n → NNReal,
    (∑ q, a q) ≤ 1 ∧ (∀ q, b q ≤ 1) ∧ (∀ x q, (∑ z, T x q z) ≤ 1) ∧
    ∀ w, (value a b T w : ℝ) = f w

def table {m p : ℕ} (P : Fin m → Fin p → NNReal) : List (Sum (Fin m) (Fin p)) → NNReal
  | [Sum.inl i, Sum.inr j] => P i j
  | _ => 0

def embed {m p : ℕ} : Sum (Fin m) (Fin p) → Mark m p := Sum.elim Mark.left Mark.right

private theorem language_map {m p : ℕ} (P : Fin m → Fin p → NNReal) :
    ∀ w, TwoLetterOrder.language P (w.map embed) = table P w
  | [] => rfl
  | List.cons (Sum.inr _) _ => rfl
  | [Sum.inl _] => rfl
  | List.cons (Sum.inl _) (List.cons (Sum.inl _) _) => rfl
  | [Sum.inl _,Sum.inr _] => rfl
  | List.cons (Sum.inl _) (List.cons (Sum.inr _) (List.cons _ _)) => rfl

private theorem restrict_suffix {m p n : ℕ} (T : Mark m p → Fin n → Fin n → NNReal)
    (b : Fin n → NNReal) (w : List (Sum (Fin m) (Fin p))) :
    suffix (fun x => T (embed x)) b w = suffixValue T b (w.map embed) := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    funext q
    change (∑ z, T (embed x) q z * suffix (fun y => T (embed y)) b xs z) = _
    rw [ih]
    rfl

private theorem map_or_tick {m p : ℕ} (w : List (Mark m p)) :
    (∃ v : List (Sum (Fin m) (Fin p)), w = v.map embed) ∨ Mark.tick ∈ w := by
  induction w with
  | nil => exact Or.inl ⟨[], rfl⟩
  | cons x xs ih =>
    rcases ih with ⟨v, rfl⟩ | h
    · cases x with
      | left i => exact Or.inl ⟨List.cons (Sum.inl i) v, rfl⟩
      | right j => exact Or.inl ⟨List.cons (Sum.inr j) v, rfl⟩
      | tick => exact Or.inr List.mem_cons_self
    · exact Or.inr (List.mem_cons_of_mem x h)

private theorem zero_tick_suffix {n m p : ℕ}
    (T : Sum (Fin m) (Fin p) → Fin n → Fin n → NNReal) (b : Fin n → NNReal)
    (w : List (Mark m p)) (h : Mark.tick ∈ w) :
    ∀ q, suffixValue (symbolStep 0 (fun i => T (Sum.inl i)) (fun j => T (Sum.inr j))) b w q = 0 := by
  induction w with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | h'
    · simp [suffix_cons, symbolStep]
    · simp [suffix_cons, ih h']

private theorem zero_tick_language {m p : ℕ} (P : Fin m → Fin p → NNReal) :
    ∀ (w : List (Mark m p)), Mark.tick ∈ w → TwoLetterOrder.language P w = 0
  | [], _ => rfl
  | List.cons (Mark.right _) _, _ => rfl
  | List.cons Mark.tick _, _ => rfl
  | [Mark.left _], _ => rfl
  | List.cons (Mark.left _) (List.cons (Mark.left _) _), _ => rfl
  | List.cons (Mark.left _) (List.cons Mark.tick _), _ => rfl
  | [Mark.left _,Mark.right _], h => by simp at h
  | List.cons (Mark.left _) (List.cons (Mark.right _) (List.cons _ _)), _ => rfl

theorem delete_dead_letter {m p N : ℕ} (P : Fin m → Fin p → NNReal) :
    realizesAtMost (fun w => (table P w : ℝ)) N ↔ TwoLetterOrder.AutomatonLE P N := by
  constructor
  · rintro ⟨n,hn,a,b,T,ha,hb,ht,hv⟩
    let E := symbolStep (0 : Fin n → Fin n → NNReal) (fun i => T (Sum.inl i)) (fun j => T (Sum.inr j))
    have hE : (fun x => E (embed x)) = T := by funext x; cases x <;> rfl
    refine ⟨n,hn,a,b,0,(fun i => T (Sum.inl i)),(fun j => T (Sum.inr j)),ha,hb,?_,?_⟩
    · intro x q
      cases x with
      | left i => exact ht (Sum.inl i) q
      | right j => exact ht (Sum.inr j) q
      | tick => simp [symbolStep]
    · intro w
      rcases map_or_tick w with ⟨v,rfl⟩ | h
      · rw [language_map]
        have hs := restrict_suffix E b v
        rw [hE] at hs
        change (∑ q, a q * suffixValue E b (v.map embed) q) = _
        rw [← hs]
        exact NNReal.coe_injective (hv v)
      · rw [zero_tick_language P w h]
        simp [accept, zero_tick_suffix T b w h]
  · rintro ⟨n,hn,a,b,A,L,R,ha,hb,ht,hv⟩
    let T := symbolStep A L R
    refine ⟨n,hn,a,b,(fun x => T (embed x)),ha,hb,(fun x q => ht _ q),?_⟩
    intro w
    have hs := restrict_suffix T b w
    change ((∑ q, a q * suffix (fun x => T (embed x)) b w q : NNReal) : ℝ) = (table P w : ℝ)
    rw [hs, ← language_map P w]
    exact_mod_cast hv (w.map embed)

/-- The ordinary exact-width real nonnegative factorization predicate. Zero
components may be used to pad a factorization. -/
def realFactor {m p : ℕ} (M : Fin m → Fin p → ℝ) (k : ℕ) :=
  ∃ U : Fin m → Fin k → ℝ, ∃ V : Fin k → Fin p → ℝ,
    (∀ i a, 0 ≤ U i a) ∧ (∀ a j, 0 ≤ V a j) ∧
    ∀ i j, M i j = ∑ a, U i a * V a j

theorem factor_cast_iff {m p k : ℕ} (M : Fin m → Fin p → NNReal) :
    TwoLetterOrder.FactorLE M k ↔ realFactor (fun i j => (M i j : ℝ)) k := by
  classical
  constructor
  · rintro ⟨d,hd,U,V,huv⟩
    let e : Fin d → Fin k := Fin.castLE hd
    let u := fun i (a : Fin k) => dite (a.val < d) (fun h => (U i ⟨a.val,h⟩ : ℝ)) (fun _ => 0)
    let v := fun (a : Fin k) j => dite (a.val < d) (fun h => (V ⟨a.val,h⟩ j : ℝ)) (fun _ => 0)
    refine ⟨u,v,?_,?_,?_⟩
    · intro i a
      unfold u
      by_cases h : a.val < d
      · simp [h]
      · simp [h]
    · intro a j
      unfold v
      by_cases h : a.val < d
      · simp [h]
      · simp [h]
    · intro i j
      change (M i j : ℝ) = ∑ a, u i a * v a j
      rw [huv]
      push_cast
      apply Finset.sum_bij_ne_zero (fun a _ _ => e a)
      · simp
      · intro a ha ha' b hb hb' he
        exact Fin.ext (congrArg (fun x : Fin k => x.val) he)
      · intro b _ hb
        by_cases h : b.val < d
        · refine ⟨⟨b.val,h⟩,Finset.mem_univ _,?_,rfl⟩
          simpa [u,v,h] using hb
        · simp [u,h] at hb
      · intro a _ _
        simp [e, u, v]
  · rintro ⟨u,v,hu,hv,hM⟩
    refine ⟨k,le_rfl, fun i a => ⟨u i a,hu i a⟩, fun a j => ⟨v a j,hv a j⟩, ?_⟩
    intro i j
    apply NNReal.coe_injective
    rw [NNReal.coe_sum]
    change (M i j : ℝ) = ∑ a, u i a * v a j
    exact hM i j

theorem semantic_reduction {m p k : ℕ} (M : Fin m → Fin p → NNReal) (c : NNReal)
    (hc : c ≠ 0) (hr : ∀ i, (∑ j, M i j) ≤ c) (hn : ∃ i j, M i j ≠ 0) :
    realizesAtMost (fun w => (table (TwoLetterOrder.scaled M c) w : ℝ)) (k+2) ↔
      realFactor (fun i j => (M i j : ℝ)) k :=
  (delete_dead_letter _).trans ((TwoLetterOrder.scaled_two_letter_order M c hc hr hn k).trans
    (factor_cast_iff M))

#print axioms semantic_reduction
end KWBudget

namespace KWBudget

/-- Rational-input to real-output compilation, preserving the value of every word. -/
theorem wordValue_cast {m p : ℕ} (P : Fin m → Fin p → ℚ)
    (A : Fin m → Fin p → NNReal) (hf : ∀ i j, (P i j : ℝ) = (A i j : ℝ)) :
    ∀ w, ((KWInput.wordValue P w : ℚ) : ℝ) = (table A w : ℝ)
  | [] => by simp [KWInput.wordValue, table]
  | List.cons (Sum.inr _) _ => by simp [KWInput.wordValue, table]
  | [Sum.inl _] => by simp [KWInput.wordValue, table]
  | List.cons (Sum.inl _) (List.cons (Sum.inl _) _) => by simp [KWInput.wordValue, table]
  | [Sum.inl i,Sum.inr j] => hf i j
  | List.cons (Sum.inl _) (List.cons (Sum.inr _) (List.cons _ _)) => by simp [KWInput.wordValue, table]

private theorem table_zero {m p : ℕ} :
    ∀ w : List (Sum (Fin m) (Fin p)), table (fun _ _ => 0) w = 0
  | [] => rfl
  | List.cons (Sum.inr _) _ => rfl
  | [Sum.inl _] => rfl
  | List.cons (Sum.inl _) (List.cons (Sum.inl _) _) => rfl
  | [Sum.inl _,Sum.inr _] => rfl
  | List.cons (Sum.inl _) (List.cons (Sum.inr _) (List.cons _ _)) => rfl

/-- Decision-level many-one correspondence for the actual explicit rational
initial vector, final vector and letter matrices. Inputs may have zero dimensions
or comprise only zeros. The comparison PA may use arbitrary real probabilities. -/
theorem rational_machine_iff_real_factor {m p k : ℕ} (M : Fin m → Fin p → ℚ)
    (hM : ∀ i j, 0 ≤ M i j) (c : ℚ) (hc : 0 < c) (hr : ∀ i, ∑ j, M i j ≤ c) :
    realizesAtMost (fun w => ((KWInput.accept (KWInput.start m) (KWInput.stop m)
      (KWInput.step (fun i j => M i j / c)) w : ℚ) : ℝ)) (k+2) ↔
      realFactor (fun i j => (M i j : ℝ)) k := by
  let A : Fin m → Fin p → NNReal := fun i j => ⟨(M i j : ℝ), by exact_mod_cast hM i j⟩
  let C : NNReal := ⟨(c : ℝ), by exact_mod_cast hc.le⟩
  have hC : C ≠ 0 := by
    intro h
    have he := congrArg NNReal.toReal h
    change (c : ℝ) = 0 at he
    exact hc.ne' (by exact_mod_cast he)
  have hrow (i : Fin m) : ∑ j, A i j ≤ C := by
    change ((∑ j, A i j : NNReal) : ℝ) ≤ (c : ℝ)
    rw [NNReal.coe_sum]
    change (∑ j, (M i j : ℝ)) ≤ (c : ℝ)
    exact_mod_cast hr i
  have cast_table (i : Fin m) (j : Fin p) :
      ((M i j / c : ℚ) : ℝ) = (TwoLetterOrder.scaled A C i j : ℝ) := by
    change ((M i j / c : ℚ) : ℝ) = (M i j : ℝ) / (c : ℝ)
    norm_cast
  have hw : (fun w => ((KWInput.accept (KWInput.start m) (KWInput.stop m)
      (KWInput.step (fun i j => M i j / c)) w : ℚ) : ℝ)) =
      (fun w => (table (TwoLetterOrder.scaled A C) w : ℝ)) := by
    funext w
    rw [KWInput.accept_explicit]
    exact wordValue_cast _ _ cast_table _
  rw [hw]
  by_cases hn : ∃ i j, A i j ≠ 0
  · exact semantic_reduction A C hC hrow hn
  · have hz (i : Fin m) (j : Fin p) : A i j = 0 := by
      by_contra h
      exact hn ⟨i,j,h⟩
    have hscaled : TwoLetterOrder.scaled A C = fun _ _ => 0 := by
      funext i j
      simp [TwoLetterOrder.scaled, hz]
    have hmzero (i : Fin m) (j : Fin p) : (M i j : ℝ) = 0 := congrArg NNReal.toReal (hz i j)
    rw [hscaled]
    constructor
    · intro _
      exact ⟨0,0,by simp,by simp, fun i j => by simp [hmzero]⟩
    · intro _
      exact ⟨0, Nat.zero_le _, 0, 0, 0, by simp, by simp, by simp,
        fun w => by simp [value, table_zero]⟩

#print axioms rational_machine_iff_real_factor
end KWBudget

namespace KWBudget
/-- A total map of rational nonnegative input tables to explicit rational PAs
on the ordinary two-family alphabet with no extra letters. -/
theorem dyadic_input_reduction {m p k : ℕ} (M : Fin m → Fin p → ℚ)
    (hM : ∀ i j, 0 ≤ M i j) :
    realizesAtMost (fun w => ((KWInput.accept (KWInput.start m) (KWInput.stop m)
      (KWInput.step (fun i j => M i j / (PfaBits.dyadicScale M : ℚ))) w : ℚ) : ℝ)) (k+2) ↔
      realFactor (fun i j => (M i j : ℝ)) k :=
  rational_machine_iff_real_factor M hM _ (PfaBits.dyadicScale_pos M) (PfaBits.row_sum_le_scale M hM)

#print axioms dyadic_input_reduction
end KWBudget

namespace KWBudget
def realizesExactly {σ : Type*} (f : List σ → ℝ) (n : ℕ) :=
  ∃ a : Fin n → NNReal, ∃ b : Fin n → NNReal, ∃ T : σ → Fin n → Fin n → NNReal,
    (∑ q, a q) ≤ 1 ∧ (∀ q, b q ≤ 1) ∧ (∀ x q, (∑ z, T x q z) ≤ 1) ∧
    ∀ w, (value a b T w : ℝ) = f w

theorem exact_budget_iff {σ : Type*} (f : List σ → ℝ) (N : ℕ) :
    realizesExactly f N ↔ realizesAtMost f N := by
  constructor
  · intro h
    exact ⟨N, le_rfl, h⟩
  · rintro ⟨n, hn, a, b, T, ha, hb, ht, he⟩
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hn
    let pad (v : Fin n → NNReal) : Fin (n+s) → NNReal := Fin.addCases v (fun _ => 0)
    let S (x : σ) : Fin (n+s) → Fin (n+s) → NNReal :=
      Fin.addCases (fun q => pad (T x q)) (fun _ _ => 0)
    have sum_pad (v : Fin n → NNReal) : (∑ q, pad v q) = ∑ q, v q := by
      simp [pad, Fin.sum_univ_add]
    have preserve (w : List σ) (q : Fin n) :
        suffix S (pad b) w (Fin.castAdd s q) = suffix T b w q := by
      induction w generalizing q with
      | nil => simp [suffix, pad]
      | cons x xs ih =>
        simp only [suffix, List.foldr_cons, S, Fin.addCases_left]
        rw [Fin.sum_univ_add]
        simp only [pad, Fin.addCases_left, Fin.addCases_right, zero_mul, Finset.sum_const_zero, add_zero]
        apply Finset.sum_congr rfl
        intro z hz
        exact congrArg (fun y => T x q z * y) (ih z)
    refine ⟨pad a, pad b, S, (sum_pad a).le.trans ha, ?_, ?_, ?_⟩
    · exact Fin.addCases (fun q => by simpa [pad] using hb q) (fun q => by simp [pad])
    · intro x
      exact Fin.addCases (fun q => by simpa [S, sum_pad] using ht x q) (fun q => by simp [S])
    · intro w
      rw [← he w]
      unfold value
      rw [Fin.sum_univ_add]
      simp [pad, preserve]
end KWBudget

namespace KWBudget
/-- The explicit rational input has an equivalent real reactive PA of exactly k+2
states if and only if the original matrix admits a real width-k nonnegative factorization. -/
theorem exact_dyadic_reduction {m p k : ℕ} (M : Fin m → Fin p → ℚ)
    (hM : ∀ i j, 0 ≤ M i j) :
    realizesExactly (fun w => ((KWInput.accept (KWInput.start m) (KWInput.stop m)
      (KWInput.step (fun i j => M i j / (PfaBits.dyadicScale M : ℚ))) w : ℚ) : ℝ)) (k+2) ↔
      realFactor (fun i j => (M i j : ℝ)) k :=
  (exact_budget_iff _ _).trans (dyadic_input_reduction M hM)

#print axioms exact_dyadic_reduction
end KWBudget

namespace KWBudget

/-- Admissibility of the actual rational input together with the decision equivalence
for exactly k+2 real states over its original alphabet. -/
theorem valid_exact_instance {m p k : ℕ} (M : Fin m → Fin p → ℚ) (hM : ∀ i j, 0 ≤ M i j) :
    (∀ q, 0 ≤ (KWInput.start m q : ℚ)) ∧ (∑ q, (KWInput.start m q : ℚ)) = 1 ∧
    (∀ q, 0 ≤ (KWInput.stop m q : ℚ) ∧ (KWInput.stop m q : ℚ) ≤ 1) ∧
    (∀ x q z, 0 ≤ KWInput.step (fun i j => M i j / (PfaBits.dyadicScale M : ℚ)) x q z) ∧
    (∀ x q, (∑ z, KWInput.step (fun i j => M i j / (PfaBits.dyadicScale M : ℚ)) x q z) ≤ 1) ∧
    (realizesExactly (fun w => ((KWInput.accept (KWInput.start m) (KWInput.stop m)
      (KWInput.step (fun i j => M i j / (PfaBits.dyadicScale M : ℚ))) w : ℚ) : ℝ)) (k+2) ↔
      realFactor (fun i j => (M i j : ℝ)) k) := by
  have hs : 0 < (PfaBits.dyadicScale M : ℚ) := by exact_mod_cast PfaBits.dyadicScale_pos M
  have hb (i : Fin m) (j : Fin p) : M i j ≤ (PfaBits.dyadicScale M : ℚ) :=
    by
      have HH : M i j ≤ ∑ t, M i t := Finset.single_le_sum (fun t _ => hM i t) (Finset.mem_univ j)
      exact HH.trans (PfaBits.row_sum_le_scale M hM i)
  obtain ⟨ha, hsum, he, ht, hr, hwords⟩ := KWInput.explicit_machine
    (fun i j => M i j / (PfaBits.dyadicScale M : ℚ))
    (fun i j => ⟨div_nonneg (hM i j) hs.le, (div_le_one hs).mpr (hb i j)⟩)
  exact ⟨ha,hsum,he,ht,hr,exact_dyadic_reduction M hM⟩

#print axioms valid_exact_instance
end KWBudget
