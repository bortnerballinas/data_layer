module

public import LeanMathResearch.TwoPoleOrders
public import Mathlib.Data.Fintype.Powerset

@[expose] public section

open scoped BigOperators

namespace TwoPoleSeparation

private theorem distinct_supports {n h : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ) (hdiag : ∀ i, M i i = 0)
    (hoff : ∀ i j, i ≠ j → 0 < M i j)
    (hf : h ∈ TwoPoleOrders.factorSizes M) : n ≤ 2 ^ h := by
  classical
  obtain ⟨U, V, hU, hV, eq⟩ := hf
  let supp := fun i : Fin n => Finset.univ.filter (fun k : Fin h => U i k ≠ 0)
  have hzero (j : Fin n) (k : Fin h) : U j k * V k j = 0 := by
    have hz : ∑ t, U j t * V t j = 0 := by
      simpa only [← eq, Matrix.mul_apply] using hdiag j
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun t _ => mul_nonneg (hU j t) (hV t j))).1
      hz k (Finset.mem_univ _)
  have inj : Function.Injective supp := by
    intro i j same
    by_contra ne
    have hrow (k : Fin h) : U i k * V k j = 0 := by
      by_cases h : U i k = 0
      · simp [h]
      · have mem : k ∈ supp i := by simpa [supp] using h
        rw [same] at mem
        have hn : U j k ≠ 0 := by simpa [supp] using mem
        simp [(mul_eq_zero.mp (hzero j k)).resolve_left hn]
    have z : M i j = 0 := by rw [← eq, Matrix.mul_apply]; simp [hrow]
    exact (hoff i j ne).ne' z
  simpa using Fintype.card_le_of_injective supp inj

/-- Explicitly normalized squared distances of the n integers 0 through n-1. -/
def distances (q : ℕ) (i j : Fin (q+2)) : ℝ := ((i.val : ℝ) - j.val)^2
def colMass (q : ℕ) (j : Fin (q+2)) : ℝ := ∑ i, distances q i j
noncomputable def table (q : ℕ) : Matrix (Fin (q+2)) (Fin (q+2)) ℝ :=
  fun i j => distances q i j / colMass q j
noncomputable def uniform (q : ℕ) : Matrix (Fin (q+2)) (Fin 1) ℝ := fun _ _ => ((q+2 : ℕ) : ℝ)⁻¹
def rowOnes (q : ℕ) : Matrix (Fin 1) (Fin (q+2)) ℝ := fun _ _ => 1

private theorem distance_pos {q : ℕ} {i j : Fin (q+2)} (hne : i ≠ j) : 0 < distances q i j := by
  have hn : i.val ≠ j.val := fun h => hne (Fin.ext h)
  have hr : (i.val : ℝ) ≠ j.val := by exact_mod_cast hn
  exact sq_pos_of_ne_zero (sub_ne_zero.mpr hr)

private theorem mass_pos (q : ℕ) (j : Fin (q+2)) : 0 < colMass q j := by
  obtain ⟨i, hi⟩ := exists_ne j
  apply Finset.sum_pos' (fun k _ => sq_nonneg ((k.val : ℝ) - j.val))
  exact ⟨i, Finset.mem_univ _, distance_pos hi⟩

/-- Fixed decay rates 1/2 and 1/4. An ordinary realization has three states, a finite
positive realization exists, and every positive realization needs at least log2(q+2) states. -/
theorem unbounded_positive_order (q : ℕ) :
    let H := TwoPoleOrders.response (table q) (uniform q) (rowOnes q) (1/2) (1/2)
    3 ∈ TwoPoleOrders.linearSizes H ∧
    q+2 ∈ TwoPoleOrders.positiveSizes H ∧
    ∀ h ∈ TwoPoleOrders.positiveSizes H, q+2 ≤ 2 ^ h := by
  have cols (j : Fin (q+2)) : ∑ i, table q i j = 1 := by
    change ∑ i, distances q i j / colMass q j = 1
    rw [← Finset.sum_div]
    exact div_self (mass_pos q j).ne'
  have vmass : ∑ i, uniform q i 0 = 1 := by
    simp only [uniform, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ (by positivity)
  have nn (i j : Fin (q+2)) : 0 ≤ table q i j := div_nonneg (sq_nonneg _) (mass_pos q j).le
  have posSizes (h : ℕ) : h ∈ TwoPoleOrders.positiveSizes
      (TwoPoleOrders.response (table q) (uniform q) (rowOnes q) (1/2) (1/2)) ↔
      h ∈ TwoPoleOrders.factorSizes (table q) :=
    ReleaseProofs.two_pole_positive_order _ _ _ _ _ (fun _ _ => rfl)
      (fun i j => by simp [uniform]; positivity) vmass cols (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  constructor
  · let U : Matrix (Fin (q+2)) (Fin 3) ℝ := fun i => ![(i.val : ℝ)^2, (-2)*(i.val : ℝ), 1]
    let V : Matrix (Fin 3) (Fin (q+2)) ℝ := fun k j =>
      (![1, (j.val : ℝ), (j.val : ℝ)^2] : Fin 3 → ℝ) k / colMass q j
    have UV : U * V = table q := by
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_three]
      simp [U, V, table, distances]
      ring
    exact LeanMathResearch.LinearTwoPole.time_response_from_factorization _ _ _ _ _
      (fun _ _ => rfl) vmass cols U V UV
  constructor
  · apply (posSizes _).2
    refine ⟨_, 1, nn, ?_, Matrix.mul_one _⟩
    intro i j
    rw [Matrix.one_apply]
    split <;> norm_num
  · intro h hh
    apply distinct_supports (table q) _ _ ((posSizes h).1 hh)
    · intro i
      simp [table, distances]
    · intro i j ne
      exact div_pos (distance_pos ne) (mass_pos q j)

/-- For each budget the explicit stable family has a three-state linear model and
a finite positive model, while every positive model uses more than the budget. -/
theorem exceeds_every_budget (K : ℕ) :
    let q := 2 ^ K
    let H := TwoPoleOrders.response (table q) (uniform q) (rowOnes q) (1/2) (1/2)
    3 ∈ TwoPoleOrders.linearSizes H ∧
    q+2 ∈ TwoPoleOrders.positiveSizes H ∧
    ∀ h ∈ TwoPoleOrders.positiveSizes H, K < h := by
  obtain ⟨ordinary, positive, lower⟩ := unbounded_positive_order (2 ^ K)
  refine ⟨ordinary, positive, fun h hm => ?_⟩
  by_contra! le
  have p : 2 ^ h ≤ (2 : ℕ) ^ K := Nat.pow_le_pow_right (by decide) le
  have bound := lower _ hm
  omega

end TwoPoleSeparation
