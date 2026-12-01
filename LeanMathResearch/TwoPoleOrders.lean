module

public import LeanMathResearch.LinearTwoPole
public import LeanMathResearch.TwoPolePositiveOrder

@[expose] public section

namespace TwoPoleOrders

/-- The complete sequence of matrix-valued Markov parameters of the specified system. -/
def response {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (v : Matrix (Fin n) (Fin 1) ℝ) (O : Matrix (Fin 1) (Fin n) ℝ)
    (μ lam : ℝ) (t : ℕ) : Matrix (Fin m) (Fin n) ℝ :=
  ((1 - μ) * μ ^ t) • (M * v * O + lam ^ t • (M - M * v * O))

def factorSizes {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : Set ℕ :=
  {h | ∃ U : Matrix (Fin m) (Fin h) ℝ, ∃ V : Matrix (Fin h) (Fin n) ℝ,
    (∀ i j, 0 ≤ U i j) ∧ (∀ i j, 0 ≤ V i j) ∧ U * V = M}

def linearSizes {m n : ℕ} (H : ℕ → Matrix (Fin m) (Fin n) ℝ) : Set ℕ :=
  {h | ∃ A : Matrix (Fin h) (Fin h) ℝ, ∃ B : Matrix (Fin h) (Fin n) ℝ,
    ∃ C : Matrix (Fin m) (Fin h) ℝ, ∀ t, C * A ^ t * B = H t}

def positiveSizes {m n : ℕ} (H : ℕ → Matrix (Fin m) (Fin n) ℝ) : Set ℕ :=
  {h | ∃ A : Matrix (Fin h) (Fin h) ℝ, ∃ B : Matrix (Fin h) (Fin n) ℝ,
    ∃ C : Matrix (Fin m) (Fin h) ℝ,
      (∀ i j, 0 ≤ A i j) ∧ (∀ i j, 0 ≤ B i j) ∧ (∀ i j, 0 ≤ C i j) ∧
      ∀ t, C * A ^ t * B = H t}

/-- Ordinary and positive minimum state dimensions of the very same all-time response. -/
theorem minimum_orders {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (v : Matrix (Fin n) (Fin 1) ℝ) (O : Matrix (Fin 1) (Fin n) ℝ) (μ lam : ℝ)
    (hO : ∀ i j, O i j = 1) (hM : ∀ i j, 0 ≤ M i j)
    (hcols : ∀ j, ∑ i, M i j = 1) (hv : ∀ i j, 0 < v i j)
    (hvs : ∑ i, v i 0 = 1) (hμ : 0 < μ) (hμ' : μ < 1) (hlam : 0 < lam) (hlam' : lam < 1) :
    IsLeast (linearSizes (response M v O μ lam)) M.rank ∧
    IsLeast (positiveSizes (response M v O μ lam)) (sInf (factorSizes M)) := by
  constructor
  · exact LeanMathResearch.LinearTwoPole.ordinary_order M v O μ lam hO hM hcols hv hvs hμ hμ' hlam hlam'
  · have eqSizes : positiveSizes (response M v O μ lam) = factorSizes M := by
      ext h
      exact ReleaseProofs.two_pole_positive_order M v O μ lam hO (fun i j => (hv i j).le)
        hvs hcols hμ hμ' hlam hlam'
    rw [eqSizes]
    have hmem : n ∈ factorSizes M := by
      refine ⟨M, 1, hM, ?_, Matrix.mul_one _⟩
      intro i j
      rw [Matrix.one_apply]
      split <;> norm_num
    exact ⟨Nat.sInf_mem ⟨n, hmem⟩, fun _ hh => Nat.sInf_le hh⟩

end TwoPoleOrders
