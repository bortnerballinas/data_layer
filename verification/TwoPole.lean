module

import all LeanMathResearch.TwoPoleOrders
import Lean

open scoped BigOperators

example : ∀ {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (v : Matrix (Fin n) (Fin 1) ℝ) (O : Matrix (Fin 1) (Fin n) ℝ) (μ lam : ℝ),
    (∀ i j, O i j = 1) → (∀ i j, 0 ≤ M i j) → (∀ j, ∑ i, M i j = 1) →
    (∀ i j, 0 < v i j) → (∑ i, v i 0 = 1) → 0 < μ → μ < 1 → 0 < lam → lam < 1 →
    let H := fun t : ℕ => ((1-μ)*μ^t) • (M*v*O + lam^t • (M-M*v*O))
    IsLeast {r : ℕ | ∃ A : Matrix (Fin r) (Fin r) ℝ, ∃ B : Matrix (Fin r) (Fin n) ℝ,
                      ∃ C : Matrix (Fin m) (Fin r) ℝ, ∀ t, C * A ^ t * B = H t} M.rank ∧
    IsLeast {r : ℕ | ∃ A : Matrix (Fin r) (Fin r) ℝ, ∃ B : Matrix (Fin r) (Fin n) ℝ,
                      ∃ C : Matrix (Fin m) (Fin r) ℝ, (∀ i j, 0 ≤ A i j) ∧
                      (∀ i j, 0 ≤ B i j) ∧ (∀ i j, 0 ≤ C i j) ∧ ∀ t, C * A ^ t * B = H t}
      (sInf {k : ℕ | ∃ U : Matrix (Fin m) (Fin k) ℝ, ∃ V : Matrix (Fin k) (Fin n) ℝ,
                    (∀ i j, 0 ≤ U i j) ∧ (∀ i j, 0 ≤ V i j) ∧ U * V = M}) :=
  @TwoPoleOrders.minimum_orders

#print axioms TwoPoleOrders.minimum_orders

open Lean Elab Command in
run_cmd do
  let name := ``TwoPoleOrders.minimum_orders
  let axs ← Lean.collectAxioms name
  unless axs.all ([``propext, ``Classical.choice, ``Quot.sound].contains ·) do
    throwError "Unexpected axiom in {name}: {axs}"
  logInfo m!"MATCHED {name} | axioms {axs}"
