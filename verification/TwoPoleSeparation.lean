module

import all LeanMathResearch.TwoPoleSeparation
import Lean

open scoped BigOperators

example (K : ℕ) :
    let n := 2 ^ K + 2
    let M : Matrix (Fin n) (Fin n) ℝ := fun i j =>
      ((i.val : ℝ) - j.val)^2 / ∑ z : Fin n, ((z.val : ℝ) - j.val)^2
    let v : Matrix (Fin n) (Fin 1) ℝ := fun _ _ => (n : ℝ)⁻¹
    let O : Matrix (Fin 1) (Fin n) ℝ := fun _ _ => 1
    let H := fun t : ℕ =>
      ((1 - (1/2 : ℝ)) * (1/2 : ℝ)^t) • (M*v*O + (1/2 : ℝ)^t • (M-M*v*O))
    let positive := fun k : ℕ =>
      ∃ A : Matrix (Fin k) (Fin k) ℝ, ∃ B : Matrix (Fin k) (Fin n) ℝ,
      ∃ C : Matrix (Fin n) (Fin k) ℝ,
      (∀ i j, 0 ≤ A i j) ∧ (∀ i j, 0 ≤ B i j) ∧ (∀ i j, 0 ≤ C i j) ∧
      ∀ t, C * A ^ t * B = H t
    (∃ A : Matrix (Fin 3) (Fin 3) ℝ, ∃ B : Matrix (Fin 3) (Fin n) ℝ,
     ∃ C : Matrix (Fin n) (Fin 3) ℝ, ∀ t, C * A ^ t * B = H t) ∧
    positive n ∧ ∀ h, positive h → K < h :=
  TwoPoleSeparation.exceeds_every_budget K

#print axioms TwoPoleSeparation.exceeds_every_budget

open Lean Elab Command in
run_cmd do
  let name := ``TwoPoleSeparation.exceeds_every_budget
  let axs ← Lean.collectAxioms name
  unless axs.all ([``propext, ``Classical.choice, ``Quot.sound].contains ·) do
    throwError "Unexpected axiom in {name}: {axs}"
  logInfo m!"MATCHED {name} | axioms {axs}"
