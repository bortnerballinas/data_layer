module

import all LeanMathResearch.SICWords
import Lean
example : ∀ {d : Nat}, 0 < d → ((∃ k : Nat, ∃ ops : Fin (d*d) → Fin k → Matrix (Fin d) (Fin d) Complex, ∃ s : Matrix (Fin d) (Fin d) Complex, (@Matrix.PosSemidef (Fin d) Complex inferInstance Complex.partialOrder inferInstance s) ∧ s.trace = 1 ∧ Finset.sum Finset.univ (fun i => R47Kraus.effect (ops i)) = 1 ∧ ∀ w, R47SICWords.wordTrace ops s w = R47SICWords.markovMass w) ↔ (∃ Q : Fin (d*d) → Matrix (Fin d) (Fin d) Complex, (∀ a, (@Matrix.PosSemidef (Fin d) Complex inferInstance Complex.partialOrder inferInstance (Q a))) ∧ (∀ a, (Q a).trace = 1) ∧ (∀ a, (Q a).rank = 1) ∧ (∀ a, Q a * Q a = Q a) ∧ Finset.sum Finset.univ Q = SMul.smul (d:Complex) (1 : Matrix (Fin d) (Fin d) Complex) ∧ ∀ a b, a ≠ b → (Q a * Q b).trace = Inv.inv ((d:Complex) + 1))) := @R47SICWords.all_words_iff_sic
#print axioms R47SICWords.all_words_iff_sic
example : ∀ {d : Nat}, 0 < d → ((∃ k : Nat, ∃ ops : Fin (d*d) → Fin k → Matrix (Fin d) (Fin d) Complex, ∃ s : Matrix (Fin d) (Fin d) Complex, (@Matrix.PosSemidef (Fin d) Complex inferInstance Complex.partialOrder inferInstance s) ∧ s.trace = 1 ∧ Finset.sum Finset.univ (fun i => R47Kraus.effect (ops i)) = 1 ∧ Finset.sum Finset.univ (fun i => R47Kraus.act (ops i) s) = s ∧ ∀ w, R47SICWords.wordTrace ops s w = R47SICWords.markovMass w) ↔ (∃ Q : Fin (d*d) → Matrix (Fin d) (Fin d) Complex, (∀ a, (@Matrix.PosSemidef (Fin d) Complex inferInstance Complex.partialOrder inferInstance (Q a))) ∧ (∀ a, (Q a).trace = 1) ∧ (∀ a, (Q a).rank = 1) ∧ (∀ a, Q a * Q a = Q a) ∧ Finset.sum Finset.univ Q = SMul.smul (d:Complex) (1 : Matrix (Fin d) (Fin d) Complex) ∧ ∀ a b, a ≠ b → (Q a * Q b).trace = Inv.inv ((d:Complex) + 1))) := @R47SICWords.stationary_all_words_iff_sic
#print axioms R47SICWords.stationary_all_words_iff_sic
example : ∀ {d k : Nat}, 0 < d → ∀ (K : Fin (d*d) → Fin k → Matrix (Fin d) (Fin d) Complex) (σ : Matrix (Fin d) (Fin d) Complex), (@Matrix.PosSemidef (Fin d) Complex inferInstance Complex.partialOrder inferInstance σ) → σ.trace = 1 → Finset.sum Finset.univ (fun i => R47Kraus.effect (K i)) = 1 → (∀ w : List (Fin (d*d)), w.length ≤ 2 → R47SICWords.wordTrace K σ w = R47SICWords.markovMass w) → (∃ Q : Fin (d*d) → Matrix (Fin d) (Fin d) Complex, (∀ a, (@Matrix.PosSemidef (Fin d) Complex inferInstance Complex.partialOrder inferInstance (Q a))) ∧ (∀ a, (Q a).trace = 1) ∧ (∀ a, (Q a).rank = 1) ∧ (∀ a, Q a * Q a = Q a) ∧ Finset.sum Finset.univ Q = SMul.smul (d:Complex) (1 : Matrix (Fin d) (Fin d) Complex) ∧ ∀ a b, a ≠ b → (Q a * Q b).trace = Inv.inv ((d:Complex) + 1)) ∧ ∀ w, R47SICWords.wordTrace K σ w = R47SICWords.markovMass w := @R47SICWords.short_words_force_all_words
#print axioms R47SICWords.short_words_force_all_words

open Lean Elab Command in
run_cmd do
  for name in [``R47SICWords.all_words_iff_sic, ``R47SICWords.stationary_all_words_iff_sic, ``R47SICWords.short_words_force_all_words] do
    let axioms ← Lean.collectAxioms name
    unless axioms.all ([``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "Unexpected axiom in {name}: {axioms}"
    logInfo m!"MATCHED {name} | axioms {axioms}"
