module

import all LeanMathResearch.KWReactiveMinimisation
import all LeanMathResearch.KWFiniteCertificate
import Lean
open scoped BigOperators

example : ∀ {m p : ℕ} (A : Fin m → Fin p → ℚ) (k : ℕ), 0 < m → 0 < p → (∀ i j, 0 ≤ A i j) → (PfaBits.machineOutput A k).length ≤ (2 * (PfaBits.matrixInput A k).length + 3)^3 * (8 * (PfaBits.matrixInput A k).length + 7) + 2 * (PfaBits.matrixInput A k).length + 15 := @PfaBits.complete_binary_size
#print axioms PfaBits.complete_binary_size

example : ∀ {m p k : ℕ} (M : Fin m → Fin p → ℚ), (∀ i j, 0 ≤ M i j) → ((∃ a : Fin (k+2) → NNReal, ∃ b : Fin (k+2) → NNReal, ∃ T : Sum (Fin m) (Fin p) → Fin (k+2) → Fin (k+2) → NNReal, (Finset.univ.sum a ≤ 1) ∧ (∀ q, b q ≤ 1) ∧ (∀ x q, Finset.univ.sum (T x q) ≤ 1) ∧ ∀ w : List (Sum (Fin m) (Fin p)), (KWBudget.value a b T w : ℝ) = ((KWInput.accept (KWInput.start m) (KWInput.stop m) (KWInput.step (fun i j => M i j / (PfaBits.dyadicScale M : ℚ))) w : ℚ) : ℝ)) ↔ (∃ U : Fin m → Fin k → ℝ, ∃ V : Fin k → Fin p → ℝ, (∀ i z, 0 ≤ U i z) ∧ (∀ z j, 0 ≤ V z j) ∧ ∀ i j, (M i j : ℝ) = Finset.univ.sum (fun z => U i z * V z j))) := @KWBudget.exact_dyadic_reduction
#print axioms KWBudget.exact_dyadic_reduction

example : ∀ {m p k : ℕ} (M : Fin m → Fin p → ℚ), (∀ i j, 0 ≤ M i j) → ((∃ n : ℕ, n ≤ k+2 ∧ (∃ a : Fin n → NNReal, ∃ b : Fin n → NNReal, ∃ T : Sum (Fin m) (Fin p) → Fin n → Fin n → NNReal, (Finset.univ.sum a ≤ 1) ∧ (∀ q, b q ≤ 1) ∧ (∀ x q, Finset.univ.sum (T x q) ≤ 1) ∧ ∀ w : List (Sum (Fin m) (Fin p)), (KWBudget.value a b T w : ℝ) = ((KWInput.accept (KWInput.start m) (KWInput.stop m) (KWInput.step (fun i j => M i j / (PfaBits.dyadicScale M : ℚ))) w : ℚ) : ℝ))) ↔ (∃ U : Fin m → Fin k → ℝ, ∃ V : Fin k → Fin p → ℝ, (∀ i z, 0 ≤ U i z) ∧ (∀ z j, 0 ≤ V z j) ∧ ∀ i j, (M i j : ℝ) = Finset.univ.sum (fun z => U i z * V z j))) := @KWBudget.dyadic_input_reduction
#print axioms KWBudget.dyadic_input_reduction

example : ∀ {m p k : ℕ} (M : Fin m → Fin p → ℚ), (∀ i j, 0 ≤ M i j) →  (∀ q, 0 ≤ (KWInput.start m q : ℚ)) ∧ Finset.univ.sum (fun q => (KWInput.start m q : ℚ)) = 1 ∧ (∀ q, 0 ≤ (KWInput.stop m q : ℚ) ∧ (KWInput.stop m q : ℚ) ≤ 1) ∧ (∀ a s t, 0 ≤ KWInput.step (fun i j => M i j / (PfaBits.dyadicScale M : ℚ)) a s t) ∧ (∀ a s, Finset.univ.sum (fun t => KWInput.step (fun i j => M i j / (PfaBits.dyadicScale M : ℚ)) a s t) ≤ 1) ∧ ((∃ a : Fin (k+2) → NNReal, ∃ b : Fin (k+2) → NNReal, ∃ T : Sum (Fin m) (Fin p) → Fin (k+2) → Fin (k+2) → NNReal, (Finset.univ.sum a ≤ 1) ∧ (∀ q, b q ≤ 1) ∧ (∀ x q, Finset.univ.sum (T x q) ≤ 1) ∧ ∀ w : List (Sum (Fin m) (Fin p)), (KWBudget.value a b T w : ℝ) = ((KWInput.accept (KWInput.start m) (KWInput.stop m) (KWInput.step (fun i j => M i j / (PfaBits.dyadicScale M : ℚ))) w : ℚ) : ℝ)) ↔ (∃ U : Fin m → Fin k → ℝ, ∃ V : Fin k → Fin p → ℝ, (∀ i z, 0 ≤ U i z) ∧ (∀ z j, 0 ≤ V z j) ∧ ∀ i j, (M i j : ℝ) = Finset.univ.sum (fun z => U i z * V z j))) := @KWBudget.valid_exact_instance
#print axioms KWBudget.valid_exact_instance

example : ∀ {L : Type} {s t : ℕ} (X : L → Matrix (Fin s) (Fin s) ℝ)
  (Y : L → Matrix (Fin t) (Fin t) ℝ) (u v : Fin s → ℝ) (p q : Fin t → ℝ),
  (∀ w : List L, dotProduct u (KWCertificate.wordColumn X v w) =
    dotProduct p (KWCertificate.wordColumn Y q w)) ↔
  ∃ K : Matrix (Fin (s+t+1)) (Sum (Fin s) (Fin t)) ℝ,
    K 0 = Sum.elim u p ∧ Matrix.mulVec K (Sum.elim v (-q)) = 0 ∧
    ∀ ℓ, ∃ V : Matrix (Fin (s+t+1)) (Fin (s+t+1)) ℝ,
      K * Matrix.fromBlocks (X ℓ) 0 0 (Y ℓ) = V * K := @KWCertificate.equal_languages_iff_certificate
#print axioms KWCertificate.equal_languages_iff_certificate

example : ∀ {L : Type} [Fintype L] {s : ℕ} (X : L → Matrix (Fin s) (Fin s) ℝ)
  (u v : Fin s → ℝ) (h : ℕ),
  (∃ z : Fin (h+1), ∃ Y : L → Matrix (Fin z.val) (Fin z.val) ℝ,
    ∃ p q : Fin z.val → ℝ, KWCertificate.admissible Y p q ∧
      ∀ w : List L, dotProduct u (KWCertificate.wordColumn X v w) =
        dotProduct p (KWCertificate.wordColumn Y q w)) ↔
  (∃ z : Fin (h+1), ∃ Y : L → Matrix (Fin z.val) (Fin z.val) ℝ,
    ∃ p q : Fin z.val → ℝ, KWCertificate.admissible Y p q ∧
      ∃ K : Matrix (Fin (s+z.val+1)) (Sum (Fin s) (Fin z.val)) ℝ,
        K 0 = Sum.elim u p ∧ Matrix.mulVec K (Sum.elim v (-q)) = 0 ∧
        ∃ D : L → Matrix (Fin (s+z.val+1)) (Fin (s+z.val+1)) ℝ,
          ∀ ℓ, K * Matrix.fromBlocks (X ℓ) 0 0 (Y ℓ) = D ℓ * K) := @KWCertificate.bounded_minimisation_iff_finite_certificate
#print axioms KWCertificate.bounded_minimisation_iff_finite_certificate

open Lean Elab Command in
run_cmd do
  for name in [``PfaBits.complete_binary_size, ``KWBudget.exact_dyadic_reduction, ``KWBudget.dyadic_input_reduction, ``KWBudget.valid_exact_instance, ``KWCertificate.equal_languages_iff_certificate, ``KWCertificate.bounded_minimisation_iff_finite_certificate] do
    let axioms ← Lean.collectAxioms name
    unless axioms.all ([``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "Unexpected axiom in {name}: {axioms}"
    logInfo m!"MATCHED {name} | axioms {axioms}"
