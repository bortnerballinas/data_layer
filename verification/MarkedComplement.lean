module

import all LeanMathResearch.MarkedComplement

example : ∀ T : MarkedComplement.Mat, (Matrix.transpose T * MarkedComplement.B * T = MarkedComplement.B ∧ Matrix.mulVec T MarkedComplement.v = MarkedComplement.w) ↔ T = MarkedComplement.first ∨ T = MarkedComplement.second := @MarkedComplement.classification
#print axioms MarkedComplement.classification

example : ¬ ∃ T : MarkedComplement.Mat, Matrix.transpose T * MarkedComplement.B * T = MarkedComplement.B ∧ Matrix.mulVec T MarkedComplement.v = MarkedComplement.w ∧ ∀ (i j : Fin 4), T i j % 5 = (MarkedComplement.C ^ (5 * j.val)) i 0 % 5 := @MarkedComplement.pure_impossible
#print axioms MarkedComplement.pure_impossible

example : ∀ T : MarkedComplement.Mat, (Matrix.transpose T * MarkedComplement.B * T = MarkedComplement.B ∧ Matrix.mulVec T MarkedComplement.v = MarkedComplement.w ∧ ∀ (i j : Fin 4), (T * MarkedComplement.C) i j % 5 = (MarkedComplement.C ^ 5 * T) i j % 5) ↔ T = MarkedComplement.first := @MarkedComplement.mixed_unique
#print axioms MarkedComplement.mixed_unique

example : MarkedComplement.C^4-MarkedComplement.C^3-MarkedComplement.C^2-MarkedComplement.C+1=0 ∧ MarkedComplement.C*MarkedComplement.invC=1 ∧ MarkedComplement.invC*MarkedComplement.C=1 ∧ ∀ (i j : Fin 4), MarkedComplement.B i j = Matrix.trace (MarkedComplement.C ^ i.val * MarkedComplement.invC ^ j.val) := @MarkedComplement.power_trace
#print axioms MarkedComplement.power_trace

example : MarkedComplement.den % 5 = 2 ∧ Matrix.transpose MarkedComplement.num * MarkedComplement.B * MarkedComplement.num = HSMul.hSMul (MarkedComplement.den ^ 2) MarkedComplement.B ∧ Matrix.mulVec MarkedComplement.num MarkedComplement.v = HSMul.hSMul MarkedComplement.den MarkedComplement.other ∧ ∀ (i j : Fin 4), MarkedComplement.num i j % 5 = (MarkedComplement.den * (MarkedComplement.C ^ (5 * j.val)) i 0) % 5 := @MarkedComplement.rational_witness
#print axioms MarkedComplement.rational_witness

example : (∃ T : MarkedComplement.Mat, Matrix.transpose T * MarkedComplement.B * T = MarkedComplement.B ∧ Matrix.mulVec T MarkedComplement.v = MarkedComplement.other) ∧ (∀ n : ℕ, ∃ T : MarkedComplement.Mat, (∀ (i j : Fin 4), Int.ModEq ((5 : ℤ)^(n+1)) ((Matrix.transpose T * MarkedComplement.B * T) i j) (MarkedComplement.B i j)) ∧ (∀ i : Fin 4, Int.ModEq ((5 : ℤ)^(n+1)) (Matrix.mulVec T MarkedComplement.v i) (MarkedComplement.other i)) ∧ (∀ (i j : Fin 4), T i j % 5 = (MarkedComplement.C ^ (5 * j.val)) i 0 % 5)) ∧ ¬∃ T : MarkedComplement.Mat, Matrix.transpose T * MarkedComplement.B * T = MarkedComplement.B ∧ Matrix.mulVec T MarkedComplement.v = MarkedComplement.other ∧ (∀ (i j : Fin 4), T i j % 5 = (MarkedComplement.C ^ (5 * j.val)) i 0 % 5) := @MarkedComplement.marked_local_global_failure
#print axioms MarkedComplement.marked_local_global_failure

