module

import all LeanMathResearch.SquareMark

example : Matrix.transpose SquareMark.base * MarkedComplement.B * SquareMark.base = MarkedComplement.B ∧ Matrix.mulVec SquareMark.base MarkedComplement.v = MarkedComplement.other ∧ SquareMark.d % 5 = 1 ∧ Matrix.transpose SquareMark.N * MarkedComplement.B * SquareMark.N = HSMul.hSMul (SquareMark.d^2) MarkedComplement.B ∧ Matrix.mulVec SquareMark.N MarkedComplement.v = HSMul.hSMul SquareMark.d MarkedComplement.v ∧ (∀ (i j : Fin 4), (SquareMark.base * (SquareMark.N * SquareMark.N)) i j % 5 = (MarkedComplement.C ^ (5 * j.val)) i 0 % 5) := @SquareMark.square_certificate
#print axioms SquareMark.square_certificate

example : ∃ A : MarkedComplement.Mat, Matrix.transpose A * MarkedComplement.B * A = MarkedComplement.B ∧ Matrix.mulVec A MarkedComplement.v = MarkedComplement.other ∧ (∀ n : ℕ, ∃ U : MarkedComplement.Mat, (∀ (i j : Fin 4), Int.ModEq ((5 : ℤ)^(n+1)) ((Matrix.transpose U * MarkedComplement.B * U) i j) (MarkedComplement.B i j)) ∧ (∀ i : Fin 4, Int.ModEq ((5:ℤ)^(n+1)) (Matrix.mulVec U MarkedComplement.v i) (MarkedComplement.v i)) ∧ (∀ (i j : Fin 4), (A * (U*U)) i j % 5 = (MarkedComplement.C ^ (5 * j.val)) i 0 % 5)) ∧ ¬∃ T : MarkedComplement.Mat, Matrix.transpose T * MarkedComplement.B * T = MarkedComplement.B ∧ Matrix.mulVec T MarkedComplement.v = MarkedComplement.other ∧ (∀ (i j : Fin 4), (T) i j % 5 = (MarkedComplement.C ^ (5 * j.val)) i 0 % 5) := @SquareMark.same_square_class_failure
#print axioms SquareMark.same_square_class_failure
