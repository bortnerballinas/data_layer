module
import all LeanMathResearch.DirectedPolynomial

open scoped Pointwise

universe u
variable {G : Type u} [Group G] [DecidableEq G]

example (A : Finset G) (d C : ℕ) (hd : 0 < d) (hC : 0 < C)
    (volume : ∀ n : ℕ, n^d ≤ (((insert 1 A ∪ (insert 1 A)⁻¹)^(C*n))).card) :
    ∀ n : ℕ, n^d ≤ ((insert 1 A)^((12*C*3^d)*n)).card :=
  DirectedPolynomial.polynomial_lower_transfer A d C hd hC volume

example (A : Finset G) (d : ℕ) (hd : 0 < d)
    (volume : ∃ L : ℕ, 0 < L ∧ ∀ n : ℕ,
      n^d ≤ L * (((insert 1 A ∪ (insert 1 A)⁻¹)^n)).card) :
    ∃ K : ℕ, 0 < K ∧ ∀ n : ℕ, n^d ≤ K * ((insert 1 A)^n).card :=
  DirectedPolynomial.same_degree_lower_bound A d hd volume

#print axioms DirectedPolynomial.polynomial_lower_transfer
#print axioms DirectedPolynomial.same_degree_lower_bound
