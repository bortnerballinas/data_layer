module

import all LeanMathResearch.ResolventHeat
import all LeanMathResearch.GraphClocks
import all LeanMathResearch.OriginalProblem
import all LeanMathResearch.DirectedShift
import all LeanMathResearch.KautzCollision
import all LeanMathResearch.DirectedBall
import all LeanMathResearch.ComplexObstruction
import Lean

example :
∀ {k : ℕ} (frequencies weights : Fin k → ℝ) (xs : List ℝ),
  (∃ τ : ℝ, τ > 0 ∧ ResolventHeat.heat frequencies weights τ ≠ 0) →
  xs.Nodup →
  (∀ x ∈ xs, ∀ j, frequencies j < x) →
  (∀ x ∈ xs, ResolventHeat.resolvent frequencies weights x = 0) →
  ∃ orient : ℝ, ResolventHeat.Alt (ResolventHeat.heat frequencies weights) (xs.length + 1) 0 orient
  := @ResolventHeat.resolvent_zeros_force_heat

#print axioms ResolventHeat.resolvent_zeros_force_heat

example :
∀ {k : ℕ} (frequencies weights : Fin k → ℝ) (xs : List ℝ),
  (∃ τ : ℝ, τ > 0 ∧ ResolventHeat.heat frequencies weights τ ≠ 0) →
  (∀ x ∈ xs, ∀ j, frequencies j < x) →
  (∀ x : ℝ, ∀ q : ℕ, q < xs.count x →
    iteratedDeriv q (ResolventHeat.resolvent frequencies weights) x = 0) →
  ∃ orient : ℝ, ResolventHeat.Alt (ResolventHeat.heat frequencies weights) (xs.length + 1) 0 orient
  := @ResolventHeat.resolvent_derivatives_force_heat

#print axioms ResolventHeat.resolvent_derivatives_force_heat

example :
∀ {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hs : B.IsHermitian)
  (p q : Fin n) (rates : List ℝ),
  (∃ u : ℝ, u > 0 ∧ GraphClocks.heatGap B p q u ≠ 0) →
  (∀ y ∈ rates, ∀ k, hs.eigenvalues k < y) →
  (∀ y : ℝ, ∀ d : ℕ, d < rates.count y →
    iteratedDeriv d (GraphClocks.resolventGap B p q) y = 0) →
  ∃ orient : ℝ, ResolventHeat.Alt (GraphClocks.heatGap B p q) (rates.length + 1) 0 orient
 := @GraphClocks.matrix_zeros_force_crossings

#print axioms GraphClocks.matrix_zeros_force_crossings

example :
∀ {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hs : B.IsHermitian)
  (p q : Fin n) (rates : List ℝ),
  (∃ u : ℝ, u > 0 ∧ GraphClocks.heatGap B p q u ≠ 0) →
  (∀ y ∈ rates, ∀ k, hs.eigenvalues k < y) →
  (∀ y : ℝ, ∀ d : ℕ, d < rates.count y →
    iteratedDeriv d (GraphClocks.resolventGap B p q) y = 0) →
  ∃ ts : List ℝ, ts.length = rates.length ∧ ts.Pairwise (· < ·) ∧
    ∀ u ∈ ts, 0 < u ∧ GraphClocks.heatGap B p q u = 0
 := @GraphClocks.matrix_zeros_force_distinct_zeros

#print axioms GraphClocks.matrix_zeros_force_distinct_zeros

example :
∀ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
  (u v : Fin n) (xs : List ℝ),
  xs.Nodup →
  (∀ α ∈ xs, α > 0) →
  (∀ α ∈ xs, ∀ j, (G.isHermitian_adjMatrix ℝ).eigenvalues j < α⁻¹) →
  (∀ α ∈ xs, ((1 - α • G.adjMatrix ℝ)⁻¹) u u =
    ((1 - α • G.adjMatrix ℝ)⁻¹) v v) →
  ∃ ys : List ℝ, ys.length = xs.length ∧ ys.Pairwise (· < ·) ∧
    ∀ t ∈ ys, 0 < t ∧ (NormedSpace.exp (t • G.adjMatrix ℝ)) u u =
      (NormedSpace.exp (t • G.adjMatrix ℝ)) v v
 := @GraphClocks.graph_centrality_comparison

#print axioms GraphClocks.graph_centrality_comparison

example : Fintype.card AlgebraicCentrality.Vertex = 80 := @AlgebraicCentrality.graphSize
#print axioms AlgebraicCentrality.graphSize

example : ∀ v w : AlgebraicCentrality.Vertex, AlgebraicCentrality.adjacency v w = 0 ∨ AlgebraicCentrality.adjacency v w = 1 := @AlgebraicCentrality.zeroOne
#print axioms AlgebraicCentrality.zeroOne

example : ∀ v : AlgebraicCentrality.Vertex, AlgebraicCentrality.adjacency v v = 0 := @AlgebraicCentrality.loopless
#print axioms AlgebraicCentrality.loopless

example : ∃ z : AlgebraicCentrality.Vertex → ℝ, AlgebraicCentrality.adjacency.mulVec (AlgebraicCentrality.adjacency.mulVec z) = 0 ∧ AlgebraicCentrality.adjacency.mulVec z ≠ 0 := @AlgebraicCentrality.kernelChain
#print axioms AlgebraicCentrality.kernelChain

example : ∀ s : ℝ, (NormedSpace.exp (HSMul.hSMul s AlgebraicCentrality.adjacency)) AlgebraicCentrality.firstVertex AlgebraicCentrality.firstVertex - (NormedSpace.exp (HSMul.hSMul s AlgebraicCentrality.adjacency)) AlgebraicCentrality.secondVertex AlgebraicCentrality.secondVertex = 2*s^2*(1-s) := @AlgebraicCentrality.allTimes
#print axioms AlgebraicCentrality.allTimes

example : ¬ (∀ B : Matrix AlgebraicCentrality.Vertex AlgebraicCentrality.Vertex ℝ, (∀ v w, B v w = 0 ∨ B v w = 1) → (∀ v, B v v = 0) → (∃ z : AlgebraicCentrality.Vertex → ℝ, B.mulVec (B.mulVec z) = 0 ∧ B.mulVec z ≠ 0) → ∀ x y, (NormedSpace.exp B) x x = (NormedSpace.exp B) y y → ∀ n : ℕ, (B^n) x x = (B^n) y y) := @AlgebraicCentrality.directedClaimFails
#print axioms AlgebraicCentrality.directedClaimFails

example : ∀ [Fintype KautzThree.State] [DecidableEq KautzThree.State] (n : ℕ) (u v : KautzThree.State), (KautzThree.adjacency^n) u v = KautzThree.walks n u v := @KautzThree.powers_count
#print axioms KautzThree.powers_count

example : ∀ [Fintype KautzThree.State] [DecidableEq KautzThree.State] (t : ℝ), (NormedSpace.exp (HSMul.hSMul t KautzThree.realAdj)) KautzThree.x KautzThree.x - (NormedSpace.exp (HSMul.hSMul t KautzThree.realAdj)) KautzThree.y KautzThree.y = t^3*(t-4)/24 := @KautzThree.actual_exponential_difference
#print axioms KautzThree.actual_exponential_difference

example : ∀ [Fintype KautzThree.State] [DecidableEq KautzThree.State], (NormedSpace.exp (HSMul.hSMul (4:ℝ) KautzThree.realAdj)) KautzThree.x KautzThree.x = (NormedSpace.exp (HSMul.hSMul (4:ℝ) KautzThree.realAdj)) KautzThree.y KautzThree.y ∧ (KautzThree.realAdj^3) KautzThree.x KautzThree.x ≠ (KautzThree.realAdj^3) KautzThree.y KautzThree.y := @KautzThree.actual_collision_at_four
#print axioms KautzThree.actual_collision_at_four

open scoped Pointwise
universe u

example : ∀ {G : Type u} [Group G] [DecidableEq G] (A : Finset G) (n r : ℕ),
    2 * ((insert 1 A)^n).card ≤ (((insert 1 A) ∪ (insert 1 A)⁻¹)^r).card →
    ((insert 1 A)^n).card ≤ 2*r*(((insert 1 A)^(n+1)).card - ((insert 1 A)^n).card) := @DirectedBall.boundary
example : ∀ {G : Type u} [Group G] [DecidableEq G] (A : Finset G) (N r : ℕ), 0 < r →
    min ((((insert 1 A) ∪ (insert 1 A)⁻¹)^r).card / 2 : ℚ) ((1+1/(2*(r:ℚ)))^N) ≤
    ((insert 1 A)^N).card := @DirectedBall.two_scale
example : ∀ {G : Type u} [Group G] [DecidableEq G] (A : Finset G) (r k : ℕ), 0 < r →
    2^(k+1) ≤ (((insert 1 A) ∪ (insert 1 A)⁻¹)^r).card →
    2^k ≤ ((insert 1 A)^(2*r*k)).card := @DirectedBall.finite_exponent_transfer
example : ∀ {G : Type u} [Group G] [DecidableEq G] (A : Finset G) (C : ℕ), 0 < C →
    (∀ j : ℕ, 2^j ≤ (((insert 1 A) ∪ (insert 1 A)⁻¹)^(C*j)).card) →
    ∀ k : ℕ, 2^k ≤ ((insert 1 A)^(2*(C*(k+1))*k)).card := @DirectedBall.exponential_to_square_root

#print axioms DirectedBall.boundary
#print axioms DirectedBall.two_scale
#print axioms DirectedBall.finite_exponent_transfer
#print axioms DirectedBall.exponential_to_square_root

example : ∃ z : AlgebraicCentrality.Vertex → ℂ,
    (AlgebraicCentrality.adjacency.map Complex.ofRealHom).mulVec
      ((AlgebraicCentrality.adjacency.map Complex.ofRealHom).mulVec z) = 0 ∧
    (AlgebraicCentrality.adjacency.map Complex.ofRealHom).mulVec z ≠ 0 :=
  AlgebraicCentrality.complexKernelChain
#print axioms AlgebraicCentrality.complexKernelChain

example : ∀ (S R : Matrix AlgebraicCentrality.Vertex AlgebraicCentrality.Vertex ℂ)
    (eigenvalues : AlgebraicCentrality.Vertex → ℂ), S * R = 1 → R * S = 1 →
    AlgebraicCentrality.adjacency.map Complex.ofRealHom ≠ S * Matrix.diagonal eigenvalues * R :=
  AlgebraicCentrality.noComplexDiagonalization
#print axioms AlgebraicCentrality.noComplexDiagonalization

example :
   (NormedSpace.exp AlgebraicCentrality.adjacency)
      AlgebraicCentrality.firstVertex AlgebraicCentrality.firstVertex =
   (NormedSpace.exp AlgebraicCentrality.adjacency)
      AlgebraicCentrality.secondVertex AlgebraicCentrality.secondVertex ∧
   (AlgebraicCentrality.adjacency ^ 2) AlgebraicCentrality.firstVertex AlgebraicCentrality.firstVertex ≠
   (AlgebraicCentrality.adjacency ^ 2) AlgebraicCentrality.secondVertex AlgebraicCentrality.secondVertex :=
  AlgebraicCentrality.conjectureCounterexample
#print axioms AlgebraicCentrality.conjectureCounterexample

open Lean Elab Command in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let targets := [``ResolventHeat.resolvent_zeros_force_heat,
    ``ResolventHeat.resolvent_derivatives_force_heat,
    ``GraphClocks.matrix_zeros_force_crossings,
    ``GraphClocks.matrix_zeros_force_distinct_zeros,
    ``GraphClocks.graph_centrality_comparison,
    ``AlgebraicCentrality.graphSize,
    ``AlgebraicCentrality.zeroOne,
    ``AlgebraicCentrality.loopless,
    ``AlgebraicCentrality.kernelChain,
    ``AlgebraicCentrality.allTimes,
    ``AlgebraicCentrality.directedClaimFails,
    ``KautzThree.powers_count,
    ``KautzThree.actual_exponential_difference,
    ``KautzThree.actual_collision_at_four,
    ``DirectedBall.boundary,
    ``DirectedBall.two_scale,
    ``DirectedBall.finite_exponent_transfer,
    ``DirectedBall.exponential_to_square_root,
    ``AlgebraicCentrality.complexKernelChain,
    ``AlgebraicCentrality.noComplexDiagonalization,
    ``AlgebraicCentrality.conjectureCounterexample]
  for name in targets do
    let axioms ← Lean.collectAxioms name
    unless axioms.all (fun ax => allowed.contains ax) do
      throwError "Unexpected axiom in {name}: {axioms}"
    logInfo m!"MATCHED {name} | axioms {axioms}"
