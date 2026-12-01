module

import all LeanMathResearch.DirectedClocks

open DirectedClocks

example : ∀ t : ℝ, NormedSpace.exp (t • graph) ((0,0) : Vertex) (0,0) -
    NormedSpace.exp (t • graph) ((0,1) : Vertex) (0,1) =
      (Real.cos (2*t) - Real.cos (4*t)) / 2 := real_gap

example :
  (∀ v, graph v v = 0) ∧ (∀ v w, 0 ≤ graph v w) ∧
  (∃ length : ℕ, (graph ^ length) ((0,0) : Vertex) (0,0) ≠
    (graph ^ length) ((0,1) : Vertex) (0,1)) ∧
  {β : ℝ | 0 < β ∧ NormedSpace.exp (β • graph) ((0,0) : Vertex) (0,0) =
    NormedSpace.exp (β • graph) ((0,1) : Vertex) (0,1)}.Infinite ∧
  (∀ j : ℕ,
    NormedSpace.exp ((Real.pi/4 + j*Real.pi) • graph) ((0,1) : Vertex) (0,1) <
      NormedSpace.exp ((Real.pi/4 + j*Real.pi) • graph) ((0,0) : Vertex) (0,0) ∧
    NormedSpace.exp ((Real.pi/2 + j*Real.pi) • graph) ((0,0) : Vertex) (0,0) <
      NormedSpace.exp ((Real.pi/2 + j*Real.pi) • graph) ((0,1) : Vertex) (0,1)) :=
  DirectedClocks.counterexample

#print axioms DirectedClocks.real_gap
#print axioms DirectedClocks.counterexample
