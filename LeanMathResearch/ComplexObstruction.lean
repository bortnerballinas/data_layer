module

public import LeanMathResearch.DirectedShift
import all LeanMathResearch.DirectedShift
public import Mathlib.Analysis.Complex.Basic

public section

open Matrix

namespace AlgebraicCentrality

/-- The zero Jordan chain persists on extension of scalars to the complex numbers. -/
theorem complexKernelChain :
    ∃ z : Vertex → ℂ,
      (adjacency.map Complex.ofRealHom).mulVec ((adjacency.map Complex.ofRealHom).mulVec z) = 0 ∧
      (adjacency.map Complex.ofRealHom).mulVec z ≠ 0 := by
  obtain ⟨v, hzero, hne⟩ := kernelChain
  have castVec (w : Vertex → ℝ) :
      (adjacency.map Complex.ofRealHom).mulVec (fun i => (w i : ℂ)) =
        fun i => ((adjacency.mulVec w) i : ℂ) := by
    funext i
    exact (Complex.ofRealHom.map_mulVec adjacency w i).symm
  refine ⟨fun i => (v i : ℂ), ?_, ?_⟩
  · rw [castVec,castVec,hzero]
    funext i
    simp
  · rw [castVec]
    intro h
    apply hne
    funext i
    have e := congrFun h i
    change ((adjacency.mulVec v) i : ℂ) = 0 at e
    change (adjacency.mulVec v) i = 0
    exact_mod_cast e

/-- The concrete adjacency matrix has no diagonalization over the complex numbers. -/
theorem noComplexDiagonalization (P Q : Matrix Vertex Vertex ℂ)
    (d : Vertex → ℂ) (hPQ : P * Q = 1) (hQP : Q * P = 1) :
    adjacency.map Complex.ofRealHom ≠ P * diagonal d * Q := by
  let A := adjacency.map Complex.ofRealHom
  obtain ⟨z,hzero,hne⟩ := complexKernelChain
  intro h
  have commute (w : Vertex → ℂ) : Q.mulVec (A.mulVec w) = (diagonal d).mulVec (Q.mulVec w) := by
    dsimp [A]
    rw [h, mulVec_mulVec, mulVec_mulVec, ← mul_assoc, ← mul_assoc, hQP, one_mul]
  have hz : (diagonal d).mulVec ((diagonal d).mulVec (Q.mulVec z)) = 0 := by
    rw [← commute, ← commute, hzero, mulVec_zero]
  have hz' : (diagonal d).mulVec (Q.mulVec z) = 0 := by
    funext i
    have s := congrFun hz i
    simp only [mulVec_diagonal, Pi.zero_apply] at s ⊢
    rcases mul_eq_zero.mp s with e | e
    · simp [e]
    · exact e
  have hz'' : Q.mulVec (A.mulVec z) = 0 := (commute _).trans hz'
  have back := congrArg (fun w => P.mulVec w) hz''
  rw [mulVec_mulVec,hPQ,one_mulVec,mulVec_zero] at back
  exact hne back

end AlgebraicCentrality
