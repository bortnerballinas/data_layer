module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

/-!
# Infinite subgraph-centrality interlacings on a positively weighted digraph

The two components are weighted four-cycles. Their respective forward and
backward weights are (3,1) and (4,0). Zero represents a missing arc. The
Fourier transform simultaneously diagonalizes their circulant matrices.
For the original real matrix exponential the centrality difference is
(cos(2t) - cos(4t)) / 2. This gives a negative answer to Problem 3 of
Deniskin and Benzi, *New results and open problems on subgraph centrality*.
-/

public section

namespace DirectedClocks
open Matrix Complex
open scoped BigOperators
set_option maxHeartbeats 4000000

abbrev Mat := Matrix (Fin 4) (Fin 4) ℂ
noncomputable def F : Mat := !![1,1,1,1; 1,I,-1,-I; 1,-1,1,-1; 1,-I,-1,I]
noncomputable def H : Mat := !![1,1,1,1; 1,-I,-1,I; 1,-1,1,-1; 1,I,-1,-I]
noncomputable def G : Mat := ((1/4:ℂ) • H)
private theorem inv_right : F * G = 1 := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    norm_num [F, G, H, Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply, Complex.I_mul_I] <;> ring_nf <;> norm_num [Complex.I_sq]
private theorem inv_left : G * F = 1 := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    norm_num [F, G, H, Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply, Complex.I_mul_I] <;> ring_nf <;> norm_num [Complex.I_sq]
noncomputable def U : Matˣ := ⟨F, G, inv_right, inv_left⟩
noncomputable def block (b : ℂ) : Mat :=
  !![0,2+b,0,2-b; 2-b,0,2+b,0; 0,2-b,0,2+b; 2+b,0,2-b,0]
noncomputable def eigenvalues (b : ℂ) : Fin 4 → ℂ := ![4,2*b*I,-4,-2*b*I]
private theorem decomp (b : ℂ) : block b = F * diagonal (eigenvalues b) * G := by
  ext i j : 1
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal]
  fin_cases i <;> fin_cases j <;>
    norm_num [block, F, G, H, Matrix.mul_apply, Fin.sum_univ_four, Matrix.diagonal_apply,
      Complex.I_mul_I, eigenvalues] <;> ring_nf <;> norm_num [Complex.I_sq, pow_succ] <;> ring
noncomputable def blocks : Fin 2 → Mat := ![block 1, block 2]
abbrev Vertex := Fin 4 × Fin 2
noncomputable def adjacency : Matrix Vertex Vertex ℂ := blockDiagonal blocks
noncomputable def heat (t : ℝ) (a : Fin 2) : ℂ :=
  NormedSpace.exp ((t:ℂ) • adjacency) (0,a) (0,a)

private theorem first (b z : ℂ) :
    NormedSpace.exp (z • block b) 0 0 =
    (Complex.exp (z*4) + Complex.exp (z*(2*b*I)) + Complex.exp (z*(-4)) +
      Complex.exp (z*(-2*b*I))) / 4 := by
  have hh : z • block b = F * diagonal (fun i => z * eigenvalues b i) * G := by
    rw [decomp, ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul]
    rfl
  rw [hh]
  have he := Matrix.exp_units_conj U (diagonal (fun i => z * eigenvalues b i))
  change NormedSpace.exp (F * _ * G) = F * _ * G at he
  rw [he, Matrix.exp_diagonal, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Pi.exp_def]
  norm_num [F, G, H, Fin.sum_univ_four, eigenvalues, ← Complex.exp_eq_exp_ℂ]
  ring

open scoped Matrix.Norms.Operator in
theorem gap (t : ℝ) : heat t 0 - heat t 1 =
    ((Real.cos (2*t) - Real.cos (4*t))/2 : ℝ) := by
  unfold heat adjacency
  rw [← Matrix.blockDiagonal_smul, Matrix.exp_blockDiagonal]
  simp only [Matrix.blockDiagonal_apply_eq]
  erw [Pi.exp_def (𝔸 := fun _ : Fin 2 => Mat) ((t:ℂ) • blocks)]
  change NormedSpace.exp ((t:ℂ) • block 1) 0 0 - NormedSpace.exp ((t:ℂ) • block 2) 0 0 = _
  rw [first, first]
  simp only [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_cos, Complex.ofReal_mul,
    Complex.ofReal_ofNat, Complex.cos]
  ring_nf

noncomputable def weights : Matrix Vertex Vertex ℕ :=
  blockDiagonal ![
      !![0,3,0,1; 1,0,3,0; 0,1,0,3; 3,0,1,0],
      !![0,4,0,0; 0,0,4,0; 0,0,0,4; 4,0,0,0]]
theorem natural_weights : ∀ i j, adjacency i j = (weights i j : ℂ) := by
  rintro ⟨i,k⟩ ⟨j,l⟩
  fin_cases k <;> fin_cases l <;> fin_cases i <;> fin_cases j <;>
    norm_num [weights, adjacency, blocks, block, Matrix.blockDiagonal_apply]

noncomputable def graph : Matrix Vertex Vertex ℝ := weights.map Nat.cast
noncomputable def temperature (t : ℝ) (a : Fin 2) : ℝ :=
  NormedSpace.exp (t • graph) (0,a) (0,a)

open scoped Matrix.Norms.Operator in
theorem real_readout (t : ℝ) (a : Fin 2) : (temperature t a : ℂ) = heat t a := by
  let f : Matrix Vertex Vertex ℝ →+* Matrix Vertex Vertex ℂ := Complex.ofRealHom.mapMatrix
  have hf : Continuous f := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    exact Complex.continuous_ofReal.comp
      ((continuous_apply j).comp (continuous_apply i))
  have ha : f (t • graph) = (t:ℂ) • adjacency := by
    ext i j : 1
    change ((t * (weights i j : ℝ) : ℝ) : ℂ) = (t:ℂ) * adjacency i j
    rw [natural_weights]
    push_cast
    rfl
  have h := NormedSpace.map_exp f hf (t • graph)
  rw [ha] at h
  exact congrArg (fun B : Matrix Vertex Vertex ℂ => B (0,a) (0,a)) h

theorem real_gap (t : ℝ) : temperature t 0 - temperature t 1 =
    (Real.cos (2*t) - Real.cos (4*t))/2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sub, real_readout, real_readout, gap]

private theorem periodic_gap (k : ℕ) (t : ℝ) :
    temperature (t+k*Real.pi) 0 - temperature (t+k*Real.pi) 1 =
      (Real.cos (2*t) - Real.cos (4*t))/2 := by
  rw [real_gap]
  rw [show 2*(t+k*Real.pi) = 2*t+k*(2*Real.pi) by ring]
  rw [show 4*(t+k*Real.pi) = 4*t+(2*k : ℕ)*(2*Real.pi) by push_cast; ring]
  rw [Real.cos_add_nat_mul_two_pi, Real.cos_add_nat_mul_two_pi]

/-- Two non-cospectral vertices have infinitely many positive equality times.
Their order also reverses strictly on infinitely many successive intervals. -/
theorem counterexample :
    (∀ i, graph i i = 0) ∧
    (∀ i j, 0 ≤ graph i j) ∧
    (∃ n : ℕ, (graph ^ n) ((0,0):Vertex) (0,0) ≠ (graph^n) ((0,1):Vertex) (0,1)) ∧
    Set.Infinite {t : ℝ | 0 < t ∧ temperature t 0 = temperature t 1} ∧
    (∀ k : ℕ, temperature (Real.pi/4+k*Real.pi) 1 < temperature (Real.pi/4+k*Real.pi) 0 ∧
      temperature (Real.pi/2+k*Real.pi) 0 < temperature (Real.pi/2+k*Real.pi) 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨i,k⟩
    fin_cases k <;> fin_cases i <;> norm_num [graph,weights,Matrix.blockDiagonal_apply]
  · intro i j
    change 0 ≤ (weights i j : ℝ)
    positivity
  · refine ⟨2, ?_⟩
    norm_num [pow_two,graph,weights,Matrix.mul_apply,← Finset.univ_product_univ,Finset.sum_product,
      Fin.sum_univ_four,Fin.sum_univ_two,Matrix.blockDiagonal_apply]
  · let f (n : ℕ) : ℝ := (n+1:ℕ)*Real.pi
    apply (Set.infinite_range_of_injective (f := f) ?_).mono
    · rintro _ ⟨n,rfl⟩
      constructor
      · dsimp [f]
        positivity
      · have h := periodic_gap (n+1) 0
        simp [f] at h ⊢
        linarith
    · intro m n h
      have hn : (↑(m+1) : ℝ) = ↑(n+1) :=
        mul_right_cancel₀ Real.pi_ne_zero h
      exact Nat.succ.inj (Nat.cast_injective hn)
  · intro k
    have h₁ := periodic_gap k (Real.pi/4)
    have h₂ := periodic_gap k (Real.pi/2)
    rw [show 2*(Real.pi/4) = Real.pi/2 by ring, show 4*(Real.pi/4) = Real.pi by ring,
      Real.cos_pi_div_two, Real.cos_pi] at h₁
    rw [show 2*(Real.pi/2) = Real.pi by ring, show 4*(Real.pi/2) = 2*Real.pi by ring,
      Real.cos_pi, Real.cos_two_pi] at h₂
    constructor <;> linarith

end DirectedClocks
