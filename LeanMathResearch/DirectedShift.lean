module

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Tactic
@[expose] public section

open scoped Matrix.Norms.Operator

set_option maxHeartbeats 1000000

namespace AlgebraicCentrality

abbrev Word := Prod Bool (Prod Bool (Prod Bool Bool))
abbrev Vertex := Prod Word (Fin 5)

def nextBit (x : Word) (b : Bool) : Word := (x.2.1, x.2.2.1, x.2.2.2, b)

def Shift : Matrix Word Word ℝ := fun x y =>
  (if y = nextBit x false then 1 else 0) + (if y = nextBit x true then 1 else 0)

def Five : Matrix (Fin 5) (Fin 5) ℝ := fun i j => if i = j then 0 else 1

def adjacency : Matrix Vertex Vertex ℝ := Matrix.kroneckerMap (fun a b : ℝ => a * b) Shift Five

def firstVertex : Vertex := ((false,true,false,true),0)
def secondVertex : Vertex := ((false,false,true,false),0)

private theorem shift_mul (M : Matrix Word Word ℝ) (x y : Word) :
    (Shift * M) x y = M (nextBit x false) y + M (nextBit x true) y := by
  simp [Matrix.mul_apply, Shift, add_mul, ite_mul, Finset.sum_add_distrib]

private theorem bit_step (n : ℕ) (x y : Word) :
    (Shift^(n+1)) x y = (Shift^n) (nextBit x false) y + (Shift^n) (nextBit x true) y := by
  rw [pow_succ', shift_mul]

private theorem bit_four (x y : Word) : (Shift^4) x y = 1 := by
  rw [bit_step 3]
  simp_rw [bit_step 2, bit_step 1, bit_step 0]
  obtain ⟨a,b,c,d⟩ := y
  cases a <;> cases b <;> cases c <;> cases d <;> norm_num [Matrix.one_apply, nextBit]

private theorem bit_tail (k : ℕ) (x y : Word) : (Shift^(k+4)) x y = 2^k := by
  induction k generalizing x with
  | zero => simpa using bit_four x y
  | succ k ih =>
    have he : k+1+4 = (k+4)+1 := by omega
    rw [he, bit_step, ih, ih, pow_succ]
    ring

private theorem product_power (k : ℕ) :
    adjacency^k = Matrix.kroneckerMap (fun a b : ℝ => a * b) (Shift^k) (Five^k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, adjacency, ← Matrix.mul_kronecker_mul, ← pow_succ, ← pow_succ]

private theorem two_five : (Five^2) 0 0 = 4 := by
  norm_num [pow_two, Matrix.mul_apply, Five, Fin.sum_univ_succ]

private theorem three_five : (Five^3) 0 0 = 12 := by
  have he : (3:ℕ) = 2+1 := rfl
  norm_num [he, pow_succ, Matrix.mul_apply, Five, Fin.sum_univ_succ]

/-- Exact diagonal difference for every walk length on the actual 80-vertex adjacency. -/
theorem diagonalDifference (k : ℕ) :
    (adjacency^k) firstVertex firstVertex - (adjacency^k) secondVertex secondVertex =
      if k = 2 then 4 else if k = 3 then -12 else 0 := by
  rw [product_power]
  simp only [firstVertex, secondVertex, Matrix.kronecker_apply]
  by_cases hk : 4 ≤ k
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk
    have h₂ : t + 4 ≠ 2 := by omega
    have h₃ : t + 4 ≠ 3 := by omega
    simp [Nat.add_comm 4 t, h₂, h₃, bit_tail]
  · interval_cases k
    · norm_num [Matrix.one_apply]
    · norm_num [Shift, nextBit, Five]
    · rw [bit_step 1, bit_step 1, two_five]
      norm_num [Shift, nextBit]
    · rw [bit_step 2, bit_step 2, three_five]
      simp_rw [bit_step 1]
      norm_num [Shift, nextBit]


theorem graphSize : Fintype.card Vertex = 80 := by decide

theorem zeroOne (v w : Vertex) : adjacency v w = 0 ∨ adjacency v w = 1 := by
  obtain ⟨x,i⟩ := v
  obtain ⟨y,j⟩ := w
  change Shift x y * Five i j = 0 ∨ Shift x y * Five i j = 1
  have hne : nextBit x false ≠ nextBit x true := by simp [nextBit]
  by_cases h0 : y = nextBit x false
  · subst y
    by_cases h : i = j <;> simp [Shift, Five, h, hne]
  · by_cases h1 : y = nextBit x true <;> by_cases h : i = j <;> simp [Shift, Five, h, h0, h1, Ne.symm hne]

theorem loopless (v : Vertex) : adjacency v v = 0 := by
  obtain ⟨x,i⟩ := v
  change Shift x x * Five i i = 0
  simp [Five]

private theorem fiveSum (i : Fin 5) : ∑ j, Five i j = 4 := by
  fin_cases i <;> norm_num [Five, Fin.sum_univ_succ]

private theorem sumShift (x : Word) (f : Word → ℝ) :
    (∑ y, Shift x y * f y) = f (nextBit x false) + f (nextBit x true) := by
  simp [Shift, add_mul, ite_mul, Finset.sum_add_distrib]

private theorem action (f : Word → ℝ) (x : Word) (i : Fin 5) :
    adjacency.mulVec (fun v => f v.1) (x,i) =
      4 * (f (nextBit x false) + f (nextBit x true)) := by
  change (∑ v : Vertex, adjacency (x,i) v * f v.1) = _
  rw [Fintype.sum_prod_type]
  simp only [adjacency, Matrix.kronecker_apply]
  calc
    _ = ∑ y : Word, (Shift x y * f y) * ∑ j : Fin 5, Five i j := by
      apply Finset.sum_congr rfl
      intro y hy
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    _ = _ := by rw [fiveSum, ← Finset.sum_mul, sumShift]; ring

private def signBit (b : Bool) : ℝ := if b = true then 1 else -1

/-- A nonzero vector in the image killed by the actual adjacency, witnessing a
nontrivial Jordan block at zero even after complexification. -/
theorem kernelChain : ∃ z : Vertex → ℝ,
    adjacency.mulVec (adjacency.mulVec z) = 0 ∧ adjacency.mulVec z ≠ 0 := by
  let f : Word → ℝ := fun w => signBit w.2.2.1
  let g : Word → ℝ := fun w => 8 * signBit w.2.2.2
  have first : adjacency.mulVec (fun v => f v.1) = fun v => g v.1 := by
    funext v
    obtain ⟨x,i⟩ := v
    rw [action]
    dsimp [f,g,nextBit]
    ring
  refine ⟨fun v => f v.1, ?_, ?_⟩
  · rw [first]
    funext v
    obtain ⟨x,i⟩ := v
    rw [action]
    norm_num [g,nextBit,signBit]
  · rw [first]
    intro hz
    have h := congrFun hz firstVertex
    norm_num [g,firstVertex,signBit] at h

end AlgebraicCentrality



namespace DirectedCentrality



theorem centrality_difference {V : Type} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (i j : V) (t : ℝ)
    (h2 : (A^2) i i - (A^2) j j = 4)
    (h3 : (A^3) i i - (A^3) j j = -12)
    (hother : ∀ k : ℕ, k ≠ 2 → k ≠ 3 → (A^k) i i = (A^k) j j) :
    (NormedSpace.exp (t • A)) i i - (NormedSpace.exp (t • A)) j j = 2*t^2*(1-t) := by
  have hm : HasSum (fun n : ℕ => (n.factorial : ℝ)⁻¹ • (t • A)^n) (NormedSpace.exp (t • A)) :=
    NormedSpace.exp_series_hasSum_exp' (t • A)
  have hd (v : V) : HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹ * (t^n * (A^n) v v)))
      ((NormedSpace.exp (t • A)) v v) := by
    have hval := Pi.hasSum.mp hm.matrix_diag v
    simpa only [smul_pow, Matrix.diag_apply, Matrix.smul_apply, smul_eq_mul] using hval
  have hdelta := (hd i).sub (hd j)
  have hs := (hasSum_ite_eq (2 : ℕ) (2*t^2)).add (hasSum_ite_eq (3 : ℕ) (-2*t^3))
  have hz : HasSum (fun n : ℕ =>
      (n.factorial : ℝ)⁻¹ * (t^n * (A^n) i i) - (n.factorial : ℝ)⁻¹ * (t^n * (A^n) j j)) (2*t^2*(1-t)) := by
    have hv : 2*t^2 + -2*t^3 = 2*t^2*(1-t) := by ring
    rw [← hv]
    apply hs.congr
    intro s
    apply Finset.sum_congr rfl
    intro k hk
    change (if k  = 2 then 2*t^2 else 0) + (if k  = 3 then -2*t^3 else 0) =
      (k.factorial : ℝ)⁻¹ * (t^k * (A^k) i i) - (k.factorial : ℝ)⁻¹ * (t^k * (A^k) j j)
    rw [← mul_sub, ← mul_sub]
    by_cases he : k = 2
    · subst k
      norm_num [h2, Nat.factorial]
      ring
    · by_cases hf : k = 3
      · subst k
        norm_num [h3, Nat.factorial]
        ring
      · simp [he, hf, hother k he hf]
  exact hdelta.unique hz

end DirectedCentrality

namespace AlgebraicCentrality


/-- The actual matrix exponential on the explicitly defined 80-state graph, for every real time. -/
theorem allTimes (t : ℝ) :
    (NormedSpace.exp (t • adjacency)) firstVertex firstVertex -
    (NormedSpace.exp (t • adjacency)) secondVertex secondVertex = 2*t^2*(1-t) := by
  apply DirectedCentrality.centrality_difference
  · simpa using diagonalDifference 2
  · simpa using diagonalDifference 3
  · intro k htwo hthree
    exact sub_eq_zero.mp (by simpa [htwo,hthree] using diagonalDifference k)

/-- At the ordinary inverse temperature one the vertices agree, despite different second moments. -/
theorem conjectureCounterexample :
    (NormedSpace.exp adjacency) firstVertex firstVertex =
      (NormedSpace.exp adjacency) secondVertex secondVertex ∧
    (adjacency^2) firstVertex firstVertex ≠ (adjacency^2) secondVertex secondVertex := by
  constructor
  · apply sub_eq_zero.mp
    simpa using allTimes 1
  · have h : (adjacency^2) firstVertex firstVertex - (adjacency^2) secondVertex secondVertex = 4 := by
      simpa using diagonalDifference 2
    linarith
/-- The universal implication for 0–1 loopless matrices with a nontrivial Jordan chain at zero fails already at time one. -/
theorem directedClaimFails :
    ¬ (∀ A : Matrix Vertex Vertex ℝ,
      (∀ v w, A v w = 0 ∨ A v w = 1) → (∀ v, A v v = 0) →
      (∃ z : Vertex → ℝ, A.mulVec (A.mulVec z) = 0 ∧ A.mulVec z ≠ 0) →
      ∀ i j, (NormedSpace.exp A) i i = (NormedSpace.exp A) j j →
      ∀ k : ℕ, (A^k) i i = (A^k) j j) := by
  intro claim
  exact conjectureCounterexample.2
    (claim adjacency zeroOne loopless kernelChain firstVertex secondVertex conjectureCounterexample.1 2)
end AlgebraicCentrality
