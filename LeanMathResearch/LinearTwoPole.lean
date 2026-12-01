module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.Tactic

@[expose] public section

/-! Volume XXII, section III. For the specified two-pole response, this file computes
the least dimension of a real linear realization over all natural times. -/
namespace LeanMathResearch.LinearTwoPole

/-- A basis of the column space gives a factorization of inner dimension exactly the rank. -/
theorem rank_factorization {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    ∃ U : Matrix (Fin m) (Fin M.rank) ℝ,
      ∃ V : Matrix (Fin M.rank) (Fin n) ℝ, U * V = M := by
  classical
  let W := Submodule.span ℝ (Set.range M.col)
  have dim : Module.finrank ℝ W = M.rank := M.rank_eq_finrank_span_cols.symm
  let b := Module.finBasisOfFinrankEq ℝ W dim
  let col : Fin n → W := fun j => ⟨M.col j, Submodule.subset_span ⟨j, rfl⟩⟩
  let U : Matrix (Fin m) (Fin M.rank) ℝ := fun i k => (b k).val i
  let V : Matrix (Fin M.rank) (Fin n) ℝ := fun k j => b.repr (col j) k
  refine ⟨U, V, ?_⟩
  ext i j
  let ev : LinearMap (RingHom.id ℝ) W ℝ := (LinearMap.proj i).comp W.subtype
  have hz := congrArg ev (b.sum_repr (col j))
  rw [Matrix.mul_apply]
  change (∑ k, ev (b k) * b.repr (col j) k) = ev (col j)
  simpa only [map_sum, map_smul, smul_eq_mul, mul_comm] using hz


/-- The elementary projection formula used in the archived nonnegative construction. -/
theorem projection_power {R : Type} [Ring R] [Algebra ℝ R]
    (Z : R) (hZ : Z*Z=Z) (lam : ℝ) (t : ℕ) :
    (lam • (1:R) + (1-lam) • Z)^t = Z + lam^t • (1-Z) := by
  let K : R := lam • (1:R) + (1-lam) • Z
  have hs : lam+(1-lam)=1 := by ring
  have hz : Z*K=Z := by
    simp only [K,mul_add,mul_smul_comm,mul_one,hZ,← add_smul]
    rw [hs,one_smul]
  have hI : (1-Z)*K=lam • (1-Z) := by
    simp only [K,mul_add,mul_smul_comm,mul_one,sub_mul,one_mul,hZ,sub_self,smul_zero,add_zero]
  change K^t = _
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ,ih,add_mul,smul_mul_assoc,hz,hI,smul_smul,pow_succ]

/-- The canonical transition recovers every time step from an arbitrary real factorization. -/
theorem time_response_from_factorization {m n h : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (v : Matrix (Fin n) (Fin 1) ℝ) (O : Matrix (Fin 1) (Fin n) ℝ) (mu lam : ℝ)
    (hO : ∀ i j, O i j = 1) (hvs : ∑ i, v i 0 = 1) (hcols : ∀ j, ∑ i, M i j = 1)
    (U : Matrix (Fin m) (Fin h) ℝ) (V : Matrix (Fin h) (Fin n) ℝ) (hUV : U*V=M) :
    ∃ A : Matrix (Fin h) (Fin h) ℝ, ∃ B : Matrix (Fin h) (Fin n) ℝ,
      ∃ C : Matrix (Fin m) (Fin h) ℝ, ∀ t : ℕ,
        C*A^t*B = ((1-mu)*mu^t) • (M*v*O + lam^t • (M-M*v*O)) := by
  let J : Matrix (Fin 1) (Fin m) ℝ := fun _ _ => 1
  have hJM : J*M=O := by
    ext i j
    rw [Matrix.mul_apply,hO]
    simpa only [J,one_mul] using hcols j
  have hOv : O*v=1 := by
    ext i j
    have hi : i=0 := Subsingleton.elim _ _
    have hj : j=0 := Subsingleton.elim _ _
    rw [hi,hj,Matrix.mul_apply,Matrix.one_apply]
    simp [hO,hvs]
  let Z : Matrix (Fin h) (Fin h) ℝ := (V*v)*(J*U)
  have hZ : Z*Z=Z := by
    calc
      _ = (V*v)*(((J*(U*V))*v))*(J*U) := by simp only [Z,Matrix.mul_assoc]
      _ = Z := by rw [hUV,hJM,hOv,Matrix.mul_one]
  have hS : U*Z*V=M*v*O := by
    calc
      _ = ((U*V)*v)*(J*(U*V)) := by simp only [Z,Matrix.mul_assoc]
      _ = _ := by rw [hUV,hJM]
  let K : Matrix (Fin h) (Fin h) ℝ := lam • (1:Matrix (Fin h) (Fin h) ℝ) + (1-lam) • Z
  refine ⟨mu • K,V,(1-mu) • U, ?_⟩
  intro t
  have hp : ∀ j : ℕ, (mu • K)^j=mu^j • K^j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ,ih,pow_succ,pow_succ]
      simp only [smul_mul_assoc,mul_smul_comm,smul_smul,mul_comm mu (mu^j)]
  rw [hp,Matrix.smul_mul,Matrix.mul_smul,smul_smul,Matrix.smul_mul]
  have hK : K^t = Z+lam^t • (1-Z) := projection_power Z hZ lam t
  rw [hK,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,hUV,hS]

/-- The rank is attainable, and the time-zero block bounds every realizing dimension below. -/
theorem ordinary_order {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (v : Matrix (Fin n) (Fin 1) ℝ) (O : Matrix (Fin 1) (Fin n) ℝ) (mu lam : ℝ)
    (hO : ∀ i j, O i j = 1) (_hM : ∀ i j, 0 ≤ M i j)
    (hcols : ∀ j, ∑ i, M i j = 1) (_hv : ∀ i j, 0 < v i j) (hvs : ∑ i, v i 0 = 1)
    (_hmu : 0 < mu) (hmu1 : mu < 1) (_hlam : 0 < lam) (_hlam1 : lam < 1) :
    IsLeast {h : ℕ | ∃ A : Matrix (Fin h) (Fin h) ℝ, ∃ B : Matrix (Fin h) (Fin n) ℝ,
        ∃ C : Matrix (Fin m) (Fin h) ℝ, ∀ t : ℕ,
          C*A^t*B = ((1-mu)*mu^t) • (M*v*O + lam^t • (M-M*v*O))} M.rank := by
  constructor
  · obtain ⟨U, V, hUV⟩ := rank_factorization M
    exact time_response_from_factorization M v O mu lam hO hvs hcols U V hUV
  · intro h hh
    obtain ⟨A, B, C, ht⟩ := hh
    have hzero : C*B = (1-mu) • M := by simpa using ht 0
    have hp : 0 < 1-mu := by linarith
    have hm : ((1/(1-mu)) • C)*B = M := by
      rw [Matrix.smul_mul,hzero,smul_smul]
      have hinv : 1/(1-mu)*(1-mu)=1 := by field_simp
      rw [hinv,one_smul]
    rw [← hm]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width _)

end LeanMathResearch.LinearTwoPole

#print axioms LeanMathResearch.LinearTwoPole.ordinary_order
