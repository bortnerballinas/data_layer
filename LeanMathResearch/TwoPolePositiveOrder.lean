module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.Tactic

@[expose] public section
namespace ReleaseProofs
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

theorem two_pole_positive_order
    {m n h : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (v : Matrix (Fin n) (Fin 1) ℝ) (O : Matrix (Fin 1) (Fin n) ℝ) (mu lam : ℝ)
    (hO : ∀ i j, O i j = 1)
    (hv : ∀ i j, 0 ≤ v i j) (hvs : ∑ i, v i 0 = 1)
    (hcols : ∀ j, ∑ i, M i j = 1)
    (hmu : 0 < mu) (hmu1 : mu < 1) (hlam : 0 < lam) (hlam1 : lam < 1) :
    (∃ A : Matrix (Fin h) (Fin h) ℝ, ∃ B : Matrix (Fin h) (Fin n) ℝ,
        ∃ C : Matrix (Fin m) (Fin h) ℝ,
        (∀ i j, 0 ≤ A i j) ∧ (∀ i j, 0 ≤ B i j) ∧
        (∀ i j, 0 ≤ C i j) ∧
        ∀ t : ℕ, C*A^t*B = ((1-mu)*mu^t) • (M*v*O + lam^t • (M-M*v*O))) ↔
    (∃ U : Matrix (Fin m) (Fin h) ℝ, ∃ V : Matrix (Fin h) (Fin n) ℝ,
        (∀ i j, 0 ≤ U i j) ∧ (∀ i j, 0 ≤ V i j) ∧ U*V=M) := by
  constructor
  · rintro ⟨A,B,C,hA,hB,hC,hH⟩
    have hp : 0 < 1-mu := by linarith
    have h0 : C*B = (1-mu) • M := by
      simpa using hH 0
    refine ⟨(1/(1-mu)) • C,B,?_,hB,?_⟩
    · intro i j
      exact mul_nonneg (by positivity) (hC i j)
    · rw [Matrix.smul_mul,h0,smul_smul]
      have h : 1/(1-mu)*(1-mu)=1 := by field_simp
      rw [h,one_smul]
  · rintro ⟨U,V,hU,hV,hUV⟩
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
    have hZnn : ∀ i j, 0 ≤ Z i j := by
      intro i j
      change 0 ≤ ((V*v)*(J*U)) i j
      rw [Matrix.mul_apply]
      apply Finset.sum_nonneg
      intro l hl
      apply mul_nonneg
      · rw [Matrix.mul_apply]
        exact Finset.sum_nonneg (fun a _ => mul_nonneg (hV i a) (hv a l))
      · rw [Matrix.mul_apply]
        exact Finset.sum_nonneg (fun a _ => mul_nonneg (by simp [J]) (hU a j))
    have hKnn : ∀ i j, 0 ≤ K i j := by
      intro i j
      change 0 ≤ lam*(1:Matrix (Fin h) (Fin h) ℝ) i j + (1-lam)*Z i j
      apply add_nonneg
      · apply mul_nonneg hlam.le
        by_cases hij : i=j <;> simp [Matrix.one_apply,hij]
      · exact mul_nonneg (by linarith) (hZnn i j)
    refine ⟨mu • K,V,(1-mu) • U,?_,hV,?_,?_⟩
    · intro i j
      exact mul_nonneg hmu.le (hKnn i j)
    · intro i j
      exact mul_nonneg (by linarith) (hU i j)
    · intro t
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
end ReleaseProofs