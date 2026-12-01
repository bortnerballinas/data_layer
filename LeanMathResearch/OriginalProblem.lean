module

public import LeanMathResearch.GraphClocks
import all LeanMathResearch.GraphClocks
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.Algebra.Group.Pi.Units

public section

open Matrix
open scoped BigOperators

namespace GraphClocks

variable {n : ℕ} {A : Mat n}

noncomputable def centralityResolvent (A : Mat n) (p : Fin n) (α : ℝ) : ℝ :=
  ((1 - α • A)⁻¹) p p

theorem scaled_gap (hA : A.IsHermitian) (p q : Fin n) (α : ℝ) (ha : 0 < α)
    (hx : ∀ i, hA.eigenvalues i < α⁻¹) :
    centralityResolvent A p α - centralityResolvent A q α = α⁻¹ * resolventGap A p q α⁻¹ := by
  have harg : α⁻¹ • (1 : Mat n) - A = basisConj hA (diagonal (fun i => α⁻¹ - hA.eigenvalues i)) := by
    conv_lhs => rw [spec hA]
    have hsc : α⁻¹ • (1 : Mat n) = basisConj hA (α⁻¹ • 1) := by simp
    rw [hsc, ← map_sub, ← diagonal_one, ← diagonal_smul, ← diagonal_sub]
    simp [Pi.smul_def, smul_eq_mul]
  have hu : IsUnit (α⁻¹ • (1 : Mat n) - A).det := by
    apply (Matrix.isUnit_iff_isUnit_det _).mp
    rw [harg]
    apply IsUnit.map (basisConj hA)
    exact Matrix.isUnit_diagonal.mpr (Pi.isUnit_iff.mpr (fun i => isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (ne_of_gt (hx i)))))
  have heq : 1 - α • A = α • (α⁻¹ • (1 : Mat n) - A) := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
  let := invertibleOfNonzero ha.ne'
  unfold centralityResolvent resolventGap
  rw [heq, Matrix.inv_smul _ _ hu, invOf_eq_inv]
  simp [Matrix.smul_apply, smul_eq_mul, mul_sub]

theorem identically_zero_times (f : ℝ → ℝ) (h : ∀ t, 0 < t → f t = 0) (k : ℕ)
    (a : ℝ) (ha : 0 ≤ a) : ∃ ts : List ℝ, ts.length = k ∧ ts.Pairwise (· < ·) ∧
    ∀ t ∈ ts, a < t ∧ f t = 0 := by
  induction k generalizing a with
  | zero => exact ⟨[], by simp⟩
  | succ k ih =>
    obtain ⟨ts, hl, hp, hz⟩ := ih (a+1) (by linarith)
    refine ⟨(a+1)::ts, by simp [hl], List.pairwise_cons.mpr ⟨fun t ht => (hz t ht).1, hp⟩, ?_⟩
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact ⟨by linarith, h _ (by linarith)⟩
    · exact ⟨lt_trans (by linarith : a < a+1) (hz t ht).1, (hz t ht).2⟩

/-- Deniskin and Benzi's resolvent/exponential interlacing comparison on finite
simple undirected graphs, using the original positive alpha parametrization. -/
theorem graph_centrality_comparison (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (p q : Fin n) (parameters : List ℝ) (hd : parameters.Nodup)
    (hpos : ∀ α ∈ parameters, 0 < α)
    (hdom : ∀ α ∈ parameters, ∀ i, (G.isHermitian_adjMatrix ℝ).eigenvalues i < α⁻¹)
    (hz : ∀ α ∈ parameters, centralityResolvent (G.adjMatrix ℝ) p α = centralityResolvent (G.adjMatrix ℝ) q α) :
    ∃ ts : List ℝ, ts.length = parameters.length ∧ ts.Pairwise (· < ·) ∧
      ∀ t ∈ ts, 0 < t ∧ (NormedSpace.exp (t • G.adjMatrix ℝ)) p p =
        (NormedSpace.exp (t • G.adjMatrix ℝ)) q q := by
  let B := G.adjMatrix ℝ
  have hs := G.isHermitian_adjMatrix ℝ
  have hgoal : ∃ ts : List ℝ, ts.length = parameters.length ∧ ts.Pairwise (· < ·) ∧
      ∀ t ∈ ts, 0 < t ∧ heatGap B p q t = 0 := by
    by_cases hnon : ∃ t, 0 < t ∧ heatGap B p q t ≠ 0
    · let nodes := parameters.map (fun x => x⁻¹)
      have hnodes : nodes.Nodup := hd.map inv_injective
      have hr x (h : x ∈ nodes) : ∃ α ∈ parameters, α⁻¹ = x := List.mem_map.mp h
      have hbound x (h : x ∈ nodes) : ∀ i, hs.eigenvalues i < x := by
        obtain ⟨α, hα, rfl⟩ := hr x h
        exact hdom α hα
      have hzero x (j : ℕ) (hj : j < nodes.count x) : iteratedDeriv j (resolventGap B p q) x = 0 := by
        have hle := List.nodup_iff_count_le_one.mp hnodes x
        obtain rfl : j = 0 := by omega
        obtain ⟨α, hα, rfl⟩ := hr x (List.count_pos_iff.mp hj)
        rw [iteratedDeriv_zero]
        have hx := scaled_gap hs p q α (hpos α hα) (hdom α hα)
        rw [hz α hα, sub_self] at hx
        exact (mul_eq_zero.mp hx.symm).resolve_left (inv_ne_zero (hpos α hα).ne')
      simpa [nodes] using matrix_zeros_force_distinct_zeros hs p q nodes hnon hbound hzero
    · push Not at hnon
      exact identically_zero_times _ hnon _ 0 le_rfl
  obtain ⟨ts, hl, hp, ht⟩ := hgoal
  exact ⟨ts,hl,hp,fun t h => ⟨(ht t h).1, sub_eq_zero.mp (ht t h).2⟩⟩

end GraphClocks
