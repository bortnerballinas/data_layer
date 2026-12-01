module

public import LeanMathResearch.ResolventHeat
import all LeanMathResearch.ResolventHeat
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

public section

open Matrix Filter Set
open scoped Topology BigOperators

namespace GraphClocks

variable {m : ℕ}
abbrev Mat (m : ℕ) := Matrix (Fin m) (Fin m) ℝ

noncomputable def heatGap (A : Mat m) (u v : Fin m) (t : ℝ) : ℝ :=
  (NormedSpace.exp (t • A)) u u - (NormedSpace.exp (t • A)) v v

noncomputable def resolventGap (A : Mat m) (u v : Fin m) (x : ℝ) : ℝ :=
  ((x • (1 : Mat m) - A)⁻¹) u u - ((x • (1 : Mat m) - A)⁻¹) v v

variable {A : Mat m} (hA : A.IsHermitian)

noncomputable def basisConj : Mat m ≃⋆ₐ[ℝ] Mat m :=
  Unitary.conjStarAlgAut ℝ _ hA.eigenvectorUnitary

theorem spec : A = basisConj hA (diagonal hA.eigenvalues) := by
  simpa [basisConj, Function.comp_def] using hA.spectral_theorem

theorem exp_diag (t : ℝ) : NormedSpace.exp (t • A) =
    basisConj hA (diagonal (fun i => Real.exp (hA.eigenvalues i * t))) := by
  have harg : t • A = basisConj hA (diagonal (fun i => t * hA.eigenvalues i)) := by
    conv_lhs => rw [spec hA]
    rw [← map_smul, ← diagonal_smul]
    rfl
  rw [harg]
  dsimp only [basisConj, Unitary.conjStarAlgAut_apply]
  have hc := Matrix.exp_units_conj (Unitary.toUnits hA.eigenvectorUnitary)
    (diagonal (fun i => t * hA.eigenvalues i))
  convert hc using 1
  · rfl
  rw [Matrix.exp_diagonal, Pi.exp_def, ← Real.exp_eq_exp_ℝ]
  simp [mul_comm]

theorem inv_diag (x : ℝ) (hx : ∀ i, hA.eigenvalues i < x) :
    (x • (1 : Mat m) - A)⁻¹ =
    basisConj hA (diagonal (fun i => (x - hA.eigenvalues i)⁻¹)) := by
  have harg : x • (1 : Mat m) - A = basisConj hA (diagonal (fun i => x - hA.eigenvalues i)) := by
    conv_lhs => rw [spec hA]
    have hsc : x • (1 : Mat m) = basisConj hA (x • 1) := by simp
    rw [hsc, ← map_sub, ← diagonal_one, ← diagonal_smul, ← diagonal_sub]
    simp [Pi.smul_def, smul_eq_mul]
  apply Matrix.inv_eq_right_inv
  rw [harg, ← map_mul, diagonal_mul_diagonal]
  suffices hh : (fun i => (x - hA.eigenvalues i) * (x - hA.eigenvalues i)⁻¹) = 1 by
    rw [hh]
    change basisConj hA (diagonal fun _ => (1 : ℝ)) = 1
    rw [diagonal_one, map_one]
  funext i
  exact mul_inv_cancel₀ (sub_ne_zero.mpr (ne_of_gt (hx i)))

noncomputable def weights (u v : Fin m) (i : Fin m) : ℝ :=
  hA.eigenvectorUnitary u i ^ 2 - hA.eigenvectorUnitary v i ^ 2

theorem gap_spectral (f : Fin m → ℝ) (u v : Fin m) :
    (basisConj hA (diagonal f)) u u - (basisConj hA (diagonal f)) v v =
    ∑ i, weights hA u v i * f i := by
  dsimp only [basisConj, Unitary.conjStarAlgAut_apply]
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp [weights, Matrix.star_apply]
  ring

theorem heat_spectral (u v : Fin m) :
    heatGap A u v = ResolventHeat.heat hA.eigenvalues (weights hA u v) := by
  funext t
  unfold heatGap ResolventHeat.heat
  rw [exp_diag hA, gap_spectral]

theorem resolvent_spectral (u v : Fin m) (x : ℝ) (hx : ∀ i, hA.eigenvalues i < x) :
    resolventGap A u v x = ResolventHeat.resolvent hA.eigenvalues (weights hA u v) x := by
  unfold resolventGap ResolventHeat.resolvent
  rw [inv_diag hA x hx, gap_spectral]
  simp [div_eq_mul_inv]

/-- Confluent resolvent return-probability measurements on a real symmetric
matrix force alternating fixed-time diagonal exponential measurements. -/
theorem matrix_zeros_force_crossings (u v : Fin m) (nodes : List ℝ)
    (hn : ∃ t, 0 < t ∧ heatGap A u v t ≠ 0)
    (habove : ∀ s ∈ nodes, ∀ i, hA.eigenvalues i < s)
    (hz : ∀ x : ℝ, ∀ j : ℕ, j < nodes.count x →
      iteratedDeriv j (resolventGap A u v) x = 0) :
    ∃ e : ℝ, ResolventHeat.Alt (heatGap A u v) (nodes.length+1) 0 e := by
  rw [heat_spectral hA] at hn ⊢
  apply ResolventHeat.resolvent_derivatives_force_heat _ _ _ hn habove
  intro x j hj
  have hx := habove x (List.count_pos_iff.mp (by omega : 0 < nodes.count x))
  have near : ∀ᶠ y in 𝓝 x, ∀ i, hA.eigenvalues i < y :=
    Filter.eventually_all.mpr (fun i => Ioi_mem_nhds (hx i))
  have he : resolventGap A u v =ᶠ[𝓝 x] ResolventHeat.resolvent hA.eigenvalues (weights hA u v) := by
    filter_upwards [near] with y hy
    exact resolvent_spectral hA u v y hy
  rw [← he.iteratedDeriv_eq j]
  exact hz x j hj


theorem zeros_after (f : ℝ → ℝ) (hf : Continuous f) {n : ℕ} {a e : ℝ}
    (ha : e * f a < 0) (hs : ResolventHeat.Alt f n a e) :
    ∃ ts : List ℝ, ts.length = n ∧ ts.Pairwise (· < ·) ∧ ∀ z ∈ ts, a < z ∧ f z = 0 := by
  induction n generalizing a e with
  | zero => exact ⟨[], by simp⟩
  | succ n ih =>
    obtain ⟨b, hb, hx, hr⟩ := hs
    have hc : Continuous (fun t => e * f t) := continuous_const.mul hf
    obtain ⟨w, hw, h0⟩ := intermediate_value_Ioo hb.le hc.continuousOn ⟨ha, hx⟩
    have he : e ≠ 0 := by intro he; simp [he] at ha
    have hw0 : f w = 0 := (mul_eq_zero.mp h0).resolve_left he
    obtain ⟨ts, hn, hp, hts⟩ := ih (by simpa using hx : -e * f b < 0) hr
    refine ⟨w :: ts, by simp [hn], List.pairwise_cons.mpr ⟨?_,hp⟩, ?_⟩
    · intro z hz
      exact hw.2.trans (hts z hz).1
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact ⟨hw.1, hw0⟩
      · exact ⟨hb.trans (hts z hz).1, (hts z hz).2⟩

include hA in
theorem heatGap_continuous (u v : Fin m) : Continuous (heatGap A u v) := by
  rw [heat_spectral hA]
  unfold ResolventHeat.heat
  fun_prop

/-- Every list of resolvent roots, counted up to analytic multiplicity above the
spectrum, admits a strictly ordered equally long list of positive heat roots. -/
theorem matrix_zeros_force_distinct_zeros (u v : Fin m) (nodes : List ℝ)
    (hn : ∃ t, 0 < t ∧ heatGap A u v t ≠ 0)
    (habove : ∀ s ∈ nodes, ∀ i, hA.eigenvalues i < s)
    (hz : ∀ x : ℝ, ∀ j : ℕ, j < nodes.count x →
      iteratedDeriv j (resolventGap A u v) x = 0) :
    ∃ ts : List ℝ, ts.length = nodes.length ∧ ts.Pairwise (· < ·) ∧
      ∀ t ∈ ts, 0 < t ∧ heatGap A u v t = 0 := by
  obtain ⟨e, b, hb, he, hr⟩ := matrix_zeros_force_crossings hA u v nodes hn habove hz
  obtain ⟨ts, hl, hp, hr'⟩ := zeros_after _ (heatGap_continuous hA u v) (by simpa using he : -e * heatGap A u v b < 0) hr
  exact ⟨ts, hl, hp, fun t ht => ⟨hb.trans (hr' t ht).1, (hr' t ht).2⟩⟩

end GraphClocks

