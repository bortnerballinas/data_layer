module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Tactic
@[expose] public section

open Matrix Unitary
open scoped BigOperators Matrix ComplexOrder

namespace R47SIC

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A zero diagonal at i kills both the ith row and the ith column. -/
theorem psd_zero_row_col {A : Matrix ι ι Complex} (hA : A.PosSemidef)
    {i : ι} (hi : A i i = 0) (j : ι) : A i j = 0 ∧ A j i = 0 := by
  have h0 : dotProduct (star (Pi.single i (1 : Complex))) (A.mulVec (Pi.single i 1)) = 0 := by
    simp [Pi.star_single, Matrix.col, hi]
  have hcol := hA.dotProduct_mulVec_zero_iff.mp h0
  rw [Matrix.mulVec_single_one] at hcol
  have hj : A j i = 0 := congrFun hcol j
  obtain hrow := hA.isHermitian.apply i j
  exact ⟨by simpa [hj] using hrow.symm, hj⟩

/-- If only the i-th diagonal can be nonzero, the whole matrix is its
trace times the standard one-coordinate projection. -/
theorem psd_single_diagonal {A : Matrix ι ι Complex} (hA : A.PosSemidef) (i : ι)
    (off : ∀ j, j ≠ i → A j j = 0) :
    A = A.trace • Matrix.diagonal (Pi.single i (1 : Complex)) := by
  have tr : A.trace = A i i := by
    exact Fintype.sum_eq_single i off
  ext j k
  by_cases hj : j = i
  · subst j
    by_cases hk : k = i
    · subst k
      simp [tr]
    · have hki := (psd_zero_row_col hA (off k hk) i).2
      simpa [Matrix.diagonal_apply, Ne.symm hk] using hki
  · have hjk := (psd_zero_row_col hA (off j hj) k).1
    simpa [Matrix.diagonal_apply, Pi.single_eq_of_ne hj, ite_self] using hjk

end R47SIC

namespace R47SIC
private theorem weights {I : Type*} [Fintype I] [DecidableEq I] (p q : I → Real)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (h1 : ∑ i, p i = 1)
    (hm : ∑ i, p i * q i = ∑ i, q i) (hpos : ∃ i, q i ≠ 0) :
    ∃ j, p j = 1 ∧ (∀ i, i ≠ j → p i = 0 ∧ q i = 0) := by
  have bound (i : I) : p i ≤ 1 := by
    rw [← h1]
    exact Finset.single_le_sum (fun k _ => hp k) (Finset.mem_univ i)
  have hz : ∑ i, (1 - p i) * q i = 0 := by
    simp only [sub_mul,one_mul,Finset.sum_sub_distrib]
    linarith
  have member (i : I) : (1 - p i) * q i = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => mul_nonneg (sub_nonneg.mpr (bound k)) (hq k))).mp hz i (Finset.mem_univ i)
  obtain ⟨j,hj⟩ := hpos
  have hpj : p j = 1 := by
    have hh := (mul_eq_zero.mp (member j)).resolve_right hj
    linarith
  refine ⟨j,hpj,?_⟩
  intro i hij
  have hrem := Finset.sum_erase_add Finset.univ p (Finset.mem_univ j)
  rw [h1,hpj] at hrem
  have er : ∑ k ∈ Finset.univ.erase j, p k = 0 := by linarith
  have hpi := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hp k)).mp er i (Finset.mem_erase.mpr ⟨hij,Finset.mem_univ i⟩)
  exact ⟨hpi, by simpa [hpi] using member i⟩

private theorem trace_conjugated {d : ℕ} (U : Matrix.unitaryGroup (Fin d) Complex)
    (A : Matrix (Fin d) (Fin d) Complex) :
    ((Unitary.conjStarAlgAut Complex _ (star U)) A).trace = A.trace := by
  rw [Unitary.conjStarAlgAut_star_apply, Matrix.trace_mul_cycle]
  rw [← Unitary.coe_star, Unitary.coe_mul_star_self, one_mul]

private theorem diagonal_saturation {d : ℕ} (A E : Matrix (Fin d) (Fin d) Complex)
    (hA : A.PosSemidef) (hE : E.PosSemidef) (htr : A.trace = 1)
    (hne : E ≠ 0) (heq : (A*E).trace = E.trace) :
    ∃ j, hA.isHermitian.eigenvalues j = 1 ∧
      ∀ i, i ≠ j → hA.isHermitian.eigenvalues i = 0 ∧
        ((Unitary.conjStarAlgAut Complex _ (star hA.isHermitian.eigenvectorUnitary)) E) i i = 0 := by
  let phi := Unitary.conjStarAlgAut Complex _ (star hA.isHermitian.eigenvectorUnitary)
  let B := phi E
  let p := hA.isHermitian.eigenvalues
  have bpos : B.PosSemidef := by
    change (phi E).PosSemidef
    change ((Unitary.conjStarAlgAut Complex _ (star hA.isHermitian.eigenvectorUnitary)) E).PosSemidef
    rw [Unitary.conjStarAlgAut_star_apply]
    exact hE.conjTranspose_mul_mul_same (hA.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) Complex)
  have hdiag : phi A = Matrix.diagonal (fun i => (p i : Complex)) := hA.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
  have ht : ∑ i, p i = 1 := by
    have h := congrArg Complex.re (hA.isHermitian.trace_eq_sum_eigenvalues.symm.trans htr)
    simpa [Complex.re_sum,p] using h
  have hM : (Matrix.diagonal (fun i => (p i : Complex)) * B).trace = B.trace := by
    change (Matrix.diagonal (fun i => (p i : Complex)) * phi E).trace = (phi E).trace
    rw [← hdiag, ← map_mul]
    exact (trace_conjugated _ _).trans (heq.trans (trace_conjugated _ _).symm)
  have hmreal : ∑ i, p i * (B i i).re = ∑ i, (B i i).re := by
    have hh := congrArg Complex.re hM
    simpa [Matrix.trace, Matrix.diag, Matrix.diagonal_mul,Complex.re_sum,Complex.mul_re] using hh
  have isreal (i : Fin d) : (B i i).im = 0 := (Complex.nonneg_iff.mp bpos.diag_nonneg).2.symm
  have hq (i : Fin d) : 0 ≤ (B i i).re := (Complex.nonneg_iff.mp bpos.diag_nonneg).1
  have hn : ∃ i, (B i i).re ≠ 0 := by
    by_contra! hall
    apply hne
    apply phi.injective
    rw [map_zero]
    apply bpos.trace_eq_zero_iff.mp
    exact Finset.sum_eq_zero (fun i _ => Complex.ext (hall i) (isreal i))
  obtain ⟨j,hj,hrest⟩ := weights p (fun i => (B i i).re) hA.eigenvalues_nonneg hq ht hmreal hn
  exact ⟨j,hj,fun i hi => ⟨(hrest i hi).1, Complex.ext (hrest i hi).2 (isreal i)⟩⟩

/-- Equality in tr(A E) ≤ tr E for a density matrix A and a nonzero positive
effect E forces a rank-one projection and determines the whole effect. -/
theorem saturated_effect {d : ℕ} (A E : Matrix (Fin d) (Fin d) Complex)
    (hA : A.PosSemidef) (hE : E.PosSemidef) (htr : A.trace = 1)
    (hne : E ≠ 0) (heq : (A*E).trace = E.trace) :
    A.rank = 1 ∧ A * A = A ∧ E = E.trace • A := by
  obtain ⟨j,hj,hs⟩ := diagonal_saturation A E hA hE htr hne heq
  let phi := Unitary.conjStarAlgAut Complex _ (star hA.isHermitian.eigenvectorUnitary)
  let J := Matrix.diagonal (Pi.single j (1 : Complex))
  have hd : phi A = J := by
    apply hA.isHermitian.conjStarAlgAut_star_eigenvectorUnitary.trans
    apply congrArg Matrix.diagonal
    funext i
    by_cases hi : i = j
    · subst i
      simp [hj,Function.comp_apply]
    · simp [Function.comp_apply, (hs i hi).1, Pi.single_eq_of_ne hi]
  have hh : J * J = J := by
    unfold J
    rw [Matrix.diagonal_mul_diagonal]
    apply congrArg Matrix.diagonal
    funext i
    by_cases h : i = j
    · subst i; simp
    · simp [Pi.single_eq_of_ne h]
  have bpos : (phi E).PosSemidef := by
    change ((Unitary.conjStarAlgAut Complex _ (star hA.isHermitian.eigenvectorUnitary)) E).PosSemidef
    rw [Unitary.conjStarAlgAut_star_apply]
    exact hE.conjTranspose_mul_mul_same (hA.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) Complex)
  constructor
  · rw [hA.isHermitian.rank_eq_card_non_zero_eigs]
    apply Fintype.card_eq_one_iff.mpr
    refine ⟨⟨j, by rw [hj]; norm_num⟩, ?_⟩
    intro i
    apply Subtype.ext
    by_contra h
    exact i.property (hs i.val h).1
  constructor
  · apply phi.injective
    change phi (A*A) = phi A
    rw [map_mul, hd, hh]
  · apply phi.injective
    change phi E = phi (E.trace • A)
    rw [map_smul,hd]
    have h := psd_single_diagonal bpos j (fun i hi => (hs i hi).2)
    have htrE : (phi E).trace = E.trace := trace_conjugated _ _
    exact h.trans (by rw [htrE])


/-- A normalized state evaluates a positive effect below its trace. -/
theorem density_trace_bound {d : ℕ} (A E : Matrix (Fin d) (Fin d) Complex)
    (hA : A.PosSemidef) (hE : E.PosSemidef) (ht : A.trace = 1) :
    (A*E).trace.re ≤ E.trace.re := by
  let U := hA.isHermitian.eigenvectorUnitary
  let phi := Unitary.conjStarAlgAut Complex _ (star U)
  let p := hA.isHermitian.eigenvalues
  have hD : phi A = Matrix.diagonal (fun i => (p i : Complex)) :=
    hA.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
  have bpos : (phi E).PosSemidef := by
    change ((Unitary.conjStarAlgAut Complex _ (star U)) E).PosSemidef
    rw [Unitary.conjStarAlgAut_star_apply]
    exact hE.conjTranspose_mul_mul_same (U : Matrix (Fin d) (Fin d) Complex)
  have ht' : ∑ i, p i = 1 := by
    have h := congrArg Complex.re (hA.isHermitian.trace_eq_sum_eigenvalues.symm.trans ht)
    simpa [Complex.re_sum,p] using h
  have bound (i : Fin d) : p i ≤ 1 := by
    rw [←ht']
    exact Finset.single_le_sum (fun k _ => hA.eigenvalues_nonneg k) (Finset.mem_univ i)
  have he' : ∀ i, p i * ((phi E) i i).re ≤ ((phi E) i i).re := by
    intro i
    exact mul_le_of_le_one_left (Complex.nonneg_iff.mp bpos.diag_nonneg).1 (bound i)
  have h := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => he' i)
  rw [← trace_conjugated U (A*E), ← trace_conjugated U E]
  change (phi (A*E)).trace.re ≤ (phi E).trace.re
  rw [map_mul, hD]
  simpa [Matrix.trace, Matrix.diag, Matrix.diagonal_mul,Complex.re_sum,Complex.mul_re] using h

/-- When each of d² diagonal probabilities is 1/d, the complete POVM
trace budget is saturated. Every state and effect is a matching pure pair. -/
theorem saturated_table {d : ℕ} (hd : 0 < d)
    (r f : Fin (d*d) → Matrix (Fin d) (Fin d) Complex)
    (hr : ∀ i, (r i).PosSemidef) (hf : ∀ i, (f i).PosSemidef)
    (ht : ∀ i, (r i).trace = 1) (hF : ∑ i, f i = 1)
    (hdiag : ∀ i, (r i * f i).trace = (d : Complex)⁻¹) :
    ∀ i, (r i).rank = 1 ∧ r i*r i = r i ∧ f i = (d:Complex)⁻¹ • r i := by
  have dn : (d:Real) ≠ 0 := by exact_mod_cast hd.ne'
  have cn : (d:Complex) ≠ 0 := by exact_mod_cast hd.ne'
  have coerc : ((d:Complex)⁻¹).re = (d:Real)⁻¹ := by
    rw [←Complex.ofReal_natCast, ←Complex.ofReal_inv, Complex.ofReal_re]
  have lower (i : Fin (d*d)) : (d:Real)⁻¹ ≤ (f i).trace.re := by
    have h := density_trace_bound (r i) (f i) (hr i) (hf i) (ht i)
    rw [hdiag,coerc] at h
    exact h
  have sumtr : ∑ i, (f i).trace.re = (d:Real) := by
    rw [←Complex.re_sum, ←Matrix.trace_sum,hF]
    simp
  have sumconst : ∑ _ : Fin (d*d), (d:Real)⁻¹ = d := by
    simp [dn]
  have hz : ∑ i, ((f i).trace.re - (d:Real)⁻¹) = 0 := by
    rw [Finset.sum_sub_distrib,sumtr,sumconst,sub_self]
  intro i
  have eqreal := (Finset.sum_eq_zero_iff_of_nonneg
    (fun k (_ : k ∈ Finset.univ) => sub_nonneg.mpr (lower k))).mp hz i (Finset.mem_univ i)
  have e : (f i).trace = (d:Complex)⁻¹ := by
    apply Complex.ext
    · rw [coerc]; linarith
    · have hh := (Complex.nonneg_iff.mp (hf i).trace_nonneg).2
      simpa using hh.symm
  have nz : f i ≠ 0 := by
    intro he
    rw [he] at e
    apply (inv_ne_zero cn)
    simpa using e.symm
  have h := saturated_effect (r i) (f i) (hr i) (hf i) (ht i) nz ((hdiag i).trans e.symm)
  simpa [e] using h

/-- The full two-level observable probability table forces exactly the
off-diagonal Hilbert--Schmidt overlaps in a symmetric informationally complete family. -/
theorem sic_of_table {d : ℕ} (hd : 0 < d)
    (r f : Fin (d*d) → Matrix (Fin d) (Fin d) Complex)
    (hr : ∀ i, (r i).PosSemidef) (hf : ∀ i, (f i).PosSemidef)
    (ht : ∀ i, (r i).trace = 1) (hF : ∑ i, f i = 1)
    (hdiag : ∀ i, (r i * f i).trace = (d : Complex)⁻¹)
    (hoff : ∀ i j, i ≠ j → (r i * f j).trace = ((d:Complex)*((d:Complex)+1))⁻¹) :
    (∀ i, (r i).rank = 1 ∧ r i*r i = r i ∧ f i = (d:Complex)⁻¹ • r i) ∧
    (∑ i, r i) = (d:Complex) • (1 : Matrix (Fin d) (Fin d) Complex) ∧
    ∀ i j, i ≠ j → (r i*r j).trace = ((d:Complex)+1)⁻¹ := by
  have h := saturated_table hd r f hr hf ht hF hdiag
  have hn : (d:Complex) ≠ 0 := by exact_mod_cast hd.ne'
  have fill : ∀ i, (d:Complex) • f i = r i := by
    intro i
    rw [(h i).2.2,smul_smul,mul_inv_cancel₀ hn,one_smul]
  refine ⟨h,?_,?_⟩
  · calc
      _ = ∑ i, (d:Complex) • f i := Finset.sum_congr rfl (fun i _ => (fill i).symm)
      _ = _ := by rw [← Finset.smul_sum,hF]
  · intro i j hij
    have hh := hoff i j hij
    rw [(h j).2.2,Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul] at hh
    rw [_root_.mul_inv_rev] at hh
    calc
      _ = (d:Complex) * ((d:Complex)⁻¹ * (r i*r j).trace) := by field_simp
      _ = _ := by rw [hh]; field_simp


/-- Conversely, a tight equiangular family of pure states produces the
two-level table with the canonical effects. -/
theorem table_of_sic {d : ℕ} (hd : 0 < d)
    (r : Fin (d*d) → Matrix (Fin d) (Fin d) Complex)
    (hr : ∀ i, (r i).PosSemidef) (ht : ∀ i, (r i).trace = 1)
    (hp : ∀ i, r i * r i = r i)
    (hsum : ∑ i, r i = (d:Complex) • (1 : Matrix (Fin d) (Fin d) Complex))
    (hov : ∀ i j, i ≠ j → (r i*r j).trace = ((d:Complex)+1)⁻¹) :
    ∃ f : Fin (d*d) → Matrix (Fin d) (Fin d) Complex,
      (∀ i, (f i).PosSemidef) ∧ (∑ i, f i) = 1 ∧
      (∀ i, (r i*f i).trace = (d:Complex)⁻¹) ∧
      ∀ i j, i ≠ j → (r i*f j).trace = ((d:Complex)*((d:Complex)+1))⁻¹ := by
  have hn : (d:Complex) ≠ 0 := by exact_mod_cast hd.ne'
  have hnon : 0 ≤ (d:Complex)⁻¹ := by positivity
  refine ⟨fun i => (d:Complex)⁻¹ • r i, fun i => (hr i).smul hnon, ?_, ?_, ?_⟩
  · rw [← Finset.smul_sum, hsum, smul_smul, inv_mul_cancel₀ hn,one_smul]
  · intro i
    rw [Matrix.mul_smul, hp i,Matrix.trace_smul,ht i,smul_eq_mul,mul_one]
  · intro i j hij
    rw [Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul,hov i j hij,_root_.mul_inv_rev,mul_comm]


/-- In the specified dimension, a fixed list of d² density matrices
admits a measurement with the two-level table exactly when it is a SIC. -/
theorem table_iff_sic {d : ℕ} (hd : 0 < d)
    (r : Fin (d*d) → Matrix (Fin d) (Fin d) Complex)
    (hr : ∀ i, (r i).PosSemidef) (ht : ∀ i, (r i).trace = 1) :
    (∃ f : Fin (d*d) → Matrix (Fin d) (Fin d) Complex,
      (∀ i, (f i).PosSemidef) ∧ (∑ i, f i) = 1 ∧
      (∀ i, (r i*f i).trace = (d:Complex)⁻¹) ∧
      ∀ i j, i ≠ j → (r i*f j).trace = ((d:Complex)*((d:Complex)+1))⁻¹) ↔
    (∀ i, (r i).rank = 1 ∧ r i*r i = r i) ∧
    (∑ i, r i) = (d:Complex) • (1 : Matrix (Fin d) (Fin d) Complex) ∧
    ∀ i j, i ≠ j → (r i*r j).trace = ((d:Complex)+1)⁻¹ := by
  constructor
  · rintro ⟨f,hf,hF,hdiag,hoff⟩
    obtain ⟨h,hsum,hpair⟩ := sic_of_table hd r f hr hf ht hF hdiag hoff
    exact ⟨fun i => ⟨(h i).1,(h i).2.1⟩,hsum,hpair⟩
  · rintro ⟨h,hsum,hpair⟩
    exact table_of_sic hd r hr ht (fun i => (h i).2) hsum hpair

end R47SIC



namespace R47Kraus
universe u
variable {d : ℕ} {κ : Type u} [Fintype κ]
abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) Complex

def effect (K : κ → Mat d) : Mat d := ∑ a, (K a).conjTranspose * K a
def act (K : κ → Mat d) (X : Mat d) : Mat d := ∑ a, K a * X * (K a).conjTranspose

theorem act_trace (K : κ → Mat d) (X : Mat d) :
    (act K X).trace = (effect K * X).trace := by
  simp only [act, effect, Finset.sum_mul, Matrix.trace_sum]
  exact Finset.sum_congr rfl (fun i _ => Matrix.trace_mul_cycle _ _ _)

private theorem single_sandwich (j : Fin d) (X : Mat d) :
    let J := Matrix.diagonal (Pi.single j (1 : Complex))
    J * X * J = (J * X).trace • J := by
  let J : Mat d := Matrix.diagonal (Pi.single j (1 : Complex))
  have ht : (J * X).trace = X j j := by
    simp [J, Matrix.trace, Matrix.diag, Matrix.diagonal_mul, Pi.single_apply]
  change J * X * J = (J * X).trace • J
  rw [ht]
  ext i k
  by_cases hi : i = j <;> by_cases hk : k = j <;>
    simp_all [J, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.diagonal_apply]
  all_goals grind

theorem rank_one_sandwich (P X : Mat d) (hP : P.PosSemidef) (htrace : P.trace = 1)
    (hrank : P.rank = 1) : P * X * P = (P * X).trace • P := by
  let U := hP.isHermitian.eigenvectorUnitary
  let φ := Unitary.conjStarAlgAut Complex _ (star U)
  let p := hP.isHermitian.eigenvalues
  have hcard : Fintype.card (Subtype (fun i => p i ≠ 0)) = 1 := by
    simpa only [hP.isHermitian.rank_eq_card_non_zero_eigs] using hrank
  obtain ⟨j, hj⟩ := Fintype.card_eq_one_iff.mp hcard
  have hoff (i : Fin d) (hi : i ≠ j.val) : p i = 0 := by
    by_contra he
    exact hi (congrArg Subtype.val (hj ⟨i, he⟩))
  have hp : ∑ i, (p i : Complex) = 1 := hP.isHermitian.trace_eq_sum_eigenvalues.symm.trans htrace
  have hon : (p j : Complex) = 1 := by
    rw [Finset.sum_eq_single j.val (fun i _ h => by simp [hoff i h]) (by simp)] at hp
    exact hp
  let J := Matrix.diagonal (Pi.single j.val (1 : Complex))
  have hd : φ P = J := by
    apply hP.isHermitian.conjStarAlgAut_star_eigenvectorUnitary.trans
    apply congrArg Matrix.diagonal
    funext i
    by_cases hi : i = j.val
    · subst i
      simpa [Function.comp_apply] using hon
    · simp [Function.comp_apply, hoff i hi, Pi.single_eq_of_ne hi, p]
  have htr (Y : Mat d) : (φ Y).trace = Y.trace := by
    change ((Unitary.conjStarAlgAut Complex _ (star U)) Y).trace = Y.trace
    rw [Unitary.conjStarAlgAut_star_apply, Matrix.trace_mul_cycle]
    rw [← Unitary.coe_star, Unitary.coe_mul_star_self, one_mul]
  apply φ.injective
  change φ (P*X*P) = φ ((P*X).trace • P)
  rw [map_mul, map_mul, map_smul, hd, ← htr (P * X), map_mul, hd]
  exact single_sandwich _ _

theorem kraus_support (K : κ → Mat d) (P : Mat d) (hPP : P*P=P)
    (hE : effect K = (effect K).trace • P) (a : κ) : K a * P = K a := by
  let B : Mat d := 1-P
  have hPB : P * B = 0 := by simp [B, mul_sub, hPP]
  have hsum : ∑ i, (K i * B).conjTranspose * (K i * B) = 0 := by
    calc
      _ = B.conjTranspose * effect K * B := by simp [effect, Matrix.conjTranspose_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
      _ = 0 := by rw [mul_assoc, hE, Matrix.smul_mul, hPB, smul_zero, mul_zero]
  have hz : ∑ i, ((K i * B).conjTranspose * (K i * B)).trace = 0 := by
    rw [← Matrix.trace_sum, hsum, Matrix.trace_zero]
  have hn (i : κ) : 0 ≤ ((K i * B).conjTranspose * (K i * B)).trace :=
    (Matrix.posSemidef_conjTranspose_mul_self _).trace_nonneg
  have hz1 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hn i)).mp hz a (Finset.mem_univ a)
  have hzero := Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp hz1
  simpa [B, mul_sub, sub_eq_zero, eq_comm] using hzero

/-- A saturated outcome of an arbitrary finite Kraus instrument is
measure-and-prepare on every input matrix. -/
theorem saturated_measure_prepare (K : κ → Mat d) (P : Mat d) (hP : P.PosSemidef)
    (htr : P.trace = 1) (hne : effect K ≠ 0)
    (hsat : (P * effect K).trace = (effect K).trace) :
    ∃ ω : Mat d, ω.PosSemidef ∧ ω.trace = 1 ∧
      ∀ X : Mat d, act K X = (effect K * X).trace • ω := by
  classical
  have hepos : (effect K).PosSemidef := by
    exact Matrix.posSemidef_sum _ (fun i _ => Matrix.posSemidef_conjTranspose_mul_self _)
  obtain ⟨hr, hPP, hE⟩ := R47SIC.saturated_effect P (effect K) hP hepos htr hne hsat
  have he : (effect K).trace ≠ 0 := fun h => hne (hepos.trace_eq_zero_iff.mp h)
  have hk (a : κ) := kraus_support K P hPP hE a
  have hk' (a : κ) : P * (K a).conjTranspose = (K a).conjTranspose := by
    simpa [Matrix.conjTranspose_mul, hP.isHermitian.eq] using congrArg Matrix.conjTranspose (hk a)
  have hact (X : Mat d) : act K X = (P*X).trace • act K P := by
    unfold act
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro a _
    calc
      _ = (K a * P) * X * (P * (K a).conjTranspose) := by rw [hk, hk']
      _ = K a * (P*X*P) * (K a).conjTranspose := by simp [mul_assoc]
      _ = _ := by rw [rank_one_sandwich P X hP htr hr, Matrix.mul_smul, Matrix.smul_mul]
  have ha : (act K P).PosSemidef :=
    Matrix.posSemidef_sum _ (fun a _ => hP.mul_mul_conjTranspose_same (K a))
  have htrace : (act K P).trace = (effect K).trace := by
    rw [act_trace, Matrix.trace_mul_comm, hsat]
  refine ⟨(effect K).trace⁻¹ • act K P, ha.smul (inv_nonneg.mpr hepos.trace_nonneg), ?_, ?_⟩
  · rw [Matrix.trace_smul, htrace, smul_eq_mul, inv_mul_cancel₀ he]
  · intro X
    rw [hact, smul_smul]
    apply congrArg (fun c : Complex => c • act K P)
    have eq₁ := congrArg (fun Y : Mat d => (Y * X).trace) hE
    change (effect K * X).trace = ((effect K).trace • P * X).trace at eq₁
    rw [eq₁, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    field_simp

/-- One observation with positive outcome probability fixes the prepared density
matrix, hence the action of the original operation on every matrix. -/
theorem instrument_recovered_from_one_observation (K : κ → Mat d) (P σ τ : Mat d)
    (hP : P.PosSemidef) (htr : P.trace = 1) (hne : effect K ≠ 0)
    (hsat : (P * effect K).trace = (effect K).trace)
    (hobs : act K σ = (effect K * σ).trace • τ) (hprob : (effect K * σ).trace ≠ 0) :
    ∀ X : Mat d, act K X = (effect K * X).trace • τ := by
  obtain ⟨ω, hpos, htrω, hω⟩ := saturated_measure_prepare K P hP htr hne hsat
  have hh := (hω σ).symm.trans hobs
  have hτ : ω = τ := by
    have h := congrArg (fun Y : Mat d => (effect K * σ).trace⁻¹ • Y) hh
    simpa [smul_smul, inv_mul_cancel₀ hprob] using h
  simpa only [hτ] using hω

end R47Kraus


namespace R47SICWords
abbrev Symbol (d : ℕ) := Fin (d * d)

def reciprocalNat (n : Nat) : Complex := Complex.ofReal (Rat.cast ((n:Rat)⁻¹))

@[simp] theorem reciprocalNat_eq (n : Nat) : reciprocalNat n = (n:Complex)⁻¹ := by
  simp [reciprocalNat]

def weight (d : ℕ) : Complex := reciprocalNat d * reciprocalNat d
def transition {d : ℕ} (i j : Symbol d) : Complex :=
  if i = j then reciprocalNat d else reciprocalNat (d*(d+1))

def markovTail {d : ℕ} (i : Symbol d) (w : List (Symbol d)) : Complex :=
  List.foldr (fun j tail prev => transition prev j * tail j) (fun _ => (1 : Complex)) w i

theorem tail_nil {d : ℕ} (i : Symbol d) : markovTail i [] = 1 := rfl
theorem tail_cons {d : ℕ} (i j : Symbol d) (w : List (Symbol d)) :
    markovTail i (List.cons j w) = transition i j * markovTail j w := rfl

def markovMass {d : ℕ} (w : List (Symbol d)) : Complex :=
  match w with
  | [] => 1
  | List.cons i t => weight d * markovTail i t

theorem mass_nil {d : ℕ} : @markovMass d [] = 1 := rfl
theorem mass_cons {d : ℕ} (i : Symbol d) (t : List (Symbol d)) :
    markovMass (List.cons i t) = weight d * markovTail i t := rfl

def wordTrace {d k : ℕ} (K : Symbol d → Fin k → R47Kraus.Mat d) (X : R47Kraus.Mat d)
    (w : List (Symbol d)) : Complex :=
  List.foldr (fun i tail s => tail (R47Kraus.act (K i) s)) Matrix.trace w X

theorem trace_nil {d k : ℕ} (K : Symbol d → Fin k → R47Kraus.Mat d) (X : R47Kraus.Mat d) :
    wordTrace K X [] = X.trace := rfl

theorem trace_cons {d k : ℕ} (K : Symbol d → Fin k → R47Kraus.Mat d) (X : R47Kraus.Mat d)
    (i : Symbol d) (t : List (Symbol d)) :
    wordTrace K X (List.cons i t) = wordTrace K (R47Kraus.act (K i) X) t := rfl

def HasSIC (d : ℕ) :=
  ∃ P : Symbol d → R47Kraus.Mat d, (∀ i, (P i).PosSemidef) ∧
    (∀ i, (P i).trace = 1) ∧ (∀ i, (P i).rank = 1) ∧
    (∀ i, P i * P i = P i) ∧ (∑ i, P i) = (d:Complex) • (1 : R47Kraus.Mat d) ∧
    ∀ i j, i ≠ j → (P i * P j).trace = ((d:Complex)+1)⁻¹

def HasInstrument (d : ℕ) :=
  ∃ k : ℕ, ∃ K : Symbol d → Fin k → R47Kraus.Mat d, ∃ σ : R47Kraus.Mat d,
    σ.PosSemidef ∧ σ.trace = 1 ∧ (∑ i, R47Kraus.effect (K i)) = 1 ∧
      ∀ w, wordTrace K σ w = markovMass w

def HasStationaryInstrument (d : ℕ) :=
  ∃ k : ℕ, ∃ K : Symbol d → Fin k → R47Kraus.Mat d, ∃ σ : R47Kraus.Mat d,
    σ.PosSemidef ∧ σ.trace = 1 ∧ (∑ i, R47Kraus.effect (K i)) = 1 ∧
      (∑ i, R47Kraus.act (K i) σ) = σ ∧ ∀ w, wordTrace K σ w = markovMass w

theorem stationary_forget {d : ℕ} : HasStationaryInstrument d → HasInstrument d := by
  rintro ⟨k,K,σ,hσ,ht,hE,_hstationary,hw⟩
  exact ⟨k,K,σ,hσ,ht,hE,hw⟩

private theorem act_smul {d k : ℕ} (K : Fin k → R47Kraus.Mat d) (c : Complex) (X : R47Kraus.Mat d) :
    R47Kraus.act K (c • X) = c • R47Kraus.act K X := by
  simp [R47Kraus.act,Finset.smul_sum]

private theorem word_smul {d k : ℕ} (K : Symbol d → Fin k → R47Kraus.Mat d) (c : Complex)
    (X : R47Kraus.Mat d) (w : List (Symbol d)) : wordTrace K (c • X) w = c * wordTrace K X w := by
  induction w generalizing X with
  | nil => simp [trace_nil,Matrix.trace_smul]
  | cons i w ih => simp [trace_cons,act_smul,ih]

theorem short_words_force_all_words {d k : ℕ} (hd : 0 < d)
    (K : Symbol d → Fin k → R47Kraus.Mat d) (σ : R47Kraus.Mat d) (hσ : σ.PosSemidef)
    (htrσ : σ.trace = 1) (hE : ∑ i, R47Kraus.effect (K i) = 1)
    (words : ∀ w : List (Symbol d), w.length ≤ 2 → wordTrace K σ w = markovMass w) :
    HasSIC d ∧ ∀ w, wordTrace K σ w = markovMass w := by
  let β := weight d
  have dn : (d:Complex) ≠ 0 := by exact_mod_cast hd.ne'
  have bn : β ≠ 0 := by simp [β,weight,dn]
  have bp : 0 ≤ β⁻¹ := by simp only [β,weight,reciprocalNat_eq]; positivity
  let r := fun i => β⁻¹ • R47Kraus.act (K i) σ
  have first i : (R47Kraus.act (K i) σ).trace = β := by simpa [trace_cons,trace_nil,mass_cons,tail_nil,β] using words [i] (by simp)
  have second i j : (R47Kraus.effect (K j) * R47Kraus.act (K i) σ).trace = β * transition i j := by
    simpa only [trace_cons,trace_nil,mass_cons,tail_cons,tail_nil,mul_one,R47Kraus.act_trace,β] using words [i,j] (by simp)
  have rt i : (r i).trace = 1 := by simp [r,Matrix.trace_smul,first i,bn]
  have rp i : (r i).PosSemidef := by
    apply Matrix.PosSemidef.smul _ bp
    apply Matrix.posSemidef_sum
    intro _ _
    exact hσ.mul_mul_conjTranspose_same _
  have ft i : (R47Kraus.effect (K i)).PosSemidef := by
    exact Matrix.posSemidef_sum _ (fun a _ => Matrix.posSemidef_conjTranspose_mul_self _)
  have table i j : (r i * R47Kraus.effect (K j)).trace = transition i j := by
    have hv : r i = β⁻¹ • R47Kraus.act (K i) σ := rfl
    rw [Matrix.trace_mul_comm,hv,Matrix.mul_smul,Matrix.trace_smul,
      smul_eq_mul,second,←mul_assoc,inv_mul_cancel₀ bn,one_mul]
  obtain ⟨hi,hs,ho⟩ := R47SIC.sic_of_table hd r (fun i => R47Kraus.effect (K i)) rp ft rt hE
    (fun i => by simpa [transition] using table i i)
    (fun i j hij => by simpa [transition,hij] using table i j)
  refine ⟨⟨r,rp,rt,fun i => (hi i).1, fun i => (hi i).2.1,hs,ho⟩,?_⟩
  have init (i) : R47Kraus.act (K i) σ = β • r i := by simp [r, smul_smul, bn]
  have recover (i) (X) : R47Kraus.act (K i) X = (R47Kraus.effect (K i) * X).trace • r i := by
    have eqTr : (R47Kraus.effect (K i)).trace = (d:Complex)⁻¹ := by
      rw [(hi i).2.2,Matrix.trace_smul,rt,smul_eq_mul,mul_one]
    have nz : R47Kraus.effect (K i) ≠ 0 := by
      intro h
      rw [h, Matrix.trace_zero] at eqTr
      exact (inv_ne_zero dn) eqTr.symm
    have eqSat : (r i * R47Kraus.effect (K i)).trace = (R47Kraus.effect (K i)).trace := by
      rw [table,eqTr]; simp [transition]
    have prob : (R47Kraus.effect (K i) * σ).trace = β := (R47Kraus.act_trace _ _).symm.trans (first i)
    apply R47Kraus.instrument_recovered_from_one_observation (K i) (r i) σ (r i)
      (rp i) (rt i) nz eqSat _ _ X
    · rw [prob]; exact init i
    · rw [prob]
      exact bn
  have sequence (i) (t) : wordTrace K (r i) t = markovTail i t := by
    induction t generalizing i with
    | nil => exact rt i
    | cons j t ih =>
      rw [trace_cons,recover,Matrix.trace_mul_comm,table,word_smul,ih,tail_cons]
  intro w
  cases w with
  | nil => exact htrσ
  | cons i t => rw [trace_cons,init,word_smul,sequence,mass_cons]

theorem instrument_of_sic {d : ℕ} (hd : 0 < d) (sic : HasSIC d) : HasStationaryInstrument d := by
  obtain ⟨P,hP,ht,hr,hp,hs,ho⟩ := sic
  let c := (d : Complex)⁻¹
  have dn : (d:Complex) ≠ 0 := by exact_mod_cast hd.ne'
  have cn : 0 ≤ c := by dsimp [c]; positivity
  have sc : star c = c := by simp [c]
  have cancel : (d:Complex) * (c*c) = c := by dsimp [c]; field_simp
  let K := fun i (_ : Fin d) => c • P i
  let σ := c • (1 : R47Kraus.Mat d)
  have scale (A : R47Kraus.Mat d) : d • ((c*c) • A) = c • A := by
    rw [← Nat.cast_smul_eq_nsmul Complex,smul_smul,cancel]
  have ef (i) : R47Kraus.effect (K i) = c • P i := by
    simp only [R47Kraus.effect,K,Matrix.conjTranspose_smul,sc,(hP i).isHermitian.eq,
      Matrix.smul_mul,Matrix.mul_smul,smul_smul,hp,Finset.sum_const,Finset.card_univ,Fintype.card_fin]
    exact scale _
  have action i (X : R47Kraus.Mat d) : R47Kraus.act (K i) X = (c * (P i * X).trace) • P i := by
    calc
      _ = d • ((c*c) • (P i * X * P i)) := by
        simp only [R47Kraus.act,K,Matrix.conjTranspose_smul,sc,(hP i).isHermitian.eq,
          Matrix.smul_mul, Matrix.mul_smul,smul_smul,Finset.sum_const,Finset.card_univ,
          Fintype.card_fin]
      _ = _ := by rw [scale,R47Kraus.rank_one_sandwich _ _ (hP i) (ht i) (hr i),smul_smul]
  have transAct i j : R47Kraus.act (K j) (P i) = transition i j • P j := by
    rw [action]
    by_cases e : i=j
    · subst j; simp [transition,hp,ht,c]
    · rw [ho j i (Ne.symm e)]
      simp [transition,e,c,_root_.mul_inv_rev,mul_comm]
  have start i : R47Kraus.act (K i) σ = weight d • P i := by
    rw [action]
    simp [σ,Matrix.trace_smul,ht,weight,c]
  have wt i t : wordTrace K (P i) t = markovTail i t := by
    induction t generalizing i with
    | nil => simp [trace_nil,tail_nil,ht]
    | cons j t ih => rw [trace_cons,transAct,word_smul,tail_cons,ih]
  have trσ : σ.trace = 1 := by simp [σ,Matrix.trace_smul,c,dn]
  refine ⟨d,K,σ,Matrix.PosSemidef.one.smul cn,trσ,?_,?_,?_⟩
  · simp_rw [ef]
    have hv : c * (d:Complex) = 1 := inv_mul_cancel₀ dn
    rw [← Finset.smul_sum,hs,smul_smul,hv,one_smul]
  · simp_rw [start]
    rw [← Finset.smul_sum,hs,smul_smul]
    have hc : weight d * (d:Complex) = c := by simp only [weight,reciprocalNat_eq,c]; field_simp
    rw [hc]
  · intro w
    cases w with
    | nil => exact trσ
    | cons i t => rw [trace_cons,start,word_smul,wt,mass_cons]

theorem all_words_iff_sic {d : ℕ} (hd : 0 < d) : HasInstrument d ↔ HasSIC d := by
  constructor
  · rintro ⟨k,K,σ,hσ,ht,hE,hw⟩
    exact (short_words_force_all_words hd K σ hσ ht hE (fun w _ => hw w)).1
  · intro h
    exact stationary_forget (instrument_of_sic hd h)

theorem stationary_all_words_iff_sic {d : ℕ} (hd : 0 < d) :
    HasStationaryInstrument d ↔ HasSIC d :=
  ⟨fun h => (all_words_iff_sic hd).mp (stationary_forget h), instrument_of_sic hd⟩

end R47SICWords
