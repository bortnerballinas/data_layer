module

public import Mathlib.Basic.NNReal.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Tactic

@[expose] public section


namespace KWCertificate


def wordColumn {A ι : Type} [Fintype ι] (B : A → Matrix ι ι ℝ)
    (η : ι → ℝ) (w : List A) : ι → ℝ :=
  List.foldr (fun a v => Matrix.mulVec (B a) v) η w

private theorem wordColumn_cons {A ι : Type} [Fintype ι] (B : A → Matrix ι ι ℝ)
    (η : ι → ℝ) (a : A) (w : List A) :
    wordColumn B η (List.cons a w) = Matrix.mulVec (B a) (wordColumn B η w) := rfl

/-- A universally vanishing rational-series representation has a real certificate
with one more row than any chosen capacity for the state count, expressed with polynomial equations on entries. -/
theorem zero_language_iff_certificate {A ι : Type} [Fintype ι]
    (t : ℕ) (hcard : Fintype.card ι ≤ t) (B : A → Matrix ι ι ℝ) (α η : ι → ℝ) :
    (∀ w : List A, dotProduct α (wordColumn B η w) = 0) ↔
      ∃ F : Matrix (Fin (t+1)) ι ℝ, F 0 = α ∧ Matrix.mulVec F η = 0 ∧
        ∀ a, ∃ D : Matrix (Fin (t+1)) (Fin (t+1)) ℝ, F * B a = D * F := by
  classical
  constructor
  · intro hv
    let U : Submodule ℝ (ι → ℝ) :=
      { carrier := {x | ∀ w : List A, dotProduct x (wordColumn B η w) = 0}
        zero_mem' := fun _ => zero_dotProduct _
        add_mem' := fun hx hy w => by rw [add_dotProduct, hx w, hy w, add_zero]
        smul_mem' := fun c _ hx w => by rw [smul_dotProduct, hx w, smul_zero] }
    let d := Module.finrank ℝ U
    let b := Module.finBasis ℝ U
    have hd₀ : d ≤ Fintype.card ι := by simpa [d, Module.finrank_pi] using U.finrank_le
    have hd : d ≤ t := hd₀.trans hcard
    let f : Fin t → (ι → ℝ) := fun i =>
      dite (i.val < d) (fun h => (b ⟨i.val,h⟩).val) (fun _ => 0)
    let F : Matrix (Fin (t+1)) ι ℝ := Matrix.of (Fin.cases α f)
    have hrow (i) : F i ∈ U := by
      refine Fin.cases ?_ (fun j => ?_) i
      · exact hv
      · change (dite (j.val < d) (fun h => (b ⟨j.val,h⟩).val) (fun _ => 0)) ∈ U
        by_cases h : j.val < d
        · rw [dite_eq_left h]
          exact (b _).property
        · rw [dite_eq_right h]
          exact U.zero_mem
    let S := Submodule.span ℝ (Set.range F)
    have hspan (x : ι → ℝ) (hx : x ∈ U) : x ∈ S := by
      let u : U := ⟨x,hx⟩
      have hb (k : Fin d) : (b k).val ∈ S := by
        apply Submodule.subset_span
        refine ⟨(⟨k.val, k.isLt.trans_le hd⟩ : Fin t).succ, ?_⟩
        change (dite (k.val < d) (fun h => (b ⟨k.val,h⟩).val) (fun _ => 0)) = _
        rw [dite_eq_left k.isLt]
      have he := congrArg U.subtype (b.sum_repr u)
      have he' : (∑ k : Fin d, b.repr u k • (b k).val) = x := by
        simp only [map_sum, map_smul, Submodule.subtype_apply] at he
        exact he
      rw [← he']
      exact S.sum_mem fun k _ => S.smul_mem _ (hb k)
    refine ⟨F, rfl, ?_, ?_⟩
    · funext i
      exact hrow i []
    · intro a
      have hstable (i) : (Matrix.vecMul (F i) (B a)) ∈ U := by
        intro w
        rw [← Matrix.dotProduct_mulVec]
        exact hrow i (List.cons a w)
      have hrepr (i) := (Submodule.mem_span_range_iff_exists_fun ℝ).mp
        (hspan (Matrix.vecMul (F i) (B a)) (hstable i))
      let coeffs i := Classical.choose (hrepr i)
      have hc i := Classical.choose_spec (hrepr i)
      refine ⟨Matrix.of coeffs, ?_⟩
      ext i j
      simpa [Matrix.mul_apply, Matrix.vecMul, dotProduct, Finset.sum_apply] using
        (congrFun (hc i) j).symm
  · rintro ⟨F, hfirst, hlast, hstep⟩
    have hall (w : List A) : Matrix.mulVec F (wordColumn B η w) = 0 := by
      induction w with
      | nil => exact hlast
      | cons a w ih =>
        obtain ⟨D, hD⟩ := hstep a
        rw [wordColumn_cons, Matrix.mulVec_mulVec, hD, ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_zero]
    intro w
    rw [← hfirst]
    exact congrFun (hall w) 0

#print axioms zero_language_iff_certificate

private theorem block_column {A ι κ : Type} [Fintype ι] [Fintype κ]
    (B : A → Matrix ι ι ℝ) (T : A → Matrix κ κ ℝ)
    (η : ι → ℝ) (θ : κ → ℝ) (w : List A) :
    wordColumn (fun a => Matrix.fromBlocks (B a) 0 0 (T a)) (Sum.elim η (-θ)) w =
      Sum.elim (wordColumn B η w) (-wordColumn T θ w) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [wordColumn_cons, ih, Matrix.fromBlocks_mulVec]
    have hinl (x : ι → ℝ) (y : κ → ℝ) : Sum.elim x y ∘ Sum.inl = x := rfl
    have hinr (x : ι → ℝ) (y : κ → ℝ) : Sum.elim x y ∘ Sum.inr = y := rfl
    rw [hinl, hinr, Matrix.zero_mulVec, Matrix.zero_mulVec, add_zero, zero_add, Matrix.mulVec_neg]

/-- Exact equality on every word of two finite real weighted machines, including
the empty word, is equivalent to the explicit finite row certificate. -/
theorem equal_languages_iff_certificate {A : Type} {m n : ℕ}
    (B : A → Matrix (Fin m) (Fin m) ℝ) (T : A → Matrix (Fin n) (Fin n) ℝ)
    (α η : Fin m → ℝ) (β θ : Fin n → ℝ) :
    (∀ w : List A, dotProduct α (wordColumn B η w) = dotProduct β (wordColumn T θ w)) ↔
      ∃ F : Matrix (Fin (m+n+1)) (Sum (Fin m) (Fin n)) ℝ,
        F 0 = Sum.elim α β ∧ Matrix.mulVec F (Sum.elim η (-θ)) = 0 ∧
        ∀ a, ∃ D : Matrix (Fin (m+n+1)) (Fin (m+n+1)) ℝ,
          F * Matrix.fromBlocks (B a) 0 0 (T a) = D * F := by
  have h := @zero_language_iff_certificate A (Sum (Fin m) (Fin n)) _ (m+n) (by simp) (fun a => Matrix.fromBlocks (B a) 0 0 (T a))
    (Sum.elim α β) (Sum.elim η (-θ))
  simpa only [block_column, sumElim_dotProduct_sumElim, dotProduct_neg, ← sub_eq_add_neg,
    sub_eq_zero] using h

#print axioms equal_languages_iff_certificate

/-- The initial distribution and each transition row are separately
substochastic. Final weights are in the closed unit interval. -/
def admissible {A : Type} {m : ℕ} (B : A → Matrix (Fin m) (Fin m) ℝ)
    (α η : Fin m → ℝ) :=
  (∀ i, 0 ≤ α i) ∧ (∑ i, α i) ≤ 1 ∧ (∀ i, 0 ≤ η i ∧ η i ≤ 1) ∧
    (∀ a i j, 0 ≤ B a i j) ∧ ∀ a i, (∑ j, B a i j) ≤ 1

/-- For a finite alphabet the right side is a finite disjunction over candidate
sizes of systems of polynomial equations and inequalities, with no word quantifier. -/
theorem bounded_minimisation_iff_finite_certificate
    {A : Type} [Fintype A] {m : ℕ} (B : A → Matrix (Fin m) (Fin m) ℝ)
    (α η : Fin m → ℝ) (b : ℕ) :
    (∃ k : Fin (b+1), ∃ T : A → Matrix (Fin k.val) (Fin k.val) ℝ,
      ∃ β θ : Fin k.val → ℝ, admissible T β θ ∧
        ∀ w : List A, dotProduct α (wordColumn B η w) = dotProduct β (wordColumn T θ w)) ↔
    (∃ k : Fin (b+1), ∃ T : A → Matrix (Fin k.val) (Fin k.val) ℝ,
      ∃ β θ : Fin k.val → ℝ, admissible T β θ ∧
        ∃ F : Matrix (Fin (m+k.val+1)) (Sum (Fin m) (Fin k.val)) ℝ,
          F 0 = Sum.elim α β ∧ Matrix.mulVec F (Sum.elim η (-θ)) = 0 ∧
          ∃ D : A → Matrix (Fin (m+k.val+1)) (Fin (m+k.val+1)) ℝ,
            ∀ a, F * Matrix.fromBlocks (B a) 0 0 (T a) = D a * F) := by
  constructor
  · rintro ⟨k, T, β, θ, hadm, hw⟩
    obtain ⟨F, hf, hz, hs⟩ := (equal_languages_iff_certificate B T α η β θ).mp hw
    let D a := Classical.choose (hs a)
    have hD a := Classical.choose_spec (hs a)
    exact ⟨k,T,β,θ,hadm,F,hf,hz,D,hD⟩
  · rintro ⟨k, T, β, θ, hadm, F, hf, hz, D, hD⟩
    exact ⟨k, T, β, θ, hadm, (equal_languages_iff_certificate B T α η β θ).mpr
      ⟨F, hf, hz, fun a => ⟨D a,hD a⟩⟩⟩

#print axioms bounded_minimisation_iff_finite_certificate

end KWCertificate
