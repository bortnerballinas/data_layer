module

public import LeanMathResearch.MarkedComplement

@[expose] public section

/-! A marked local–global failure within a single rational square class of transports. -/
namespace SquareMark

open MarkedComplement

private def four {A : Type} (a b c d : A) (i : Fin 4) : A :=
  match i.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | _ => d

def base : Mat := four
  (four (-6) 36 (-258) (-221)) (four (-2) 11 (-72) (-62))
  (four 4 (-30) 209 178) (four 1 (-6) 42 36)

def d : ℤ := 5566638073328836

def N : Mat := four
  (four 3661982246880230 (-3362314026274511) (-8855904153562389) (-7127550208760135))
  (four 5892166932766832 2057121332261100 4516416572715280 6344703627562432)
  (four 1895933850791556 (-5115989197462038) 462820549603126 (-2459247471606594))
  (four (-2345997971759496) 3675461700207108 1948663605118560 5612342994054940)

/-- Clearing the denominator of a rational isometry fixing v.  Composing its
square with one global integral transport gives the exact required residue. -/
theorem square_certificate :
    Isometry base ∧ Matrix.mulVec base v = other ∧ d % 5 = 1 ∧
    N.transpose * B * N = (d^2) • B ∧ Matrix.mulVec N v = d • v ∧
    Pure (base * (N*N)) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_⟩
  intro i j
  fin_cases i <;> fin_cases j <;> decide

/-- All orders of 5-adic accuracy are realizable in the square of the marked
source stabilizer attached to one fixed, integral global transport. -/
theorem same_square_class_failure :
    ∃ A : Mat, Isometry A ∧ Matrix.mulVec A v = other ∧
      (∀ n : ℕ, ∃ U : Mat,
        (∀ i j, Int.ModEq ((5:ℤ)^(n+1)) ((U.transpose * B * U) i j) (B i j)) ∧
        (∀ i, Int.ModEq ((5:ℤ)^(n+1)) (Matrix.mulVec U v i) (v i)) ∧
        Pure (A * (U * U))) ∧
      ¬∃ T : Mat, Isometry T ∧ Matrix.mulVec T v = other ∧ Pure T := by
  obtain ⟨hb,hy,hd,hq,hv,hp⟩ := square_certificate
  refine ⟨base,hb,hy,?_,marked_local_global_failure.2.2⟩
  intro n
  have hc : IsCoprime d (5 : ℤ) := ⟨1,-1113327614665767,by decide⟩
  have hc' : IsCoprime d ((5:ℤ)^(n+1)) := hc.pow_right
  obtain ⟨a,b,hab⟩ := hc'
  have ha : Int.ModEq ((5:ℤ)^(n+1)) (a*d) 1 := by
    apply Int.modEq_iff_dvd.mpr
    exact ⟨b,by linarith only [hab, mul_comm b ((5:ℤ)^(n+1))]⟩
  have hdvd : (5:ℤ) ∣ (5:ℤ)^(n+1) := ⟨5^n, by rw [pow_succ,mul_comm]⟩
  have ha5 := Int.ModEq.of_dvd hdvd ha
  have h1 : Int.ModEq 5 a 1 := by
    have h2 : Int.ModEq 5 d 1 := hd
    exact ((by simpa using h2.mul_left a : Int.ModEq 5 (a*d) a).symm).trans ha5
  refine ⟨a • N,?_,?_,?_⟩
  · intro i j
    rw [Matrix.transpose_smul,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,hq]
    change Int.ModEq _ (a*(a*(d^2*B i j))) (B i j)
    have hm := (ha.pow 2).mul_right (B i j)
    convert hm using 1 <;> ring
  · intro i
    rw [Matrix.smul_mulVec,hv]
    change Int.ModEq _ (a*(d*v i)) (v i)
    simpa [mul_assoc] using ha.mul_right (v i)
  · intro i j
    rw [Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_smul,Matrix.mul_smul]
    change Int.ModEq 5 (a*(a*((base*(N*N)) i j))) ((C^(5*j.val)) i 0)
    have hm := (h1.pow 2).mul_right ((base*(N*N)) i j)
    apply Int.ModEq.trans _ (hp i j)
    convert hm using 1 <;> ring

end SquareMark
