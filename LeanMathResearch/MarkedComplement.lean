module

public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Data.Int.ModEq
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Integral isometries carrying one marked vector to another in a quartic trace lattice. -/

@[expose] public section

namespace MarkedComplement

open Matrix

abbrev Vec := Fin 4 → ℤ
abbrev Mat := Matrix (Fin 4) (Fin 4) ℤ

def four {A : Type} (a b c d : A) (i : Fin 4) : A :=
  match i.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | _ => d

def B : Mat := four
  (four 4 1 3 7)
  (four 1 4 1 3)
  (four 3 1 4 1)
  (four 7 3 1 4)
def C : Mat := four
  (four 0 0 0 (-1))
  (four 1 0 0 1)
  (four 0 1 0 1)
  (four 0 0 1 1)
def v : Vec := four (-7) (-4) (-1) 5
def w : Vec := four (-382) (-1012) (-409) 923
def first : Mat := four
  (four 49 (-24) (-70) (-41))
  (four 130 (-62) (-185) (-107))
  (four 52 (-26) (-76) (-45))
  (four (-118) 57 170 99)
def second : Mat := four
  (four (-49) 4 (-91) (-160))
  (four (-130) 10 (-243) (-425))
  (four (-52) 5 (-97) (-170))
  (four 118 (-10) 221 386)
abbrev Isometry (T : Mat) := T.transpose * B * T = B
abbrev Mixed (T : Mat) := ∀ i j, (T * C) i j % 5 = (C ^ 5 * T) i j % 5
abbrev Pure (T : Mat) := ∀ (i j : Fin 4), T i j % 5 = (C ^ (5*j.val)) i 0 % 5

/-- Inverse of the companion action in the ordered power basis. -/
def invC : Mat := four
  (four 1 1 0 0)
  (four 1 0 1 0)
  (four 1 0 0 1)
  (four (-1) 0 0 0)

/-- The given integral Gram matrix is the trace pairing of the companion action
for f = X⁴ − X³ − X² − X + 1, using the involution α ↦ α⁻¹. -/
theorem power_trace :
    C^4-C^3-C^2-C+1=0 ∧ C*invC=1 ∧ invC*C=1 ∧
    ∀ (i j : Fin 4), B i j = Matrix.trace (C^i.val * invC^j.val) := by
  refine ⟨?_, by decide, by decide, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> decide
  · intro i j; fin_cases i <;> fin_cases j <;> decide

def pair (x y : Vec) : ℤ := dotProduct x (Matrix.mulVec B y)
def e : Vec := four 1 0 0 0
def h : Vec := four (-1) (-4) (-2) 2
def k : Vec := four 2 (-6) 11 (-5)
def coord (a b c : ℤ) : Vec := four (a-b+c) (-2*b-2*c) (-b+6*c) (b-3*c)

private theorem invariance (T : Mat) (hT : Isometry T) (x y : Vec) :
    pair (Matrix.mulVec T x) (Matrix.mulVec T y) = pair x y := by
  unfold pair
  rw [dotProduct_comm (Matrix.mulVec T x), ← dotProduct_transpose_mulVec]
  simpa only [mulVec_mulVec, Matrix.mul_assoc] using
    congrArg (fun A : Mat => dotProduct x (Matrix.mulVec A y)) hT

private theorem coords {x : Vec} (hx : pair v x = 0) : ∃ a b c : ℤ, x = coord a b c := by
  simp [four, pair,v,B, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at hx
  refine ⟨x 0 + (x 2+2*x 3) - (x 2+x 3)/3, x 2+2*x 3, (x 2+x 3)/3, ?_⟩
  funext i
  fin_cases i <;> simp [coord, four] <;> omega

private theorem squares (a b c : ℤ) :
    4 * pair (coord a b c) (coord a b c) =
      (4*a-2*b-c)^2+13*(2*b-c)^2+650*c^2 := by
  simp [four, pair, coord, B, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  ring

private theorem epair (a b c : ℤ) : pair e (coord a b c) = 4*a-2*b-c := by
  simp [four, pair, coord, e, B, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  ring

private theorem hpair (a b c : ℤ) : pair h (coord a b c) = 26*b-13*c := by
  simp [four, pair, coord, h, B, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  ring

private theorem smallThird (a b c : ℤ) (hq : pair (coord a b c) (coord a b c) ≤ 52) :
    c = 0 := by
  by_contra hc
  have hs : 1 ≤ c^2 := by
    have hp : 0 < c^2 := sq_pos_of_ne_zero hc
    omega
  nlinarith only [squares a b c, hq, hs, sq_nonneg (4*a-2*b-c), sq_nonneg (2*b-c)]

private theorem firstLine (x : Vec) (ho : pair v x = 0) (hn : pair x x = 4) :
    x = e ∨ x = -e := by
  obtain ⟨a,b,c,rfl⟩ := coords ho
  have hc := smallThird a b c (by omega)
  subst c
  have hb : b=0 := by
    by_contra hb
    have ht : 0 < b^2 := sq_pos_of_ne_zero hb
    nlinarith only [squares a b 0, hn, ht, sq_nonneg (4*a-2*b-0)]
  subst b
  have hs : a=1 ∨ a= -1 := by
    have hz : (a-1)*(a+1)=0 := by nlinarith only [squares a 0 0, hn]
    rcases mul_eq_zero.mp hz with h' | h' <;> omega
  rcases hs with rfl | rfl <;> decide

private theorem secondLine (x : Vec) (ho : pair v x = 0) (he : pair e x = 0)
    (hn : pair x x = 52) : x = h ∨ x = -h := by
  obtain ⟨a,b,c,rfl⟩ := coords ho
  have hc := smallThird a b c (by omega)
  subst c
  rw [epair] at he
  have hb : b = 2*a := by omega
  subst b
  have hs : a=1 ∨ a= -1 := by
    have hz : (a-1)*(a+1)=0 := by nlinarith only [squares a (2*a) 0, hn]
    rcases mul_eq_zero.mp hz with h' | h' <;> omega
  rcases hs with rfl | rfl <;> decide

private theorem lastLine (x : Vec) (ho : pair v x = 0) (he : pair e x = 0)
    (hh : pair h x = 0) (hn : pair x x = pair k k) : x = k ∨ x = -k := by
  obtain ⟨a,b,c,rfl⟩ := coords ho
  rw [epair] at he
  rw [hpair] at hh
  have hc : c = 2*b := by omega
  subst c
  have ha : a=b := by omega
  subst a
  have hk : pair k k = 650 := by decide
  rw [hk] at hn
  have hs : b=1 ∨ b= -1 := by
    have hz : (b-1)*(b+1)=0 := by nlinarith only [squares b b (2*b), hn]
    rcases mul_eq_zero.mp hz with h' | h' <;> omega
  rcases hs with rfl | rfl <;> decide

def stabilizerMate : Mat := four
  (four (-1) (-1) (-2) (-4))
  (four 0 (-1) (-2) (-2))
  (four 0 (-1) 0 (-1))
  (four 0 1 1 2)
def inverseFirst : Mat := four
  (four 61 (-46) (-65) (-54))
  (four 106 (-82) (-115) (-97))
  (four 86 (-65) (-91) (-76))
  (four (-136) 104 145 122)

private theorem detByLines (T U : Mat) (h₀ : Matrix.mulVec T v = Matrix.mulVec U v)
    (h₁ : Matrix.mulVec T e = Matrix.mulVec U e) (h₂ : Matrix.mulVec T h = Matrix.mulVec U h) (h₃ : Matrix.mulVec T k = Matrix.mulVec U k) : T = U := by
  ext i j
  have h₀' := congrFun h₀ i
  have h₁' := congrFun h₁ i
  have h₂' := congrFun h₂ i
  have h₃' := congrFun h₃ i
  simp [four, Matrix.mulVec,dotProduct,Fin.sum_univ_succ,v,e,h,k] at h₀' h₁' h₂' h₃'
  fin_cases j <;> dsimp <;> omega

private theorem pairingSign {T : Mat} {x y : Vec} (ht : Isometry T)
    (hz : Matrix.mulVec T x = x ∨ Matrix.mulVec T x = -x) (hxy : pair x y = 0) :
    pair x (Matrix.mulVec T y) = 0 := by
  have H := invariance T ht x y
  rw [hxy] at H
  rcases hz with h'|h' <;> rw [h'] at H
  · exact H
  · simpa [pair] using H

private theorem stabilizer (T : Mat) (ht : Isometry T) (hv : Matrix.mulVec T v = v) :
    T = 1 ∨ T = stabilizerMate := by
  have eL := firstLine (Matrix.mulVec T e) (pairingSign ht (Or.inl hv) (by decide))
    ((invariance T ht e e).trans (by decide))
  have hL := secondLine (Matrix.mulVec T h) (pairingSign ht (Or.inl hv) (by decide))
    (pairingSign ht eL (by decide)) ((invariance T ht h h).trans (by decide))
  have kL := lastLine (Matrix.mulVec T k) (pairingSign ht (Or.inl hv) (by decide))
    (pairingSign ht eL (by decide)) (pairingSign ht hL (by decide)) (invariance T ht k k)
  rcases eL with E|E <;> rcases hL with H|H <;> rcases kL with K|K
  all_goals first
    | exact Or.inl (detByLines T 1 (hv.trans (by decide)) (E.trans (by decide))
        (H.trans (by decide)) (K.trans (by decide)))
    | exact Or.inr (detByLines T stabilizerMate (hv.trans (by decide)) (E.trans (by decide))
        (H.trans (by decide)) (K.trans (by decide)))
    | have rv := congrFun hv 0
      have re := congrFun E 0
      have rh := congrFun H 0
      have rk := congrFun K 0
      simp [four, Matrix.mulVec,dotProduct,Fin.sum_univ_succ,v,e,h,k] at re rh rk rv
      omega

/-- Complete integral classification for the two marked vectors. -/
theorem classification (T : Mat) :
    (Isometry T ∧ Matrix.mulVec T v = w) ↔ T = first ∨ T = second := by
  constructor
  · rintro ⟨ht,hv⟩
    have hi : Isometry inverseFirst := by decide
    have hiw : Matrix.mulVec inverseFirst w = v := by decide
    have uiso : Isometry (inverseFirst*T) := by
      unfold Isometry at *
      rw [transpose_mul]
      calc
        _ = T.transpose * (inverseFirst.transpose * B * inverseFirst) * T := by
          simp only [Matrix.mul_assoc]
        _ = _ := by rw [hi,ht]
    have uv : Matrix.mulVec (inverseFirst*T) v = v := by rw [← mulVec_mulVec,hv,hiw]
    have inv : first*inverseFirst=1 := by decide
    have restore : first*(inverseFirst*T)=T := by rw [← Matrix.mul_assoc, inv, Matrix.one_mul]
    rcases stabilizer _ uiso uv with h'|h'
    · left; rw [← restore,h',Matrix.mul_one]
    · right; rw [← restore,h']; decide
  · intro hT
    rcases hT with rfl|rfl <;> decide

/-- Exactly one of the integral marked isometries intertwines multiplication by α and α⁵ mod 5. -/
theorem mixed_unique (T : Mat) :
    (Isometry T ∧ Matrix.mulVec T v = w ∧ Mixed T) ↔ T = first := by
  constructor
  · rintro ⟨hi,hv,hm⟩
    rcases (classification T).mp ⟨hi,hv⟩ with H|H
    · exact H
    · subst T
      exact False.elim ((by decide : ¬Mixed second) hm)
  · rintro rfl
    decide

/-- No integral marked isometry realizes the prescribed pure Frobenius on the power basis. -/
theorem pure_impossible : ¬∃ T : Mat, Isometry T ∧ Matrix.mulVec T v = w ∧ Pure T := by
  rintro ⟨T,hi,hv,hp⟩
  rcases (classification T).mp ⟨hi,hv⟩ with H|H <;> subst T
  · exact (by decide : ¬Pure first) hp
  · exact (by decide : ¬Pure second) hp

/-- A second endpoint selected so the local Frobenius mark, including the endpoint,
is realizable at every finite 5-adic precision. -/
def other : Vec := four (-949) (-268) 773 155
def globalMove : Mat := four
  (four 6 7 (-281) (-232))
  (four 2 1 (-80) (-66))
  (four (-4) (-5) 230 191)
  (four (-1) (-1) 46 38)
def undo : Mat := four
  (four (-34) (-41) 8 (-319))
  (four (-8) (-11) 2 (-78))
  (four (-29) (-35) 6 (-268))
  (four 34 41 (-7) 314)
/-- The rational local move has this numerator and denominator prime to 5. -/
def num : Mat := four
  (four (-566017968) 13148760828 (-25132913448) (-23621919500))
  (four (-108706780) 3796429770 (-6868118754) (-6486851350))
  (four 307891560 (-10748855236) 20366169588 18974580848)
  (four 82479510 (-2158621171) 4072906429 3828969835)

def den : ℤ := 149219812

private theorem separate : ¬∃ T : Mat, Isometry T ∧ Matrix.mulVec T v = other ∧ Pure T := by
  rintro ⟨T, ht, hv, hp⟩
  have hi : Isometry undo := by decide
  have hu : Isometry (undo*T) := by
    unfold Isometry at *
    rw [transpose_mul]
    calc
      _ = T.transpose * (undo.transpose * B * undo) * T := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hi, ht]
  have hfix : Matrix.mulVec (undo*T) v = v := by
    rw [← mulVec_mulVec,hv]
    decide
  have inv : globalMove*undo=1 := by decide
  have back : globalMove*(undo*T)=T := by rw [← Matrix.mul_assoc, inv, Matrix.one_mul]
  rcases stabilizer _ hu hfix with h1|h2
  · rw [h1,Matrix.mul_one] at back
    rw [← back] at hp
    exact (by decide : ¬Pure globalMove) hp
  · rw [h2] at back
    rw [← back] at hp
    exact (by decide : ¬Pure (globalMove*stabilizerMate)) hp

/-- Clearing a denominator prime to 5 yields an actual 5-integral isometry
mapping the endpoint exactly, with the prescribed residue on the full lattice. -/
theorem rational_witness :
    den % 5 = 2 ∧ num.transpose * B * num = (den ^ 2) • B ∧
    Matrix.mulVec num v = den • other ∧
    ∀ (i j : Fin 4), num i j % 5 = (den * (C ^ (5*j.val)) i 0) % 5 := by
  decide

/-- The endpoint and its entire Frobenius mark agree at every 5-power level.
An unmarked global isometry exists, but every integral global choice fails the mark. -/
theorem marked_local_global_failure :
    (∃ T : Mat, Isometry T ∧ Matrix.mulVec T v = other) ∧
    (∀ n : ℕ, ∃ T : Mat,
      (∀ i j, Int.ModEq ((5:ℤ)^(n+1)) ((T.transpose * B * T) i j) (B i j)) ∧
      (∀ i, Int.ModEq ((5:ℤ)^(n+1)) (Matrix.mulVec T v i) (other i)) ∧ Pure T) ∧
    ¬∃ T : Mat, Isometry T ∧ Matrix.mulVec T v = other ∧ Pure T := by
  refine ⟨⟨globalMove, by decide, by decide⟩, ?_, separate⟩
  intro n
  obtain ⟨_hden,hn,hv,hf⟩ := rational_witness
  have cop : IsCoprime den (5:ℤ) := ⟨3,-89531887,by decide⟩
  have cp : IsCoprime den ((5:ℤ)^(n+1)) := cop.pow_right
  obtain ⟨a,b,hab⟩ := cp
  have ha : Int.ModEq ((5:ℤ)^(n+1)) (a*den) 1 := by
    apply Int.modEq_iff_dvd.mpr
    exact ⟨b, by linarith only [hab, mul_comm b ((5:ℤ)^(n+1))]⟩
  have hdvd : (5:ℤ) ∣ (5:ℤ)^(n+1) := ⟨5^n, by rw [pow_succ, mul_comm]⟩
  have ha5 := Int.ModEq.of_dvd hdvd ha
  refine ⟨a • num, ?_, ?_, ?_⟩
  · intro i j
    rw [Matrix.transpose_smul,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,hn]
    change Int.ModEq _ (a*(a*(den^2*B i j))) (B i j)
    have hm := (ha.pow 2).mul_right (B i j)
    convert hm using 1 <;> ring
  · intro i
    rw [Matrix.smul_mulVec,hv]
    change Int.ModEq _ (a*(den*other i)) (other i)
    simpa [mul_assoc] using ha.mul_right (other i)
  · intro i j
    change Int.ModEq 5 (a * num i j) ((C ^ (5*j.val)) i 0)
    have hm : Int.ModEq 5 (num i j) (den * (C ^ (5*j.val)) i 0) := hf i j
    apply (hm.mul_left a).trans
    simpa [mul_assoc] using ha5.mul_right ((C ^ (5*j.val)) i 0)

end MarkedComplement
