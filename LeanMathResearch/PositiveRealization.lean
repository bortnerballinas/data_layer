module

public import Mathlib.Basic.NNReal.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Tactic

@[expose] public section


/-! Extracting the internal states of a marked nonnegative automaton.
The left marker is read first, followed by any number of ticks and a right marker.
All weights are nonnegative reals. The marker matrices, initial and final weights
are arbitrary. The three zero conditions follow from zero acceptance on the
empty word, on a left marker followed by ticks, and on ticks followed by a
right marker. No stochastic normalization is needed for this direction. -/

namespace MarkedPositive

/-- Weights after a left marker, in row-vector convention. -/
def afterLeft {n m : ℕ} (a : Fin n → NNReal) (L : Fin m → Fin n → Fin n → NNReal)
    (i : Fin m) (q : Fin n) : NNReal := ∑ k, a k * L i k q

/-- Weights for a right marker followed by immediate acceptance. -/
def beforeRight {n p : ℕ} (b : Fin n → NNReal) (R : Fin p → Fin n → Fin n → NNReal)
    (j : Fin p) (q : Fin n) : NNReal := ∑ k, R j q k * b k

/-- Forward propagation, summing predecessor states over a chosen state set. -/
def forward {n : ℕ} (S : Finset (Fin n)) (A : Fin n → Fin n → NNReal)
    (v : Fin n → NNReal) (t : ℕ) : Fin n → NNReal :=
  Nat.rec v (fun _ prev q => ∑ k ∈ S, prev k * A k q) t

theorem forward_succ {n : ℕ} (S : Finset (Fin n)) (A : Fin n → Fin n → NNReal)
    (v : Fin n → NNReal) (t : ℕ) (q : Fin n) :
    forward S A v (t+1) q = ∑ k ∈ S, forward S A v t k * A k q := rfl

/-- Backward propagation on all states. -/
def backward {n : ℕ} (A : Fin n → Fin n → NNReal) (v : Fin n → NNReal) (t : ℕ) :
    Fin n → NNReal := Nat.rec v (fun _ prev q => ∑ k, A q k * prev k) t

/-- The response on a left marker, t ticks and a right marker.
Only values of the boundary vectors and transition matrix on S enter this sum. -/
def response {n m p : ℕ} (S : Finset (Fin n)) (A : Fin n → Fin n → NNReal)
    (u : Fin m → Fin n → NNReal) (v : Fin p → Fin n → NNReal)
    (i : Fin m) (j : Fin p) (t : ℕ) : NNReal := ∑ q ∈ S, forward S A (u i) t q * v j q

/-- Three necessary zero-word conditions for the marked language. -/
def boundaryZeros {n m p : ℕ} (a b : Fin n → NNReal) (A : Fin n → Fin n → NNReal)
    (u : Fin m → Fin n → NNReal) (v : Fin p → Fin n → NNReal) :=
  (∑ q, a q * b q) = 0 ∧
  (∀ i t, (∑ q, forward Finset.univ A (u i) t q * b q) = 0) ∧
  (∀ j t, (∑ q, a q * backward A (v j) t q) = 0)

private theorem zeroTerm {n : ℕ} {f : Fin n → NNReal} (h : ∑ q, f q = 0) (q : Fin n) :
    f q = 0 := by
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => (zero_le : 0 ≤ f k))).1 h q (Finset.mem_univ q)

private theorem forward_zero {n : ℕ} (A : Fin n → Fin n → NNReal)
    (u : Fin n → NNReal) (hu : ∀ q, u q = 0) (t : ℕ) (q : Fin n) :
    forward Finset.univ A u t q = 0 := by
  induction t generalizing q with
  | zero => exact hu q
  | succ t ih => simp [forward_succ, ih]

/-- The all-time extraction used in the lower bound of volumes VII and VIII.
The same restricted transition weights work simultaneously for every i, j and t. -/
theorem extract_internal_states {n m p : ℕ} (a b : Fin n → NNReal)
    (A : Fin n → Fin n → NNReal) (L : Fin m → Fin n → Fin n → NNReal)
    (R : Fin p → Fin n → Fin n → NNReal)
    (hz : boundaryZeros a b A (afterLeft a L) (beforeRight b R))
    (hn : ∃ i j t, response Finset.univ A (afterLeft a L) (beforeRight b R) i j t ≠ 0) :
    ∃ S : Finset (Fin n), S.card + 2 ≤ n ∧ ∀ i j t,
      response S A (afterLeft a L) (beforeRight b R) i j t =
      response Finset.univ A (afterLeft a L) (beforeRight b R) i j t := by
  classical
  let u := afterLeft a L
  let v := beforeRight b R
  obtain ⟨hempty, hprefix, hsuffix⟩ := hz
  obtain ⟨i₀, j₀, t₀, hnon⟩ := hn
  change response Finset.univ A u v i₀ j₀ t₀ ≠ 0 at hnon
  have ha : ∃ s, a s ≠ 0 := by
    by_contra! h
    have hu : ∀ k, u i₀ k = 0 := by simp [u, afterLeft, h]
    exact hnon (by simp [response, forward_zero A (u i₀) hu])
  have hb : ∃ e, b e ≠ 0 := by
    by_contra! h
    exact hnon (by simp [response, v, beforeRight, h])
  obtain ⟨s, hs⟩ := ha
  obtain ⟨e, he⟩ := hb
  have hse : e ≠ s := by
    intro h
    subst e
    exact (mul_ne_zero hs he) (zeroTerm hempty s)
  let past := fun q => ∃ i t, forward Finset.univ A (u i) t q ≠ 0
  let future := fun q => ∃ j t, backward A (v j) t q ≠ 0
  let S := Finset.univ.filter (fun q => past q ∧ future q)
  have memS : ∀ q, q ∈ S ↔ past q ∧ future q := by simp [S]
  have ns : s ∉ S := by
    intro h
    obtain ⟨j, t, ht⟩ := ((memS s).1 h).2
    exact (mul_ne_zero hs ht) (zeroTerm (hsuffix j t) s)
  have ne : e ∉ S := by
    intro h
    obtain ⟨i, t, ht⟩ := ((memS e).1 h).1
    exact (mul_ne_zero ht he) (zeroTerm (hprefix i t) e)
  have hsall : s ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ s
  have heall : e ∈ (Finset.univ.erase s) := Finset.mem_erase.mpr ⟨hse, Finset.mem_univ e⟩
  have hsub : S ⊆ (Finset.univ.erase s).erase e := by
    intro q hq
    apply Finset.mem_erase.mpr
    constructor
    · intro h
      subst q; exact ne hq
    · apply Finset.mem_erase.mpr
      constructor
      · intro h
        subst q; exact ns hq
      · exact Finset.mem_univ q
  have hcard := Finset.card_le_card hsub
  have hcard₁ := Finset.card_erase_add_one hsall
  have hcard₂ := Finset.card_erase_add_one heall
  simp only [Finset.card_univ, Fintype.card_fin] at hcard₁
  refine ⟨S, by omega, ?_⟩
  have backstep : ∀ k q, A k q ≠ 0 → future q → future k := by
    intro k q hA hq
    obtain ⟨j, t, ht⟩ := hq
    refine ⟨j, t+1, ?_⟩
    intro hz'
    exact (mul_ne_zero hA ht) (zeroTerm hz' q)
  have retain : ∀ i t q, q ∈ S →
      forward Finset.univ A (u i) t q = forward S A (u i) t q := by
    intro i t
    induction t with
    | zero => intro q hq; rfl
    | succ t ih =>
      intro q hq
      simp only [forward_succ]
      calc
        _ = ∑ k ∈ S, forward Finset.univ A (u i) t k * A k q := by
          symm
          apply Finset.sum_subset (Finset.subset_univ S)
          intro k _ hk
          by_contra hnz
          have hp := (mul_ne_zero_iff.mp hnz)
          exact hk ((memS k).2 ⟨⟨i,t,hp.1⟩, backstep k q hp.2 ((memS q).1 hq).2⟩)
        _ = _ := Finset.sum_congr rfl (fun k hk => by rw [ih k hk])
  intro i j t
  change response S A u v i j t = response Finset.univ A u v i j t
  unfold response
  calc
    _ = ∑ k ∈ S, forward Finset.univ A (u i) t k * v j k :=
      Finset.sum_congr rfl (fun k hk => by rw [retain i t k hk])
    _ = _ := by
      apply Finset.sum_subset (Finset.subset_univ S)
      intro k _ hk
      by_contra hnz
      have hp := mul_ne_zero_iff.mp hnz
      exact hk ((memS k).2 ⟨⟨i,t,hp.1⟩, ⟨j,0,hp.2⟩⟩)

/-- Three disjoint sorts of input symbols for the complete word language. -/
inductive Mark (m p : ℕ) where
  | left (i : Fin m)
  | tick
  | right (j : Fin p)

def symbolStep {n m p : ℕ} (A : Fin n → Fin n → NNReal)
    (L : Fin m → Fin n → Fin n → NNReal) (R : Fin p → Fin n → Fin n → NNReal) :
    Mark m p → Fin n → Fin n → NNReal
  | Mark.left i => L i
  | Mark.tick => A
  | Mark.right j => R j

def ticks (m p t : ℕ) : List (Mark m p) := List.replicate t Mark.tick

def markedWord {m p : ℕ} (i : Fin m) (j : Fin p) (t : ℕ) : List (Mark m p) :=
  List.cons (Mark.left i) (List.append (ticks m p t) [Mark.right j])

/-- Standard weighted-word evaluation, with right boundary b at the empty suffix. -/
def suffixValue {n m p : ℕ} (T : Mark m p → Fin n → Fin n → NNReal)
    (b : Fin n → NNReal) (w : List (Mark m p)) : Fin n → NNReal :=
  w.foldr (fun x next q => ∑ k, T x q k * next k) b

theorem suffix_nil {n m p : ℕ} (T : Mark m p → Fin n → Fin n → NNReal)
    (b : Fin n → NNReal) (q : Fin n) : suffixValue T b [] q = b q := rfl

theorem suffix_cons {n m p : ℕ} (T : Mark m p → Fin n → Fin n → NNReal)
    (b : Fin n → NNReal) (x : Mark m p) (xs : List (Mark m p)) (q : Fin n) :
    suffixValue T b (List.cons x xs) q = ∑ k, T x q k * suffixValue T b xs k := rfl

def accept {n m p : ℕ} (a b : Fin n → NNReal)
    (T : Mark m p → Fin n → Fin n → NNReal) (w : List (Mark m p)) : NNReal :=
  ∑ q, a q * suffixValue T b w q

private theorem sum_swap {n : ℕ} (X : Fin n → Fin n → NNReal) (u z : Fin n → NNReal) :
    (∑ q, (∑ k, u k * X k q) * z q) = ∑ k, u k * ∑ q, X k q * z q := by
  simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

private theorem back_last {n : ℕ} (A : Fin n → Fin n → NNReal)
    (z : Fin n → NNReal) (t : ℕ) (q : Fin n) :
    backward A (fun k => ∑ l, A k l * z l) t q = backward A z (t+1) q := by
  induction t generalizing q with
  | zero => rfl
  | succ t ih => exact Finset.sum_congr rfl (fun k _ => congrArg (fun x => A q k * x) (ih k))

private theorem pair_ticks {n : ℕ} (A : Fin n → Fin n → NNReal)
    (u z : Fin n → NNReal) (t : ℕ) :
    (∑ q, forward Finset.univ A u t q * z q) = ∑ q, u q * backward A z t q := by
  induction t generalizing z with
  | zero => rfl
  | succ t ih =>
    calc
      _ = ∑ k, forward Finset.univ A u t k * ∑ q, A k q * z q :=
        sum_swap A (forward Finset.univ A u t) z
      _ = _ := by rw [ih]; simp only [back_last]

private theorem suffix_ticks {n m p : ℕ} (T : Mark m p → Fin n → Fin n → NNReal)
    (b : Fin n → NNReal) (w : List (Mark m p)) (t : ℕ) (q : Fin n) :
    suffixValue T b (List.append (ticks m p t) w) q =
      backward (T Mark.tick) (suffixValue T b w) t q := by
  induction t generalizing q with
  | zero => rfl
  | succ t ih =>
    have hw : List.append (ticks m p (t+1)) w = List.cons Mark.tick (List.append (ticks m p t) w) := by
      simp [ticks, List.replicate_succ, List.append_eq]
    rw [hw, suffix_cons]
    exact Finset.sum_congr rfl (fun k _ => congrArg (fun x => T Mark.tick q k * x) (ih k))

private theorem enter_ticks {n m p : ℕ} (a b : Fin n → NNReal)
    (A : Fin n → Fin n → NNReal) (L : Fin m → Fin n → Fin n → NNReal)
    (R : Fin p → Fin n → Fin n → NNReal) (i : Fin m) (t : ℕ) (w : List (Mark m p)) :
    accept a b (symbolStep A L R) (List.cons (Mark.left i) (List.append (ticks m p t) w)) =
    ∑ q, forward Finset.univ A (afterLeft a L i) t q * suffixValue (symbolStep A L R) b w q := by
  rw [pair_ticks]
  unfold accept
  simp only [suffix_cons, suffix_ticks]
  exact (sum_swap (L i) a (backward A (suffixValue (symbolStep A L R) b w) t)).symm

/-- For every nonzero complete word language supported on a left marker, ticks, and a right
marker, removing at least two states preserves all marked responses exactly. -/
theorem marked_language_lower_bound {n m p : ℕ} (a b : Fin n → NNReal)
    (A : Fin n → Fin n → NNReal) (L : Fin m → Fin n → Fin n → NNReal)
    (R : Fin p → Fin n → Fin n → NNReal)
    (hs : ∀ w, accept a b (symbolStep A L R) w ≠ 0 → ∃ i j t, w = markedWord i j t)
    (hn : ∃ w, accept a b (symbolStep A L R) w ≠ 0) :
    ∃ S : Finset (Fin n), S.card + 2 ≤ n ∧ ∀ i j t,
      response S A (afterLeft a L) (beforeRight b R) i j t =
      accept a b (symbolStep A L R) (markedWord i j t) := by
  let T := symbolStep A L R
  let u := afterLeft a L
  let v := beforeRight b R
  have hword : ∀ i j t, accept a b T (markedWord i j t) = response Finset.univ A u v i j t := by
    intro i j t
    exact enter_ticks a b A L R i t [Mark.right j]
  have hz : boundaryZeros a b A u v := by
    refine ⟨?_, ?_, ?_⟩
    · change accept a b T [] = 0
      by_contra h
      obtain ⟨i,j,t,h⟩ := hs [] h
      simp [markedWord] at h
    · intro i t
      have h0 : accept a b T (List.cons (Mark.left i) (ticks m p t)) = 0 := by
        by_contra h
        obtain ⟨i',j',t',h⟩ := hs _ h
        have hmem : Mark.right j' ∈ List.cons (Mark.left i) (ticks m p t) := by
          rw [h]
          simp [markedWord]
        simp [ticks] at hmem
      have he := enter_ticks a b A L R i t []
      have he' : accept a b T (List.cons (Mark.left i) (ticks m p t)) =
          ∑ q, forward Finset.univ A (u i) t q * b q := by
        simpa only [List.append_eq, List.append_nil, suffix_nil, T, u] using he
      exact he'.symm.trans h0
    · intro j t
      have h0 : accept a b T (List.append (ticks m p t) [Mark.right j]) = 0 := by
        by_contra h
        obtain ⟨i',j',t',h⟩ := hs _ h
        have hmem : Mark.left i' ∈ List.append (ticks m p t) [Mark.right j] := by
          rw [h]
          simp [markedWord]
        simp [ticks] at hmem
      unfold accept at h0
      simp only [suffix_ticks] at h0
      exact h0
  obtain ⟨w, h⟩ := hn
  obtain ⟨i, j, t, hw⟩ := hs w h
  subst w
  have hnz : response Finset.univ A u v i j t ≠ 0 := by rw [← hword]; exact h
  obtain ⟨S, hsize, hkeep⟩ := extract_internal_states a b A L R hz ⟨i,j,t,hnz⟩
  exact ⟨S, hsize, fun x y k => (hkeep x y k).trans (hword x y k).symm⟩

#print axioms extract_internal_states
#print axioms marked_language_lower_bound
end MarkedPositive
