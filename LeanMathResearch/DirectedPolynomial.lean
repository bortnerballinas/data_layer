module

public import LeanMathResearch.DirectedBall

@[expose] public section

namespace DirectedPolynomial

universe u

open DirectedBall

variable {G : Type u} [Group G] [DecidableEq G]

private theorem forward_card_mono (A : Finset G) : Monotone (fun n => (forward A n).card) :=
  monotone_nat_of_le_succ (fun n => Finset.card_le_card (forward_mono A n))

/-- An interval of radii below half the symmetric comparison ball must accumulate
at least its length times the initial volume, after multiplying the boundary by 2r. -/
private theorem portion (A : Finset G) (a m r : ℕ)
    (small : 2 * (forward A (a+m)).card ≤ (symmetric A r).card) :
    m * (forward A a).card ≤ 2*r*((forward A (a+m)).card - (forward A a).card) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have inc : (forward A (a+m)).card ≤ (forward A (a+m+1)).card :=
      forward_card_mono A (Nat.le_succ (a+m))
    have old : (forward A a).card ≤ (forward A (a+m)).card :=
      forward_card_mono A (Nat.le_add_right a m)
    have sh : 2 * (forward A (a+m)).card ≤ (symmetric A r).card :=
      le_trans (Nat.mul_le_mul_left 2 inc) small
    have first := ih sh
    have next := (old.trans (boundary A (a+m) r sh))
    rw [Nat.succ_mul]
    have sum := Nat.add_le_add first next
    rw [← Nat.mul_add] at sum
    have dif : (forward A (a+m)).card - (forward A a).card +
          ((forward A ((a+m)+1)).card - (forward A (a+m)).card) =
        (forward A ((a+m)+1)).card - (forward A a).card := by omega
    simpa only [dif, Nat.add_succ] using sum

/-- Comparison at every integer scale. A polynomial lower bound on the symmetric
balls of any group forces the same degree lower bound on positive words in the
original generators alone. -/
theorem polynomial_lower_transfer (A : Finset G) (d C : ℕ) (hd : 0 < d) (hC : 0 < C)
    (hB : ∀ n : ℕ, n^d ≤ (symmetric A (C*n)).card) :
    ∀ n : ℕ, n^d ≤ (forward A ((12*C*3^d)*n)).card := by
  let D := 12*C*3^d
  change ∀ n, n^d ≤ (forward A (D*n)).card
  have one (m : ℕ) : 1 ≤ (forward A m).card := by
    apply Finset.card_pos.mpr
    exact ⟨1, Finset.one_mem_pow (Finset.mem_insert_self 1 A)⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases tiny : n ≤ 1
    · interval_cases n
      · simp [Nat.zero_pow hd]
      · simpa using one D
    have hn : 0 < n := by omega
    let k := n / 2
    have hk : 0 < k := by dsimp [k]; omega
    have kn : k < n := by dsimp [k]; omega
    have n3 : n ≤ 3*k := by dsimp [k]; omega
    have dk : k ≤ n-k := by dsimp [k]; omega
    have hstart := ih k kn
    by_contra! below
    let r := C * (2*n)
    have twice : 2 ≤ (2 : ℕ)^d := by
      obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
      rw [pow_succ]
      have : 0 < (2 : ℕ)^e := by positivity
      omega
    have hb : 2 * (forward A (D*n)).card ≤ (symmetric A r).card := by
      calc
        _ ≤ 2 * n^d := Nat.mul_le_mul_left _ below.le
        _ ≤ 2^d * n^d := Nat.mul_le_mul_right _ twice
        _ = (2*n)^d := (Nat.mul_pow ..).symm
        _ ≤ _ := hB _
    let m := D*(n-k)
    have tim : D*k+m = D*n := by
      change D*k+D*(n-k)=_
      rw [← Nat.mul_add]; congr 1; omega
    have step := portion A (D*k) m r (tim.symm ▸ hb)
    rw [tim] at step
    have lower : 2*r*n^d ≤ m*(forward A (D*k)).card := by
      calc
        2*r*n^d ≤ (12*C*k)*((3*k)^d) := by
          apply Nat.mul_le_mul
          · change 2*(C*(2*n)) ≤ _
            nlinarith [Nat.mul_le_mul_left (4*C) n3]
          · exact Nat.pow_le_pow_left n3 _
        _ = (D*k)*k^d := by dsimp [D]; rw [Nat.mul_pow]; ring
        _ ≤ m*(forward A (D*k)).card := by
          exact Nat.mul_le_mul (Nat.mul_le_mul_left _ dk) hstart
    have hp : 0 < 2*r := by dsimp [r]; positivity
    have hlt : (forward A (D*n)).card - (forward A (D*k)).card < n^d :=
      (Nat.sub_le ..).trans_lt below
    exact (not_lt_of_ge (lower.trans step)) (Nat.mul_lt_mul_of_pos_left hlt hp)

/-- At the very same radii, the directed word balls inherit every integer polynomial
lower growth degree of the symmetric word balls. The conclusion is pointwise for all n. -/
theorem same_degree_lower_bound (A : Finset G) (d : ℕ) (hd : 0 < d)
    (symmetric_lower : ∃ L : ℕ, 0 < L ∧ ∀ n : ℕ, n^d ≤ L*(symmetric A n).card) :
    ∃ K : ℕ, 0 < K ∧ ∀ n : ℕ, n^d ≤ K*(forward A n).card := by
  obtain ⟨L, hL, hb⟩ := symmetric_lower
  have scaled (n : ℕ) : n^d ≤ (symmetric A (L*n)).card := by
    have le : L*n^d ≤ L*(symmetric A (L*n)).card := calc
      _ ≤ L^d*n^d := Nat.mul_le_mul_right _ (Nat.le_self_pow hd.ne' L)
      _ = (L*n)^d := (Nat.mul_pow ..).symm
      _ ≤ _ := hb _
    exact Nat.le_of_mul_le_mul_left le hL
  let D := 12*L*3^d
  have hD : 0 < D := by dsimp [D]; positivity
  have main : ∀ n, n^d ≤ (forward A (D*n)).card :=
    polynomial_lower_transfer A d L hd hL scaled
  refine ⟨(2*D)^d, by positivity, fun n => ?_⟩
  by_cases tiny : n < D
  · have one : 1 ≤ (forward A n).card := Finset.card_pos.mpr
        ⟨1, Finset.one_mem_pow (Finset.mem_insert_self 1 A)⟩
    calc
      n^d ≤ (2*D)^d := Nat.pow_le_pow_left (by omega) _
      _ ≤ (2*D)^d * (forward A n).card := by simpa using Nat.mul_le_mul_left ((2*D)^d) one
  let q := n/D
  have qpos : 0 < q := Nat.div_pos (Nat.le_of_not_gt tiny) hD
  have lower : q^d ≤ (forward A n).card := by
    apply (main q).trans
    apply forward_card_mono A
    simpa [q, Nat.mul_comm] using Nat.div_mul_le_self n D
  have len : n ≤ (2*D)*q := by
    have a : n < D*(q+1) := Nat.lt_mul_div_succ n hD
    have b : D*(q+1) ≤ D*(2*q) := Nat.mul_le_mul_left _ (by omega)
    calc
      _ ≤ D*(2*q) := a.le.trans b
      _ = _ := by ring
  calc
    n^d ≤ ((2*D)*q)^d := Nat.pow_le_pow_left len _
    _ = (2*D)^d * q^d := Nat.mul_pow .. 
    _ ≤ _ := Nat.mul_le_mul_left _ lower

end DirectedPolynomial
