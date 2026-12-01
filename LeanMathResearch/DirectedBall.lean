module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Tactic

@[expose] public section

open scoped Pointwise BigOperators

namespace DirectedBall

universe u

variable {G : Type u} [Group G] [DecidableEq G]

def good (F : Finset G) (g : G) := F.filter (fun x => g * x ∈ F)
def bad (F : Finset G) (g : G) := F.filter (fun x => g * x ∉ F)

theorem card_split (F : Finset G) (g : G) : (good F g).card + (bad F g).card = F.card :=
  Finset.card_filter_add_card_filter_not _

theorem good_inv_le (F : Finset G) (g : G) : (good F g).card ≤ (good F g⁻¹).card := by
  apply Finset.card_le_card_of_injOn (fun x => g*x)
  · intro x hx
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨h2, by simpa using h1⟩
  · intro x _ y _ h; exact mul_left_cancel h

theorem bad_inv (F : Finset G) (g : G) : (bad F g⁻¹).card = (bad F g).card := by
  have h := good_inv_le F g
  have h' : (good F g⁻¹).card ≤ (good F g).card := by simpa using good_inv_le F g⁻¹
  have hs := card_split F g
  have hs' := card_split F g⁻¹
  omega

theorem bad_mul (F : Finset G) (s t : G) :
    (bad F (s*t)).card ≤ (bad F t).card + (bad F s).card := by
  let D := bad F (s*t)
  have h₁ : (D.filter (fun x => t*x ∈ F)).card ≤ (bad F s).card := by
    apply Finset.card_le_card_of_injOn (fun x => t*x)
    · intro x hx
      obtain ⟨hm, hy⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hy, by simpa [mul_assoc] using (Finset.mem_filter.mp hm).2⟩
    · intro x _ y _ h; exact mul_left_cancel h
  have h₂ : (D.filter (fun x => t*x ∉ F)).card ≤ (bad F t).card := by
    apply Finset.card_le_card
    intro x hx
    obtain ⟨hm, hy⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hm).1, hy⟩
  have h₃ : (D.filter (fun x => t*x ∈ F)).card + (D.filter (fun x => t*x ∉ F)).card = D.card := Finset.card_filter_add_card_filter_not _
  change D.card ≤ _
  omega

def forward (A : Finset G) (n : ℕ) := (insert 1 A)^n
def symmetric (A : Finset G) (r : ℕ) := ((insert 1 A) ∪ (insert 1 A)⁻¹)^r

theorem next_mem {A : Finset G} {n : ℕ} {a x : G} (ha : a ∈ insert 1 A) (hx : x ∈ forward A n) :
    a*x ∈ forward A (n+1) := by
  rw [forward, pow_succ']
  exact Finset.mem_mul.mpr ⟨a, ha, x, hx, rfl⟩

theorem forward_mono (A : Finset G) (n : ℕ) : forward A n ⊆ forward A (n+1) := by
  intro x hx
  simpa using next_mem (Finset.mem_insert_self (1:G) A) hx

theorem bad_letter (A : Finset G) (n : ℕ) {s : G} (hs : s ∈ insert 1 A) :
    (bad (forward A n) s).card ≤ (forward A (n+1)).card - (forward A n).card := by
  let F := forward A n
  have hi : (bad F s).card ≤ (forward A (n+1) \ F).card := by
    apply Finset.card_le_card_of_injOn (fun x => s*x)
    · intro x hx
      obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_sdiff.mpr ⟨next_mem hs h1, h2⟩
    · intro x _ y _ h; exact mul_left_cancel h
  have ht := Finset.card_sdiff_add_card_eq_card (forward_mono A n)
  change (bad F s).card ≤ _ - F.card
  change (forward A (n+1) \ F).card + F.card = _ at ht
  omega

theorem bad_word (A : Finset G) (n r : ℕ) {g : G} (hg : g ∈ symmetric A r) :
    (bad (forward A n) g).card ≤ r * ((forward A (n+1)).card - (forward A n).card) := by
  induction r generalizing g with
  | zero =>
    have : g = 1 := by simpa [symmetric] using hg
    simp [this, bad]
  | succ r ih =>
    rw [symmetric, pow_succ] at hg
    obtain ⟨t, ht, s, hs, rfl⟩ := Finset.mem_mul.mp hg
    have h := ih ht
    have h' : (bad (forward A n) s).card ≤ (forward A (n+1)).card - (forward A n).card := by
      rcases Finset.mem_union.mp hs with hs|hs
      · exact bad_letter A n hs
      · obtain ⟨a,ha,rfl⟩ := Finset.mem_inv.mp hs
        simpa [bad_inv] using bad_letter A n ha
    have h'' := bad_mul (forward A n) t s
    rw [Nat.succ_mul]
    omega

theorem total_good (F B : Finset G) : ∑ g ∈ B, (good F g).card ≤ F.card * F.card := by
  classical
  have column (x : G) : (B.filter (fun g => g*x ∈ F)).card ≤ F.card := by
    apply Finset.card_le_card_of_injOn (fun g => g*x)
    · intro g hg; exact (Finset.mem_filter.mp hg).2
    · intro g _ h _ he; exact mul_right_cancel he
  calc
    ∑ g ∈ B, (good F g).card = ∑ g ∈ B, ∑ x ∈ F, if g*x ∈ F then 1 else 0 := by simp [good,Finset.sum_boole]
    _ = ∑ x ∈ F, ∑ g ∈ B, if g*x ∈ F then 1 else 0 := Finset.sum_comm
    _ ≤ ∑ _ ∈ F, F.card := by
      apply Finset.sum_le_sum
      intro x _
      simpa [Finset.sum_boole] using column x
    _ = _ := by simp

theorem boundary (A : Finset G) (n r : ℕ)
    (hb : 2*(forward A n).card ≤ (symmetric A r).card) :
    (forward A n).card ≤ 2*r*((forward A (n+1)).card - (forward A n).card) := by
  let F := forward A n
  let B := symmetric A r
  have fpos : 0 < F.card := Finset.card_pos.mpr ⟨1,Finset.one_mem_pow (Finset.mem_insert_self 1 A)⟩
  change 2*F.card ≤ B.card at hb
  have bp : B.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨g,hg,hle⟩ : ∃ g : G, g ∈ B ∧ 2*(good F g).card ≤ F.card := by
    by_contra! hno
    have hlt : (∑ _ ∈ B, F.card) < ∑ g ∈ B, 2*(good F g).card :=
      Finset.sum_lt_sum_of_nonempty bp (fun g hg => hno g hg)
    simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at hlt
    have ht := total_good F B
    have hc := Nat.mul_le_mul_right F.card hb
    nlinarith
  have h1 := card_split F g
  have h2 := bad_word A n r hg
  change (bad F g).card ≤ r*((forward A (n+1)).card - F.card) at h2
  change F.card ≤ 2*r*((forward A (n+1)).card - F.card)
  rw [Nat.mul_assoc]; omega

/-- A finite-scale comparison between positive and symmetric balls, without asymptotic hypotheses. -/
theorem two_scale (A : Finset G) (N r : ℕ) (hr : 0 < r) :
    min ((symmetric A r).card / 2 : ℚ) ((1 + 1 / (2 * (r : ℚ))) ^ N) ≤ (forward A N).card := by
  by_cases large : (symmetric A r).card ≤ 2 * (forward A N).card
  · apply (min_le_left _ _).trans
    have hh : ((symmetric A r).card : ℚ) ≤ 2 * ((forward A N).card : ℚ) := by exact_mod_cast large
    linarith
  · apply (min_le_right _ _).trans
    have mono : Monotone (fun n => (forward A n).card) := monotone_nat_of_le_succ (fun n => Finset.card_le_card (forward_mono A n))
    have factor : 0 < 2*(r : ℚ) := by positivity
    have grow (j : ℕ) (hj : j < N) :
        ((forward A j).card : ℚ) * (1 + 1 / (2 * (r : ℚ))) ≤ (forward A (j+1)).card := by
      have comp : (forward A j).card ≤ (forward A N).card := mono (Nat.le_of_lt hj)
      have hb := boundary A j r (by omega)
      have step := Finset.card_le_card (forward_mono A j)
      have casts : ((forward A j).card : ℚ) ≤ 2 * (r : ℚ) * ((forward A (j+1)).card - ((forward A j).card : ℚ)) := by
        have hh : ((forward A j).card : ℚ) ≤ ((2*r*((forward A (j+1)).card - (forward A j).card) : ℕ) : ℚ) := by exact_mod_cast hb
        simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub step] using hh
      have hdiv : ((forward A j).card : ℚ) / (2 * (r : ℚ)) ≤ (forward A (j+1)).card - ((forward A j).card : ℚ) :=
        (div_le_iff₀ factor).mpr (by linarith [mul_comm (2 * (r : ℚ)) (((forward A (j+1)).card : ℚ) - ((forward A j).card : ℚ))])
      rw [mul_add, mul_one, mul_one_div]; linarith
    have iter (j : ℕ) (hj : j ≤ N) : (1 + 1 / (2 * (r : ℚ))) ^ j ≤ (forward A j).card := by
      induction j with
      | zero => simp [forward]
      | succ j ih =>
        rw [pow_succ]
        have hstep := grow j (by omega)
        exact (mul_le_mul_of_nonneg_right (ih (by omega)) (by positivity)).trans hstep
    exact iter N le_rfl

/-- A symmetric ball with at least 2^(k+1) elements forces 2^k positive words by radius 2rk. -/
theorem finite_exponent_transfer (A : Finset G) (r k : ℕ) (hr : 0 < r)
    (hb : 2^(k+1) ≤ (symmetric A r).card) :
    2^k ≤ (forward A (2*r*k)).card := by
  have h1 : (2 : ℚ)^k ≤ (symmetric A r).card / 2 := by
    have hz : (2:ℚ)^(k+1) ≤ (symmetric A r).card := by exact_mod_cast hb
    rw [pow_succ] at hz
    linarith
  have factor : (0:ℚ) < 2*r := by positivity
  have hbase : -(2:ℚ) ≤ 1/(2*(r:ℚ)) := by linarith [one_div_nonneg.mpr factor.le]
  have bern := one_add_mul_le_pow hbase (2*r)
  have h2 : (2:ℚ) ≤ (1 + 1/(2*(r:ℚ)))^(2*r) := by
    push_cast at bern
    rw [mul_one_div, div_self (ne_of_gt factor), one_add_one_eq_two] at bern
    exact bern
  have nnd : (2:ℚ)^k ≤ (1 + 1/(2*(r:ℚ)))^(2*r*k) := by
    rw [pow_mul]; exact pow_le_pow_left₀ (by norm_num) h2 k
  have done := (le_min h1 nnd).trans (two_scale A (2*r*k) r hr)
  exact_mod_cast done

/-- Exponential symmetric growth implies square-root exponential positive growth, in discrete scales. -/
theorem exponential_to_square_root (A : Finset G) (C : ℕ) (hC : 0 < C)
    (eg : ∀ j : ℕ, 2^j ≤ (symmetric A (C*j)).card) (k : ℕ) :
    2^k ≤ (forward A (2*(C*(k+1))*k)).card :=
  finite_exponent_transfer A (C*(k+1)) k (by positivity) (eg (k+1))

#print axioms DirectedBall.boundary
#print axioms DirectedBall.two_scale
#print axioms DirectedBall.finite_exponent_transfer
#print axioms DirectedBall.exponential_to_square_root

end DirectedBall
