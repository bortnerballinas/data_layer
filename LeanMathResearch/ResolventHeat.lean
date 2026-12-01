module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic

public section

open Filter Set
open scoped Topology BigOperators

namespace ResolventHeat

/-- Ordered observations after a, with signs alternating from the multiplier e. -/
def Alt (f : ℝ → ℝ) : ℕ → ℝ → ℝ → Prop
  | 0, _, _ => True
  | n + 1, a, e => ∃ b, a < b ∧ 0 < e * f b ∧ Alt f n b (-e)

theorem alt_left {f : ℝ → ℝ} {n : ℕ} {a b e : ℝ} (hab : a ≤ b)
    (h : Alt f n b e) : Alt f n a e := by
  cases n with
  | zero => trivial
  | succ n =>
    obtain ⟨t, ht, hs, hrem⟩ := h
    exact ⟨t, lt_of_le_of_lt hab ht, hs, hrem⟩

theorem alt_positive {f g : ℝ → ℝ} (hg : ∀ t, 0 < g t) (n : ℕ) (a e : ℝ) :
    Alt (fun t => g t * f t) n a e ↔ Alt f n a e := by
  induction n generalizing a e with
  | zero => rfl
  | succ n ih =>
    simp only [Alt, ← mul_left_comm (g _) e, mul_pos_iff_of_pos_left (hg _), ih]

theorem slope_sign {h d : ℝ → ℝ} (hd : ∀ x, HasDerivAt h (d x) x)
    {a b e : ℝ} (hab : a < b) (hup : e * h a < e * h b) :
    ∃ u, a < u ∧ u < b ∧ 0 < e * d u := by
  obtain ⟨u, hu, heq⟩ := exists_hasDerivAt_eq_slope h d hab
    (continuous_iff_continuousAt.mpr (fun t => (hd t).continuousAt)).continuousOn
    (fun t _ => hd t)
  refine ⟨u, hu.1, hu.2, ?_⟩
  rw [heq, mul_div_assoc', mul_sub]
  exact div_pos (sub_pos.mpr hup) (sub_pos.mpr hab)

theorem alt_tail {h d : ℝ → ℝ} (hd : ∀ x, HasDerivAt h (d x) x)
    (hlim : Tendsto h atTop (𝓝 0)) {n : ℕ} {a e : ℝ}
    (hstart : e * h a < 0) (hz : Alt h n a e) : Alt d (n+1) a e := by
  induction n generalizing a e with
  | zero =>
    have hlim' : Tendsto (fun t => e * h t) atTop (𝓝 0) := by
      simpa using hlim.const_mul e
    obtain ⟨b, hb, hlt⟩ := ((eventually_gt_atTop a).and
      (hlim'.eventually (Ioi_mem_nhds hstart))).exists
    obtain ⟨u, hu, _, hs⟩ := slope_sign hd hb hlt
    exact ⟨u, hu, hs, trivial⟩
  | succ n ih =>
    obtain ⟨b, hb, hs, hz'⟩ := hz
    obtain ⟨u, hu, hub, hsu⟩ := slope_sign hd hb (hstart.trans hs)
    refine ⟨u, hu, hsu, alt_left hub.le (ih ?_ hz')⟩
    simpa using hs

theorem alt_gain {h d : ℝ → ℝ} (hd : ∀ x, HasDerivAt h (d x) x)
    (hlim : Tendsto h atTop (𝓝 0)) (hzero : h 0 = 0)
    {n : ℕ} {e : ℝ} (hz : Alt h (n+1) 0 e) : Alt d (n+2) 0 e := by
  obtain ⟨b, hb, hs, hz'⟩ := hz
  have hup : e * h 0 < e * h b := by simpa [hzero] using hs
  obtain ⟨u, hu, hub, hsu⟩ := slope_sign hd hb hup
  refine ⟨u, hu, hsu, alt_left hub.le (alt_tail hd hlim ?_ hz')⟩
  simpa using hs

variable {m : ℕ}

noncomputable def heat (a c : Fin m → ℝ) (t : ℝ) : ℝ := ∑ i, c i * Real.exp (a i * t)
noncomputable def resolvent (a c : Fin m → ℝ) (x : ℝ) : ℝ := ∑ i, c i / (x - a i)
noncomputable def divided (a c : Fin m → ℝ) (s : ℝ) (i : Fin m) : ℝ := c i / (s - a i)
noncomputable def damped (a c : Fin m → ℝ) (s t : ℝ) : ℝ :=
  ∑ i, divided a c s i * Real.exp ((a i - s) * t)

theorem damped_factor (a c : Fin m → ℝ) (s t : ℝ) :
    damped a c s t = Real.exp (-s*t) * heat a (divided a c s) t := by
  unfold damped heat
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← mul_left_comm, ← Real.exp_add]
  congr 2
  ring

theorem damped_deriv (a c : Fin m → ℝ) (s : ℝ) (hs : ∀ i, a i < s) (t : ℝ) :
    HasDerivAt (damped a c s) (Real.exp (-s*t) * (-heat a c t)) t := by
  have hd (i : Fin m) : HasDerivAt (fun x => divided a c s i * Real.exp ((a i-s)*x))
      (divided a c s i * (Real.exp ((a i-s)*t) * (a i-s))) t := by
    simpa using (((hasDerivAt_id t).const_mul (a i-s)).exp.const_mul (divided a c s i))
  convert HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hd i) using 1
  · rfl
  unfold heat
  rw [mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold divided
  rw [show (a i - s) * t = a i * t + -s * t by ring, Real.exp_add]
  field_simp [ne_of_gt (sub_pos.mpr (hs i))]
  ring

theorem damped_limit (a c : Fin m → ℝ) (s : ℝ) (hs : ∀ i, a i < s) :
    Tendsto (damped a c s) atTop (𝓝 0) := by
  have hi (i : Fin m) : Tendsto (fun t => divided a c s i * Real.exp ((a i - s) * t))
      atTop (𝓝 (0 : ℝ)) := by
    simpa [Function.comp_def] using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (sub_neg.mpr (hs i)))).const_mul (divided a c s i)
  unfold damped
  simpa using tendsto_finsetSum Finset.univ (fun i _ => hi i)

theorem divided_resolvent (a c : Fin m → ℝ) {s x : ℝ}
    (hs : ∀ i, a i < s) (hx : ∀ i, a i < x) :
    (x-s) * resolvent a (divided a c s) x = resolvent a c s - resolvent a c x := by
  unfold resolvent divided
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  field_simp [ne_of_gt (sub_pos.mpr (hs i)), ne_of_gt (sub_pos.mpr (hx i))]
  ring

theorem alt_neg (f : ℝ → ℝ) (n : ℕ) (a e : ℝ) :
    Alt (fun t => -f t) n a e ↔ Alt f n a (-e) := by
  induction n generalizing a e with
  | zero => rfl
  | succ n ih => simp only [Alt, mul_neg, neg_mul, ih, neg_neg]

theorem divided_nonzero (a c : Fin m → ℝ) (s : ℝ) (hs : ∀ i, a i < s)
    (hn : ∃ t, 0 < t ∧ heat a c t ≠ 0) :
    ∃ t, 0 < t ∧ heat a (divided a c s) t ≠ 0 := by
  by_contra! hzero
  obtain ⟨t, ht, hn'⟩ := hn
  have hz : damped a c s =ᶠ[𝓝 t] (fun _ => 0) := by
    filter_upwards [Ioi_mem_nhds ht] with x hx
    simp [damped_factor, hzero x hx]
  have hd := (damped_deriv a c s hs t).unique
    ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hz)
  exact (mul_ne_zero (Real.exp_ne_zero _) (neg_ne_zero.mpr hn')) hd

theorem alt_undivide (a c : Fin m → ℝ) (s : ℝ) (hs : ∀ i, a i < s)
    (hs0 : resolvent a c s = 0) {n : ℕ} {e : ℝ}
    (he : Alt (heat a (divided a c s)) (n+1) 0 e) :
    Alt (heat a c) (n+2) 0 (-e) := by
  have hzero : damped a c s 0 = 0 := by simpa [damped, divided, resolvent] using hs0
  have hfact : damped a c s = fun t => Real.exp (-s*t) * heat a (divided a c s) t :=
    funext (damped_factor a c s)
  have he' : Alt (damped a c s) (n+1) 0 e := by
    rw [hfact]
    exact (alt_positive (fun t => Real.exp_pos (-s*t)) _ _ _).mpr he
  have hgain := alt_gain (damped_deriv a c s hs) (damped_limit a c s hs) hzero he'
  have hg := (alt_positive (fun t => Real.exp_pos (-s*t)) _ _ _).mp hgain
  exact (alt_neg (heat a c) _ _ _).mp hg

/-- Distinct real resolvent zeros strictly above the entire finite real spectrum force
one more alternating strict heat observation than the number of zeros. -/
theorem resolvent_zeros_force_heat (a c : Fin m → ℝ) (roots : List ℝ)
    (hn : ∃ t, 0 < t ∧ heat a c t ≠ 0) (hnd : roots.Nodup)
    (habove : ∀ s ∈ roots, ∀ i, a i < s) (hz : ∀ s ∈ roots, resolvent a c s = 0) :
    ∃ e : ℝ, Alt (heat a c) (roots.length+1) 0 e := by
  induction roots generalizing c with
  | nil =>
    obtain ⟨t, ht, hn'⟩ := hn
    exact ⟨heat a c t, t, ht, mul_self_pos.mpr hn', trivial⟩
  | cons s roots ih =>
    have hs := habove s List.mem_cons_self
    have hs0 := hz s List.mem_cons_self
    have hrest : ∀ x ∈ roots, resolvent a (divided a c s) x = 0 := by
      intro x hx
      have hxu := List.mem_cons_of_mem s hx
      have hxs : x ≠ s := fun he => hnd.notMem (he ▸ hx)
      have h := divided_resolvent a c hs (habove x hxu)
      rw [hs0, hz x hxu, sub_self] at h
      exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hxs)
    obtain ⟨e, he⟩ := ih (divided a c s) (divided_nonzero a c s hs hn) hnd.of_cons
      (fun x hx => habove x (List.mem_cons_of_mem s hx)) hrest
    exact ⟨-e, alt_undivide a c s hs hs0 he⟩

/-- The j-th reciprocal-power moment. For positive j this is the
resolvent derivative of order j-1 divided by its signed factorial. -/
noncomputable def jet (a c : Fin m → ℝ) (x : ℝ) (j : ℕ) : ℝ :=
  ∑ i, c i / (x-a i)^j

theorem jet_first (a c : Fin m → ℝ) (x : ℝ) : jet a c x 1 = resolvent a c x := by
  simp [jet, resolvent]

theorem jet_same (a c : Fin m → ℝ) (s : ℝ) (j : ℕ) :
    jet a (divided a c s) s j = jet a c s (j+1) := by
  unfold jet divided
  apply Finset.sum_congr rfl
  intro i _
  rw [div_div, pow_succ, mul_comm]

theorem jet_step (a c : Fin m → ℝ) {s x : ℝ} (hs : ∀ i, a i < s)
    (hx : ∀ i, a i < x) (j : ℕ) :
    (x-s) * jet a (divided a c s) x (j+1) =
    jet a (divided a c s) x j - jet a c x (j+1) := by
  unfold jet divided
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [pow_succ]
  field_simp [ne_of_gt (sub_pos.mpr (hs i)), ne_of_gt (sub_pos.mpr (hx i))]
  ring

theorem jet_peel (a c : Fin m → ℝ) {s x : ℝ} (hs : ∀ i, a i < s)
    (hx : ∀ i, a i < x) (hxs : x ≠ s) (hs0 : resolvent a c s = 0)
    (n : ℕ) (hzero : ∀ j, j < n → jet a c x (j+1) = 0) :
    jet a (divided a c s) x n = 0 := by
  induction n with
  | zero => simpa [jet, divided, resolvent] using hs0
  | succ n ih =>
    have h := jet_step a c hs hx n
    rw [ih (fun j hj => hzero j (by omega)), hzero n (by omega), sub_self] at h
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hxs)

/-- A pole-free, repeated interpolation node consumes a separate heat sign change
for every vanishing derivative, even for tangential resolvent zeros. -/
theorem resolvent_jets_force_heat (a c : Fin m → ℝ) (nodes : List ℝ)
    (hn : ∃ t, 0 < t ∧ heat a c t ≠ 0)
    (habove : ∀ s ∈ nodes, ∀ i, a i < s)
    (hz : ∀ x : ℝ, ∀ j : ℕ, j < nodes.count x → jet a c x (j+1) = 0) :
    ∃ e : ℝ, Alt (heat a c) (nodes.length+1) 0 e := by
  induction nodes generalizing c with
  | nil =>
    obtain ⟨t, ht, hn'⟩ := hn
    exact ⟨heat a c t, t, ht, mul_self_pos.mpr hn', trivial⟩
  | cons s tail ih =>
    have hs := habove s List.mem_cons_self
    have hs0 : resolvent a c s = 0 := by
      rw [← jet_first]
      exact hz s 0 (by simp)
    have hrest (x : ℝ) (j : ℕ) (hj : j < tail.count x) :
        jet a (divided a c s) x (j+1) = 0 := by
      by_cases he : x = s
      · subst x
        rw [jet_same]
        exact hz s (j+1) (by simpa using hj)
      · have hxmem : x ∈ tail := List.count_pos_iff.mp (by omega)
        refine jet_peel a c hs (habove _ (List.mem_cons_of_mem _ hxmem)) he hs0 _ ?_
        intro q hq
        exact hz x q (by rw [List.count_cons_of_ne (Ne.symm he)]; omega)
    obtain ⟨e, he⟩ := ih (divided a c s) (divided_nonzero a c s hs hn)
      (fun x hx => habove x (List.mem_cons_of_mem s hx)) hrest
    exact ⟨-e, alt_undivide a c s hs hs0 he⟩


theorem jet_deriv (a c : Fin m → ℝ) {x : ℝ} (hx : ∀ i, a i < x) (j : ℕ) :
    HasDerivAt (fun y => jet a c y (j+1))
      (-(j+1 : ℝ) * jet a c x (j+2)) x := by
  have hi (i : Fin m) :
      HasDerivAt (fun y => c i / (y-a i)^(j+1))
        (-(j+1 : ℝ) * (c i / (x-a i)^(j+2))) x := by
    have hu := ((hasDerivAt_id x).sub_const (a i)).fun_pow (j+1)
    have hd := (hasDerivAt_const x (c i)).fun_div hu
      (pow_ne_zero _ (sub_ne_zero.mpr (ne_of_gt (hx i))))
    convert hd using 1
    · rfl
    change -(j+1 : ℝ) * (c i / (x-a i)^(j+2)) =
      (0 * (x-a i)^(j+1) - c i * ((↑(j+1 : ℕ) : ℝ) * (x-a i)^((j+1)-1) * 1)) /
        ((x-a i)^(j+1))^2
    simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, zero_mul, zero_sub, mul_one]
    rw [show j+2 = (j+1)+1 by omega, pow_succ, pow_succ]
    field_simp [sub_ne_zero.mpr (ne_of_gt (hx i))]
  unfold jet
  rw [Finset.mul_sum]
  exact HasDerivAt.fun_sum (fun i _ => hi i)

theorem deriv_formula (a c : Fin m → ℝ) (j : ℕ) (x : ℝ) (hx : ∀ i, a i < x) :
    iteratedDeriv j (resolvent a c) x = (-1 : ℝ)^j * j.factorial * jet a c x (j+1) := by
  induction j generalizing x with
  | zero => simp [jet_first]
  | succ j ih =>
    have he : iteratedDeriv j (resolvent a c) =ᶠ[𝓝 x]
        (fun y => (-1 : ℝ)^j * j.factorial * jet a c y (j+1)) := by
      have near : ∀ᶠ y in 𝓝 x, ∀ i, a i < y :=
        Filter.eventually_all.mpr (fun i => Ioi_mem_nhds (hx i))
      filter_upwards [near] with y hy
      exact ih y hy
    have hd := ((jet_deriv a c hx j).const_mul ((-1 : ℝ)^j * j.factorial)).congr_of_eventuallyEq he
    rw [iteratedDeriv_succ, hd.deriv, pow_succ, Nat.factorial_succ]
    push_cast
    ring

/-- Distinct and confluent resolvent observations with total zero multiplicity r
force r+1 alternating, nonzero heat samples on the open positive time axis. -/
theorem resolvent_derivatives_force_heat (a c : Fin m → ℝ) (nodes : List ℝ)
    (hn : ∃ t, 0 < t ∧ heat a c t ≠ 0)
    (habove : ∀ s ∈ nodes, ∀ i, a i < s)
    (hz : ∀ x : ℝ, ∀ j : ℕ, j < nodes.count x → iteratedDeriv j (resolvent a c) x = 0) :
    ∃ e : ℝ, Alt (heat a c) (nodes.length+1) 0 e := by
  apply resolvent_jets_force_heat a c nodes hn habove
  intro x j hj
  have hxmem : x ∈ nodes := List.count_pos_iff.mp (by omega)
  have hd := hz x j hj
  rw [deriv_formula a c j x (habove x hxmem)] at hd
  exact (mul_eq_zero.mp hd).resolve_left (by positivity)

end ResolventHeat

