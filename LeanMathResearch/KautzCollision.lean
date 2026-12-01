module

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Tactic

@[expose] public section

open scoped Matrix.Norms.Operator

set_option maxHeartbeats 1000000

namespace KautzThree

structure State where
  a : Fin 3
  b : Fin 3
  c : Fin 3
  d : Fin 3
  e : Fin 3
  f : Fin 3
  ab : a ≠ b
  bc : b ≠ c
  cd : c ≠ d
  de : d ≠ e
  ef : e ≠ f

def push (u : State) (s : Fin 3) (h : u.f ≠ s) : State :=
  ⟨u.b, u.c, u.d, u.e, u.f, s, u.bc, u.cd, u.de, u.ef, h⟩

def branch (u : State) (s : Fin 3) (g : State → ℕ) : ℕ :=
  dite (u.f ≠ s) (fun h => g (push u s h)) (fun _ => 0)

def walks (n : ℕ) : State → State → ℕ :=
  Nat.rec
    (fun u v : State => if u.a = v.a ∧ u.b = v.b ∧ u.c = v.c ∧ u.d = v.d ∧ u.e = v.e ∧ u.f = v.f then 1 else 0)
    (fun _ (recur : State → State → ℕ) (u v : State) =>
      branch u 0 (fun q => recur q v) +
      branch u 1 (fun q => recur q v) +
      branch u 2 (fun q => recur q v)) n

def x : State := ⟨0,1,0,2,0,1,by decide,by decide,by decide,by decide,by decide⟩
def y : State := ⟨0,2,1,0,2,1,by decide,by decide,by decide,by decide,by decide⟩

theorem five_x (u : State) : walks 5 u x = if u.f = 0 then 1 else 0 := by
  obtain ⟨a,b,c,d,e,f,ab,bc,cd,de,ef⟩ := u
  fin_cases f <;> rfl

theorem five_y (u : State) : walks 5 u y = if u.f = 0 then 1 else 0 := by
  obtain ⟨a,b,c,d,e,f,ab,bc,cd,de,ef⟩ := u
  fin_cases f <;> rfl

theorem same_tail (n : ℕ) : ∀ u v : State, u.f = v.f → walks (n+5) u x = walks (n+5) v y := by
  induction n with
  | zero =>
    intro u v h
    simp [five_x, five_y, h]
  | succ n ih =>
    intro u v h
    have one (s : Fin 3) :
        branch u s (fun q => walks (n+5) q x) =
        branch v s (fun q => walks (n+5) q y) := by
      unfold branch
      by_cases hu : u.f = s
      · have hv : v.f = s := h.symm.trans hu
        simp [hu, hv]
      · have hv : v.f ≠ s := fun hvs => hu (h.trans hvs)
        simpa [hu, hv] using ih (push u s hu) (push v s hv) rfl
    exact congrArg₂ Nat.add (congrArg₂ Nat.add (one 0) (one 1)) (one 2)

theorem closed_walk_difference (n : ℕ) :
    (walks n x x : ℤ) - (walks n y y : ℤ) =
      (if n = 3 then -1 else if n = 4 then 1 else 0) := by
  by_cases small : n < 5
  · interval_cases n <;> rfl
  · obtain ⟨k, hk⟩ : ∃ k, n = k+5 := ⟨n-5, by omega⟩
    subst n
    have h := same_tail k x y (by rfl)
    have h₃ : k+5 ≠ 3 := by omega
    have h₄ : k+5 ≠ 4 := by omega
    simp [h, h₃, h₄]

def address (u : State) := (u.a, u.b, u.c, u.d, u.e, u.f)

theorem address_injective : Function.Injective address := by
  intro u v h
  cases u
  cases v
  simp_all [address]

theorem state_fintype : Nonempty (Fintype State) :=
  ⟨Fintype.ofInjective address address_injective⟩

def adjacency : Matrix State State ℕ := fun u v => walks 1 u v

theorem fields_equal (u v : State) :
    u = v ↔ u.a = v.a ∧ u.b = v.b ∧ u.c = v.c ∧ u.d = v.d ∧ u.e = v.e ∧ u.f = v.f := by
  cases u
  cases v
  simp_all

theorem walks_zero [DecidableEq State] (u v : State) : walks 0 u v = if u = v then 1 else 0 := by
  classical
  simp [walks, fields_equal]

theorem walks_succ (n : ℕ) (u v : State) :
    walks (n+1) u v = branch u 0 (fun q => walks n q v) +
      branch u 1 (fun q => walks n q v) + branch u 2 (fun q => walks n q v) := rfl

theorem sum_branch [Fintype State] [DecidableEq State] (u : State) (s : Fin 3) (g : State → ℕ) :
    (∑ j, branch u s (fun q => if q = j then 1 else 0) * g j) =
      branch u s g := by
  classical
  by_cases h : u.f ≠ s
  · simp [branch, h, ite_mul]
  · simp [branch, h]

theorem powers_count [Fintype State] [DecidableEq State] (n : ℕ) (u v : State) :
    (adjacency^n) u v = walks n u v := by
  induction n generalizing u v with
  | zero =>
    simp [walks_zero, Matrix.one_apply]
  | succ n ih =>
    rw [pow_succ', Matrix.mul_apply]
    simp only [adjacency, walks_succ, walks_zero, add_mul, Finset.sum_add_distrib, ih]
    rw [sum_branch, sum_branch, sum_branch]

theorem matrix_closed_difference [Fintype State] [DecidableEq State] (n : ℕ) :
    ((adjacency^n) x x : ℤ) - ((adjacency^n) y y : ℤ) =
      (if n = 3 then -1 else if n = 4 then 1 else 0) := by
  simp only [powers_count]
  exact closed_walk_difference n

theorem weighted_walk_difference (t : ℝ) :
    (tsum (fun n : ℕ => (((walks n x x : ℝ) - (walks n y y : ℝ)) * t^n / Nat.factorial n))) =
    t^3 * (t-4) / 24 := by
  have hreal (n : ℕ) : (walks n x x : ℝ) - (walks n y y : ℝ) =
      (if n = 3 then -1 else if n = 4 then 1 else 0) := by
    by_cases h3 : n = 3
    · subst n
      have hx : walks 3 x x = 0 := rfl
      have hy : walks 3 y y = 1 := rfl
      norm_num [hx, hy]
    · by_cases h4 : n = 4
      · subst n
        have hx : walks 4 x x = 1 := rfl
        have hy : walks 4 y y = 0 := rfl
        norm_num [hx, hy]
      · have h := closed_walk_difference n
        simp [h3, h4] at h ⊢
        exact_mod_cast h
  let f := fun n : ℕ => (((walks n x x : ℝ) - (walks n y y : ℝ)) * t^n / Nat.factorial n)
  have hs : ∀ n, n ∉ ({3,4} : Finset ℕ) → f n = 0 := by
    intro n hn
    have h3 : n ≠ 3 := by intro h; apply hn; simp [h]
    have h4 : n ≠ 4 := by intro h; apply hn; simp [h]
    simp [f, hreal, h3, h4]
  change tsum f = _
  rw [tsum_eq_sum hs]
  norm_num [f, hreal, Nat.factorial]
  ring

def realAdj : Matrix State State ℝ := adjacency.map (Nat.castRingHom ℝ)

theorem pow_real [Fintype State] [DecidableEq State] (n : ℕ) (u v : State) :
    (realAdj^n) u v = (walks n u v : ℝ) := by
  calc
    _ = ((adjacency^n).map (Nat.castRingHom ℝ)) u v :=
      congrFun (congrFun (adjacency.map_pow (Nat.castRingHom ℝ) n).symm u) v
    _ = ((adjacency^n) u v : ℝ) := rfl
    _ = _ := by rw [powers_count]

theorem actual_exponential_difference [Fintype State] [DecidableEq State] (t : ℝ) :
    (NormedSpace.exp (t • realAdj)) x x - (NormedSpace.exp (t • realAdj)) y y =
      t^3 * (t-4)/24 := by
  have hm : HasSum (fun n : ℕ => (n.factorial : ℝ)⁻¹ • (t • realAdj)^n)
      (NormedSpace.exp (t • realAdj)) := NormedSpace.exp_series_hasSum_exp' _
  have hd (v : State) : HasSum
      (fun n : ℕ => (n.factorial : ℝ)⁻¹ * (t^n * ((walks n v v : ℕ) : ℝ)))
      ((NormedSpace.exp (t • realAdj)) v v) := by
    have h0 := Pi.hasSum.mp hm.matrix_diag v
    simpa only [smul_pow, Matrix.diag_apply, Matrix.smul_apply, smul_eq_mul, pow_real] using h0
  have hdelta := (hd x).sub (hd y)
  rw [← hdelta.tsum_eq, ← weighted_walk_difference t]
  apply tsum_congr
  intro n
  ring

theorem actual_collision_at_four [Fintype State] [DecidableEq State] :
    (NormedSpace.exp ((4:ℝ) • realAdj)) x x = (NormedSpace.exp ((4:ℝ) • realAdj)) y y ∧
    (realAdj^3) x x ≠ (realAdj^3) y y := by
  constructor
  · have h := actual_exponential_difference 4
    norm_num at h
    linarith
  · have hx : walks 3 x x = 0 := rfl
    have hy : walks 3 y y = 1 := rfl
    norm_num [pow_real, hx, hy]

end KautzThree
