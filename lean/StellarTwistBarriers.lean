import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-!
# Lean 4 Companion: Algebraic, Rational, and ODE-Barrier Lemmas for Paper 1

Machine-checked verification (Lean 4.32.1 + Mathlib, zero `sorry`, standard axioms only)
of the elementary algebraic identities, polynomial positivity estimates, rational/exponential
bounds, integrating-factor ODE positivity principle, and H\"older exponent ledger used in:

  M. Flanagan, *Twist of the stellar frequency map for isotropic Lane--Emden equilibria*.

All equation and theorem references correspond to `stellar_twist_manuscript.pdf`.
-/

namespace StellarTwist

/-! ## Part 0: Integrating-Factor ODE Positivity Principle (Lemma 3 & Theorem 2(a)) -/

/-- Integrating-factor positivity principle used in Lemma 3 (for `X = t - 5(3-m)/3`)
and Theorem 2(a) (for `Φ = ϑ + ϑ²/4 - m`): if `E > 0` on `(0, R)`, `E(0) * Φ(0) = 0`,
`E * Φ` is continuous on `[0, R]`, and `deriv (E * Φ) > 0` on `(0, R)`, then `Φ > 0`
on `(0, R)`. -/
theorem integrating_factor_pos {R : ℝ} {E Φ : ℝ → ℝ}
    (hE_pos : ∀ r ∈ Set.Ioo 0 R, 0 < E r)
    (h_zero : E 0 * Φ 0 = 0)
    (h_cont : ContinuousOn (fun r => E r * Φ r) (Set.Icc 0 R))
    (h_deriv : ∀ r ∈ Set.Ioo 0 R,
      ∃ d, HasDerivAt (fun x => E x * Φ x) d r ∧ 0 < d) :
    ∀ r ∈ Set.Ioo 0 R, 0 < Φ r := by
  intro r hr
  have h_strict : StrictMonoOn (fun x => E x * Φ x) (Set.Icc 0 R) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 R) h_cont
    intro x hx
    rw [interior_Icc] at hx
    rcases h_deriv x hx with ⟨d, hd, hdpos⟩
    rwa [hd.deriv]
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 R := ⟨le_rfl, le_of_lt (lt_trans hr.1 hr.2)⟩
  have hr_mem : r ∈ Set.Icc 0 R := ⟨le_of_lt hr.1, le_of_lt hr.2⟩
  have h_prod_pos : 0 < E r * Φ r := by
    rw [← h_zero]
    exact h_strict h0_mem hr_mem hr.1
  exact pos_of_mul_pos_right h_prod_pos (le_of_lt (hE_pos r hr))

/-! ## Part I: Lemma 3 (Section 2) — Lane--Emden Barrier Algebra & Bounds -/

/-- Exact ODE algebraic identity for `X = t - (5/3)(3 - m)` in Lemma 3:
`t(m - 1 + zt) + (5/3)m(3 - m - t) = (m - 1 - 5m/3 + z(t + 5d/3)) X + (5d/3) d (5z - 1)/3`. -/
theorem lemma3_X_ode_identity (m t z : ℝ) :
    let d := 3 - m
    let X := t - (5 / 3) * d
    t * (m - 1 + z * t) + (5 / 3) * m * (3 - m - t) =
      (m - 1 - (5 / 3) * m + z * (t + (5 / 3) * d)) * X +
      ((5 / 3) * d) * d * (5 * z - 1) / 3 := by
  dsimp only
  ring

/-- Positivity of the forcing term in Lemma 3's `X`-barrier for `0 < m < 3` and `n < 5`. -/
theorem lemma3_X_forcing_pos {m n : ℝ} (hm : m < 3) (hn_pos : 0 < n) (hn5 : n < 5) :
    let d := 3 - m
    let z := 1 / n
    0 < ((5 / 3) * d) * d * (5 * z - 1) / 3 := by
  dsimp only
  have hd : 0 < 3 - m := by linarith
  have hz : 0 < 5 * (1 / n) - 1 := by
    have h1 : (1 : ℝ) < 5 / n := (one_lt_div hn_pos).2 hn5
    have h2 : 5 * (1 / n) = 5 / n := by ring
    linarith
  positivity

/-- Exact upper barrier derivative on `m = 3 - (3/4)w` in Lemma 3:
strictly negative for `0 < w < 2` and `b₀ > 1/4` (i.e. `n < 5`). -/
theorem lemma3_upper_barrier_neg {w b₀ : ℝ}
    (hw0 : 0 < w) (hw2 : w < 2) (hb0 : 1 / 4 < b₀) :
    let m := 3 - (3 / 4) * w
    let t := (1 + b₀) * w
    m * (3 - m - t) + (3 / 4) * w * (m - 1 + b₀ * w) =
      3 * w * (1 / 4 - b₀) * (1 - w / 2) ∧
    m * (3 - m - t) + (3 / 4) * w * (m - 1 + b₀ * w) < 0 := by
  dsimp only
  have hid :
      (3 - 3 / 4 * w) * (3 - (3 - 3 / 4 * w) - (1 + b₀) * w) +
        3 / 4 * w * (3 - 3 / 4 * w - 1 + b₀ * w) =
      3 * w * (1 / 4 - b₀) * (1 - w / 2) := by ring
  refine ⟨hid, ?_⟩
  rw [hid]
  have h1 : 0 < b₀ - 1 / 4 := by linarith
  have h2 : 0 < 1 - w / 2 := by linarith
  have hpos : 0 < 3 * w * (b₀ - 1 / 4) * (1 - w / 2) := by positivity
  linarith

/-- Lower bound on the right-hand side of eq. (2.3) for `w ≥ 6`:
`(w - 2) / (3 - w + (2/3)w²) ≥ 3 / (2(w + 2))`. -/
theorem lemma3_pbound_large_w {w : ℝ} (hw : 6 ≤ w) :
    3 / (2 * (w + 2)) ≤ (w - 2) / (3 - w + (2 / 3) * w ^ 2) := by
  have hden1 : 0 < 2 * (w + 2) := by linarith
  have hden2 : 0 < 3 - w + (2 / 3) * w ^ 2 := by nlinarith
  rw [div_le_div_iff₀ hden1 hden2]
  nlinarith

/-- Elementary bound `exp(5/12) < 153/100` (via `Real.exp_bound`), implying
`3 * 2^(-3/2) * exp(5/12) < 13/8` in Lemma 3. -/
theorem lemma3_p6_bound :
    3 * (2 * Real.sqrt 2)⁻¹ * Real.exp (5 / 12) < 13 / 8 := by
  have hexp : Real.exp (5 / 12) < 153 / 100 := by
    have hb := Real.exp_bound (x := (5 / 12 : ℝ)) (n := 4)
      (by norm_num) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hb
    norm_num at hb
    linarith [(abs_le.mp hb).2]
  have hsqrt2 : (1414 / 1000 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hinv : (2 * Real.sqrt 2)⁻¹ < (2 * (1414 / 1000 : ℝ))⁻¹ :=
    inv_strictAnti₀ (by positivity) (by linarith)
  have hexp_pos : 0 < Real.exp (5 / 12) := Real.exp_pos _
  calc
    3 * (2 * Real.sqrt 2)⁻¹ * Real.exp (5 / 12)
      < 3 * (2 * (1414 / 1000 : ℝ))⁻¹ * (153 / 100) := by
        nlinarith [inv_pos.mpr (by positivity : (0 : ℝ) < 2 * Real.sqrt 2)]
    _ < 13 / 8 := by norm_num

/-- Elementary algebraic peak inequality used in Lemma 3:
for all `x > 0` and `a > 0`, `(x - a) / (x * √x) ≤ 2 / (3 * √(3a))`. -/
theorem lemma3_peak_ineq {x a : ℝ} (hx : 0 < x) (ha : 0 < a) :
    (x - a) / (x * Real.sqrt x) ≤ 2 / (3 * Real.sqrt (3 * a)) := by
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
  have hsa : 0 < Real.sqrt (3 * a) := Real.sqrt_pos.2 (by positivity)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hsq : 0 ≤ (Real.sqrt x - Real.sqrt (3 * a)) ^ 2 * (2 * Real.sqrt x + Real.sqrt (3 * a)) := by
    positivity
  have h1 : Real.sqrt x ^ 2 = x := Real.sq_sqrt (le_of_lt hx)
  have h2 : Real.sqrt (3 * a) ^ 2 = 3 * a := Real.sq_sqrt (by positivity)
  nlinarith [sq_nonneg (Real.sqrt x - Real.sqrt (3 * a))]

/-- Deduction of Lemma 3's third barrier `t*m*(m + 6 - w) + 3*(3 - m) > 0` for `w ≥ 6`
given `p = m*w ≤ (13/8) * (8/(w+2))^(3/2)`, `0 < m`, `0 < t`, and `t*m < (5/3)*p`. -/
theorem lemma3_third_barrier_large_w {m t w p : ℝ}
    (hw : 6 ≤ w) (hm_pos : 0 < m) (ht_pos : 0 < t) (hp_eq : p = m * w)
    (htm : t * m < (5 / 3) * p)
    (hp_bound : p ≤ (13 / 8) * (8 * Real.sqrt 8) / ((w + 2) * Real.sqrt (w + 2))) :
    0 < t * m * (m + 6 - w) + 3 * (3 - m) := by
  have hx : 0 < w + 2 := by linarith
  have ha : (0 : ℝ) < 77 / 10 := by norm_num
  have hpeak := lemma3_peak_ineq hx ha
  have h_w2 : w - 6 + 9 / (5 * w) ≤ (w + 2) - 77 / 10 := by
    have : 9 / (5 * w) ≤ 3 / 10 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  have hp_pos : 0 < p := by rw [hp_eq]; positivity
  have h_fac :
      (13 / 8 : ℝ) * (8 * Real.sqrt 8) * (2 / (3 * Real.sqrt (3 * (77 / 10)))) < 27 / 5 := by
    have hs8 : Real.sqrt 8 < 2829 / 1000 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    have hs77 : (4806 / 1000 : ℝ) < Real.sqrt (3 * (77 / 10)) := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    have hinv : (3 * Real.sqrt (3 * (77 / 10)))⁻¹ < (3 * (4806 / 1000 : ℝ))⁻¹ :=
      inv_strictAnti₀ (by positivity) (by linarith)
    calc
      (13 / 8 : ℝ) * (8 * Real.sqrt 8) * (2 / (3 * Real.sqrt (3 * (77 / 10))))
        = 26 * Real.sqrt 8 * (3 * Real.sqrt (3 * (77 / 10)))⁻¹ := by ring
      _ < 26 * (2829 / 1000) * (3 * (4806 / 1000 : ℝ))⁻¹ := by
          have hs8_pos : 0 < Real.sqrt 8 := Real.sqrt_pos.2 (by norm_num)
          nlinarith [inv_pos.mpr (by positivity : (0 : ℝ) < 3 * Real.sqrt (3 * (77 / 10)))]
      _ < 27 / 5 := by norm_num
  have h_prod : p * (w - 6 + 9 / (5 * w)) < 27 / 5 := by
    have h1 : p * (w - 6 + 9 / (5 * w)) ≤ p * ((w + 2) - 77 / 10) :=
      mul_le_mul_of_nonneg_left h_w2 (le_of_lt hp_pos)
    have h2 : p * ((w + 2) - 77 / 10) ≤
        ((13 / 8) * (8 * Real.sqrt 8) / ((w + 2) * Real.sqrt (w + 2))) * ((w + 2) - 77 / 10) :=
      mul_le_mul_of_nonneg_right hp_bound (by linarith)
    have h3 : ((13 / 8) * (8 * Real.sqrt 8) / ((w + 2) * Real.sqrt (w + 2))) * ((w + 2) - 77 / 10) =
        (13 / 8) * (8 * Real.sqrt 8) * (((w + 2) - 77 / 10) / ((w + 2) * Real.sqrt (w + 2))) := by
      ring
    have h4 : (13 / 8) * (8 * Real.sqrt 8) * (((w + 2) - 77 / 10) / ((w + 2) * Real.sqrt (w + 2))) ≤
        (13 / 8) * (8 * Real.sqrt 8) * (2 / (3 * Real.sqrt (3 * (77 / 10)))) :=
      mul_le_mul_of_nonneg_left hpeak (by positivity)
    linarith
  have h9 : (5 / 3) * p * (w - 6) + 3 * m < 9 := by
    have hw_ne : w ≠ 0 := by linarith
    have h_eq : (5 / 3) * p * (w - 6) + 3 * m = (5 / 3) * (p * (w - 6 + 9 / (5 * w))) := by
      rw [hp_eq]
      field_simp
      ring
    linarith
  have htm_m : 0 < t * m * m := by positivity
  nlinarith

/-! ## Part II: Lemma 4 (Section 4) — Comparison Across Apsidal Branches -/

/-- Bounds `0 < κ_c < 1` in Section 4 (using `t < 10`, `mt < 5`, and Lemma 3 `t > (5/3)(3 - m)`). -/
theorem lemma4_kappa_bounds {m t : ℝ} (hm0 : 0 < m)
    (ht10 : t < 10) (hmt5 : m * t < 5) (hbar : (5 / 3) * (3 - m) < t) :
    0 < (7 * m + 3 - m * t) / (3 * (m + 1) ^ 2) ∧
    (7 * m + 3 - m * t) / (3 * (m + 1) ^ 2) < 1 := by
  have hden : 0 < 3 * (m + 1) ^ 2 := by positivity
  constructor
  · apply div_pos _ hden
    by_cases hm1 : m ≤ 1
    · nlinarith
    · linarith
  · rw [div_lt_one hden]
    have h3m : 0 < 3 * m - 1 + t := by linarith
    nlinarith

/-- Strict positivity of `v₁` in eq. (4.5) of Lemma 4. -/
theorem lemma4_v1_pos {m t x : ℝ} (hm0 : 0 < m) (hx0 : 0 < x)
    (hbar : (5 / 3) * (3 - m) < t) :
    0 < m * x * (3 * m + t + 4 * x - 5) := by
  have hlin : 0 < 3 * m + t + 4 * x - 5 := by linarith
  positivity

/-- Lower bound from eq. (4.6) to `L(q)` in eq. (4.7) using `zt ≤ q - m + 1`. -/
theorem lemma4_P_lower_bound {m t z q : ℝ} (ht0 : 0 < t)
    (hzt : z * t ≤ q - m + 1) :
    let d := t - 3 + m;
    -5 * m * d ^ 2 / q + (7 * m + 6 * t - 21) * q -
      2 * m ^ 2 + m * t + 3 * m + 3 * t ^ 2 - 12 * t + 9 ≤
    -5 * m * d ^ 2 / q + (7 * m + 9 * t - 21) * q -
      2 * m ^ 2 - 2 * m * t + 3 * m - 3 * t ^ 2 * z + 3 * t ^ 2 - 9 * t + 9 := by
  dsimp only
  nlinarith

/-- Monotonicity (non-strict, sufficient for `q₀ ≤ q`) of `L(q)` in `q > 0`
for `0 < m < 3` and `t > (5/3)(3 - m)`. -/
theorem lemma4_L_strict_mono {m t q₀ q : ℝ}
    (hm0 : 0 < m) (hm3 : m < 3) (hbar : (5 / 3) * (3 - m) < t)
    (hq₀_pos : 0 < q₀) (hqq : q₀ ≤ q) :
    let d := t - 3 + m;
    -5 * m * d ^ 2 / q₀ + (7 * m + 6 * t - 21) * q₀ -
      2 * m ^ 2 + m * t + 3 * m + 3 * t ^ 2 - 12 * t + 9 ≤
    -5 * m * d ^ 2 / q + (7 * m + 6 * t - 21) * q -
      2 * m ^ 2 + m * t + 3 * m + 3 * t ^ 2 - 12 * t + 9 := by
  dsimp only
  have hcoef : 0 < 7 * m + 6 * t - 21 := by linarith
  have hdiv : 5 * m * (t - 3 + m) ^ 2 / q ≤ 5 * m * (t - 3 + m) ^ 2 / q₀ := by
    apply div_le_div_of_nonneg_left (by positivity) hq₀_pos hqq
  have hneg1 : -5 * m * (t - 3 + m) ^ 2 / q₀ = -(5 * m * (t - 3 + m) ^ 2 / q₀) := by ring
  have hneg2 : -5 * m * (t - 3 + m) ^ 2 / q = -(5 * m * (t - 3 + m) ^ 2 / q) := by ring
  rw [hneg1, hneg2]
  nlinarith

/-- Crown-jewel algebraic reduction and positivity in Lemma 4, eq. (4.8):
under `3 q₀² - 2 m q₀ = m (t - 3 + m)`, `η = q₀ / m`, `λ = (3 - m) / t`,
`R₀ = η (3 η - 2)`, `D_* = 1 - λ + λ R₀`, we have the exact identity (4.8)
and strict positivity `L(q₀) > 0` across the entire domain `0 < m < 3`, `t > (5/3)(3 - m)`. -/
theorem lemma4_L_q0_identity_and_pos {m t q₀ : ℝ}
    (hm0 : 0 < m) (hm3 : m < 3) (hbar : (5 / 3) * (3 - m) < t)
    (hq₀_pos : 0 < q₀) (hroot : 3 * q₀ ^ 2 - 2 * m * q₀ = m * (t - 3 + m)) :
    let d := t - 3 + m
    let η := q₀ / m
    let lam := (3 - m) / t
    let R₀ := η * (3 * η - 2)
    let Dstar := 1 - lam + lam * R₀
    let Lq₀ := -5 * m * d ^ 2 / q₀ + (7 * m + 6 * t - 21) * q₀ -
      2 * m ^ 2 + m * t + 3 * m + 3 * t ^ 2 - 12 * t + 9
    Lq₀ = (9 * (1 - lam) * R₀ / Dstar ^ 2) *
            ((9 - 3 * lam) * η ^ 2 - (15 - 10 * lam) * η + 7 - 7 * lam) ∧
    0 < Lq₀ := by
  dsimp only
  have ht0 : 0 < t := by linarith
  have hd0 : 0 < t - 3 + m := by linarith
  have hlam0 : 0 < (3 - m) / t := div_pos (by linarith) ht0
  have hlam35 : (3 - m) / t < 3 / 5 := by
    rw [div_lt_iff₀ ht0]
    linarith
  have hη_gt : 2 / 3 < q₀ / m := by
    have h1 : 0 < 3 * q₀ ^ 2 - 2 * m * q₀ := by nlinarith
    have h2 : 2 * m < 3 * q₀ := by nlinarith
    rw [div_lt_div_iff₀ (by norm_num) hm0]
    linarith
  have hR₀ : 0 < (q₀ / m) * (3 * (q₀ / m) - 2) := by
    have : 0 < 3 * (q₀ / m) - 2 := by linarith
    positivity
  have hDstar : 0 < 1 - (3 - m) / t + (3 - m) / t * ((q₀ / m) * (3 * (q₀ / m) - 2)) := by
    have : 0 < 1 - (3 - m) / t := by linarith
    positivity
  have hm_ne : m ≠ 0 := ne_of_gt hm0
  have ht_ne : t ≠ 0 := ne_of_gt ht0
  have hq₀_ne : q₀ ≠ 0 := ne_of_gt hq₀_pos
  have hD_ne : 1 - (3 - m) / t + (3 - m) / t * ((q₀ / m) * (3 * (q₀ / m) - 2)) ≠ 0 :=
    ne_of_gt hDstar
  -- Express `d` via `hroot`: `t - 3 + m = m * R₀`
  have hd_eq : t - 3 + m = m * ((q₀ / m) * (3 * (q₀ / m) - 2)) := by
    field_simp
    linarith
  have hm_eq : m = 3 * (1 - (3 - m) / t) /
      (1 - (3 - m) / t + (3 - m) / t * ((q₀ / m) * (3 * (q₀ / m) - 2))) := by
    rw [eq_div_iff hD_ne]
    field_simp
    nlinarith [hroot]
  have ht_eq : t = 3 * ((q₀ / m) * (3 * (q₀ / m) - 2)) /
      (1 - (3 - m) / t + (3 - m) / t * ((q₀ / m) * (3 * (q₀ / m) - 2))) := by
    rw [eq_div_iff hD_ne]
    field_simp
    nlinarith [hroot]
  have hid :
      -5 * m * (t - 3 + m) ^ 2 / q₀ + (7 * m + 6 * t - 21) * q₀ -
        2 * m ^ 2 + m * t + 3 * m + 3 * t ^ 2 - 12 * t + 9 =
      (9 * (1 - (3 - m) / t) * ((q₀ / m) * (3 * (q₀ / m) - 2)) /
        (1 - (3 - m) / t + (3 - m) / t * ((q₀ / m) * (3 * (q₀ / m) - 2))) ^ 2) *
      ((9 - 3 * ((3 - m) / t)) * (q₀ / m) ^ 2 - (15 - 10 * ((3 - m) / t)) * (q₀ / m) +
        7 - 7 * ((3 - m) / t)) := by
    set η := q₀ / m
    set lam := (3 - m) / t
    set R₀ := η * (3 * η - 2)
    set Dstar := 1 - lam + lam * R₀
    have hq_sub : q₀ = m * η := by simp only [η]; field_simp
    have h1 : t - 3 + m = m * R₀ := hd_eq
    have h2 : m = 3 * (1 - lam) / Dstar := hm_eq
    have h3 : t = 3 * R₀ / Dstar := ht_eq
    rw [h1, hq_sub, h2, h3]
    have h1lam : 1 - lam ≠ 0 := by linarith
    have hη_ne : η ≠ 0 := by linarith
    field_simp [hD_ne, h1lam, hη_ne]
    simp only [R₀, Dstar]
    ring
  refine ⟨hid, ?_⟩
  rw [hid]
  set η := q₀ / m
  set lam := (3 - m) / t
  have hbrack : 0 < (9 - 3 * lam) * η ^ 2 - (15 - 10 * lam) * η + 7 - 7 * lam := by
    have h_at_0 : 0 < 9 * η ^ 2 - 15 * η + 7 := by nlinarith [sq_nonneg (3 * η - 5 / 2)]
    have h_at_35 : 0 < (36 / 5) * η ^ 2 - 9 * η + 14 / 5 := by
      have hfac : (36 / 5) * η ^ 2 - 9 * η + 14 / 5 = (1 / 5) * (12 * η - 7) * (3 * η - 2) := by
        ring
      rw [hfac]
      have : 0 < 12 * η - 7 := by linarith
      have : 0 < 3 * η - 2 := by linarith
      positivity
    have hconv :
        (9 - 3 * lam) * η ^ 2 - (15 - 10 * lam) * η + 7 - 7 * lam =
        (1 - (5 / 3) * lam) * (9 * η ^ 2 - 15 * η + 7) +
        ((5 / 3) * lam) * ((36 / 5) * η ^ 2 - 9 * η + 14 / 5) := by ring
    rw [hconv]
    have hc1 : 0 < 1 - (5 / 3) * lam := by linarith
    have hc2 : 0 < (5 / 3) * lam := by linarith
    positivity
  have h1lam : 0 < 1 - lam := by linarith
  positivity

/-- End-to-end Lemma 4 crossing polynomial positivity (eqs. (4.6)--(4.8)):
whenever `v₀ ≤ 0` (`q ≥ q₀`) and `zt ≤ q - m + 1`, the normalized crossing
polynomial `16 s⁴ x² / (m g⁴ q) · 𝒫` is strictly positive. -/
theorem lemma4_crossing_poly_pos {m t z q q₀ : ℝ}
    (hm0 : 0 < m) (hm3 : m < 3) (hbar : (5 / 3) * (3 - m) < t)
    (hq₀_pos : 0 < q₀) (hroot : 3 * q₀ ^ 2 - 2 * m * q₀ = m * (t - 3 + m))
    (hqq : q₀ ≤ q) (hzt : z * t ≤ q - m + 1) :
    let d := t - 3 + m;
    0 < -5 * m * d ^ 2 / q + (7 * m + 9 * t - 21) * q -
      2 * m ^ 2 - 2 * m * t + 3 * m - 3 * t ^ 2 * z + 3 * t ^ 2 - 9 * t + 9 := by
  dsimp only
  have ht0 : 0 < t := by linarith
  have h1 := (lemma4_L_q0_identity_and_pos hm0 hm3 hbar hq₀_pos hroot).2
  have h2 := lemma4_L_strict_mono hm0 hm3 hbar hq₀_pos hqq
  have h3 := lemma4_P_lower_bound ht0 hzt
  linarith

/-! ## Part III: Section 5 (Theorem 1) — Strict Circular Concavity & Slope Bounds -/

/-- Exact lower bound on `C` in Section 5 proving `f_c'' < 0` on circular orbits. -/
theorem sec5_circular_concavity_pos {m t z : ℝ}
    (hm0 : 0 < m) (hm3 : m < 3) (hz : z < 2 / 5)
    (hbar : (5 / 3) * (3 - m) < t) :
    let astar := 3 - m
    let dstar := t - (5 / 3) * astar
    let C := astar ^ 3 + t * (3 * m ^ 3 - 7 * m ^ 2 + m - 21) +
      t ^ 2 * (m ^ 2 + 3 * m + 6 + 2 * z * (m - 3) * (m + 1))
    (4 / 9) * astar ^ 3 + (1 / 3) * astar * (9 * m ^ 2 + 8 * m + 15) * dstar +
      (1 / 5) * (9 * m ^ 2 + 7 * m + 18) * dstar ^ 2 < C ∧
    0 < C := by
  dsimp only
  have ha : 0 < 3 - m := by linarith
  have hd : 0 < t - (5 / 3) * (3 - m) := by linarith
  have ht0 : 0 < t := by linarith
  have hid_at_25 :
      (3 - m) ^ 3 + t * (3 * m ^ 3 - 7 * m ^ 2 + m - 21) +
        t ^ 2 * (m ^ 2 + 3 * m + 6 + 2 * (2 / 5) * (m - 3) * (m + 1)) =
      (4 / 9) * (3 - m) ^ 3 + (1 / 3) * (3 - m) * (9 * m ^ 2 + 8 * m + 15) * (t - (5 / 3) * (3 - m)) +
        (1 / 5) * (9 * m ^ 2 + 7 * m + 18) * (t - (5 / 3) * (3 - m)) ^ 2 := by ring
  have hstep :
      (3 - m) ^ 3 + t * (3 * m ^ 3 - 7 * m ^ 2 + m - 21) +
        t ^ 2 * (m ^ 2 + 3 * m + 6 + 2 * (2 / 5) * (m - 3) * (m + 1)) <
      (3 - m) ^ 3 + t * (3 * m ^ 3 - 7 * m ^ 2 + m - 21) +
        t ^ 2 * (m ^ 2 + 3 * m + 6 + 2 * z * (m - 3) * (m + 1)) := by
    have hdiff : 0 < t ^ 2 * (2 * (2 / 5 - z) * (3 - m) * (m + 1)) := by
      have : 0 < 2 / 5 - z := by linarith
      positivity
    linarith
  have hlb_pos :
      0 < (4 / 9) * (3 - m) ^ 3 +
          (1 / 3) * (3 - m) * (9 * m ^ 2 + 8 * m + 15) * (t - (5 / 3) * (3 - m)) +
          (1 / 5) * (9 * m ^ 2 + 7 * m + 18) * (t - (5 / 3) * (3 - m)) ^ 2 := by
    positivity
  exact ⟨by linarith, by linarith⟩

/-- Circular slope bounds `0 < S < 1 / √(1+m) < 1` (used in Sections 5 and 7). -/
theorem sec5_circular_slope_bounds {m t : ℝ}
    (hm0 : 0 < m) (hm3 : m < 3) (ht : 3 - m < t) :
    let S := (3 - m) * Real.sqrt (1 + m) / (3 - m + m * t)
    0 < S ∧ S < 1 / Real.sqrt (1 + m) ∧ S < 1 := by
  dsimp only
  have h1m : 0 < 1 + m := by linarith
  have hs : 0 < Real.sqrt (1 + m) := Real.sqrt_pos.2 h1m
  have hden : 0 < 3 - m + m * t := by nlinarith
  have hpos : 0 < (3 - m) * Real.sqrt (1 + m) / (3 - m + m * t) := by
    have : 0 < 3 - m := by linarith
    positivity
  have hlt_inv : (3 - m) * Real.sqrt (1 + m) / (3 - m + m * t) < 1 / Real.sqrt (1 + m) := by
    rw [div_lt_div_iff₀ hden hs]
    have hsq : Real.sqrt (1 + m) * Real.sqrt (1 + m) = 1 + m := Real.mul_self_sqrt (le_of_lt h1m)
    nlinarith
  have hinv_lt_one : 1 / Real.sqrt (1 + m) < 1 := by
    rw [div_lt_one hs]
    rw [Real.lt_sqrt (by norm_num)]
    linarith
  exact ⟨hpos, hlt_inv, lt_trans hlt_inv hinv_lt_one⟩

/-! ## Part IV: Section 6 (Theorem 2) — Outer Reversal & Radial-Edge Barrier -/

/-- Exact rational Riemann sum bound and exponential bound in Theorem 2(b) (`n ≥ 4`):
`3/7 + 1/3 + 3/13 + 3/19 < 6/5`, `exp(3/5) < 11/6`, and `3 (7/27)^(3/2) exp(3/5) < 3/4`. -/
theorem thm2b_riemann_and_p6_bound :
    (3 / 7 + 1 / 3 + 3 / 13 + 3 / 19 : ℝ) < 6 / 5 ∧
    Real.exp (3 / 5) < 11 / 6 ∧
    3 * ((7 / 27 : ℝ) * Real.sqrt (7 / 27)) * Real.exp (3 / 5) < 3 / 4 := by
  have hsum : (3 / 7 + 1 / 3 + 3 / 13 + 3 / 19 : ℝ) < 6 / 5 := by norm_num
  have hexp : Real.exp (3 / 5) < 11 / 6 := by
    have hb := Real.exp_bound (x := (3 / 5 : ℝ)) (n := 4)
      (by norm_num) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hb
    norm_num at hb
    linarith [(abs_le.mp hb).2]
  have hs : Real.sqrt (7 / 27 : ℝ) < 51 / 100 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hs_pos : 0 < Real.sqrt (7 / 27 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hexp_pos : 0 < Real.exp (3 / 5) := Real.exp_pos _
  refine ⟨hsum, hexp, ?_⟩
  calc
    3 * ((7 / 27 : ℝ) * Real.sqrt (7 / 27)) * Real.exp (3 / 5)
      < 3 * ((7 / 27 : ℝ) * (51 / 100)) * (11 / 6) := by nlinarith
    _ < 3 / 4 := by norm_num

/-- Strict negativity of the outer-circle reversal polynomial in Theorem 2(b)
for all `n ≥ 4` and `0 < m ≤ 1/8`. -/
theorem thm2b_outer_circle_poly_neg {n m : ℝ} (hn : 4 ≤ n) (hm0 : 0 < m) (hm8 : m ≤ 1 / 8) :
    6 * n * m ^ 2 + (8 * n ^ 2 - 14 * n + 20) * m - 12 * n ^ 2 + 60 * n - 60 < 0 := by
  have h1 : 0 < 8 * n ^ 2 - 14 * n + 20 := by nlinarith
  have hmono :
      6 * n * m ^ 2 + (8 * n ^ 2 - 14 * n + 20) * m - 12 * n ^ 2 + 60 * n - 60 ≤
      6 * n * (1 / 8) ^ 2 + (8 * n ^ 2 - 14 * n + 20) * (1 / 8) - 12 * n ^ 2 + 60 * n - 60 := by
    have hdiff :
        (6 * n * (1 / 8) ^ 2 + (8 * n ^ 2 - 14 * n + 20) * (1 / 8)) -
        (6 * n * m ^ 2 + (8 * n ^ 2 - 14 * n + 20) * m) =
        (1 / 8 - m) * (6 * n * (1 / 8 + m) + (8 * n ^ 2 - 14 * n + 20)) := by ring
    have hnn : 0 ≤ (1 / 8 - m) * (6 * n * (1 / 8 + m) + (8 * n ^ 2 - 14 * n + 20)) := by
      have : 0 ≤ 1 / 8 - m := by linarith
      positivity
    linarith
  have hat8 :
      6 * n * (1 / 8) ^ 2 + (8 * n ^ 2 - 14 * n + 20) * (1 / 8) - 12 * n ^ 2 + 60 * n - 60 =
      -11 * n ^ 2 + (1867 / 32) * n - 115 / 2 := by ring
  nlinarith

/-- Exact algebraic barrier identity and forcing positivity for Theorem 2(a)
(radial-edge negativity `T_L(E, 0) < 0` across all `1 < k < 7/2`). -/
theorem thm2a_radial_barrier_identity_and_pos {ϑ Φ : ℝ} (hϑ0 : 0 < ϑ) (hϑ2 : ϑ < 2) :
    let m := ϑ + (1 / 4) * ϑ ^ 2 - Φ
    let c := 2 - ϑ / 3 + ϑ ^ 2 / 6 + (2 / 3) * Φ
    ϑ * (1 + ϑ / 2) * (m - 1 - ϑ) + (2 / 3) * m * (3 - m) =
      ϑ * (2 - ϑ) ^ 2 * (ϑ + 3) / 12 - c * Φ ∧
    0 < ϑ * (2 - ϑ) ^ 2 * (ϑ + 3) / 12 := by
  dsimp only
  refine ⟨by ring, ?_⟩
  have h2 : 0 < 2 - ϑ := by linarith
  positivity

/-- Positivity of the central circular limit numerator `n(40 - n)/1260 > 0`
in Theorem 2 for `5/2 < n < 5`. -/
theorem thm2_central_limit_pos {n : ℝ} (hn1 : 5 / 2 < n) (hn2 : n < 5) :
    0 < n * (40 - n) / 1260 := by
  have : 0 < 40 - n := by linarith
  positivity

/-! ## Part V: Section 8 (Theorem 6) — Explicit H\"older Exponent Ledger -/

/-- Exact rational exponent ledger for the radial-cutoff balance `h = λ^(1/9)`
and final closed-half-plane H\"older exponent `γ = (1/4) min(1/36, k - 1)` in Theorem 6. -/
theorem thm6_holder_exponent_ledger {k : ℝ} (hk : 1 < k) :
    (1 / 2 - (1 / 2) * (1 / 9) : ℝ) = 4 / 9 ∧
    (1 / 4 - 2 * (1 / 9) : ℝ) = 1 / 36 ∧
    (1 / 2 - 3 * (1 / 9) : ℝ) = 1 / 6 ∧
    ((1 / 4) * (1 / 9) : ℝ) = 1 / 36 ∧
    min (4 / 9 : ℝ) (min (1 / 36) (1 / 6)) = 1 / 36 ∧
    0 < (1 / 4) * min (1 / 36 : ℝ) (k - 1) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  have hk1 : 0 < k - 1 := by linarith
  have hmin : 0 < min (1 / 36 : ℝ) (k - 1) := lt_min (by norm_num) hk1
  linarith

end StellarTwist

-- Axiom check for every headline theorem (must use only standard Lean axioms)
#print axioms StellarTwist.integrating_factor_pos
#print axioms StellarTwist.lemma3_X_ode_identity
#print axioms StellarTwist.lemma3_X_forcing_pos
#print axioms StellarTwist.lemma3_upper_barrier_neg
#print axioms StellarTwist.lemma3_pbound_large_w
#print axioms StellarTwist.lemma3_p6_bound
#print axioms StellarTwist.lemma3_peak_ineq
#print axioms StellarTwist.lemma3_third_barrier_large_w
#print axioms StellarTwist.lemma4_kappa_bounds
#print axioms StellarTwist.lemma4_v1_pos
#print axioms StellarTwist.lemma4_P_lower_bound
#print axioms StellarTwist.lemma4_L_strict_mono
#print axioms StellarTwist.lemma4_L_q0_identity_and_pos
#print axioms StellarTwist.lemma4_crossing_poly_pos
#print axioms StellarTwist.sec5_circular_concavity_pos
#print axioms StellarTwist.sec5_circular_slope_bounds
#print axioms StellarTwist.thm2b_riemann_and_p6_bound
#print axioms StellarTwist.thm2b_outer_circle_poly_neg
#print axioms StellarTwist.thm2a_radial_barrier_identity_and_pos
#print axioms StellarTwist.thm2_central_limit_pos
#print axioms StellarTwist.thm6_holder_exponent_ledger
