module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ethan R. Burnett and Hanspeter Schaub, "Spacecraft Relative Motion Dynamics and Control Using
Fundamental Solution Constants", arXiv:2112.02678 (v1), https://arxiv.org/abs/2112.02678.
Original paper copyright (c) 2021 Ethan R. Burnett and Hanspeter Schaub, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Eccentric Keplerian Chief Orbit Parameters and Kinematic Derivatives

Formalization of the eccentric Keplerian chief-orbit parametrization and kinematic identities
supporting Section 2.1 of Burnett and Schaub (`arXiv:2112.02678v1`):
- `KeplerChiefOrbit`: six physical orbital elements `(μ, a, e, inc, ω, θ₀)` with `θ = ω + f`.
- Auxiliary orbital parameters and invariants (`q1`, `q2`, `eta`, `p`, `h`, `meanMotion`,
  `kappa`, `kappa0`, `radius`, `r0`, `vr`, `vr0`, `vt`, `vt0`, `thetaDot`, `R21`, `A0`, `B0`,
  `gamma`, `C0`) with `_def` unfolding equations and positivity/nonvanishing guarantees for
  bounded elliptic orbits (`0 ≤ e < 1`).
- Exact Keplerian chief-orbit kinematic differential equations in argument of latitude `θ`
  (`hasDerivAt_kappa`, `hasDerivAt_radius`, `hasDerivAt_vr`, `hasDerivAt_vt`,
  `hasDerivAt_thetaDot`).

## Main declarations

- `Papers.arxiv_2112_02678.KeplerChiefOrbit`,
  `Papers.arxiv_2112_02678.KeplerChiefOrbit.q1`,
  `Papers.arxiv_2112_02678.KeplerChiefOrbit.q2`,
  `Papers.arxiv_2112_02678.KeplerChiefOrbit.eta`,
  `Papers.arxiv_2112_02678.KeplerChiefOrbit.p`,
  `Papers.arxiv_2112_02678.KeplerChiefOrbit.h`,
  `Papers.arxiv_2112_02678.KeplerChiefOrbit.meanMotion`,
  `Papers.arxiv_2112_02678.KeplerChiefOrbit.kappa`,
  `Papers.arxiv_2112_02678.KeplerChiefOrbit.radius`,
  `Papers.arxiv_2112_02678.KeplerChiefOrbit.vr`,
  `Papers.arxiv_2112_02678.KeplerChiefOrbit.vt`,
  `Papers.arxiv_2112_02678.KeplerChiefOrbit.thetaDot`,
  `Papers.arxiv_2112_02678.KeplerChiefOrbit.R21`,
  `Papers.arxiv_2112_02678.KeplerChiefOrbit.A0`,
  `Papers.arxiv_2112_02678.KeplerChiefOrbit.B0`,
  `Papers.arxiv_2112_02678.KeplerChiefOrbit.gamma`,
  `Papers.arxiv_2112_02678.KeplerChiefOrbit.C0`.
- `Papers.arxiv_2112_02678.KeplerChiefOrbit.hasDerivAt_kappa`,
  `Papers.arxiv_2112_02678.KeplerChiefOrbit.hasDerivAt_radius`,
  `Papers.arxiv_2112_02678.KeplerChiefOrbit.hasDerivAt_vr`,
  `Papers.arxiv_2112_02678.KeplerChiefOrbit.hasDerivAt_vt`,
  `Papers.arxiv_2112_02678.KeplerChiefOrbit.hasDerivAt_thetaDot`.

## Source correspondence

Read against `Burnett_JGCD_arXiv_winter2021.tex`
(`arXiv:2112.02678v1`), Section 2.1 (Eq. (24)).
-/

public section

namespace Papers.arxiv_2112_02678

/-! ### Chief Orbit Structure and Auxiliary Quantities -/

/-- Physical orbital parameters `(μ, a, e, inc, ω, θ₀)` specifying an eccentric Keplerian chief
orbit parameterized by argument of latitude `θ = ω + f`. -/
@[ext]
structure KeplerChiefOrbit where
  /-- Gravitational parameter `μ`. -/
  μ : ℝ
  /-- Semi-major axis `a`. -/
  a : ℝ
  /-- Orbital eccentricity `e`. -/
  e : ℝ
  /-- Orbital inclination `i`. -/
  inc : ℝ
  /-- Argument of periapsis `ω`. -/
  ω : ℝ
  /-- Initial argument of latitude `θ₀`. -/
  θ₀ : ℝ

namespace KeplerChiefOrbit

section Auxiliary

variable (o : KeplerChiefOrbit)

/-- Eccentricity vector first component `q₁ = e cos ω`. -/
noncomputable def q1 : ℝ := o.e * Real.cos o.ω
/-- Eccentricity vector second component `q₂ = e sin ω`. -/
noncomputable def q2 : ℝ := o.e * Real.sin o.ω
/-- Eccentricity factor `η = √(1 - q₁² - q₂²)`. -/
noncomputable def eta : ℝ := Real.sqrt (1 - o.q1 ^ 2 - o.q2 ^ 2)
/-- Semilatus rectum `p = a (1 - e²)`. -/
def p : ℝ := o.a * (1 - o.e ^ 2)
/-- Specific angular momentum magnitude `h = √(μ p)`. -/
noncomputable def h : ℝ := Real.sqrt (o.μ * o.p)
/-- Chief mean motion `n = √(μ / a³)`. -/
noncomputable def meanMotion : ℝ := Real.sqrt (o.μ / o.a ^ 3)
/-- Dimensionless orbit-shape factor `κ(θ) = 1 + q₁ cos θ + q₂ sin θ`. -/
noncomputable def kappa (θ : ℝ) : ℝ := 1 + o.q1 * Real.cos θ + o.q2 * Real.sin θ
/-- Initial shape factor `κ₀ = κ(θ₀)`. -/
noncomputable def kappa0 : ℝ := o.kappa o.θ₀
/-- Chief radial distance `r(θ) = p / κ(θ)`. -/
noncomputable def radius (θ : ℝ) : ℝ := o.p / o.kappa θ
/-- Initial chief radial distance `r₀ = r(θ₀)`. -/
noncomputable def r0 : ℝ := o.radius o.θ₀
/-- Chief radial velocity `vᵣ(θ) = (h / p) (q₁ sin θ - q₂ cos θ)`. -/
noncomputable def vr (θ : ℝ) : ℝ := (o.h / o.p) * (o.q1 * Real.sin θ - o.q2 * Real.cos θ)
/-- Initial radial velocity `v_{r,0} = vᵣ(θ₀)`. -/
noncomputable def vr0 : ℝ := o.vr o.θ₀
/-- Chief transverse velocity `vₜ(θ) = h / r(θ)`. -/
noncomputable def vt (θ : ℝ) : ℝ := o.h / o.radius θ
/-- Initial transverse velocity `v_{t,0} = vₜ(θ₀)`. -/
noncomputable def vt0 : ℝ := o.vt o.θ₀
/-- Chief argument-of-latitude rate `θ̇(θ) = h / r(θ)²`. -/
noncomputable def thetaDot (θ : ℝ) : ℝ := o.h / (o.radius θ) ^ 2
/-- Secular drift coupling entry `R₂₁ = -(3 a η) / (2 r₀²)`. -/
noncomputable def R21 : ℝ := -(3 * o.a * o.eta) / (2 * o.r0 ^ 2)
/-- Initial phase projection `A = q₂ cos θ₀ - q₁ sin θ₀`. -/
noncomputable def A0 : ℝ := o.q2 * Real.cos o.θ₀ - o.q1 * Real.sin o.θ₀
/-- Initial phase projection `B = q₁ cos θ₀ + q₂ sin θ₀`. -/
noncomputable def B0 : ℝ := o.q1 * Real.cos o.θ₀ + o.q2 * Real.sin o.θ₀
/-- Auxiliary invariant `γ = A² + B² - 1`. -/
noncomputable def gamma : ℝ := o.A0 ^ 2 + o.B0 ^ 2 - 1
/-- Auxiliary scaling constant `C = h r₀² / (a μ γ)`. -/
noncomputable def C0 : ℝ := o.h * o.r0 ^ 2 / (o.a * o.μ * o.gamma)

/-- Unfolded formula for `q1`. -/
theorem q1_def : o.q1 = o.e * Real.cos o.ω := by rfl
/-- Unfolded formula for `q2`. -/
theorem q2_def : o.q2 = o.e * Real.sin o.ω := by rfl
/-- Unfolded formula for `eta`. -/
theorem eta_def : o.eta = Real.sqrt (1 - o.q1 ^ 2 - o.q2 ^ 2) := by rfl
/-- Unfolded formula for `p`. -/
theorem p_def : o.p = o.a * (1 - o.e ^ 2) := by rfl
/-- Unfolded formula for `h`. -/
theorem h_def : o.h = Real.sqrt (o.μ * o.p) := by rfl
/-- Unfolded formula for `meanMotion`. -/
theorem meanMotion_def : o.meanMotion = Real.sqrt (o.μ / o.a ^ 3) := by rfl
/-- Unfolded formula for `kappa`. -/
theorem kappa_def (θ : ℝ) : o.kappa θ = 1 + o.q1 * Real.cos θ + o.q2 * Real.sin θ := by rfl
/-- Unfolded formula for `kappa0`. -/
theorem kappa0_def : o.kappa0 = o.kappa o.θ₀ := by rfl
/-- Unfolded formula for `radius`. -/
theorem radius_def (θ : ℝ) : o.radius θ = o.p / o.kappa θ := by rfl
/-- Unfolded formula for `r0`. -/
theorem r0_def : o.r0 = o.radius o.θ₀ := by rfl
/-- Unfolded formula for `vr`. -/
theorem vr_def (θ : ℝ) :
    o.vr θ = (o.h / o.p) * (o.q1 * Real.sin θ - o.q2 * Real.cos θ) := by rfl
/-- Unfolded formula for `vr0`. -/
theorem vr0_def : o.vr0 = o.vr o.θ₀ := by rfl
/-- Unfolded formula for `vt`. -/
theorem vt_def (θ : ℝ) : o.vt θ = o.h / o.radius θ := by rfl
/-- Unfolded formula for `vt0`. -/
theorem vt0_def : o.vt0 = o.vt o.θ₀ := by rfl
/-- Unfolded formula for `thetaDot`. -/
theorem thetaDot_def (θ : ℝ) : o.thetaDot θ = o.h / (o.radius θ) ^ 2 := by rfl
/-- Unfolded formula for `R21`. -/
theorem R21_def : o.R21 = -(3 * o.a * o.eta) / (2 * o.r0 ^ 2) := by rfl
/-- Unfolded formula for `A0`. -/
theorem A0_def : o.A0 = o.q2 * Real.cos o.θ₀ - o.q1 * Real.sin o.θ₀ := by rfl
/-- Unfolded formula for `B0`. -/
theorem B0_def : o.B0 = o.q1 * Real.cos o.θ₀ + o.q2 * Real.sin o.θ₀ := by rfl
/-- Unfolded formula for `gamma`. -/
theorem gamma_def : o.gamma = o.A0 ^ 2 + o.B0 ^ 2 - 1 := by rfl
/-- Unfolded formula for `C0`. -/
theorem C0_def : o.C0 = o.h * o.r0 ^ 2 / (o.a * o.μ * o.gamma) := by rfl

/-- Pythagorean identity `q₁² + q₂² = e²`. -/
@[simp, grind =] theorem q1_sq_add_q2_sq : o.q1 ^ 2 + o.q2 ^ 2 = o.e ^ 2 := by
  simp only [q1, q2]
  calc
    (o.e * Real.cos o.ω) ^ 2 + (o.e * Real.sin o.ω) ^ 2
        = o.e ^ 2 * (Real.cos o.ω ^ 2 + Real.sin o.ω ^ 2) := by ring
    _ = o.e ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]

/-- Identity `1 - q₁² - q₂² = 1 - e²`. -/
@[simp, grind =] theorem one_sub_q1_sq_sub_q2_sq : 1 - o.q1 ^ 2 - o.q2 ^ 2 = 1 - o.e ^ 2 := by
  linarith [o.q1_sq_add_q2_sq]

/-- Positivity of `1 - e²` for `-1 < e < 1`. -/
theorem one_sub_e_sq_pos (he_gt : -1 < o.e) (he_lt : o.e < 1) : 0 < 1 - o.e ^ 2 := by nlinarith

/-- Identity `η² = 1 - e²` for `-1 < e < 1`. -/
@[simp, grind =] theorem eta_sq (he_lt : o.e < 1) (he_gt : -1 < o.e) : o.eta ^ 2 = 1 - o.e ^ 2 := by
  rw [eta, o.one_sub_q1_sq_sub_q2_sq, Real.sq_sqrt (o.one_sub_e_sq_pos he_gt he_lt).le]

/-- Positivity of `η` for `-1 < e < 1`. -/
theorem eta_pos (he_gt : -1 < o.e) (he_lt : o.e < 1) : 0 < o.eta := by
  rw [eta, o.one_sub_q1_sq_sub_q2_sq]; exact Real.sqrt_pos.mpr (o.one_sub_e_sq_pos he_gt he_lt)

/-- Nonvanishing of `η` for `-1 < e < 1`. -/
theorem eta_ne_zero (he_gt : -1 < o.e) (he_lt : o.e < 1) : o.eta ≠ 0 :=
  (o.eta_pos he_gt he_lt).ne'

/-- Positivity of the semilatus rectum `p` for `0 < a` and `-1 < e < 1`. -/
theorem p_pos (ha : 0 < o.a) (he_gt : -1 < o.e) (he_lt : o.e < 1) : 0 < o.p :=
  mul_pos ha (o.one_sub_e_sq_pos he_gt he_lt)

/-- Nonvanishing of the semilatus rectum `p`. -/
theorem p_ne_zero (ha : 0 < o.a) (he_gt : -1 < o.e) (he_lt : o.e < 1) : o.p ≠ 0 :=
  (o.p_pos ha he_gt he_lt).ne'

/-- Identity `h² = μ p`. -/
theorem h_sq (hμ : 0 < o.μ) (ha : 0 < o.a) (he_gt : -1 < o.e) (he_lt : o.e < 1) :
    o.h ^ 2 = o.μ * o.p := Real.sq_sqrt (mul_pos hμ (o.p_pos ha he_gt he_lt)).le

/-- Positivity of specific angular momentum `h`. -/
theorem h_pos (hμ : 0 < o.μ) (ha : 0 < o.a) (he_gt : -1 < o.e) (he_lt : o.e < 1) : 0 < o.h :=
  Real.sqrt_pos.mpr (mul_pos hμ (o.p_pos ha he_gt he_lt))

/-- Nonvanishing of specific angular momentum `h`. -/
theorem h_ne_zero (hμ : 0 < o.μ) (ha : 0 < o.a) (he_gt : -1 < o.e) (he_lt : o.e < 1) : o.h ≠ 0 :=
  (o.h_pos hμ ha he_gt he_lt).ne'

/-- Positivity of chief mean motion `n`. -/
theorem meanMotion_pos (hμ : 0 < o.μ) (ha : 0 < o.a) : 0 < o.meanMotion :=
  Real.sqrt_pos.mpr (div_pos hμ (pow_pos ha 3))

/-- Identity `n² = μ / a³`. -/
theorem meanMotion_sq (hμ : 0 < o.μ) (ha : 0 < o.a) : o.meanMotion ^ 2 = o.μ / o.a ^ 3 :=
  Real.sq_sqrt (div_pos hμ (pow_pos ha 3)).le

/-- Identity `h = a² η n`. -/
theorem h_eq_a_sq_eta_meanMotion (hμ : 0 < o.μ) (ha : 0 < o.a) (he_gt : -1 < o.e)
    (he_lt : o.e < 1) : o.h = o.a ^ 2 * o.eta * o.meanMotion := by
  have hsq : o.h ^ 2 = (o.a ^ 2 * o.eta * o.meanMotion) ^ 2 := by
    rw [o.h_sq hμ ha he_gt he_lt, mul_pow, mul_pow, o.eta_sq he_lt he_gt, o.meanMotion_sq hμ ha, p]
    field_simp [ha.ne']
  nlinarith [sq_nonneg (o.h - o.a ^ 2 * o.eta * o.meanMotion),
    (o.h_pos hμ ha he_gt he_lt).le,
    mul_nonneg (mul_nonneg (sq_nonneg o.a) (o.eta_pos he_gt he_lt).le)
      (o.meanMotion_pos hμ ha).le]

/-- Bound `|q₁ cos θ + q₂ sin θ| ≤ e` for `0 ≤ e`. -/
theorem abs_q1_cos_add_q2_sin_le (he_nonneg : 0 ≤ o.e) (θ : ℝ) :
    |o.q1 * Real.cos θ + o.q2 * Real.sin θ| ≤ o.e := by
  have hsq : (o.q1 * Real.cos θ + o.q2 * Real.sin θ) ^ 2 ≤ o.e ^ 2 := by
    have hcs := Real.cos_sq_add_sin_sq θ; have hq := o.q1_sq_add_q2_sq
    nlinarith [sq_nonneg (o.q1 * Real.sin θ - o.q2 * Real.cos θ)]
  exact (sq_le_sq.mp hsq).trans_eq (abs_of_nonneg he_nonneg)

/-- Strict positivity `0 < κ(θ)` for `0 ≤ e < 1`. -/
theorem kappa_pos (he_nonneg : 0 ≤ o.e) (he_lt : o.e < 1) (θ : ℝ) : 0 < o.kappa θ := by
  have hge := neg_le_of_abs_le (o.abs_q1_cos_add_q2_sin_le he_nonneg θ); rw [kappa]; linarith

/-- Nonvanishing of `κ(θ)` for `0 ≤ e < 1`. -/
theorem kappa_ne_zero (he_nonneg : 0 ≤ o.e) (he_lt : o.e < 1) (θ : ℝ) : o.kappa θ ≠ 0 :=
  (o.kappa_pos he_nonneg he_lt θ).ne'

/-- Nonvanishing of `κ₀` for `0 ≤ e < 1`. -/
theorem kappa0_ne_zero (he_nonneg : 0 ≤ o.e) (he_lt : o.e < 1) : o.kappa0 ≠ 0 :=
  o.kappa_ne_zero he_nonneg he_lt o.θ₀

/-- Positivity of orbital radius `r(θ)` for `0 < a` and `0 ≤ e < 1`. -/
theorem radius_pos (ha : 0 < o.a) (he_nonneg : 0 ≤ o.e) (he_lt : o.e < 1) (θ : ℝ) :
    0 < o.radius θ := div_pos (o.p_pos ha (by linarith) he_lt) (o.kappa_pos he_nonneg he_lt θ)

/-- Nonvanishing of orbital radius `r(θ)`. -/
theorem radius_ne_zero (ha : 0 < o.a) (he_nonneg : 0 ≤ o.e) (he_lt : o.e < 1) (θ : ℝ) :
    o.radius θ ≠ 0 := (o.radius_pos ha he_nonneg he_lt θ).ne'

/-- Nonvanishing of initial orbital radius `r₀`. -/
theorem r0_ne_zero (ha : 0 < o.a) (he_nonneg : 0 ≤ o.e) (he_lt : o.e < 1) : o.r0 ≠ 0 :=
  o.radius_ne_zero ha he_nonneg he_lt o.θ₀

/-- Nonvanishing of transverse speed `vₜ(θ)`. -/
theorem vt_ne_zero (hμ : 0 < o.μ) (ha : 0 < o.a) (he_nonneg : 0 ≤ o.e) (he_lt : o.e < 1)
    (θ : ℝ) : o.vt θ ≠ 0 :=
  div_ne_zero (o.h_ne_zero hμ ha (by linarith) he_lt) (o.radius_ne_zero ha he_nonneg he_lt θ)

/-- Nonvanishing of initial transverse speed `v_{t,0}`. -/
theorem vt0_ne_zero (hμ : 0 < o.μ) (ha : 0 < o.a) (he_nonneg : 0 ≤ o.e) (he_lt : o.e < 1) :
    o.vt0 ≠ 0 := o.vt_ne_zero hμ ha he_nonneg he_lt o.θ₀

/-- Nonvanishing of argument-of-latitude rate `θ̇(θ)`. -/
theorem thetaDot_ne_zero (hμ : 0 < o.μ) (ha : 0 < o.a) (he_nonneg : 0 ≤ o.e) (he_lt : o.e < 1)
    (θ : ℝ) : o.thetaDot θ ≠ 0 :=
  div_ne_zero (o.h_ne_zero hμ ha (by linarith) he_lt)
    (pow_ne_zero 2 (o.radius_ne_zero ha he_nonneg he_lt θ))

/-- Identity `B + 1 = κ₀`. -/
@[simp, grind =] theorem B0_add_one : o.B0 + 1 = o.kappa0 := by simp only [B0, kappa0, kappa]; ring

/-- Identity `A² + B² = e²`. -/
@[simp, grind =] theorem A0_sq_add_B0_sq : o.A0 ^ 2 + o.B0 ^ 2 = o.e ^ 2 := by
  simp only [A0, B0]
  calc
    (o.q2 * Real.cos o.θ₀ - o.q1 * Real.sin o.θ₀) ^ 2 +
        (o.q1 * Real.cos o.θ₀ + o.q2 * Real.sin o.θ₀) ^ 2
        = (o.q1 ^ 2 + o.q2 ^ 2) * (Real.cos o.θ₀ ^ 2 + Real.sin o.θ₀ ^ 2) := by ring
    _ = o.e ^ 2 := by rw [o.q1_sq_add_q2_sq, Real.cos_sq_add_sin_sq, mul_one]

/-- Identity `γ = e² - 1`. -/
@[simp, grind =] theorem gamma_eq : o.gamma = o.e ^ 2 - 1 := by rw [gamma, o.A0_sq_add_B0_sq]

/-- Identity `γ = -η²` for `-1 < e < 1`. -/
theorem gamma_eq_neg_eta_sq (he_lt : o.e < 1) (he_gt : -1 < o.e) : o.gamma = -(o.eta ^ 2) := by
  rw [o.gamma_eq, o.eta_sq he_lt he_gt]; ring

/-- Negativity `γ < 0` for `-1 < e < 1`. -/
theorem gamma_neg (he_gt : -1 < o.e) (he_lt : o.e < 1) : o.gamma < 0 := by
  rw [o.gamma_eq]; linarith [o.one_sub_e_sq_pos he_gt he_lt]

/-- Nonvanishing of `γ` for `-1 < e < 1`. -/
theorem gamma_ne_zero (he_gt : -1 < o.e) (he_lt : o.e < 1) : o.gamma ≠ 0 :=
  (o.gamma_neg he_gt he_lt).ne

/-- Nonvanishing of `C`. -/
theorem C0_ne_zero (hμ : 0 < o.μ) (ha : 0 < o.a) (he_nonneg : 0 ≤ o.e) (he_lt : o.e < 1) :
    o.C0 ≠ 0 :=
  div_ne_zero (mul_ne_zero (o.h_ne_zero hμ ha (by linarith) he_lt)
    (pow_ne_zero 2 (o.r0_ne_zero ha he_nonneg he_lt)))
    (mul_ne_zero (mul_ne_zero ha.ne' hμ.ne') (o.gamma_ne_zero (by linarith) he_lt))

/-- Alternative expression `R₂₁ = -(3 κ₀²) / (2 a η³)`. -/
theorem R21_eq_kappa0 (ha : 0 < o.a) (he_nonneg : 0 ≤ o.e) (he_lt : o.e < 1) :
    o.R21 = -(3 * o.kappa0 ^ 2) / (2 * o.a * o.eta ^ 3) := by
  have heta_ne := o.eta_ne_zero (by linarith) he_lt
  have hk0_ne := o.kappa0_ne_zero he_nonneg he_lt
  have hp_eq : o.p = o.a * o.eta ^ 2 := by rw [p, o.eta_sq he_lt (by linarith)]
  rw [R21, r0, radius, hp_eq, ← kappa0_def]; field_simp [ha.ne', heta_ne, hk0_ne]

/-- Positivity `0 < 1 - q₁` for `0 ≤ e < 1`. -/
theorem one_sub_q1_pos (he_nonneg : 0 ≤ o.e) (he_lt : o.e < 1) : 0 < 1 - o.q1 := by
  have hsq : o.q1 ^ 2 ≤ o.e ^ 2 := by nlinarith [o.q1_sq_add_q2_sq, sq_nonneg o.q2]
  have hle : o.q1 ≤ o.e :=
    le_trans (le_abs_self _) ((sq_le_sq.mp hsq).trans_eq (abs_of_nonneg he_nonneg))
  linarith

/-- Identity `v_{r,0} = -(h / p) A`. -/
theorem vr0_eq_neg_A0 : o.vr0 = -(o.h / o.p) * o.A0 := by rw [vr0, vr, A0]; ring

/-- Half-angle sum-of-squares factorization of `(1 - q₁) κ(θ)`. -/
theorem kappa_mul_one_sub_q1_eq (he_lt : o.e < 1) (he_gt : -1 < o.e) (θ : ℝ) :
    (1 - o.q1) * o.kappa θ = (o.eta * Real.cos (θ / 2)) ^ 2 +
      (o.q2 * Real.cos (θ / 2) + (1 - o.q1) * Real.sin (θ / 2)) ^ 2 := by
  have heta_sq : o.eta ^ 2 = 1 - o.q1 ^ 2 - o.q2 ^ 2 := by
    rw [o.eta_sq he_lt he_gt, o.one_sub_q1_sq_sub_q2_sq]
  have hcos : Real.cos θ = Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 := by
    conv_lhs => rw [← mul_div_cancel₀ θ two_ne_zero]
    rw [Real.cos_two_mul']
  have hsin : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    conv_lhs => rw [← mul_div_cancel₀ θ two_ne_zero]
    rw [Real.sin_two_mul]
  rw [kappa, hcos, hsin, mul_pow, heta_sq]
  linear_combination -(1 - o.q1) * Real.cos_sq_add_sin_sq (θ / 2)

/-! ### Chief-Orbit Kinematic Derivatives in `θ` -/

/-- Exact derivative `dκ/dθ = -q₁ sin θ + q₂ cos θ`. -/
theorem hasDerivAt_kappa (θ : ℝ) :
    HasDerivAt o.kappa (-o.q1 * Real.sin θ + o.q2 * Real.cos θ) θ :=
  (((hasDerivAt_const θ 1).fun_add ((Real.hasDerivAt_cos θ).const_mul o.q1)).fun_add
    ((Real.hasDerivAt_sin θ).const_mul o.q2)).congr_deriv (by ring)

/-- Kinematic relation `dκ/dθ = -(p / h) vᵣ(θ)`. -/
theorem kappa_deriv_eq_vr (hμ : 0 < o.μ) (ha : 0 < o.a) (he_gt : -1 < o.e) (he_lt : o.e < 1)
    (θ : ℝ) : -o.q1 * Real.sin θ + o.q2 * Real.cos θ = -(o.p / o.h) * o.vr θ := by
  have hp_ne := o.p_ne_zero ha he_gt he_lt; have hh_ne := o.h_ne_zero hμ ha he_gt he_lt
  rw [vr]; field_simp [hp_ne, hh_ne]; ring

/-- Chief orbital radial ODE `dr/dθ = vᵣ(θ) / θ̇(θ)`. -/
theorem hasDerivAt_radius (hμ : 0 < o.μ) (ha : 0 < o.a) (he_nonneg : 0 ≤ o.e) (he_lt : o.e < 1)
    (θ : ℝ) : HasDerivAt o.radius (o.vr θ / o.thetaDot θ) θ := by
  have hk_ne := o.kappa_ne_zero he_nonneg he_lt θ
  refine ((hasDerivAt_const θ o.p).fun_div (o.hasDerivAt_kappa θ) hk_ne).congr_deriv ?_
  have hh_ne := o.h_ne_zero hμ ha (by linarith) he_lt
  have hp_ne := o.p_ne_zero ha (by linarith) he_lt
  rw [thetaDot, radius, vr]; field_simp [hp_ne, hh_ne, hk_ne]; ring

/-- Chief radial velocity ODE `dvᵣ/dθ = (h²/r³ - μ/r²) / θ̇`. -/
theorem hasDerivAt_vr (hμ : 0 < o.μ) (ha : 0 < o.a) (he_nonneg : 0 ≤ o.e) (he_lt : o.e < 1)
    (θ : ℝ) :
    HasDerivAt o.vr ((o.h ^ 2 / (o.radius θ) ^ 3 - o.μ / (o.radius θ) ^ 2) / o.thetaDot θ) θ := by
  refine ((((Real.hasDerivAt_sin θ).const_mul o.q1).fun_sub
    ((Real.hasDerivAt_cos θ).const_mul o.q2)).const_mul (o.h / o.p)).congr_deriv ?_
  have hp_ne := o.p_ne_zero ha (by linarith) he_lt
  have hh_ne := o.h_ne_zero hμ ha (by linarith) he_lt
  have hk_ne := o.kappa_ne_zero he_nonneg he_lt θ
  rw [thetaDot, radius]; field_simp [hp_ne, hh_ne, hk_ne]
  rw [o.h_sq hμ ha (by linarith) he_lt, kappa]; ring

/-- Chief transverse velocity ODE `dvₜ/dθ = -vᵣ(θ)`. -/
theorem hasDerivAt_vt (ha : 0 < o.a) (he_nonneg : 0 ≤ o.e) (he_lt : o.e < 1) (θ : ℝ) :
    HasDerivAt o.vt (-o.vr θ) θ := by
  have hp_ne := o.p_ne_zero ha (by linarith) he_lt
  have hfun : o.vt = fun x ↦ (o.h / o.p) * o.kappa x := by
    funext x; rw [vt, radius]; field_simp [hp_ne]
  rw [hfun]; refine ((o.hasDerivAt_kappa θ).const_mul (o.h / o.p)).congr_deriv ?_; rw [vr]; ring

/-- Chief angular-rate ODE `dθ̇/dθ = -2 vᵣ(θ) / r(θ)`. -/
theorem hasDerivAt_thetaDot (hμ : 0 < o.μ) (ha : 0 < o.a) (he_nonneg : 0 ≤ o.e) (he_lt : o.e < 1)
    (θ : ℝ) : HasDerivAt o.thetaDot (-2 * o.vr θ / o.radius θ) θ := by
  have hr_ne := o.radius_ne_zero ha he_nonneg he_lt θ
  have hh_ne := o.h_ne_zero hμ ha (by linarith) he_lt
  have htd_ne := o.thetaDot_ne_zero hμ ha he_nonneg he_lt θ
  have hd := (hasDerivAt_const θ o.h).fun_div
    ((o.hasDerivAt_radius hμ ha he_nonneg he_lt θ).fun_pow 2) (pow_ne_zero 2 hr_ne)
  refine hd.congr_deriv ?_; rw [thetaDot]; field_simp [hr_ne, hh_ne, htd_ne]; ring

end Auxiliary

end KeplerChiefOrbit

end Papers.arxiv_2112_02678
