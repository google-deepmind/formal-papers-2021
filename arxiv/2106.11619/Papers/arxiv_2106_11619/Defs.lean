module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maor Siboni, Pavel Sasorov, Baruch Meerson,
   "Fluctuations of a swarm of Brownian bees", arXiv:2106.11619 (v2),
   https://arxiv.org/abs/2106.11619, DOI: https://doi.org/10.1103/PhysRevE.104.054131. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Probability.Moments.Covariance
public import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Gaussian
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import Mathlib.Probability.Independence.Basic

/-!
# Foundations for Brownian Bees Fluctuations (Steady State, Linearization, White Noise)

Formalizes the deterministic mean-field free boundary steady state, conservation-law flux
identity, linearized periodic problem, eigenfunctions/eigenvalues, periodic Green's function,
and canonical space-time white-noise pair for the one-dimensional Brownian bees model.

## Main declarations

- `Papers.«arxiv-2106.11619».steadyRadius`: stationary swarm radius $\ell_0 = \pi / 2$.
- `Papers.«arxiv-2106.11619».steadyDensity`: deterministic steady-state density $U(x)$.
- `Papers.«arxiv-2106.11619».steadyDensity_integral`: mass normalization
  $\int_{-\pi/2}^{\pi/2} U = 1$.
- `Papers.«arxiv-2106.11619».steadyDensity_solves_ode`: steady-state equation $U'' + U = 0$ on
  $(-\pi/2, \pi/2)$.
- `Papers.«arxiv-2106.11619».eigenvalue`: linearized eigenvalues $\lambda_n = 4 n^2 - 1$.
- `Papers.«arxiv-2106.11619».greensFunction`: periodic Green's function $G(x, x'; t, t')$.
- `Papers.«arxiv-2106.11619».spaceTimeMeasure`: Lebesgue measure on $\mathbb{R} \times \mathbb{R}$.
- `Papers.«arxiv-2106.11619».IsIndependentSpaceTimeWhiteNoisePair`: independent branching and
  diffusion Gaussian space-time white noises on $L^2(\mathbb{R}^2)$.
- `Papers.«arxiv-2106.11619».exists_independentWhiteNoisePair_nontrivial`: Hilbert-space
  realization of an independent pair of space-time white noises under standard Lean axioms.

## Source correspondence

- `SSM_revision_final.tex` Eqs. `INT10`, `LAN110`, `LAN120`, `Ux`, `LAN70`, `LAN90`,
  `LAN100`, `LAN140`, `LAN150`, `LIN10`–`LIN140`, and Green's function (lines 248–252).
-/

public section

namespace Papers.arxiv_2106_11619

open MeasureTheory ProbabilityTheory Set Real

/-! ### Deterministic Free-Boundary Steady State (Eqs. `INT10`–`Ux`) -/

/-- Stationary half-width $\ell_0 = \pi / 2$ of the deterministic 1D Brownian bees swarm. -/
@[expose] noncomputable def steadyRadius : ℝ := Real.pi / 2

/-- Definitional formula for `steadyRadius`. -/
lemma steadyRadius_def : steadyRadius = Real.pi / 2 := rfl

/-- Positivity of `steadyRadius`. -/
lemma steadyRadius_pos : 0 < steadyRadius := by
  rw [steadyRadius_def]
  exact half_pos Real.pi_pos

/-- Stationary spatial particle density $U(x) = \frac{1}{2} \cos x$ for $|x| \le \pi / 2$,
and $0$ for $|x| > \pi / 2$ (normalized so $\int U = 1$). -/
@[expose] noncomputable def steadyDensity (x : ℝ) : ℝ :=
  if |x| ≤ steadyRadius then (1 / 2 : ℝ) * Real.cos x else 0

/-- Definitional formula for `steadyDensity`. -/
lemma steadyDensity_def (x : ℝ) :
    steadyDensity x = if |x| ≤ steadyRadius then (1 / 2 : ℝ) * Real.cos x else 0 := rfl

/-- On $[-\pi/2, \pi/2]$, `steadyDensity x = (1 / 2) * Real.cos x`. -/
@[simp] lemma steadyDensity_of_abs_le {x : ℝ} (hx : |x| ≤ steadyRadius) :
    steadyDensity x = (1 / 2 : ℝ) * Real.cos x := by
  rw [steadyDensity_def, ite_eq_left_iff]
  exact fun h ↦ absurd hx h

/-- Outside $[-\pi/2, \pi/2]$, `steadyDensity x = 0`. -/
@[simp] lemma steadyDensity_of_steadyRadius_lt {x : ℝ} (hx : steadyRadius < |x|) :
    steadyDensity x = 0 := by
  rw [steadyDensity_def, ite_eq_right_iff]
  exact fun h ↦ absurd h (not_le_of_gt hx)

/-- Even symmetry $U(-x) = U(x)$. -/
@[simp] lemma steadyDensity_neg (x : ℝ) : steadyDensity (-x) = steadyDensity x := by
  simp [steadyDensity_def, abs_neg, Real.cos_neg]

/-- Nonnegativity of the steady-state density $U(x) \ge 0$. -/
lemma steadyDensity_nonneg (x : ℝ) : 0 ≤ steadyDensity x := by
  rw [steadyDensity_def]
  split_ifs with h
  · have h1 : -(Real.pi / 2) ≤ x := (abs_le.mp h).1
    have h2 : x ≤ Real.pi / 2 := (abs_le.mp h).2
    exact mul_nonneg (by positivity) (Real.cos_nonneg_of_mem_Icc ⟨h1, h2⟩)
  · rfl

/-- Vanishing at the boundary $|x| = \pi / 2$. -/
@[simp] lemma steadyDensity_boundary :
    steadyDensity steadyRadius = 0 ∧ steadyDensity (-steadyRadius) = 0 := by
  simp [steadyDensity_def, abs_neg, steadyRadius_def, Real.cos_pi_div_two]

/-- Continuity of `steadyDensity` on $\mathbb{R}$. -/
theorem continuous_steadyDensity : Continuous steadyDensity := by
  have heq : steadyDensity =
      fun x ↦ if |x| ≤ steadyRadius then (1 / 2 : ℝ) * Real.cos x else 0 := rfl
  rw [heq]
  have hf : Continuous (fun x ↦ if x ≤ steadyRadius then (1 / 2 : ℝ) * Real.cos x else 0) :=
    Continuous.if_le (by fun_prop) continuous_const continuous_id continuous_const (fun x hx ↦ by
      rw [hx, steadyRadius_def, Real.cos_pi_div_two, mul_zero])
  have hcomp : Continuous ((fun x ↦ if x ≤ steadyRadius then (1 / 2 : ℝ) * Real.cos x else 0) ∘
      abs) := hf.comp continuous_abs
  refine hcomp.congr fun x ↦ ?_
  simp [Function.comp_apply, Real.cos_abs]

/-- Mass normalization $\int_{-\pi/2}^{\pi/2} U(x)\, dx = 1$. -/
theorem steadyDensity_integral :
    ∫ x in (-steadyRadius)..steadyRadius, steadyDensity x = 1 := by
  have hcongr : EqOn steadyDensity (fun x ↦ (1 / 2 : ℝ) * Real.cos x)
      (uIcc (-steadyRadius) steadyRadius) := by
    intro x hx
    rw [uIcc_of_le (by linarith [steadyRadius_pos])] at hx
    exact steadyDensity_of_abs_le (abs_le.mpr hx)
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul]
  have hsin : ∫ x in (-steadyRadius)..steadyRadius, Real.cos x = 2 := by
    rw [integral_cos, steadyRadius_def, Real.sin_pi_div_two, Real.sin_neg, Real.sin_pi_div_two]
    ring
  rw [hsin]
  norm_num

/-- On $(-\pi/2, \pi/2)$, $U''(x) + U(x) = 0$. -/
theorem steadyDensity_solves_ode {x : ℝ} (hx : |x| < steadyRadius) :
    HasDerivAt (fun y ↦ deriv steadyDensity y) (-steadyDensity x) x := by
  have hopen : IsOpen {y : ℝ | |y| < steadyRadius} :=
    isOpen_lt continuous_abs continuous_const
  have hev : (fun y ↦ deriv steadyDensity y) =ᶠ[nhds x] fun y ↦ -(1 / 2 : ℝ) * Real.sin y := by
    filter_upwards [hopen.mem_nhds hx] with y hy
    have heq_y : steadyDensity =ᶠ[nhds y] fun z ↦ (1 / 2 : ℝ) * Real.cos z := by
      filter_upwards [hopen.mem_nhds hy] with z hz
      exact steadyDensity_of_abs_le hz.le
    have hd : HasDerivAt (fun z ↦ (1 / 2 : ℝ) * Real.cos z)
        (-(1 / 2 : ℝ) * Real.sin y) y := by
      simpa [mul_neg, neg_mul] using (Real.hasDerivAt_cos y).const_mul (1 / 2 : ℝ)
    exact (hd.congr_of_eventuallyEq heq_y).deriv
  have hd2 : HasDerivAt (fun y ↦ -(1 / 2 : ℝ) * Real.sin y) (-steadyDensity x) x := by
    rw [steadyDensity_of_abs_le hx.le]
    simpa [neg_mul] using (Real.hasDerivAt_sin x).const_mul (-(1 / 2 : ℝ))
  exact hd2.congr_of_eventuallyEq hev

/-- Boundary flux identity $U'(-\pi/2^+) - U'(\pi/2^-) = 1$
(deterministic limit of Eq. `LAN150`). -/
theorem steadyDensity_boundary_flux :
    (-(1 / 2 : ℝ) * Real.sin (-steadyRadius)) - (-(1 / 2 : ℝ) * Real.sin steadyRadius) = 1 := by
  rw [steadyRadius_def, Real.sin_neg, Real.sin_pi_div_two]
  ring

/-! ### Conservation Law Flux Identity (Eq. `LAN150`) -/

/-- Differentiating $\int_{-\ell(t)}^{\ell(t)} u(x, t)\, dx = 1$ with respect to $t$ for a smooth
solution of $\partial_t u = \partial_x^2 u + u + \tilde{R}$ vanishing at $|x| = \ell(t)$ yields
the boundary-flux identity $\partial_x u(-\ell(t), t) - \partial_x u(\ell(t), t) = 1 +
\int_{-\ell(t)}^{\ell(t)} \tilde{R}(x, t)\, dx$. -/
theorem conservation_flux_identity {L : ℝ} (hL : 0 < L)
    {u ux uxx ut R : ℝ → ℝ}
    (hu : ∀ x ∈ Icc (-L) L, HasDerivAt u (ux x) x)
    (hux : ∀ x ∈ Icc (-L) L, HasDerivAt ux (uxx x) x)
    (huxx : IntervalIntegrable uxx volume (-L) L)
    (hR : IntervalIntegrable R volume (-L) L)
    (hmass : ∫ x in (-L)..L, u x = 1)
    (hdt_mass : ∫ x in (-L)..L, ut x = 0)
    (hpde : ∀ x ∈ Icc (-L) L, ut x = uxx x + u x + R x) :
    ux (-L) - ux L = 1 + ∫ x in (-L)..L, R x := by
  have hle : -L ≤ L := by linarith [hL]
  have hu_int : IntervalIntegrable u volume (-L) L := by
    have hcont : ContinuousOn u (Icc (-L) L) := fun x hx ↦
      (hu x hx).continuousAt.continuousWithinAt
    exact hcont.intervalIntegrable_of_Icc hle
  have hpde_ae : ∀ x ∈ uIcc (-L) L, ut x = uxx x + u x + R x := by
    intro x hx; rw [uIcc_of_le hle] at hx; exact hpde x hx
  have h0 : ∫ x in (-L)..L, ut x =
      ∫ x in (-L)..L, (uxx x + u x + R x) := intervalIntegral.integral_congr hpde_ae
  have hsplit : ∫ x in (-L)..L, (uxx x + u x + R x) =
      (∫ x in (-L)..L, uxx x) + (∫ x in (-L)..L, u x) + ∫ x in (-L)..L, R x := by
    have h1 : IntervalIntegrable (fun x ↦ uxx x + u x) volume (-L) L := huxx.add hu_int
    rw [intervalIntegral.integral_add h1 hR, intervalIntegral.integral_add huxx hu_int]
  have hftc : ∫ x in (-L)..L, uxx x = ux L - ux (-L) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt ?_ huxx
    intro x hx; rw [uIcc_of_le hle] at hx; exact hux x hx
  rw [h0, hsplit, hftc, hmass] at hdt_mass
  linarith

/-! ### Linearized Periodic Spectrum & Green's Function (Eqs. `LIN140` & lines 248–252) -/

/-- Decay rate $\lambda_n = 4 n^2 - 1$ for mode $n \ge 1$ (Eq. `LIN140`). -/
@[expose] def eigenvalue (n : ℕ) : ℝ := 4 * (n : ℝ) ^ 2 - 1

/-- Definitional formula for `eigenvalue`. -/
lemma eigenvalue_def (n : ℕ) : eigenvalue n = 4 * (n : ℝ) ^ 2 - 1 := rfl

/-- Positivity of $\lambda_n$ for $n \ge 1$. -/
lemma eigenvalue_pos {n : ℕ} (hn : 1 ≤ n) : 0 < eigenvalue n := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rw [eigenvalue_def]
  nlinarith

/-- Ground-state eigenvalue $\lambda_1 = 3$. -/
@[simp] lemma eigenvalue_one : eigenvalue 1 = 3 := by
  norm_num [eigenvalue_def]

/-- Sum of two eigenvalues $\lambda_n + \lambda_m = 4 (n^2 + m^2) - 2$. -/
lemma eigenvalue_add (n m : ℕ) :
    eigenvalue n + eigenvalue m = 4 * ((n : ℝ) ^ 2 + (m : ℝ) ^ 2) - 2 := by
  rw [eigenvalue_def, eigenvalue_def]
  ring

/-- Eigenfunction relation for $\cos(2 n x)$: $-\partial_x^2 \cos(2 n x) - \cos(2 n x) =
\lambda_n \cos(2 n x)$. -/
theorem cos_eigenfunction (n : ℕ) (x : ℝ) :
    -(deriv (fun y ↦ deriv (fun z ↦ Real.cos (2 * (n : ℝ) * z)) y) x) -
      Real.cos (2 * (n : ℝ) * x) = eigenvalue n * Real.cos (2 * (n : ℝ) * x) := by
  have hd1 : (fun y ↦ deriv (fun z ↦ Real.cos (2 * (n : ℝ) * z)) y) =
      fun y ↦ -(2 * (n : ℝ)) * Real.sin (2 * (n : ℝ) * y) := by
    ext y
    have h := (Real.hasDerivAt_cos (2 * (n : ℝ) * y)).comp y
      ((hasDerivAt_id y).const_mul (2 * (n : ℝ)))
    simp only [Function.comp_def] at h
    convert h.deriv using 1
    ring
  rw [hd1]
  have hd2 : HasDerivAt (fun y ↦ -(2 * (n : ℝ)) * Real.sin (2 * (n : ℝ) * y))
      (-(2 * (n : ℝ)) * (Real.cos (2 * (n : ℝ) * x) * (2 * (n : ℝ) * 1))) x :=
    ((Real.hasDerivAt_sin (2 * (n : ℝ) * x)).comp x
      ((hasDerivAt_id x).const_mul (2 * (n : ℝ)))).const_mul (-(2 * (n : ℝ)))
  rw [hd2.deriv, eigenvalue_def]
  ring

/-- Eigenfunction relation for $\sin(2 n x)$: $-\partial_x^2 \sin(2 n x) - \sin(2 n x) =
\lambda_n \sin(2 n x)$. -/
theorem sin_eigenfunction (n : ℕ) (x : ℝ) :
    -(deriv (fun y ↦ deriv (fun z ↦ Real.sin (2 * (n : ℝ) * z)) y) x) -
      Real.sin (2 * (n : ℝ) * x) = eigenvalue n * Real.sin (2 * (n : ℝ) * x) := by
  have hd1 : (fun y ↦ deriv (fun z ↦ Real.sin (2 * (n : ℝ) * z)) y) =
      fun y ↦ (2 * (n : ℝ)) * Real.cos (2 * (n : ℝ) * y) := by
    ext y
    have h := (Real.hasDerivAt_sin (2 * (n : ℝ) * y)).comp y
      ((hasDerivAt_id y).const_mul (2 * (n : ℝ)))
    simp only [Function.comp_def] at h
    convert h.deriv using 1
    ring
  rw [hd1]
  have hd2 : HasDerivAt (fun y ↦ (2 * (n : ℝ)) * Real.cos (2 * (n : ℝ) * y))
      ((2 * (n : ℝ)) * (-Real.sin (2 * (n : ℝ) * x) * (2 * (n : ℝ) * 1))) x :=
    ((Real.hasDerivAt_cos (2 * (n : ℝ) * x)).comp x
      ((hasDerivAt_id x).const_mul (2 * (n : ℝ)))).const_mul (2 * (n : ℝ))
  rw [hd2.deriv, eigenvalue_def]
  ring

/-- Periodic Green's function $G(x, x'; t, t')$ of the linearized operator
$\partial_t - \partial_x^2 - 1$ on $[-\pi/2, \pi/2]$ (lines 248–252).
Uses indicator $t' \le t$ (`0` for $t < t'$). -/
@[expose] noncomputable def greensFunction (x x' t t' : ℝ) : ℝ :=
  if t' ≤ t then
    (Real.exp (t - t') / Real.pi +
      (2 / Real.pi) * ∑' k : ℕ,
        Real.cos (2 * ((k + 1 : ℕ) : ℝ) * (x - x')) * Real.exp (-eigenvalue (k + 1) * (t - t')))
  else 0

/-- Definitional formula for `greensFunction`. -/
lemma greensFunction_def (x x' t t' : ℝ) :
    greensFunction x x' t t' =
      if t' ≤ t then
        (Real.exp (t - t') / Real.pi +
          (2 / Real.pi) * ∑' k : ℕ,
            Real.cos (2 * ((k + 1 : ℕ) : ℝ) * (x - x')) *
              Real.exp (-eigenvalue (k + 1) * (t - t')))
      else 0 := rfl

/-- Zero-integral mode property of $G$ for $t' < t$: the Fourier series over $k \ge 1$ converges
exponentially fast because $\lambda_k = 4 k^2 - 1 \ge 3 k$. -/
lemma greensFunction_oscillatory_summable {x x' t t' : ℝ} (hdt : t' < t) :
    Summable (fun k : ℕ ↦
      Real.cos (2 * ((k + 1 : ℕ) : ℝ) * (x - x')) *
        Real.exp (-eigenvalue (k + 1) * (t - t'))) := by
  have hdt_pos : 0 < t - t' := sub_pos.mpr hdt
  have hgeom : Summable (fun k : ℕ ↦ (Real.exp (-3 * (t - t'))) ^ (k + 1)) := by
    refine (summable_geometric_of_lt_one (by positivity) ?_).comp_injective
      (fun a b h ↦ Nat.succ.inj h)
    exact Real.exp_lt_one_iff.mpr (by nlinarith)
  refine Summable.of_norm_bounded hgeom (fun k ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc |Real.cos (2 * ((k + 1 : ℕ) : ℝ) * (x - x'))| * Real.exp (-eigenvalue (k + 1) * (t - t'))
      ≤ 1 * Real.exp (-eigenvalue (k + 1) * (t - t')) :=
        mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (Real.exp_pos _).le
    _ = Real.exp (-eigenvalue (k + 1) * (t - t')) := one_mul _
    _ ≤ (Real.exp (-3 * (t - t'))) ^ (k + 1) := by
        rw [← Real.exp_nat_mul, Real.exp_le_exp]
        have hk : (1 : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast Nat.succ_pos k
        rw [eigenvalue_def]
        have h3 : (3 : ℝ) * (k + 1 : ℕ) ≤ 4 * ((k + 1 : ℕ) : ℝ) ^ 2 - 1 := by nlinarith
        nlinarith

/-! ### Independent Space-Time White Noise Pair (Eqs. `LAN90`–`LAN140`) -/

/-- Two-dimensional Lebesgue space-time measure on $\mathbb{R} \times \mathbb{R}$
(time $\times$ space). -/
@[expose] noncomputable def spaceTimeMeasure : Measure (ℝ × ℝ) :=
  (volume : Measure ℝ).prod (volume : Measure ℝ)

/-- Definitional formula for `spaceTimeMeasure`. -/
lemma spaceTimeMeasure_def :
    spaceTimeMeasure = (volume : Measure ℝ).prod (volume : Measure ℝ) := rfl

/-- `spaceTimeMeasure` is $\sigma$-finite. -/
instance instSigmaFiniteSpaceTimeMeasure : SigmaFinite spaceTimeMeasure :=
  inferInstanceAs (SigmaFinite ((volume : Measure ℝ).prod (volume : Measure ℝ)))

/-- Centered Gaussian space-time white noise on $L^2(\mathbb{R} \times \mathbb{R})$. -/
structure IsSpaceTimeWhiteNoise {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (W : (ℝ × ℝ → ℝ) → Ω → ℝ) : Prop where
  /-- Joint Gaussianity of the process `W`. -/
  isGaussianProcess : IsGaussianProcess W μ
  /-- Vanishing at the zero test function almost surely. -/
  map_zero : W 0 =ᵐ[μ] 0
  /-- Almost-sure additivity on $L^2(\mathbb{R}^2)$. -/
  map_add : ∀ φ₁ φ₂, MemLp φ₁ 2 spaceTimeMeasure → MemLp φ₂ 2 spaceTimeMeasure →
    W (φ₁ + φ₂) =ᵐ[μ] W φ₁ + W φ₂
  /-- Almost-sure scalar homogeneity on $L^2(\mathbb{R}^2)$. -/
  map_smul : ∀ (c : ℝ) φ, MemLp φ 2 spaceTimeMeasure → W (c • φ) =ᵐ[μ] c • W φ
  /-- Zero mean on $L^2(\mathbb{R}^2)$. -/
  integral_eq_zero : ∀ φ, MemLp φ 2 spaceTimeMeasure → ∫ ω, W φ ω ∂μ = 0
  /-- Space-time white-noise covariance isometry $\mathbb{E}[W(\varphi_1) W(\varphi_2)] =
  \int \varphi_1 \varphi_2$. -/
  integral_mul_eq : ∀ φ₁ φ₂, MemLp φ₁ 2 spaceTimeMeasure → MemLp φ₂ 2 spaceTimeMeasure →
    ∫ ω, W φ₁ ω * W φ₂ ω ∂μ = ∫ z, φ₁ z * φ₂ z ∂spaceTimeMeasure

/-- Pair of independent centered space-time Gaussian white noises $(\eta, \chi)$ modeling
respectively the branching and Brownian-diffusion fluctuations (Eqs. `LAN90`–`LAN140`). -/
structure IsIndependentSpaceTimeWhiteNoisePair {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (η χ : (ℝ × ℝ → ℝ) → Ω → ℝ) : Prop where
  /-- Joint Gaussianity of $(\eta, \chi)$ as a single family indexed by `Bool × (ℝ × ℝ → ℝ)`. -/
  jointGaussian : IsGaussianProcess (fun (p : Bool × (ℝ × ℝ → ℝ)) ω ↦
    if p.1 then η p.2 ω else χ p.2 ω) μ
  /-- $\eta$ is a space-time white noise. -/
  eta_whiteNoise : IsSpaceTimeWhiteNoise μ η
  /-- $\chi$ is a space-time white noise. -/
  chi_whiteNoise : IsSpaceTimeWhiteNoise μ χ
  /-- Orthogonality $\mathbb{E}[\eta(\varphi_1) \chi(\varphi_2)] = 0$ (hence independence). -/
  cross_integral_eq_zero : ∀ φ₁ φ₂, MemLp φ₁ 2 spaceTimeMeasure → MemLp φ₂ 2 spaceTimeMeasure →
    ∫ ω, η φ₁ ω * χ φ₂ ω ∂μ = 0

/-- The underlying measure of a space-time white noise is a probability measure. -/
lemma IsSpaceTimeWhiteNoise.isProbabilityMeasure {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {W : (ℝ × ℝ → ℝ) → Ω → ℝ} (hW : IsSpaceTimeWhiteNoise μ W) :
    IsProbabilityMeasure μ :=
  hW.isGaussianProcess.isProbabilityMeasure

/-- Every coordinate evaluation $W(\varphi)$ of a space-time white noise belongs to $L^2(\mu)$. -/
lemma IsSpaceTimeWhiteNoise.memLp_two {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {W : (ℝ × ℝ → ℝ) → Ω → ℝ} (hW : IsSpaceTimeWhiteNoise μ W)
    (φ : ℝ × ℝ → ℝ) : MemLp (W φ) 2 μ :=
  HasGaussianLaw.memLp_two (hW.isGaussianProcess.hasGaussianLaw_eval φ)

/-- Non-tautology witness: the constant-$1$ functional violates the space-time white-noise
axioms. -/
theorem not_isSpaceTimeWhiteNoise_const_one {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) :
    ¬ IsSpaceTimeWhiteNoise μ (fun _ _ ↦ (1 : ℝ)) := by
  intro hW
  have : IsProbabilityMeasure μ := hW.isProbabilityMeasure
  have hint : ∫ _ : Ω, (1 : ℝ) ∂μ = ∫ _ : Ω, (0 : ℝ) ∂μ := integral_congr_ae hW.map_zero
  simp at hint

/-- Covariance isometry of `IsSpaceTimeWhiteNoise`. -/
theorem IsSpaceTimeWhiteNoise.covariance_eq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {W : (ℝ × ℝ → ℝ) → Ω → ℝ} (hW : IsSpaceTimeWhiteNoise μ W)
    {φ₁ φ₂ : ℝ × ℝ → ℝ} (h₁ : MemLp φ₁ 2 spaceTimeMeasure) (h₂ : MemLp φ₂ 2 spaceTimeMeasure) :
    cov[W φ₁, W φ₂; μ] = ∫ z, φ₁ z * φ₂ z ∂spaceTimeMeasure := by
  have : IsProbabilityMeasure μ := hW.isProbabilityMeasure
  rw [covariance_eq_sub (hW.memLp_two φ₁) (hW.memLp_two φ₂), hW.integral_eq_zero φ₁ h₁,
    zero_mul, sub_zero]
  simpa [Pi.mul_apply] using hW.integral_mul_eq φ₁ φ₂ h₁ h₂

/-- Zero cross-covariance between $\eta(\varphi_1)$ and $\chi(\varphi_2)$. -/
theorem IsIndependentSpaceTimeWhiteNoisePair.cross_covariance_eq_zero
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {η χ : (ℝ × ℝ → ℝ) → Ω → ℝ}
    (h : IsIndependentSpaceTimeWhiteNoisePair μ η χ)
    {φ₁ φ₂ : ℝ × ℝ → ℝ} (h₁ : MemLp φ₁ 2 spaceTimeMeasure) (h₂ : MemLp φ₂ 2 spaceTimeMeasure) :
    cov[η φ₁, χ φ₂; μ] = 0 := by
  have : IsProbabilityMeasure μ := h.eta_whiteNoise.isProbabilityMeasure
  rw [covariance_eq_sub (h.eta_whiteNoise.memLp_two φ₁) (h.chi_whiteNoise.memLp_two φ₂),
    h.eta_whiteNoise.integral_eq_zero φ₁ h₁, zero_mul, sub_zero]
  simpa [Pi.mul_apply] using h.cross_integral_eq_zero φ₁ φ₂ h₁ h₂

/-- Pairwise independence of $\eta(\varphi_1)$ and $\chi(\varphi_2)$ for $L^2(\mathbb{R}^2)$
test functions. -/
theorem IsIndependentSpaceTimeWhiteNoisePair.indepFun
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {η χ : (ℝ × ℝ → ℝ) → Ω → ℝ}
    (h : IsIndependentSpaceTimeWhiteNoisePair μ η χ)
    (mη : ∀ φ, AEMeasurable (η φ) μ) (mχ : ∀ φ, AEMeasurable (χ φ) μ)
    {φ₁ φ₂ : ℝ × ℝ → ℝ} (h₁ : MemLp φ₁ 2 spaceTimeMeasure) (h₂ : MemLp φ₂ 2 spaceTimeMeasure) :
    IndepFun (η φ₁) (χ φ₂) μ := by
  let L2Fn : Type := {f : ℝ × ℝ → ℝ // MemLp f 2 spaceTimeMeasure}
  let map : L2Fn ⊕ L2Fn → Bool × (ℝ × ℝ → ℝ) :=
    fun s ↦ match s with | Sum.inl φ => (true, φ.1) | Sum.inr φ => (false, φ.1)
  have hgp : IsGaussianProcess (Sum.elim (fun φ : L2Fn ↦ η φ.1) (fun φ : L2Fn ↦ χ φ.1)) μ := by
    have heq : Sum.elim (fun φ : L2Fn ↦ η φ.1) (fun φ : L2Fn ↦ χ φ.1) =
        (fun (p : Bool × (ℝ × ℝ → ℝ)) ω ↦ if p.1 then η p.2 ω else χ p.2 ω) ∘ map := by
      funext s ω
      rcases s with φ | φ <;> rfl
    rw [heq]
    exact h.jointGaussian.comp_right map
  let x₁ : L2Fn := ⟨φ₁, h₁⟩
  let x₂ : L2Fn := ⟨φ₂, h₂⟩
  have hind := hgp.indepFun_of_covariance_eq_zero (fun φ ↦ mη φ.1) (fun φ ↦ mχ φ.1)
    (fun s t ↦ h.cross_covariance_eq_zero s.2 t.2)
  exact hind.comp (measurable_pi_apply x₁) (measurable_pi_apply x₂)

/-! ### Canonical Hilbert-Space Realization of the Independent White-Noise Pair -/

/-- Canonical Hilbert space $L^2(\mathbb{R} \times \mathbb{R})$ indexing each white noise. -/
abbrev spaceTimeL2 : Type := Lp ℝ 2 spaceTimeMeasure

/-- Canonical sample space $\Omega_0 = (L^2(\mathbb{R}^2) \times L^2(\mathbb{R}^2)) \to
\mathbb{R}$ for $(\eta, \chi)$. -/
abbrev canonicalNoisePairSpace : Type := (spaceTimeL2 × spaceTimeL2) → ℝ

private noncomputable def pairInnerKernel (u v : spaceTimeL2 × spaceTimeL2) : ℝ :=
  inner ℝ u.1 v.1 + inner ℝ u.2 v.2

private lemma isCovarianceKernel_pairInner : IsCovarianceKernel pairInnerKernel := by
  have h1 : IsCovarianceKernel (fun u v : spaceTimeL2 × spaceTimeL2 ↦ inner ℝ u.1 v.1) :=
    isCovarianceKernel_inner Prod.fst
  have h2 : IsCovarianceKernel (fun u v : spaceTimeL2 × spaceTimeL2 ↦ inner ℝ u.2 v.2) :=
    isCovarianceKernel_inner Prod.snd
  exact h1.add h2

/-- Canonical centered Gaussian measure on `canonicalNoisePairSpace`. -/
noncomputable def canonicalNoisePairMeasure : Measure canonicalNoisePairSpace :=
  gaussianProcessLaw (0 : (spaceTimeL2 × spaceTimeL2) → ℝ) pairInnerKernel
    isCovarianceKernel_pairInner

private lemma canonicalNoisePairMeasure_eq :
    canonicalNoisePairMeasure =
      gaussianProcessLaw (0 : (spaceTimeL2 × spaceTimeL2) → ℝ) pairInnerKernel
        isCovarianceKernel_pairInner := rfl

instance instIsProbabilityMeasureCanonicalNoisePairMeasure :
    IsProbabilityMeasure canonicalNoisePairMeasure := by
  rw [canonicalNoisePairMeasure_eq]
  exact instIsProbabilityMeasureGaussianProcessLaw _ _ _

/-- Projection from test functions to $L^2(\mathbb{R}^2)$ (sending non-$L^2$ functions to $0$). -/
@[expose] noncomputable def toSpaceTimeL2 (φ : ℝ × ℝ → ℝ) : spaceTimeL2 :=
  by classical exact if h : MemLp φ 2 spaceTimeMeasure then h.toLp φ else 0

private lemma toSpaceTimeL2_eq_toLp {φ : ℝ × ℝ → ℝ} (hφ : MemLp φ 2 spaceTimeMeasure) :
    toSpaceTimeL2 φ = hφ.toLp φ := by
  classical
  simp [toSpaceTimeL2, hφ]

/-- Canonical branching white noise $\eta(\varphi)(\omega) = \omega(\varphi, 0)$. -/
@[expose] noncomputable def canonicalBranchingNoise (φ : ℝ × ℝ → ℝ)
    (ω : canonicalNoisePairSpace) : ℝ :=
  ω (toSpaceTimeL2 φ, 0)

/-- Canonical Brownian-diffusion white noise $\chi(\varphi)(\omega) = \omega(0, \varphi)$. -/
@[expose] noncomputable def canonicalDiffusionNoise (φ : ℝ × ℝ → ℝ)
    (ω : canonicalNoisePairSpace) : ℝ :=
  ω (0, toSpaceTimeL2 φ)

/-- Definitional formula for `canonicalBranchingNoise`. -/
lemma canonicalBranchingNoise_def (φ : ℝ × ℝ → ℝ) (ω : canonicalNoisePairSpace) :
    canonicalBranchingNoise φ ω = ω (toSpaceTimeL2 φ, 0) := rfl

/-- Definitional formula for `canonicalDiffusionNoise`. -/
lemma canonicalDiffusionNoise_def (φ : ℝ × ℝ → ℝ) (ω : canonicalNoisePairSpace) :
    canonicalDiffusionNoise φ ω = ω (0, toSpaceTimeL2 φ) := rfl

private lemma canonical_pair_coord_integral_mul (u v : spaceTimeL2 × spaceTimeL2) :
    ∫ ω, ω u * ω v ∂canonicalNoisePairMeasure = pairInnerKernel u v := by
  let K := pairInnerKernel
  have hK := isCovarianceKernel_pairInner
  have hgp : IsGaussianProcess (fun t (ω : canonicalNoisePairSpace) ↦ ω t)
      canonicalNoisePairMeasure := by
    rw [canonicalNoisePairMeasure_eq]
    exact isGaussianProcess_eval_gaussianProcessLaw (0 : (spaceTimeL2 × spaceTimeL2) → ℝ) K hK
  have hlp : ∀ a, MemLp (fun ω : canonicalNoisePairSpace ↦ ω a) 2 canonicalNoisePairMeasure :=
    fun a ↦ HasGaussianLaw.memLp_two (hgp.hasGaussianLaw_eval a)
  have hmean : ∀ a, ∫ ω : canonicalNoisePairSpace, ω a ∂canonicalNoisePairMeasure = 0 := fun a ↦ by
    rw [canonicalNoisePairMeasure_eq]
    exact integral_eval_gaussianProcessLaw (0 : (spaceTimeL2 × spaceTimeL2) → ℝ) K hK a
  have hcov := covariance_eq_sub (hlp u) (hlp v)
  rw [hmean u, zero_mul, sub_zero] at hcov
  have hcov_eval : cov[fun ω : canonicalNoisePairSpace ↦ ω u, fun ω ↦ ω v;
      canonicalNoisePairMeasure] = K u v := by
    rw [canonicalNoisePairMeasure_eq]
    exact covariance_eval_gaussianProcessLaw (0 : (spaceTimeL2 × spaceTimeL2) → ℝ) K hK u v
  rw [hcov_eval] at hcov
  simpa [Pi.mul_apply, K] using hcov.symm

private lemma canonical_pair_coord_zero_sq {f : canonicalNoisePairSpace → ℝ}
    (hf : MemLp f 2 canonicalNoisePairMeasure)
    (h0 : ∫ ω, f ω ^ 2 ∂canonicalNoisePairMeasure = 0) :
    f =ᵐ[canonicalNoisePairMeasure] 0 := by
  have hae := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hf.integrable_sq).mp h0
  filter_upwards [hae] with ω hω
  exact sq_eq_zero_iff.mp hω

private lemma canonical_pair_coord_lin_sq {n : ℕ} (c : Fin n → ℝ)
    (u : Fin n → spaceTimeL2 × spaceTimeL2) :
    ∫ ω : canonicalNoisePairSpace, (∑ i : Fin n, c i * ω (u i)) ^ 2
        ∂canonicalNoisePairMeasure =
      ∑ i : Fin n, ∑ j : Fin n, c i * c j * pairInnerKernel (u i) (u j) := by
  have hgp : IsGaussianProcess (fun t (ω : canonicalNoisePairSpace) ↦ ω t)
      canonicalNoisePairMeasure := by
    rw [canonicalNoisePairMeasure_eq]
    exact isGaussianProcess_eval_gaussianProcessLaw (0 : (spaceTimeL2 × spaceTimeL2) → ℝ)
      pairInnerKernel isCovarianceKernel_pairInner
  have hlp : ∀ a, MemLp (fun ω : canonicalNoisePairSpace ↦ ω a) 2 canonicalNoisePairMeasure :=
    fun a ↦ HasGaussianLaw.memLp_two (hgp.hasGaussianLaw_eval a)
  have hi : ∀ a b, Integrable (fun ω : canonicalNoisePairSpace ↦ ω a * ω b)
      canonicalNoisePairMeasure := fun a b ↦ (hlp a).integrable_mul (hlp b)
  have hexp : ∀ ω : canonicalNoisePairSpace, (∑ i, c i * ω (u i)) ^ 2 =
      ∑ i, ∑ j, (c i * c j) * (ω (u i) * ω (u j)) := fun ω ↦ by
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [hexp]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ (hi _ _).const_mul _]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ (hi _ _).const_mul _]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [integral_const_mul, canonical_pair_coord_integral_mul]

private lemma isSpaceTimeWhiteNoise_canonicalPair_proj
    (emb : spaceTimeL2 → spaceTimeL2 × spaceTimeL2)
    (hemb_zero : emb 0 = 0)
    (hemb_inner : ∀ u v, pairInnerKernel (emb u) (emb v) = inner ℝ u v) :
    IsSpaceTimeWhiteNoise canonicalNoisePairMeasure (fun φ ω ↦ ω (emb (toSpaceTimeL2 φ))) := by
  have hgp_eval : IsGaussianProcess (fun t (ω : canonicalNoisePairSpace) ↦ ω t)
      canonicalNoisePairMeasure := by
    rw [canonicalNoisePairMeasure_eq]
    exact isGaussianProcess_eval_gaussianProcessLaw (0 : (spaceTimeL2 × spaceTimeL2) → ℝ)
      pairInnerKernel isCovarianceKernel_pairInner
  have hgp : IsGaussianProcess (fun φ ω ↦ ω (emb (toSpaceTimeL2 φ))) canonicalNoisePairMeasure :=
    hgp_eval.comp_right (fun φ ↦ emb (toSpaceTimeL2 φ))
  have hlp : ∀ a, MemLp (fun ω : canonicalNoisePairSpace ↦ ω a) 2 canonicalNoisePairMeasure :=
    fun a ↦ HasGaussianLaw.memLp_two (hgp_eval.hasGaussianLaw_eval a)
  have hmean : ∀ a, ∫ ω : canonicalNoisePairSpace, ω a ∂canonicalNoisePairMeasure = 0 := fun a ↦ by
    rw [canonicalNoisePairMeasure_eq]
    exact integral_eval_gaussianProcessLaw (0 : (spaceTimeL2 × spaceTimeL2) → ℝ)
      pairInnerKernel isCovarianceKernel_pairInner a
  refine ⟨hgp, ?_, ?_, ?_, ?_, ?_⟩
  · have h0 : toSpaceTimeL2 0 = 0 := by
      rw [toSpaceTimeL2_eq_toLp MemLp.zero]
      exact Lp.ext ((MemLp.coeFn_toLp MemLp.zero).trans (Lp.coeFn_zero ℝ 2 _).symm)
    exact canonical_pair_coord_zero_sq (hlp _) (by
      simp [h0, hemb_zero, sq, canonical_pair_coord_integral_mul, pairInnerKernel])
  · intro φ₁ φ₂ h₁ h₂
    have hadd : toSpaceTimeL2 (φ₁ + φ₂) = toSpaceTimeL2 φ₁ + toSpaceTimeL2 φ₂ := by
      rw [toSpaceTimeL2_eq_toLp (h₁.add h₂), toSpaceTimeL2_eq_toLp h₁, toSpaceTimeL2_eq_toLp h₂]
      exact MemLp.toLp_add h₁ h₂
    have hzero := canonical_pair_coord_zero_sq ((hlp _).sub ((hlp _).add (hlp _))) (by
      let u := toSpaceTimeL2 φ₁; let v := toSpaceTimeL2 φ₂
      let c : Fin 3 → ℝ := fun i ↦ if i = 0 then 1 else -1
      let p : Fin 3 → spaceTimeL2 × spaceTimeL2 :=
        fun i ↦ if i = 0 then emb (u + v) else if i = 1 then emb u else emb v
      have hfn : (fun ω : canonicalNoisePairSpace ↦
          (ω (emb (toSpaceTimeL2 (φ₁ + φ₂))) -
            (ω (emb (toSpaceTimeL2 φ₁)) + ω (emb (toSpaceTimeL2 φ₂)))) ^ 2) =
          fun ω ↦ (∑ i : Fin 3, c i * ω (p i)) ^ 2 := funext fun ω ↦ by
        simp only [hadd, Fin.sum_univ_three, c, p, Fin.reduceEq, ite_true, ite_false]; ring
      change ∫ ω : canonicalNoisePairSpace,
        (ω (emb (toSpaceTimeL2 (φ₁ + φ₂))) -
          (ω (emb (toSpaceTimeL2 φ₁)) + ω (emb (toSpaceTimeL2 φ₂)))) ^ 2
          ∂canonicalNoisePairMeasure = 0
      rw [hfn, canonical_pair_coord_lin_sq c p]
      simp only [Fin.sum_univ_three, c, p, Fin.reduceEq, ite_true, ite_false, hemb_inner,
        inner_add_left, inner_add_right, real_inner_comm v u]
      ring)
    filter_upwards [hzero] with ω hω
    exact sub_eq_zero.mp hω
  · intro c φ hφ
    have hsm : toSpaceTimeL2 (c • φ) = c • toSpaceTimeL2 φ := by
      rw [toSpaceTimeL2_eq_toLp (hφ.const_smul c), toSpaceTimeL2_eq_toLp hφ]
      exact MemLp.toLp_const_smul c hφ
    have hzero := canonical_pair_coord_zero_sq ((hlp _).sub ((hlp _).const_mul c)) (by
      let u := toSpaceTimeL2 φ
      let a : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else -c
      let p : Fin 2 → spaceTimeL2 × spaceTimeL2 :=
        fun i ↦ if i = 0 then emb (c • u) else emb u
      have hfn : (fun ω : canonicalNoisePairSpace ↦
          (ω (emb (toSpaceTimeL2 (c • φ))) - c * ω (emb (toSpaceTimeL2 φ))) ^ 2) =
          fun ω ↦ (∑ i : Fin 2, a i * ω (p i)) ^ 2 := funext fun ω ↦ by
        simp only [hsm, Fin.sum_univ_two, a, p, Fin.reduceEq, ite_true, ite_false]; ring
      change ∫ ω : canonicalNoisePairSpace,
        (ω (emb (toSpaceTimeL2 (c • φ))) - c * ω (emb (toSpaceTimeL2 φ))) ^ 2
          ∂canonicalNoisePairMeasure = 0
      rw [hfn, canonical_pair_coord_lin_sq a p]
      simp only [Fin.sum_univ_two, a, p, Fin.reduceEq, ite_true, ite_false, hemb_inner,
        inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      ring)
    filter_upwards [hzero] with ω hω
    exact sub_eq_zero.mp hω
  · intro φ _
    exact hmean _
  · intro φ₁ φ₂ h₁ h₂
    rw [canonical_pair_coord_integral_mul, hemb_inner, toSpaceTimeL2_eq_toLp h₁,
      toSpaceTimeL2_eq_toLp h₂, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [h₁.coeFn_toLp, h₂.coeFn_toLp] with z hz₁ hz₂
    simp [hz₁, hz₂, mul_comm]

/-- Canonical Hilbert-space realization satisfies `IsIndependentSpaceTimeWhiteNoisePair`. -/
theorem isIndependentSpaceTimeWhiteNoisePair_canonical :
    IsIndependentSpaceTimeWhiteNoisePair canonicalNoisePairMeasure
      canonicalBranchingNoise canonicalDiffusionNoise := by
  have hgp_eval : IsGaussianProcess (fun t (ω : canonicalNoisePairSpace) ↦ ω t)
      canonicalNoisePairMeasure := by
    rw [canonicalNoisePairMeasure_eq]
    exact isGaussianProcess_eval_gaussianProcessLaw (0 : (spaceTimeL2 × spaceTimeL2) → ℝ)
      pairInnerKernel isCovarianceKernel_pairInner
  have hjoint : IsGaussianProcess (fun (p : Bool × (ℝ × ℝ → ℝ)) ω ↦
      if p.1 then canonicalBranchingNoise p.2 ω else canonicalDiffusionNoise p.2 ω)
      canonicalNoisePairMeasure := by
    let map : Bool × (ℝ × ℝ → ℝ) → spaceTimeL2 × spaceTimeL2 :=
      fun p ↦ if p.1 then (toSpaceTimeL2 p.2, 0) else (0, toSpaceTimeL2 p.2)
    have heq : (fun (p : Bool × (ℝ × ℝ → ℝ)) (ω : canonicalNoisePairSpace) ↦
        if p.1 then canonicalBranchingNoise p.2 ω else canonicalDiffusionNoise p.2 ω) =
        (fun u ω ↦ ω u) ∘ map := by
      funext p ω
      cases hp : p.1
      · simp [hp, map, canonicalDiffusionNoise_def]
      · simp [hp, map, canonicalBranchingNoise_def]
    rw [heq]
    exact hgp_eval.comp_right map
  have heta : IsSpaceTimeWhiteNoise canonicalNoisePairMeasure canonicalBranchingNoise := by
    have hproj := isSpaceTimeWhiteNoise_canonicalPair_proj
      (fun u ↦ (u, 0)) rfl (fun u v ↦ by simp [pairInnerKernel])
    exact hproj
  have hchi : IsSpaceTimeWhiteNoise canonicalNoisePairMeasure canonicalDiffusionNoise := by
    have hproj := isSpaceTimeWhiteNoise_canonicalPair_proj
      (fun u ↦ (0, u)) rfl (fun u v ↦ by simp [pairInnerKernel])
    exact hproj
  refine ⟨hjoint, heta, hchi, fun φ₁ φ₂ _ _ ↦ ?_⟩
  change ∫ ω : canonicalNoisePairSpace,
      ω (toSpaceTimeL2 φ₁, 0) * ω (0, toSpaceTimeL2 φ₂) ∂canonicalNoisePairMeasure = 0
  rw [canonical_pair_coord_integral_mul]
  simp [pairInnerKernel]

/-- Non-vacuity witness: there exists a nontrivial probability space supporting an independent
pair of centered Gaussian space-time white noises (under standard Lean axioms). -/
theorem exists_independentWhiteNoisePair_nontrivial :
    ∃ (Ω : Type) (_ : Nontrivial Ω) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (η χ : (ℝ × ℝ → ℝ) → Ω → ℝ),
      IsIndependentSpaceTimeWhiteNoisePair μ η χ :=
  ⟨canonicalNoisePairSpace, inferInstance, inferInstance, canonicalNoisePairMeasure,
    canonicalBranchingNoise, canonicalDiffusionNoise,
    isIndependentSpaceTimeWhiteNoisePair_canonical⟩

end Papers.arxiv_2106_11619
