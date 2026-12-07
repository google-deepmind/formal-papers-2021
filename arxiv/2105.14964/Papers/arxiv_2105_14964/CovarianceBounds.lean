module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viswanathan Ramachandran, Astrid Barreiro,
   Gabriele Liga, Alex Alvarado, "A Capacity Region Outer Bound for the Two-User Perturbative
   Nonlinear Fiber Optical Channel", arXiv:2105.14964 (v3), https://arxiv.org/abs/2105.14964.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_14964.ConverseSteps
public import Papers.arxiv_2105_14964.OuterBoundRegion
public import TauCeti.Analysis.Matrix.PosSemidef.Determinant
public import Mathlib.Probability.Moments.Variance

/-!
# 2D Conditional and 4D Joint Covariance Trace and Determinant Bounds

This module formalizes the 2-dimensional conditional and 4-dimensional joint covariance trace
cancellation identities, determinant-trace AM-GM bounds, and log-determinant SNR upper bounds
used in Appendix A of the two-user wavelength-division multiplexing (WDM) perturbative nonlinear
optical channel paper under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2105_14964.rotScale_var_sum_eq`,
  `Papers.arxiv_2105_14964.memlessOutputY_var_sum_algebra`,
  `Papers.arxiv_2105_14964.condOutputYRe`, `Papers.arxiv_2105_14964.condOutputYIm`,
  `Papers.arxiv_2105_14964.condOutputZRe`, `Papers.arxiv_2105_14964.condOutputZIm`,
  `Papers.arxiv_2105_14964.variance_condOutputYRe_add_condOutputYIm`,
  `Papers.arxiv_2105_14964.variance_condOutputYRe_add_condOutputYIm_le`,
  `Papers.arxiv_2105_14964.variance_condOutputZRe_add_condOutputZIm`,
  `Papers.arxiv_2105_14964.variance_condOutputZRe_add_condOutputZIm_le`:
  algebraic and measure-theoretic trace-variance cancellation identities for conditioned outputs.
* `Papers.arxiv_2105_14964.det_le_quarter_add_diag_sq`,
  `Papers.arxiv_2105_14964.det_covMatrix_fin2_le`,
  `Papers.arxiv_2105_14964.det_covMatrix_condOutputY_le`,
  `Papers.arxiv_2105_14964.det_covMatrix_condOutputZ_le`,
  `Papers.arxiv_2105_14964.half_logb_det_div_gaussianNoiseCov2D_le`,
  `Papers.arxiv_2105_14964.half_logb_det_div_gaussianNoiseCov2D_user2_le`:
  2D determinant-trace AM-GM inequalities and per-symbol conditional log-determinant SNR bounds.
* `Papers.arxiv_2105_14964.det_le_fourth_sum_diag_pow_four`,
  `Papers.arxiv_2105_14964.det_covMatrix_fin4_le`,
  `Papers.arxiv_2105_14964.quarter_joint_var_sum_circularGaussian_eq`,
  `Papers.arxiv_2105_14964.quarter_joint_var_sum_circularGaussian_le_quadGainFactor4`,
  `Papers.arxiv_2105_14964.det_jointCov_le_quadGainFactor2_pow_four`,
  `Papers.arxiv_2105_14964.det_jointCov_le_quadGainFactor4_pow_four`,
  `Papers.arxiv_2105_14964.half_logb_det_div_gaussianNoiseCov4D_le`,
  `Papers.arxiv_2105_14964.half_logb_det_div_gaussianNoiseCov4D_le_quadGainFactor2`,
  `Papers.arxiv_2105_14964.errata_eq21_strict_inequality`:
  4D joint covariance determinant-trace bounds, log-determinant sum-rate bounds, and strict
  inequality between `quadGainFactor2` and `quadGainFactor4`.

## Source correspondence

* Appendix A, Equations (17) and (19) (`\label{eq:conv4}`, lines 260–283):
  2D trace-variance cancellation and conditional covariance determinant/log-determinant bounds.
* Appendix A, Equation (21) (`\label{eq:conv6}`, lines 290–294):
  4D joint covariance determinant/log-determinant bounds and `errata_eq21_strict_inequality`.

## Formalization Notes

* In Appendix A, Equation (21) (`\label{eq:conv6}`, line 293), the last step writes `$=$` with
  coefficient $4 |g_x|^2 P_{2i}^2$ and $4 |g_w|^2 P_{1i}^2$ (`quadGainFactor4`), whereas under the
  circularly symmetric Gaussian fourth-moment relation $\mathbb{E}[|W_i|^4] = 2 P_{2i}^2$ and
  $\mathbb{E}[|X_i|^4] = 2 P_{1i}^2$ used in Equations (18) and (20) (lines 277 and 286), the exact
  quarter-trace uses coefficient $2$ (`quadGainFactor2`). Line 293 holds as a strict upper bound
  (`errata_eq21_strict_inequality` and `quarter_joint_var_sum_circularGaussian_le_quadGainFactor4`).
-/

public section

namespace Papers.arxiv_2105_14964

open MeasureTheory ProbabilityTheory Filter Topology
open scoped Real ENNReal Matrix

noncomputable section

/-! ### Appendix A 2D Conditional Covariance Trace and Determinant Bounds -/

/-- General 2D rotational-scaling variance sum identity: when in-phase and quadrature components
with variances $(v_R, v_I)$ and cross-covariance $c_{RI}$ undergo the orthogonal rotation-scaling
$(a X^R - b X^I, a X^I + b X^R)$ with independent additive noise variances $(\sigma_R^2,
\sigma_I^2)$, the cross-covariance terms $\mp 2 a b c_{RI}$ cancel in the trace:
$(a^2 v_R + b^2 v_I - 2 a b c_{RI} + \sigma_R^2) +
(a^2 v_I + b^2 v_R + 2 a b c_{RI} + \sigma_I^2) =
(a^2 + b^2)(v_R + v_I) + (\sigma_R^2 + \sigma_I^2)$. -/
theorem rotScale_var_sum_eq (a b v_R v_I c_RI σ_R_sq σ_I_sq : ℝ) :
    (a ^ 2 * v_R + b ^ 2 * v_I - 2 * a * b * c_RI + σ_R_sq) +
        (a ^ 2 * v_I + b ^ 2 * v_R + 2 * a * b * c_RI + σ_I_sq) =
      (a ^ 2 + b ^ 2) * (v_R + v_I) + (σ_R_sq + σ_I_sq) := by
  ring

/-- Specialization of the 2D trace-variance cancellation identity to the memoryless XPM channel
coefficients $a = 1 + |w|^2 g_{(x)}^R$ and $b = |w|^2 g_{(x)}^I$ with isotropic noise variance
$\sigma^2$: the sum of the conditioned in-phase and quadrature variances equals
$(1 + 2 g_{(x)}^R |w|^2 + |g_{(x)}|^2 |w|^4)(v_R + v_I) + 2 \sigma^2$. -/
theorem memlessOutputY_var_sum_algebra (g_x w : ℂ) (v_R v_I c_RI σ : ℝ) :
    ((1 + ‖w‖ ^ 2 * g_x.re) ^ 2 * v_R + (‖w‖ ^ 2 * g_x.im) ^ 2 * v_I -
          2 * (1 + ‖w‖ ^ 2 * g_x.re) * (‖w‖ ^ 2 * g_x.im) * c_RI + σ ^ 2) +
        ((1 + ‖w‖ ^ 2 * g_x.re) ^ 2 * v_I + (‖w‖ ^ 2 * g_x.im) ^ 2 * v_R +
          2 * (1 + ‖w‖ ^ 2 * g_x.re) * (‖w‖ ^ 2 * g_x.im) * c_RI + σ ^ 2) =
      effectiveGainSq g_x w * (v_R + v_I) + 2 * σ ^ 2 := by
  rw [effectiveGainSq_eq_add_sq]
  ring

/-- Conditioned in-phase (real) random output of receiver 1 given interfering symbol $W_i = w$:
$\tilde{Y}_i^R(w) = (1 + |w|^2 g_{(x)}^R) X_i^R - |w|^2 g_{(x)}^I X_i^I + N_i^{(x)R}$. -/
def condOutputYRe {Ω : Type*} (g_x w : ℂ) (X_R X_I N_R : Ω → ℝ) (ω : Ω) : ℝ :=
  (1 + ‖w‖ ^ 2 * g_x.re) * X_R ω - ‖w‖ ^ 2 * g_x.im * X_I ω + N_R ω

/-- Definitional unfolding of `condOutputYRe`. -/
theorem condOutputYRe_def {Ω : Type*} (g_x w : ℂ) (X_R X_I N_R : Ω → ℝ) (ω : Ω) :
    condOutputYRe g_x w X_R X_I N_R ω =
      (1 + ‖w‖ ^ 2 * g_x.re) * X_R ω - ‖w‖ ^ 2 * g_x.im * X_I ω + N_R ω := by rfl

/-- Conditioned quadrature (imaginary) random output of receiver 1 given interfering symbol
$W_i = w$:
$\tilde{Y}_i^I(w) = (1 + |w|^2 g_{(x)}^R) X_i^I + |w|^2 g_{(x)}^I X_i^R + N_i^{(x)I}$. -/
def condOutputYIm {Ω : Type*} (g_x w : ℂ) (X_R X_I N_I : Ω → ℝ) (ω : Ω) : ℝ :=
  (1 + ‖w‖ ^ 2 * g_x.re) * X_I ω + ‖w‖ ^ 2 * g_x.im * X_R ω + N_I ω

/-- Definitional unfolding of `condOutputYIm`. -/
theorem condOutputYIm_def {Ω : Type*} (g_x w : ℂ) (X_R X_I N_I : Ω → ℝ) (ω : Ω) :
    condOutputYIm g_x w X_R X_I N_I ω =
      (1 + ‖w‖ ^ 2 * g_x.re) * X_I ω + ‖w‖ ^ 2 * g_x.im * X_R ω + N_I ω := by rfl

/-- Conditioned in-phase (real) random output of receiver 2 given interfering symbol $X_i = x$:
$\tilde{Z}_i^R(x) = (1 + |x|^2 g_{(w)}^R) W_i^R - |x|^2 g_{(w)}^I W_i^I + N_i^{(w)R}$. -/
def condOutputZRe {Ω : Type*} (g_w x : ℂ) (W_R W_I N_R : Ω → ℝ) (ω : Ω) : ℝ :=
  (1 + ‖x‖ ^ 2 * g_w.re) * W_R ω - ‖x‖ ^ 2 * g_w.im * W_I ω + N_R ω

/-- Conditioned quadrature (imaginary) random output of receiver 2 given interfering symbol
$X_i = x$:
$\tilde{Z}_i^I(x) = (1 + |x|^2 g_{(w)}^R) W_i^I + |x|^2 g_{(w)}^I W_i^R + N_i^{(w)I}$. -/
def condOutputZIm {Ω : Type*} (g_w x : ℂ) (W_R W_I N_I : Ω → ℝ) (ω : Ω) : ℝ :=
  (1 + ‖x‖ ^ 2 * g_w.re) * W_I ω + ‖x‖ ^ 2 * g_w.im * W_R ω + N_I ω

/-- Definitional unfolding of `condOutputZRe`. -/
theorem condOutputZRe_def {Ω : Type*} (g_w x : ℂ) (W_R W_I N_R : Ω → ℝ) (ω : Ω) :
    condOutputZRe g_w x W_R W_I N_R ω =
      (1 + ‖x‖ ^ 2 * g_w.re) * W_R ω - ‖x‖ ^ 2 * g_w.im * W_I ω + N_R ω := by rfl

/-- Definitional unfolding of `condOutputZIm`. -/
theorem condOutputZIm_def {Ω : Type*} (g_w x : ℂ) (W_R W_I N_I : Ω → ℝ) (ω : Ω) :
    condOutputZIm g_w x W_R W_I N_I ω =
      (1 + ‖x‖ ^ 2 * g_w.re) * W_I ω + ‖x‖ ^ 2 * g_w.im * W_R ω + N_I ω := by rfl

/-- Variance of a difference of scaled square-integrable random variables:
$\mathrm{Var}(a X_R - b X_I) = a^2 \mathrm{Var}(X_R) - 2 a b \, \mathrm{Cov}(X_R, X_I) +
b^2 \mathrm{Var}(X_I)$. -/
private lemma variance_linear_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] (a b : ℝ) {X_R X_I : Ω → ℝ}
    (hXR : MemLp X_R 2 P) (hXI : MemLp X_I 2 P) :
    variance (fun ω ↦ a * X_R ω - b * X_I ω) P =
      a ^ 2 * variance X_R P - 2 * a * b * cov[X_R, X_I; P] + b ^ 2 * variance X_I P := by
  rw [variance_fun_sub (hXR.const_mul a) (hXI.const_mul b),
    variance_const_mul, variance_const_mul,
    covariance_const_mul_left, covariance_const_mul_right]
  ring

/-- Variance of a sum of scaled square-integrable random variables:
$\mathrm{Var}(a X_I + b X_R) = a^2 \mathrm{Var}(X_I) + 2 a b \, \mathrm{Cov}(X_R, X_I) +
b^2 \mathrm{Var}(X_R)$. -/
private lemma variance_linear_add {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] (a b : ℝ) {X_R X_I : Ω → ℝ}
    (hXR : MemLp X_R 2 P) (hXI : MemLp X_I 2 P) :
    variance (fun ω ↦ a * X_I ω + b * X_R ω) P =
      a ^ 2 * variance X_I P + 2 * a * b * cov[X_R, X_I; P] + b ^ 2 * variance X_R P := by
  rw [variance_fun_add (hXI.const_mul a) (hXR.const_mul b),
    variance_const_mul, variance_const_mul,
    covariance_const_mul_left, covariance_const_mul_right, covariance_comm X_I X_R]
  ring

/-- **Measure-theoretic 2D conditional output variance trace identity**: on any probability space
$(\Omega, P)$, for square-integrable signal components $(X_R, X_I)$ independent of the additive
noise components $N_R$ and $N_I$ with $\mathrm{Var}(N_R) = \mathrm{Var}(N_I) = \sigma^2$,
$\mathrm{Var}(\tilde{Y}_i^R(w)) + \mathrm{Var}(\tilde{Y}_i^I(w)) =
(1 + 2 g_{(x)}^R |w|^2 + |g_{(x)}|^2 |w|^4)(\mathrm{Var}(X_R) + \mathrm{Var}(X_I)) +
2 \sigma^2$. -/
theorem variance_condOutputYRe_add_condOutputYIm {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (g_x w : ℂ)
    {X_R X_I N_R N_I : Ω → ℝ} {σ : ℝ}
    (hXR : MemLp X_R 2 P) (hXI : MemLp X_I 2 P)
    (hNR : MemLp N_R 2 P) (hNI : MemLp N_I 2 P)
    (hIndepR : (fun ω ↦ (X_R ω, X_I ω)) ⟂ᵢ[P] N_R)
    (hIndepI : (fun ω ↦ (X_R ω, X_I ω)) ⟂ᵢ[P] N_I)
    (hVarNR : variance N_R P = σ ^ 2) (hVarNI : variance N_I P = σ ^ 2) :
    variance (condOutputYRe g_x w X_R X_I N_R) P +
        variance (condOutputYIm g_x w X_R X_I N_I) P =
      effectiveGainSq g_x w * (variance X_R P + variance X_I P) + 2 * σ ^ 2 := by
  set a : ℝ := 1 + ‖w‖ ^ 2 * g_x.re
  set b : ℝ := ‖w‖ ^ 2 * g_x.im
  have hMeas₁ : Measurable (fun p : ℝ × ℝ ↦ a * p.1 - b * p.2) := by fun_prop
  have hMeas₂ : Measurable (fun p : ℝ × ℝ ↦ a * p.2 + b * p.1) := by fun_prop
  have hInd₁ : (fun ω ↦ a * X_R ω - b * X_I ω) ⟂ᵢ[P] N_R :=
    hIndepR.comp hMeas₁ measurable_id
  have hInd₂ : (fun ω ↦ a * X_I ω + b * X_R ω) ⟂ᵢ[P] N_I :=
    hIndepI.comp hMeas₂ measurable_id
  have hLp₁ : MemLp (fun ω ↦ a * X_R ω - b * X_I ω) 2 P :=
    (hXR.const_mul a).sub (hXI.const_mul b)
  have hLp₂ : MemLp (fun ω ↦ a * X_I ω + b * X_R ω) 2 P :=
    (hXI.const_mul a).add (hXR.const_mul b)
  have hVarRe :
      variance (condOutputYRe g_x w X_R X_I N_R) P =
        (a ^ 2 * variance X_R P - 2 * a * b * cov[X_R, X_I; P] + b ^ 2 * variance X_I P) +
          σ ^ 2 := by
    unfold condOutputYRe
    rw [hInd₁.variance_fun_add hLp₁ hNR, variance_linear_sub a b hXR hXI, hVarNR]
  have hVarIm :
      variance (condOutputYIm g_x w X_R X_I N_I) P =
        (a ^ 2 * variance X_I P + 2 * a * b * cov[X_R, X_I; P] + b ^ 2 * variance X_R P) +
          σ ^ 2 := by
    unfold condOutputYIm
    rw [hInd₂.variance_fun_add hLp₂ hNI, variance_linear_add a b hXR hXI, hVarNI]
  rw [hVarRe, hVarIm, effectiveGainSq_eq_add_sq]
  ring

/-- Upper bound on the conditioned output variance sum under a variance power budget
$\mathrm{Var}(X_R) + \mathrm{Var}(X_I) \le P_{1i}$:
$\mathrm{Var}(\tilde{Y}_i^R(w)) + \mathrm{Var}(\tilde{Y}_i^I(w)) \le
\mathrm{effectiveGainSq}\, g_{(x)}\, w \cdot P_{1i} + 2 \sigma^2$. -/
theorem variance_condOutputYRe_add_condOutputYIm_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (g_x w : ℂ)
    {X_R X_I N_R N_I : Ω → ℝ} {σ P₁ᵢ : ℝ}
    (hXR : MemLp X_R 2 P) (hXI : MemLp X_I 2 P)
    (hNR : MemLp N_R 2 P) (hNI : MemLp N_I 2 P)
    (hIndepR : (fun ω ↦ (X_R ω, X_I ω)) ⟂ᵢ[P] N_R)
    (hIndepI : (fun ω ↦ (X_R ω, X_I ω)) ⟂ᵢ[P] N_I)
    (hVarNR : variance N_R P = σ ^ 2) (hVarNI : variance N_I P = σ ^ 2)
    (hP₁ : variance X_R P + variance X_I P ≤ P₁ᵢ) :
    variance (condOutputYRe g_x w X_R X_I N_R) P +
        variance (condOutputYIm g_x w X_R X_I N_I) P ≤
      effectiveGainSq g_x w * P₁ᵢ + 2 * σ ^ 2 := by
  rw [variance_condOutputYRe_add_condOutputYIm g_x w hXR hXI hNR hNI hIndepR hIndepI hVarNR hVarNI]
  have hmul : effectiveGainSq g_x w * (variance X_R P + variance X_I P) ≤
      effectiveGainSq g_x w * P₁ᵢ :=
    mul_le_mul_of_nonneg_left hP₁ (effectiveGainSq_nonneg g_x w)
  linarith

/-- **Measure-theoretic 2D conditional output variance trace identity for user 2**:
$\mathrm{Var}(\tilde{Z}_i^R(x)) + \mathrm{Var}(\tilde{Z}_i^I(x)) =
(1 + 2 g_{(w)}^R |x|^2 + |g_{(w)}|^2 |x|^4)(\mathrm{Var}(W_R) + \mathrm{Var}(W_I)) +
2 \sigma^2$. -/
theorem variance_condOutputZRe_add_condOutputZIm {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (g_w x : ℂ)
    {W_R W_I N_R N_I : Ω → ℝ} {σ : ℝ}
    (hWR : MemLp W_R 2 P) (hWI : MemLp W_I 2 P)
    (hNR : MemLp N_R 2 P) (hNI : MemLp N_I 2 P)
    (hIndepR : (fun ω ↦ (W_R ω, W_I ω)) ⟂ᵢ[P] N_R)
    (hIndepI : (fun ω ↦ (W_R ω, W_I ω)) ⟂ᵢ[P] N_I)
    (hVarNR : variance N_R P = σ ^ 2) (hVarNI : variance N_I P = σ ^ 2) :
    variance (condOutputZRe g_w x W_R W_I N_R) P +
        variance (condOutputZIm g_w x W_R W_I N_I) P =
      effectiveGainSq g_w x * (variance W_R P + variance W_I P) + 2 * σ ^ 2 := by
  exact variance_condOutputYRe_add_condOutputYIm g_w x hWR hWI hNR hNI hIndepR hIndepI hVarNR hVarNI

/-- Upper bound on user 2's conditioned output variance sum under a variance power budget
$\mathrm{Var}(W_R) + \mathrm{Var}(W_I) \le P_{2i}$. -/
theorem variance_condOutputZRe_add_condOutputZIm_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (g_w x : ℂ)
    {W_R W_I N_R N_I : Ω → ℝ} {σ P₂ᵢ : ℝ}
    (hWR : MemLp W_R 2 P) (hWI : MemLp W_I 2 P)
    (hNR : MemLp N_R 2 P) (hNI : MemLp N_I 2 P)
    (hIndepR : (fun ω ↦ (W_R ω, W_I ω)) ⟂ᵢ[P] N_R)
    (hIndepI : (fun ω ↦ (W_R ω, W_I ω)) ⟂ᵢ[P] N_I)
    (hVarNR : variance N_R P = σ ^ 2) (hVarNI : variance N_I P = σ ^ 2)
    (hP₂ : variance W_R P + variance W_I P ≤ P₂ᵢ) :
    variance (condOutputZRe g_w x W_R W_I N_R) P +
        variance (condOutputZIm g_w x W_R W_I N_I) P ≤
      effectiveGainSq g_w x * P₂ᵢ + 2 * σ ^ 2 := by
  exact variance_condOutputYRe_add_condOutputYIm_le g_w x hWR hWI hNR hNI hIndepR hIndepI
    hVarNR hVarNI hP₂

/-- Since $\mathrm{Var}(X_R) \le \mathbb{E}[X_R^2] = p_{1i}^R$ and $\mathrm{Var}(X_I) \le
\mathbb{E}[X_I^2] = p_{1i}^I$, a second-moment symbol power constraint
$p_{1i}^R + p_{1i}^I \le P_{1i}$ implies $\mathrm{Var}(X_R) + \mathrm{Var}(X_I) \le P_{1i}$. -/
theorem variance_add_variance_le_of_second_moment_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X_R X_I : Ω → ℝ} {P₁ᵢ : ℝ}
    (hXR : AEStronglyMeasurable X_R P) (hXI : AEStronglyMeasurable X_I P)
    (hPow : P[X_R ^ 2] + P[X_I ^ 2] ≤ P₁ᵢ) :
    variance X_R P + variance X_I P ≤ P₁ᵢ :=
  (add_le_add (variance_le_expectation_sq hXR) (variance_le_expectation_sq hXI)).trans hPow

/-- Diagonal entries of `TauCeti.covMatrix μ` equal the coordinate variances
$\mathrm{Var}(z_i; \mu)$. -/
theorem covMatrix_diag_eq_variance {ι : Type*}
    (μ : Measure (EuclideanSpace ℝ ι)) (i : ι) :
    TauCeti.covMatrix μ i i = variance (fun z : EuclideanSpace ℝ ι ↦ z i) μ := by
  rw [TauCeti.covMatrix_apply, covariance_self]
  exact (by fun_prop : Measurable (fun z : EuclideanSpace ℝ ι ↦ z i)).aemeasurable

/-- **2D positive-semidefinite determinant-trace AM-GM inequality**: for any $2 \times 2$ real
positive-semidefinite matrix $S$, $\det S \le \frac{1}{4} (S_{00} + S_{11})^2$. -/
theorem det_le_quarter_add_diag_sq {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosSemidef) :
    S.det ≤ (1 / 4 : ℝ) * (S 0 0 + S 1 1) ^ 2 := by
  have h := hS.det_le_trace_div_card_pow
  rw [Fintype.card_fin, Matrix.trace, Fin.sum_univ_two] at h
  dsimp only [Matrix.diag_apply] at h
  linarith [show ((S 0 0 + S 1 1) / (2 : ℕ) : ℝ) ^ 2 = (1 / 4 : ℝ) * (S 0 0 + S 1 1) ^ 2 by
    push_cast; ring]

/-- **2D covariance matrix determinant-trace bound**: for any finite measure $\mu$ on
`EuclideanSpace ℝ (Fin 2)` with finite second moment,
$\det(\mathrm{cov}(\mu)) \le ((\mathrm{Var}(z_0) + \mathrm{Var}(z_1)) / 2)^2$. -/
theorem det_covMatrix_fin2_le {μ : Measure (EuclideanSpace ℝ (Fin 2))}
    [IsFiniteMeasure μ] (hμ : MemLp id 2 μ) :
    (TauCeti.covMatrix μ).det ≤
      ((variance (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) μ +
          variance (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) μ) / 2) ^ 2 := by
  have h := det_le_quarter_add_diag_sq (TauCeti.posSemidef_covMatrix μ hμ)
  rw [covMatrix_diag_eq_variance, covMatrix_diag_eq_variance] at h
  linarith [show (1 / 4 : ℝ) *
      (variance (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) μ +
        variance (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) μ) ^ 2 =
    ((variance (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) μ +
        variance (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) μ) / 2) ^ 2 by ring]

/-- Nonnegativity of the trace $S_{00} + S_{11}$ of a $2 \times 2$ real
positive-semidefinite matrix. -/
private lemma trace_fin2_nonneg {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosSemidef) :
    0 ≤ S 0 0 + S 1 1 := by
  have htr : S 0 0 + S 1 1 = ∑ i : Fin 2, hS.isHermitian.eigenvalues i := by
    have h := hS.isHermitian.trace_eq_sum_eigenvalues
    rw [Matrix.trace, Fin.sum_univ_two] at h
    simpa using h
  rw [htr]
  exact Finset.sum_nonneg fun i _ ↦ hS.eigenvalues_nonneg i

/-- **User 1 2D conditional covariance determinant bound**: for any $2 \times 2$
positive-semidefinite conditional covariance matrix $S$ of $(\tilde{Y}_i^R,
\tilde{Y}_i^I)$ given $W_i = w$ whose trace satisfies
$S_{00} + S_{11} \le (1 + 2 g_{(x)}^R |w|^2 + |g_{(x)}|^2 |w|^4) P_{1i} +
2 \sigma^2$,
$\det S \le (\frac{1}{2}(1 + 2 g_{(x)}^R |w|^2 + |g_{(x)}|^2 |w|^4) P_{1i} +
\sigma^2)^2$. -/
theorem det_covMatrix_condOutputY_le {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosSemidef)
    {g_x w : ℂ} {P₁ᵢ σ : ℝ}
    (htr : S 0 0 + S 1 1 ≤ effectiveGainSq g_x w * P₁ᵢ + 2 * σ ^ 2) :
    S.det ≤ (effectiveGainSq g_x w * P₁ᵢ / 2 + σ ^ 2) ^ 2 := by
  have hdet := det_le_quarter_add_diag_sq hS
  have h0 : 0 ≤ (S 0 0 + S 1 1) / 2 := div_nonneg (trace_fin2_nonneg hS) zero_le_two
  have hhalf : (S 0 0 + S 1 1) / 2 ≤ effectiveGainSq g_x w * P₁ᵢ / 2 + σ ^ 2 := by linarith
  have hsq : ((S 0 0 + S 1 1) / 2) ^ 2 ≤ (effectiveGainSq g_x w * P₁ᵢ / 2 + σ ^ 2) ^ 2 :=
    pow_le_pow_left₀ h0 hhalf 2
  linarith [show (1 / 4 : ℝ) * (S 0 0 + S 1 1) ^ 2 = ((S 0 0 + S 1 1) / 2) ^ 2 by ring]

/-- **User 2 2D conditional covariance determinant bound**: for any $2 \times 2$
positive-semidefinite conditional covariance matrix $S$ of $(\tilde{Z}_i^R,
\tilde{Z}_i^I)$ given $X_i = x$ whose trace satisfies
$S_{00} + S_{11} \le (1 + 2 g_{(w)}^R |x|^2 + |g_{(w)}|^2 |x|^4) P_{2i} +
2 \sigma^2$,
$\det S \le (\frac{1}{2}(1 + 2 g_{(w)}^R |x|^2 + |g_{(w)}|^2 |x|^4) P_{2i} +
\sigma^2)^2$. -/
theorem det_covMatrix_condOutputZ_le {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosSemidef)
    {g_w x : ℂ} {P₂ᵢ σ : ℝ}
    (htr : S 0 0 + S 1 1 ≤ effectiveGainSq g_w x * P₂ᵢ + 2 * σ ^ 2) :
    S.det ≤ (effectiveGainSq g_w x * P₂ᵢ / 2 + σ ^ 2) ^ 2 :=
  det_covMatrix_condOutputY_le hS htr

/-- **User 1 2D conditional log-determinant SNR bound**: for $\sigma > 0$, $P_{1i} \ge 0$, and any
$2 \times 2$ positive-definite conditional covariance matrix $S$ satisfying
$S_{00} + S_{11} \le \mathrm{effectiveGainSq}\, g_{(x)}\, w \cdot P_{1i} + 2 \sigma^2$,
$\frac{1}{2} \log_2(\det S / \det(\sigma^2 I_2)) \le
\log_2(1 + \mathrm{effectiveGainSq}\, g_{(x)}\, w \cdot P_{1i} / (2 \sigma^2))$. -/
theorem half_logb_det_div_gaussianNoiseCov2D_le
    {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosDef)
    {g_x w : ℂ} {P₁ᵢ σ : ℝ} (hP₁ : 0 ≤ P₁ᵢ) (hσ : 0 < σ)
    (htr : S 0 0 + S 1 1 ≤ effectiveGainSq g_x w * P₁ᵢ + 2 * σ ^ 2) :
    (1 / 2 : ℝ) * Real.logb 2 (S.det / (gaussianNoiseCov2D σ).det) ≤
      Real.logb 2 (1 + effectiveGainSq g_x w * P₁ᵢ / (2 * σ ^ 2)) := by
  have hdet_bound := det_covMatrix_condOutputY_le hS.posSemidef htr
  rw [det_gaussianNoiseCov2D]
  have hσ4 : (0 : ℝ) < σ ^ 4 := by positivity
  have hσ2 : (0 : ℝ) < σ ^ 2 := by positivity
  have hratio_pos : 0 < S.det / σ ^ 4 := div_pos hS.det_pos hσ4
  have hgain_nonneg : 0 ≤ effectiveGainSq g_x w * P₁ᵢ :=
    mul_nonneg (effectiveGainSq_nonneg g_x w) hP₁
  have hbase_pos : 0 < 1 + effectiveGainSq g_x w * P₁ᵢ / (2 * σ ^ 2) := by positivity
  have hratio_le :
      S.det / σ ^ 4 ≤ (1 + effectiveGainSq g_x w * P₁ᵢ / (2 * σ ^ 2)) ^ 2 := by
    rw [div_le_iff₀ hσ4]
    have hfactor :
        (effectiveGainSq g_x w * P₁ᵢ / 2 + σ ^ 2) ^ 2 =
          (1 + effectiveGainSq g_x w * P₁ᵢ / (2 * σ ^ 2)) ^ 2 * σ ^ 4 := by
      field_simp [hσ2.ne']; ring
    linarith
  have hlog := Real.logb_le_logb_of_le one_lt_two hratio_pos hratio_le
  rw [Real.logb_pow] at hlog
  linarith

/-- **User 2 2D conditional log-determinant SNR bound**: for $\sigma > 0$, $P_{2i} \ge 0$, and any
$2 \times 2$ positive-definite conditional covariance matrix $S$ satisfying
$S_{00} + S_{11} \le \mathrm{effectiveGainSq}\, g_{(w)}\, x \cdot P_{2i} + 2 \sigma^2$,
$\frac{1}{2} \log_2(\det S / \det(\sigma^2 I_2)) \le
\log_2(1 + \mathrm{effectiveGainSq}\, g_{(w)}\, x \cdot P_{2i} / (2 \sigma^2))$. -/
theorem half_logb_det_div_gaussianNoiseCov2D_user2_le
    {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosDef)
    {g_w x : ℂ} {P₂ᵢ σ : ℝ} (hP₂ : 0 ≤ P₂ᵢ) (hσ : 0 < σ)
    (htr : S 0 0 + S 1 1 ≤ effectiveGainSq g_w x * P₂ᵢ + 2 * σ ^ 2) :
    (1 / 2 : ℝ) * Real.logb 2 (S.det / (gaussianNoiseCov2D σ).det) ≤
      Real.logb 2 (1 + effectiveGainSq g_w x * P₂ᵢ / (2 * σ ^ 2)) :=
  half_logb_det_div_gaussianNoiseCov2D_le hS hP₂ hσ htr

/-! ### Appendix A 4D Joint Covariance Trace and Determinant Bounds -/

/-- **4D positive-semidefinite determinant-trace AM-GM inequality**: for any $4 \times 4$ real
positive-semidefinite matrix $S$,
$\det S \le ((S_{00} + S_{11} + S_{22} + S_{33}) / 4)^4$. -/
theorem det_le_fourth_sum_diag_pow_four {S : Matrix (Fin 4) (Fin 4) ℝ} (hS : S.PosSemidef) :
    S.det ≤ ((S 0 0 + S 1 1 + S 2 2 + S 3 3) / 4) ^ 4 := by
  have h := hS.det_le_trace_div_card_pow
  rw [Fintype.card_fin, Matrix.trace, Fin.sum_univ_four] at h
  dsimp only [Matrix.diag_apply] at h
  simpa using h

/-- **4D covariance matrix determinant-trace bound**: for any finite measure $\mu$ on
`EuclideanSpace ℝ (Fin 4)` with finite second moment,
$\det(\mathrm{cov}(\mu)) \le ((\mathrm{Var}(z_0) + \mathrm{Var}(z_1) + \mathrm{Var}(z_2) +
\mathrm{Var}(z_3)) / 4)^4$. -/
theorem det_covMatrix_fin4_le {μ : Measure (EuclideanSpace ℝ (Fin 4))}
    [IsFiniteMeasure μ] (hμ : MemLp id 2 μ) :
    (TauCeti.covMatrix μ).det ≤
      ((variance (fun z : EuclideanSpace ℝ (Fin 4) ↦ z 0) μ +
          variance (fun z : EuclideanSpace ℝ (Fin 4) ↦ z 1) μ +
          variance (fun z : EuclideanSpace ℝ (Fin 4) ↦ z 2) μ +
          variance (fun z : EuclideanSpace ℝ (Fin 4) ↦ z 3) μ) / 4) ^ 4 := by
  have h := det_le_fourth_sum_diag_pow_four (TauCeti.posSemidef_covMatrix μ hμ)
  simpa only [covMatrix_diag_eq_variance] using h

/-- Quarter-trace simplification for the exact circular-Gaussian unconditioned 4D output variance
sum:
$(((1 + 2 g_x^R P_{2i} + 2 |g_x|^2 P_{2i}^2) P_{1i} + 2 \sigma^2) +
((1 + 2 g_w^R P_{1i} + 2 |g_w|^2 P_{1i}^2) P_{2i} + 2 \sigma^2)) / 4 =
\sigma^2 + \frac{1}{4}(\mathrm{quadGainFactor2}\, g_x\, P_{2i} \cdot P_{1i} +
\mathrm{quadGainFactor2}\, g_w\, P_{1i} \cdot P_{2i})$. -/
theorem quarter_joint_var_sum_circularGaussian_eq (g_x g_w : ℂ) (P₁ᵢ P₂ᵢ σ : ℝ) :
    ((quadGainFactor2 g_x P₂ᵢ * P₁ᵢ + 2 * σ ^ 2) +
        (quadGainFactor2 g_w P₁ᵢ * P₂ᵢ + 2 * σ ^ 2)) / 4 =
      σ ^ 2 + (quadGainFactor2 g_x P₂ᵢ * P₁ᵢ + quadGainFactor2 g_w P₁ᵢ * P₂ᵢ) / 4 := by
  ring

/-- Quarter-trace simplification for the 4D output variance bound with `quadGainFactor4`:
$(((1 + 2 g_x^R P_{2i} + 4 |g_x|^2 P_{2i}^2) P_{1i} + 2 \sigma^2) +
((1 + 2 g_w^R P_{1i} + 4 |g_w|^2 P_{1i}^2) P_{2i} + 2 \sigma^2)) / 4 =
\sigma^2 + \frac{1}{4}(\mathrm{quadGainFactor4}\, g_x\, P_{2i} \cdot P_{1i} +
\mathrm{quadGainFactor4}\, g_w\, P_{1i} \cdot P_{2i})$. -/
theorem quarter_joint_var_sum_quadGainFactor4_eq (g_x g_w : ℂ) (P₁ᵢ P₂ᵢ σ : ℝ) :
    ((quadGainFactor4 g_x P₂ᵢ * P₁ᵢ + 2 * σ ^ 2) +
        (quadGainFactor4 g_w P₁ᵢ * P₂ᵢ + 2 * σ ^ 2)) / 4 =
      σ ^ 2 + (quadGainFactor4 g_x P₂ᵢ * P₁ᵢ + quadGainFactor4 g_w P₁ᵢ * P₂ᵢ) / 4 := by
  ring

/-- For nonnegative symbol powers $P_{1i}, P_{2i} \ge 0$, the exact circular-Gaussian quarter-trace
with `quadGainFactor2` is bounded above by the relaxed quarter-trace with `quadGainFactor4`. -/
theorem quarter_joint_var_sum_circularGaussian_le_quadGainFactor4
    {g_x g_w : ℂ} {P₁ᵢ P₂ᵢ : ℝ} (hP₁ : 0 ≤ P₁ᵢ) (hP₂ : 0 ≤ P₂ᵢ) (σ : ℝ) :
    σ ^ 2 + (quadGainFactor2 g_x P₂ᵢ * P₁ᵢ + quadGainFactor2 g_w P₁ᵢ * P₂ᵢ) / 4 ≤
      σ ^ 2 + (quadGainFactor4 g_x P₂ᵢ * P₁ᵢ + quadGainFactor4 g_w P₁ᵢ * P₂ᵢ) / 4 := by
  have h1 : quadGainFactor2 g_x P₂ᵢ * P₁ᵢ ≤ quadGainFactor4 g_x P₂ᵢ * P₁ᵢ :=
    mul_le_mul_of_nonneg_right (quadGainFactor2_le_quadGainFactor4 g_x P₂ᵢ) hP₁
  have h2 : quadGainFactor2 g_w P₁ᵢ * P₂ᵢ ≤ quadGainFactor4 g_w P₁ᵢ * P₂ᵢ :=
    mul_le_mul_of_nonneg_right (quadGainFactor2_le_quadGainFactor4 g_w P₁ᵢ) hP₂
  linarith

/-- Nonnegativity of the trace $S_{00} + S_{11} + S_{22} + S_{33}$ of a
$4 \times 4$ real positive-semidefinite matrix. -/
private lemma trace_fin4_nonneg {S : Matrix (Fin 4) (Fin 4) ℝ} (hS : S.PosSemidef) :
    0 ≤ S 0 0 + S 1 1 + S 2 2 + S 3 3 := by
  have htr : S 0 0 + S 1 1 + S 2 2 + S 3 3 = ∑ i : Fin 4, hS.isHermitian.eigenvalues i := by
    have h := hS.isHermitian.trace_eq_sum_eigenvalues
    rw [Matrix.trace, Fin.sum_univ_four] at h
    simpa using h
  rw [htr]
  exact Finset.sum_nonneg fun i _ ↦ hS.eigenvalues_nonneg i

/-- **Sharp 4D joint covariance determinant bound with `quadGainFactor2`**: for any $4 \times 4$
positive-semidefinite joint covariance matrix $S$ whose trace is bounded by the circular-Gaussian
variance sum with `quadGainFactor2`,
$\det S \le (\sigma^2 + \frac{1}{4}(\mathrm{quadGainFactor2}\, g_x\, P_{2i} \cdot P_{1i} +
\mathrm{quadGainFactor2}\, g_w\, P_{1i} \cdot P_{2i}))^4$. -/
theorem det_jointCov_le_quadGainFactor2_pow_four
    {S : Matrix (Fin 4) (Fin 4) ℝ} (hS : S.PosSemidef)
    {g_x g_w : ℂ} {P₁ᵢ P₂ᵢ σ : ℝ}
    (htr : S 0 0 + S 1 1 + S 2 2 + S 3 3 ≤
      (quadGainFactor2 g_x P₂ᵢ * P₁ᵢ + 2 * σ ^ 2) +
        (quadGainFactor2 g_w P₁ᵢ * P₂ᵢ + 2 * σ ^ 2)) :
    S.det ≤
      (σ ^ 2 + (quadGainFactor2 g_x P₂ᵢ * P₁ᵢ + quadGainFactor2 g_w P₁ᵢ * P₂ᵢ) / 4) ^ 4 := by
  have hdet := det_le_fourth_sum_diag_pow_four hS
  have h0 : 0 ≤ (S 0 0 + S 1 1 + S 2 2 + S 3 3) / 4 :=
    div_nonneg (trace_fin4_nonneg hS) (by norm_num)
  have hq :
      (S 0 0 + S 1 1 + S 2 2 + S 3 3) / 4 ≤
        σ ^ 2 + (quadGainFactor2 g_x P₂ᵢ * P₁ᵢ + quadGainFactor2 g_w P₁ᵢ * P₂ᵢ) / 4 := by
    linarith
  exact hdet.trans (pow_le_pow_left₀ h0 hq 4)

/-- **4D joint covariance determinant bound with `quadGainFactor4`**: for any $4 \times 4$
positive-semidefinite joint covariance matrix $S$ whose trace is bounded by the variance sum
with `quadGainFactor4`,
$\det S \le (\sigma^2 + \frac{1}{4}(\mathrm{quadGainFactor4}\, g_x\, P_{2i} \cdot P_{1i} +
\mathrm{quadGainFactor4}\, g_w\, P_{1i} \cdot P_{2i}))^4$. -/
theorem det_jointCov_le_quadGainFactor4_pow_four
    {S : Matrix (Fin 4) (Fin 4) ℝ} (hS : S.PosSemidef)
    {g_x g_w : ℂ} {P₁ᵢ P₂ᵢ σ : ℝ}
    (htr : S 0 0 + S 1 1 + S 2 2 + S 3 3 ≤
      (quadGainFactor4 g_x P₂ᵢ * P₁ᵢ + 2 * σ ^ 2) +
        (quadGainFactor4 g_w P₁ᵢ * P₂ᵢ + 2 * σ ^ 2)) :
    S.det ≤
      (σ ^ 2 + (quadGainFactor4 g_x P₂ᵢ * P₁ᵢ + quadGainFactor4 g_w P₁ᵢ * P₂ᵢ) / 4) ^ 4 := by
  have hdet := det_le_fourth_sum_diag_pow_four hS
  have h0 : 0 ≤ (S 0 0 + S 1 1 + S 2 2 + S 3 3) / 4 :=
    div_nonneg (trace_fin4_nonneg hS) (by norm_num)
  have hq :
      (S 0 0 + S 1 1 + S 2 2 + S 3 3) / 4 ≤
        σ ^ 2 + (quadGainFactor4 g_x P₂ᵢ * P₁ᵢ + quadGainFactor4 g_w P₁ᵢ * P₂ᵢ) / 4 := by
    linarith
  exact hdet.trans (pow_le_pow_left₀ h0 hq 4)

/-- Deduction of the `quadGainFactor4` 4D determinant bound from the exact circular-Gaussian
`quadGainFactor2` trace bound for $P_{1i}, P_{2i} \ge 0$. -/
theorem det_jointCov_le_quadGainFactor4_of_quadGainFactor2
    {S : Matrix (Fin 4) (Fin 4) ℝ} (hS : S.PosSemidef)
    {g_x g_w : ℂ} {P₁ᵢ P₂ᵢ σ : ℝ} (hP₁ : 0 ≤ P₁ᵢ) (hP₂ : 0 ≤ P₂ᵢ)
    (htr : S 0 0 + S 1 1 + S 2 2 + S 3 3 ≤
      (quadGainFactor2 g_x P₂ᵢ * P₁ᵢ + 2 * σ ^ 2) +
        (quadGainFactor2 g_w P₁ᵢ * P₂ᵢ + 2 * σ ^ 2)) :
    S.det ≤
      (σ ^ 2 + (quadGainFactor4 g_x P₂ᵢ * P₁ᵢ + quadGainFactor4 g_w P₁ᵢ * P₂ᵢ) / 4) ^ 4 := by
  refine det_jointCov_le_quadGainFactor4_pow_four hS (htr.trans ?_)
  have hle := quarter_joint_var_sum_circularGaussian_le_quadGainFactor4 (g_x := g_x) (g_w := g_w)
    hP₁ hP₂ σ
  linarith

private lemma half_logb_det_div_gaussianNoiseCov4D_le_of_det
    {S : Matrix (Fin 4) (Fin 4) ℝ} (hS : S.PosDef) {a σ : ℝ} (hσ : 0 < σ)
    (hdet : S.det ≤ (σ ^ 2 + a / 4) ^ 4) :
    (1 / 2 : ℝ) * Real.logb 2 (S.det / (gaussianNoiseCov4D σ).det) ≤
      2 * Real.logb 2 (1 + a / (4 * σ ^ 2)) := by
  rw [det_gaussianNoiseCov4D]
  have hσ8 : (0 : ℝ) < σ ^ 8 := by positivity
  have hσ2 : (0 : ℝ) < σ ^ 2 := by positivity
  have hratio_le : S.det / σ ^ 8 ≤ (1 + a / (4 * σ ^ 2)) ^ 4 := by
    rw [div_le_iff₀ hσ8]
    have hfactor : (σ ^ 2 + a / 4) ^ 4 = (1 + a / (4 * σ ^ 2)) ^ 4 * σ ^ 8 := by
      field_simp [hσ2.ne']
    linarith
  have hlog := Real.logb_le_logb_of_le one_lt_two (div_pos hS.det_pos hσ8) hratio_le
  rw [Real.logb_pow] at hlog
  linarith

/-- **4D joint log-determinant sum-rate bound with `quadGainFactor4`**: for $\sigma > 0$ and any
$4 \times 4$ positive-definite joint covariance matrix $S$ satisfying the 4D trace bound with
`quadGainFactor4`,
$\frac{1}{2} \log_2(\det S / \det(\sigma^2 I_4)) \le
2 \log_2(1 + (\mathrm{quadGainFactor4}\, g_x\, P_{2i} \cdot P_{1i} +
\mathrm{quadGainFactor4}\, g_w\, P_{1i} \cdot P_{2i}) / (4 \sigma^2))$. -/
theorem half_logb_det_div_gaussianNoiseCov4D_le
    {S : Matrix (Fin 4) (Fin 4) ℝ} (hS : S.PosDef)
    {g_x g_w : ℂ} {P₁ᵢ P₂ᵢ σ : ℝ} (hσ : 0 < σ)
    (htr : S 0 0 + S 1 1 + S 2 2 + S 3 3 ≤
      (quadGainFactor4 g_x P₂ᵢ * P₁ᵢ + 2 * σ ^ 2) +
        (quadGainFactor4 g_w P₁ᵢ * P₂ᵢ + 2 * σ ^ 2)) :
    (1 / 2 : ℝ) * Real.logb 2 (S.det / (gaussianNoiseCov4D σ).det) ≤
      2 * Real.logb 2
        (1 + (quadGainFactor4 g_x P₂ᵢ * P₁ᵢ + quadGainFactor4 g_w P₁ᵢ * P₂ᵢ) / (4 * σ ^ 2)) :=
  half_logb_det_div_gaussianNoiseCov4D_le_of_det hS hσ
    (det_jointCov_le_quadGainFactor4_pow_four hS.posSemidef htr)

/-- **Sharp 4D joint log-determinant sum-rate bound with `quadGainFactor2`**: for $\sigma > 0$ and
any $4 \times 4$ positive-definite joint covariance matrix $S$ satisfying the exact
circular-Gaussian trace bound with `quadGainFactor2`,
$\frac{1}{2} \log_2(\det S / \det(\sigma^2 I_4)) \le
2 \log_2(1 + (\mathrm{quadGainFactor2}\, g_x\, P_{2i} \cdot P_{1i} +
\mathrm{quadGainFactor2}\, g_w\, P_{1i} \cdot P_{2i}) / (4 \sigma^2))$. -/
theorem half_logb_det_div_gaussianNoiseCov4D_le_quadGainFactor2
    {S : Matrix (Fin 4) (Fin 4) ℝ} (hS : S.PosDef)
    {g_x g_w : ℂ} {P₁ᵢ P₂ᵢ σ : ℝ} (hσ : 0 < σ)
    (htr : S 0 0 + S 1 1 + S 2 2 + S 3 3 ≤
      (quadGainFactor2 g_x P₂ᵢ * P₁ᵢ + 2 * σ ^ 2) +
        (quadGainFactor2 g_w P₁ᵢ * P₂ᵢ + 2 * σ ^ 2)) :
    (1 / 2 : ℝ) * Real.logb 2 (S.det / (gaussianNoiseCov4D σ).det) ≤
      2 * Real.logb 2
        (1 + (quadGainFactor2 g_x P₂ᵢ * P₁ᵢ + quadGainFactor2 g_w P₁ᵢ * P₂ᵢ) / (4 * σ ^ 2)) :=
  half_logb_det_div_gaussianNoiseCov4D_le_of_det hS hσ
    (det_jointCov_le_quadGainFactor2_pow_four hS.posSemidef htr)

/-- **Strict inequality between the exact circular-Gaussian fourth-power trace bound and the
relaxed `quadGainFactor4` fourth-power trace bound**: whenever $P_{1i} > 0$, $P_{2i} > 0$, and at
least one XPM coupling coefficient is nonzero ($g_x \ne 0 \lor g_w \ne 0$), the exact
circular-Gaussian fourth-power quarter-trace with `quadGainFactor2` (coefficient $2$ on $|g|^2 P^2$)
is strictly smaller than the fourth-power quarter-trace with `quadGainFactor4` (coefficient $4$ on
$|g|^2 P^2$), showing that the second step of the 4D determinant derivation in Appendix A holds as
a strict upper bound ($<$) rather than an equality ($=$) in Appendix A, Equation (21). -/
theorem errata_eq21_strict_inequality
    {g_x g_w : ℂ} {P₁ᵢ P₂ᵢ : ℝ} (hP₁ : 0 < P₁ᵢ) (hP₂ : 0 < P₂ᵢ)
    (hg : g_x ≠ 0 ∨ g_w ≠ 0) (σ : ℝ) :
    (σ ^ 2 + (quadGainFactor2 g_x P₂ᵢ * P₁ᵢ + quadGainFactor2 g_w P₁ᵢ * P₂ᵢ) / 4) ^ 4 <
      (σ ^ 2 + (quadGainFactor4 g_x P₂ᵢ * P₁ᵢ + quadGainFactor4 g_w P₁ᵢ * P₂ᵢ) / 4) ^ 4 := by
  have hbase_nonneg :
      0 ≤ σ ^ 2 + (quadGainFactor2 g_x P₂ᵢ * P₁ᵢ + quadGainFactor2 g_w P₁ᵢ * P₂ᵢ) / 4 := by
    have h1 := quadGainFactor2_nonneg g_x P₂ᵢ
    have h2 := quadGainFactor2_nonneg g_w P₁ᵢ
    positivity
  have hdiff :
      (σ ^ 2 + (quadGainFactor4 g_x P₂ᵢ * P₁ᵢ + quadGainFactor4 g_w P₁ᵢ * P₂ᵢ) / 4) -
        (σ ^ 2 + (quadGainFactor2 g_x P₂ᵢ * P₁ᵢ + quadGainFactor2 g_w P₁ᵢ * P₂ᵢ) / 4) =
      (2 * ‖g_x‖ ^ 2 * P₂ᵢ ^ 2 * P₁ᵢ + 2 * ‖g_w‖ ^ 2 * P₁ᵢ ^ 2 * P₂ᵢ) / 4 := by
    rw [quadGainFactor4_def, quadGainFactor4_def, quadGainFactor2_def, quadGainFactor2_def]
    ring
  have hdiff_pos :
      0 < (2 * ‖g_x‖ ^ 2 * P₂ᵢ ^ 2 * P₁ᵢ + 2 * ‖g_w‖ ^ 2 * P₁ᵢ ^ 2 * P₂ᵢ) / 4 := by
    rcases hg with hgx | hgw
    · have hgx_pos : 0 < ‖g_x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hgx)
      have hterm1 : 0 < 2 * ‖g_x‖ ^ 2 * P₂ᵢ ^ 2 * P₁ᵢ := by positivity
      have hterm2 : 0 ≤ 2 * ‖g_w‖ ^ 2 * P₁ᵢ ^ 2 * P₂ᵢ := by positivity
      linarith
    · have hgw_pos : 0 < ‖g_w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hgw)
      have hterm1 : 0 ≤ 2 * ‖g_x‖ ^ 2 * P₂ᵢ ^ 2 * P₁ᵢ := by positivity
      have hterm2 : 0 < 2 * ‖g_w‖ ^ 2 * P₁ᵢ ^ 2 * P₂ᵢ := by positivity
      linarith
  have hlt :
      σ ^ 2 + (quadGainFactor2 g_x P₂ᵢ * P₁ᵢ + quadGainFactor2 g_w P₁ᵢ * P₂ᵢ) / 4 <
        σ ^ 2 + (quadGainFactor4 g_x P₂ᵢ * P₁ᵢ + quadGainFactor4 g_w P₁ᵢ * P₂ᵢ) / 4 := by
    linarith
  exact pow_lt_pow_left₀ hlt hbase_nonneg (by decide)

end

end Papers.arxiv_2105_14964
