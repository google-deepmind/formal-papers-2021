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

public import PaperLib.Analysis.SpecialFunctions.ExpLogIntegral.Basic
public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
public import Papers.arxiv_2106_11619.Defs
public import Papers.arxiv_2106_11619.LinearizedSolution
public import Papers.arxiv_2106_11619.SeriesIdentities
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Fluctuations of the Swarm Radius (`L30`–`L140`)

Formalizes Section V of Siboni, Sasorov, and Meerson (*Fluctuations of a swarm of Brownian bees*,
`SSM_revision_final.tex`, Eqs. `L30`–`L140`) under standard Lean axioms:

- Zero-mean property $\mathbb{E}[\delta\ell(t)] = 0$ and stationary mean radius
  $\mathbb{E}[\ell_0 + \delta\ell_K(t)] = \pi / 2$ (line 334).
- Convergence of the branching and Brownian-diffusion two-time radius covariances
  $g_\ell^{(b)}(\tau)$ and $g_\ell^{(d)}(\tau)$ for $\tau \ne 0$, their exact equality
  $g_\ell^{(b)}(\tau) = g_\ell^{(d)}(\tau)$, and the total covariance series
  $g_\ell(\tau) = \frac{128}{\pi N} \sum_{n=1}^\infty r_n^{(\ell)} e^{-(4n^2 - 1)|\tau|}$
  (Eqs. `L30`–`L100`).
- Purely exponential long-time decay $g_\ell(\tau) \sim \frac{128}{\pi N} r_1^{(\ell)} e^{-3|\tau|}$
  governed by the ground-state eigenvalue $\lambda_1 = 3$ (line 381).
- Non-asymptotic bounds $\frac{1}{32 n} < r_n^{(\ell)} \le \frac{1}{32 n} + \frac{1}{16 n^3}$,
  large-$n$ asymptotic $r_n^{(\ell)} \simeq \frac{1}{32 n}$ (Eq. `L110`), and ultraviolet
  logarithmic divergence at $\tau = 0$ (line 387).
- Continuum upper incomplete Gamma approximation
  $g_\ell(\tau) \simeq \frac{2}{\pi N} e^{|\tau|} \Gamma(0, 4|\tau|)$ (Eq. `L120`), small-$|\tau|$
  $1/f$-noise logarithmic scaling $g_\ell(\tau) \simeq \frac{2}{\pi N} \ln \frac{1}{|\tau|}$
  (Eq. `L130`), and microscopic cutoff $\tau = 1 / N$ variance asymptotic
  $\mathrm{var}\,\ell(t) \simeq \frac{2}{\pi} \frac{\ln N}{N}$ (Eq. `L140`).

## Main declarations

- `Papers.«arxiv-2106.11619».radiusMode_integral_eq_zero`,
  `Papers.«arxiv-2106.11619».stationary_radiusPartialSum_integral`: zero-mean fluctuations and
  stationary swarm radius $\pi / 2$.
- `Papers.«arxiv-2106.11619».radiusBranchCovariance`,
  `Papers.«arxiv-2106.11619».radiusDiffusionCovariance`,
  `Papers.«arxiv-2106.11619».radiusCovariance`: stationary two-time radius covariances (Eqs.
  `L90`, `L95`).
- `Papers.«arxiv-2106.11619».tendsto_cov_radiusBranchPartialSum`,
  `Papers.«arxiv-2106.11619».tendsto_cov_radiusDiffPartialSum`,
  `Papers.«arxiv-2106.11619».tendsto_cov_radiusPartialSum`: convergence of finite-mode
  covariances to $g_\ell^{(b)}(\tau)$, $g_\ell^{(d)}(\tau)$, and $g_\ell(\tau)$ for $\tau \ne 0$.
- `Papers.«arxiv-2106.11619».tendsto_radiusCovariance_mul_exp_three`: long-time exponential decay
  with rate $\lambda_1 = 3$.
- `Papers.«arxiv-2106.11619».one_div_mul_lt_radiusCoeff`,
  `Papers.«arxiv-2106.11619».radiusCoeff_le_add_cube`,
  `Papers.«arxiv-2106.11619».tendsto_nat_mul_radiusCoeff`,
  `Papers.«arxiv-2106.11619».not_summable_radiusCoeff`: large-$n$ asymptotic `L110` and $\tau = 0$
  divergence.
- `Papers.«arxiv-2106.11619».radiusIntegralApprox`,
  `Papers.«arxiv-2106.11619».radiusLogAsymptotic`,
  `Papers.«arxiv-2106.11619».radiusCovariance_sub_integralApprox_bounds`,
  `Papers.«arxiv-2106.11619».radiusCovariance_isEquivalent_log`,
  `Papers.«arxiv-2106.11619».radiusVarianceCutoff`,
  `Papers.«arxiv-2106.11619».tendsto_radiusVarianceCutoff`: continuum integral approximation
  `L120`, $1/f$-noise logarithmic scaling `L130`, and microscopic cutoff `L140`.

## Source correspondence

- `SSM_revision_final.tex` Section V (label `lSec`, lines 332–425), Eqs. `L30`–`L140`.
-/

public section

namespace Papers.arxiv_2106_11619

open MeasureTheory ProbabilityTheory Set Real Filter Topology

/-! ### Zero-Mean & Stationary Swarm Radius (line 334) -/

private lemma branchPartialSum_memLp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {η χ : (ℝ × ℝ → ℝ) → Ω → ℝ}
    (hNoise : IsIndependentSpaceTimeWhiteNoisePair μ η χ) (N : ℝ) (K : ℕ) (t : ℝ) :
    MemLp (radiusBranchPartialSum η N K t) 2 μ := by
  induction K with
  | zero =>
    have h0 : radiusBranchPartialSum η N 0 t = 0 := by ext ω; simp [radiusBranchPartialSum_def]
    rw [h0]; exact MemLp.zero
  | succ m ihm =>
    have hm : radiusBranchPartialSum η N (m + 1) t =
        radiusBranchPartialSum η N m t + radiusBranchMode η N (m + 1) t := by
      ext ω; simp [radiusBranchPartialSum_def, Finset.sum_range_succ]
    rw [hm]; exact ihm.add (hNoise.eta_whiteNoise.memLp_two _)

private lemma diffPartialSum_memLp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {η χ : (ℝ × ℝ → ℝ) → Ω → ℝ}
    (hNoise : IsIndependentSpaceTimeWhiteNoisePair μ η χ) (N : ℝ) (K : ℕ) (t : ℝ) :
    MemLp (radiusDiffPartialSum χ N K t) 2 μ := by
  induction K with
  | zero =>
    have h0 : radiusDiffPartialSum χ N 0 t = 0 := by ext ω; simp [radiusDiffPartialSum_def]
    rw [h0]; exact MemLp.zero
  | succ m ihm =>
    have hm : radiusDiffPartialSum χ N (m + 1) t =
        radiusDiffPartialSum χ N m t + radiusDiffMode χ N (m + 1) t := by
      ext ω; simp [radiusDiffPartialSum_def, Finset.sum_range_succ]
    rw [hm]; exact ihm.add (hNoise.chi_whiteNoise.memLp_two _)

/-- Every mode $n \ge 1$ of the swarm radius fluctuation has zero expectation
$\mathbb{E}[\delta\ell_n(t)] = 0$ (line 334). -/
theorem radiusMode_integral_eq_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {η χ : (ℝ × ℝ → ℝ) → Ω → ℝ}
    (hNoise : IsIndependentSpaceTimeWhiteNoisePair μ η χ) (N : ℝ) {n : ℕ} (hn : 1 ≤ n)
    (t : ℝ) :
    ∫ ω, radiusMode η χ N n t ω ∂μ = 0 := by
  have : IsProbabilityMeasure μ := hNoise.eta_whiteNoise.isProbabilityMeasure
  have hb := (hNoise.eta_whiteNoise.memLp_two (radiusBranchKernel N n t)).integrable one_le_two
  have hd := (hNoise.chi_whiteNoise.memLp_two (radiusDiffKernel N n t)).integrable one_le_two
  simp_rw [radiusMode_def, radiusBranchMode_def, radiusDiffMode_def]
  rw [integral_add hb hd,
    hNoise.eta_whiteNoise.integral_eq_zero _ (radiusBranchKernel_memLp_two hn t),
    hNoise.chi_whiteNoise.integral_eq_zero _ (radiusDiffKernel_memLp_two hn t), add_zero]

/-- The $K$-mode branching radius truncation has zero expectation
$\mathbb{E}[\delta\ell_{b,K}(t)] = 0$. -/
theorem radiusBranchPartialSum_integral_eq_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {η χ : (ℝ × ℝ → ℝ) → Ω → ℝ}
    (hNoise : IsIndependentSpaceTimeWhiteNoisePair μ η χ) (N : ℝ) (K : ℕ) (t : ℝ) :
    ∫ ω, radiusBranchPartialSum η N K t ω ∂μ = 0 := by
  have : IsProbabilityMeasure μ := hNoise.eta_whiteNoise.isProbabilityMeasure
  induction K with
  | zero => simp [radiusBranchPartialSum_def]
  | succ K ih =>
    have hstep : radiusBranchPartialSum η N (K + 1) t =
        radiusBranchPartialSum η N K t + radiusBranchMode η N (K + 1) t := by
      ext ω; simp [radiusBranchPartialSum_def, Finset.sum_range_succ]
    rw [hstep]
    simp only [radiusBranchMode_def, Pi.add_apply]
    rw [integral_add ((branchPartialSum_memLp hNoise N K t).integrable one_le_two)
        ((hNoise.eta_whiteNoise.memLp_two
          (radiusBranchKernel N (K + 1) t)).integrable one_le_two),
      ih,
      hNoise.eta_whiteNoise.integral_eq_zero _
        (radiusBranchKernel_memLp_two (Nat.succ_pos K) t),
      add_zero]

/-- The $K$-mode Brownian-diffusion radius truncation has zero expectation
$\mathbb{E}[\delta\ell_{d,K}(t)] = 0$. -/
theorem radiusDiffPartialSum_integral_eq_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {η χ : (ℝ × ℝ → ℝ) → Ω → ℝ}
    (hNoise : IsIndependentSpaceTimeWhiteNoisePair μ η χ) (N : ℝ) (K : ℕ) (t : ℝ) :
    ∫ ω, radiusDiffPartialSum χ N K t ω ∂μ = 0 := by
  have : IsProbabilityMeasure μ := hNoise.eta_whiteNoise.isProbabilityMeasure
  induction K with
  | zero => simp [radiusDiffPartialSum_def]
  | succ K ih =>
    have hstep : radiusDiffPartialSum χ N (K + 1) t =
        radiusDiffPartialSum χ N K t + radiusDiffMode χ N (K + 1) t := by
      ext ω; simp [radiusDiffPartialSum_def, Finset.sum_range_succ]
    rw [hstep]
    simp only [radiusDiffMode_def, Pi.add_apply]
    rw [integral_add ((diffPartialSum_memLp hNoise N K t).integrable one_le_two)
        ((hNoise.chi_whiteNoise.memLp_two
          (radiusDiffKernel N (K + 1) t)).integrable one_le_two),
      ih,
      hNoise.chi_whiteNoise.integral_eq_zero _
        (radiusDiffKernel_memLp_two (Nat.succ_pos K) t),
      add_zero]

/-- Stationary expected swarm radius $\mathbb{E}[\ell_0 + \delta\ell_K(t)] = \pi / 2$ to
linearized order (line 334). -/
theorem stationary_radiusPartialSum_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {η χ : (ℝ × ℝ → ℝ) → Ω → ℝ}
    (hNoise : IsIndependentSpaceTimeWhiteNoisePair μ η χ) (N : ℝ) (K : ℕ) (t : ℝ) :
    ∫ ω, (steadyRadius + radiusPartialSum η χ N K t ω) ∂μ = steadyRadius := by
  have : IsProbabilityMeasure μ := hNoise.eta_whiteNoise.isProbabilityMeasure
  have htot_int : Integrable (radiusPartialSum η χ N K t) μ :=
    ((branchPartialSum_memLp hNoise N K t).add
      (diffPartialSum_memLp hNoise N K t)).integrable one_le_two
  rw [integral_add (integrable_const steadyRadius) htot_int, integral_const,
    Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul,
    radiusPartialSum_integral_eq_zero hNoise N K t, add_zero]

/-! ### Non-Asymptotic & Asymptotic Bounds on $r_n^{(\ell)}$ (Eqs. `L100`, `L110`) -/

private lemma radiusCoeff_poly_pos {x : ℝ} (hx : 1 ≤ x) :
    0 < 64 * x ^ 4 - 32 * x ^ 2 + 1 := by
  have hsq : 1 ≤ x ^ 2 := by nlinarith
  nlinarith [sq_nonneg (8 * x ^ 2 - 2)]

/-- Strict non-asymptotic lower bound $r_n^{(\ell)} > \frac{1}{32 n}$ for every mode $n \ge 1$. -/
theorem one_div_mul_lt_radiusCoeff {n : ℕ} (hn : 1 ≤ n) :
    1 / (32 * (n : ℝ)) < radiusCoeff n := by
  have hx : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hx_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hden_pos : 0 < 64 * (n : ℝ) ^ 4 - 32 * (n : ℝ) ^ 2 + 1 := radiusCoeff_poly_pos hx
  have harg1 : 0 < 4 * (n : ℝ) ^ 2 - 2 := by nlinarith
  have harg2 : 0 < (n : ℝ) ^ 2 - 1 / 2 := by nlinarith
  have hcoth : 1 < Real.coth (Real.pi * Real.sqrt ((n : ℝ) ^ 2 - 1 / 2)) :=
    Real.one_lt_coth_of_pos (mul_pos Real.pi_pos (Real.sqrt_pos.mpr harg2))
  have halg : 1 / (32 * (n : ℝ)) <
      (n : ℝ) ^ 2 * Real.sqrt (4 * (n : ℝ) ^ 2 - 2) /
        (64 * (n : ℝ) ^ 4 - 32 * (n : ℝ) ^ 2 + 1) := by
    rw [div_lt_div_iff₀ (by positivity) hden_pos, one_mul]
    have hsq_lt : (64 * (n : ℝ) ^ 4 - 32 * (n : ℝ) ^ 2 + 1) ^ 2 <
        (32 * (n : ℝ) * ((n : ℝ) ^ 2 * Real.sqrt (4 * (n : ℝ) ^ 2 - 2))) ^ 2 := by
      have hsr : Real.sqrt (4 * (n : ℝ) ^ 2 - 2) ^ 2 = 4 * (n : ℝ) ^ 2 - 2 :=
        Real.sq_sqrt harg1.le
      calc (64 * (n : ℝ) ^ 4 - 32 * (n : ℝ) ^ 2 + 1) ^ 2
          < 1024 * (n : ℝ) ^ 6 * (4 * (n : ℝ) ^ 2 - 2) := by
            have hx2 : 1 ≤ (n : ℝ) ^ 2 := by nlinarith
            have hx4 : 1 ≤ (n : ℝ) ^ 4 := by nlinarith
            nlinarith [sq_nonneg ((n : ℝ) ^ 3)]
        _ = 1024 * (n : ℝ) ^ 6 * Real.sqrt (4 * (n : ℝ) ^ 2 - 2) ^ 2 := by rw [hsr]
        _ = (32 * (n : ℝ) * ((n : ℝ) ^ 2 * Real.sqrt (4 * (n : ℝ) ^ 2 - 2))) ^ 2 := by ring
    have hrhs_nonneg : 0 ≤ 32 * (n : ℝ) * ((n : ℝ) ^ 2 * Real.sqrt (4 * (n : ℝ) ^ 2 - 2)) :=
      by positivity
    nlinarith
  rw [radiusCoeff_def]
  calc 1 / (32 * (n : ℝ))
      < (n : ℝ) ^ 2 * Real.sqrt (4 * (n : ℝ) ^ 2 - 2) /
          (64 * (n : ℝ) ^ 4 - 32 * (n : ℝ) ^ 2 + 1) := halg
    _ = ((n : ℝ) ^ 2 * Real.sqrt (4 * (n : ℝ) ^ 2 - 2) /
          (64 * (n : ℝ) ^ 4 - 32 * (n : ℝ) ^ 2 + 1)) * 1 := (mul_one _).symm
    _ < ((n : ℝ) ^ 2 * Real.sqrt (4 * (n : ℝ) ^ 2 - 2) /
          (64 * (n : ℝ) ^ 4 - 32 * (n : ℝ) ^ 2 + 1)) *
          Real.coth (Real.pi * Real.sqrt ((n : ℝ) ^ 2 - 1 / 2)) :=
        mul_lt_mul_of_pos_left hcoth (by positivity)
    _ = (n : ℝ) ^ 2 * Real.sqrt (4 * (n : ℝ) ^ 2 - 2) *
          Real.coth (Real.pi * Real.sqrt ((n : ℝ) ^ 2 - 1 / 2)) /
          (64 * (n : ℝ) ^ 4 - 32 * (n : ℝ) ^ 2 + 1) := by ring

private lemma coth_pi_sqrt_sub_one_le {x : ℝ} (hx : 1 ≤ x) :
    Real.coth (Real.pi * Real.sqrt (x ^ 2 - 1 / 2)) - 1 ≤ 3 / (16 * x ^ 3) := by
  have hy_arg : 2 * x ≤ Real.pi * Real.sqrt (x ^ 2 - 1 / 2) := by
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hsqrt_ge : (2 / 3 : ℝ) * x ≤ Real.sqrt (x ^ 2 - 1 / 2) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ (2 / 3 : ℝ) * x)]
      exact Real.sqrt_le_sqrt (by nlinarith)
    nlinarith
  have hy_pos : 0 < Real.pi * Real.sqrt (x ^ 2 - 1 / 2) := by linarith
  set y := Real.pi * Real.sqrt (x ^ 2 - 1 / 2)
  have hexp_ge : 1 + (32 / 3 : ℝ) * x ^ 3 ≤ Real.exp (2 * y) := by
    have hsum := Real.sum_le_exp_of_nonneg (show 0 ≤ 2 * y by linarith) 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_zero,
      Nat.factorial_one, Nat.cast_one, pow_zero, pow_one, div_one, zero_add] at hsum
    have h2f : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num
    have h3f : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num
    rw [h2f, h3f] at hsum
    have hcube : (4 * x) ^ 3 ≤ (2 * y) ^ 3 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 3
    nlinarith [sq_nonneg (2 * y)]
  have hsinh_pos : 0 < Real.sinh y := Real.sinh_pos_iff.mpr hy_pos
  have hexp_gt_one : 1 < Real.exp y := Real.one_lt_exp_iff.mpr hy_pos
  have h2y_gt_one : 1 < Real.exp (2 * y) := Real.one_lt_exp_iff.mpr (by linarith)
  have hcoth_sub : Real.coth y - 1 = 2 / (Real.exp (2 * y) - 1) := by
    rw [Real.coth_def, Real.cosh_eq, Real.sinh_eq]
    have hne : Real.exp y - Real.exp (-y) ≠ 0 := by
      have : 0 < (Real.exp y - Real.exp (-y)) / 2 := by simpa [Real.sinh_eq] using hsinh_pos
      linarith
    have hexp_mul : Real.exp (2 * y) = Real.exp y ^ 2 := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have hexp_neg : Real.exp y * Real.exp (-y) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [hexp_mul]
    have hden2 : Real.exp y ^ 2 - 1 ≠ 0 := by nlinarith
    field_simp [hne, hden2]
    linear_combination 2 * Real.exp y * hexp_neg
  rw [hcoth_sub, div_le_div_iff₀ (by linarith) (by positivity)]
  nlinarith

/-- Non-asymptotic upper bound $r_n^{(\ell)} \le \frac{1}{32 n} + \frac{1}{16 n^3}$ for every
mode $n \ge 1$. -/
theorem radiusCoeff_le_add_cube {n : ℕ} (hn : 1 ≤ n) :
    radiusCoeff n ≤ 1 / (32 * (n : ℝ)) + 1 / (16 * (n : ℝ) ^ 3) := by
  have hx : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hden_pos : 0 < 64 * (n : ℝ) ^ 4 - 32 * (n : ℝ) ^ 2 + 1 := radiusCoeff_poly_pos hx
  have harg1 : 0 < 4 * (n : ℝ) ^ 2 - 2 := by nlinarith
  have harg2 : 0 < (n : ℝ) ^ 2 - 1 / 2 := by nlinarith
  let A : ℝ := (n : ℝ) ^ 2 * Real.sqrt (4 * (n : ℝ) ^ 2 - 2) /
    (64 * (n : ℝ) ^ 4 - 32 * (n : ℝ) ^ 2 + 1)
  have hA_nonneg : 0 ≤ A := by positivity
  have hsqrt_le : Real.sqrt (4 * (n : ℝ) ^ 2 - 2) ≤ 2 * (n : ℝ) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * (n : ℝ))]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hA_le : A ≤ 1 / (32 * (n : ℝ)) + 1 / (32 * (n : ℝ) ^ 3) := by
    calc A ≤ (n : ℝ) ^ 2 * (2 * (n : ℝ)) / (64 * (n : ℝ) ^ 4 - 32 * (n : ℝ) ^ 2 + 1) := by
          dsimp [A]
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsqrt_le (by positivity)) hden_pos.le
      _ ≤ 1 / (32 * (n : ℝ)) + 1 / (32 * (n : ℝ) ^ 3) := by
          have hrhs : 1 / (32 * (n : ℝ)) + 1 / (32 * (n : ℝ) ^ 3) =
              ((n : ℝ) ^ 2 + 1) / (32 * (n : ℝ) ^ 3) := by
            field_simp [show (n : ℝ) ≠ 0 by linarith]
          rw [hrhs, div_le_div_iff₀ hden_pos (by positivity)]
          have hx2 : 1 ≤ (n : ℝ) ^ 2 := by nlinarith
          nlinarith [sq_nonneg ((n : ℝ) ^ 2 - 1)]
  have hA_le_sixteenth : A ≤ 1 / (16 * (n : ℝ)) := by
    have h3 : 1 / (32 * (n : ℝ) ^ 3) ≤ 1 / (32 * (n : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg (n : ℝ)]
    have hhalf : 1 / (32 * (n : ℝ)) + 1 / (32 * (n : ℝ)) = 1 / (16 * (n : ℝ)) := by ring
    linarith
  have hcoth_le := coth_pi_sqrt_sub_one_le hx
  have hcoth_nonneg : 0 ≤ Real.coth (Real.pi * Real.sqrt ((n : ℝ) ^ 2 - 1 / 2)) :=
    (Real.coth_pos_of_pos (mul_pos Real.pi_pos (Real.sqrt_pos.mpr harg2))).le
  have hprod_le : A * (Real.coth (Real.pi * Real.sqrt ((n : ℝ) ^ 2 - 1 / 2)) - 1) ≤
      1 / (32 * (n : ℝ) ^ 3) := by
    calc A * (Real.coth (Real.pi * Real.sqrt ((n : ℝ) ^ 2 - 1 / 2)) - 1)
        ≤ (1 / (16 * (n : ℝ))) * (3 / (16 * (n : ℝ) ^ 3)) :=
          mul_le_mul hA_le_sixteenth hcoth_le
            (sub_nonneg.mpr (Real.one_lt_coth_of_pos
              (mul_pos Real.pi_pos (Real.sqrt_pos.mpr harg2))).le)
            (by positivity)
      _ ≤ 1 / (32 * (n : ℝ) ^ 3) := by
          have hlhs : (1 / (16 * (n : ℝ))) * (3 / (16 * (n : ℝ) ^ 3)) =
              3 / (256 * (n : ℝ) ^ 4) := by ring
          rw [hlhs, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [sq_nonneg (n : ℝ)]
  have hrew : radiusCoeff n =
      A + A * (Real.coth (Real.pi * Real.sqrt ((n : ℝ) ^ 2 - 1 / 2)) - 1) := by
    rw [radiusCoeff_def]; dsimp [A]; ring
  rw [hrew]
  have hadd : (1 / (32 * (n : ℝ)) + 1 / (32 * (n : ℝ) ^ 3)) + 1 / (32 * (n : ℝ) ^ 3) =
      1 / (32 * (n : ℝ)) + 1 / (16 * (n : ℝ) ^ 3) := by ring
  linarith

/-- Explicit $O(n^{-3})$ remainder bound for $r_n^{(\ell)} - \frac{1}{32 n}$ for all $n \ge 1$. -/
theorem abs_radiusCoeff_sub_le {n : ℕ} (hn : 1 ≤ n) :
    |radiusCoeff n - 1 / (32 * (n : ℝ))| ≤ 1 / (16 * (n : ℝ) ^ 3) := by
  have hlo := one_div_mul_lt_radiusCoeff hn
  have hhi := radiusCoeff_le_add_cube hn
  rw [abs_of_pos (sub_pos.mpr hlo)]
  linarith

/-- Large-$n$ asymptotic $r_n^{(\ell)} \simeq \frac{1}{32 n}$ (Eq. `L110`):
$\lim_{n \to \infty} n \, r_n^{(\ell)} = \frac{1}{32}$. -/
theorem tendsto_nat_mul_radiusCoeff :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * radiusCoeff n) atTop (nhds (1 / 32 : ℝ)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hmaj : Tendsto (fun n : ℕ ↦ (1 / 16 : ℝ) * (1 / ((n : ℝ) ^ 2))) atTop (nhds 0) := by
    simpa using (tendsto_const_nhds (x := (1 / 16 : ℝ))).mul
      (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0)
        |>.comp tendsto_natCast_atTop_atTop))
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hmaj
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have habs := abs_radiusCoeff_sub_le hn
  have heq : (n : ℝ) * radiusCoeff n - 1 / 32 =
      (n : ℝ) * (radiusCoeff n - 1 / (32 * (n : ℝ))) := by
    field_simp [hn_pos.ne']
  rw [Real.norm_eq_abs, heq, abs_mul, abs_of_pos hn_pos]
  calc (n : ℝ) * |radiusCoeff n - 1 / (32 * (n : ℝ))|
      ≤ (n : ℝ) * (1 / (16 * (n : ℝ) ^ 3)) := mul_le_mul_of_nonneg_left habs hn_pos.le
    _ = (1 / 16 : ℝ) * (1 / ((n : ℝ) ^ 2)) := by field_simp [hn_pos.ne']

/-- Ultraviolet divergence at $\tau = 0$ (line 387): the mode sum $\sum_{n=1}^\infty r_n^{(\ell)}$
diverges because $r_n^{(\ell)} > \frac{1}{32 n}$. -/
theorem not_summable_radiusCoeff :
    ¬ Summable (fun k : ℕ ↦ radiusCoeff (k + 1)) := by
  intro hsum
  have hcomp : Summable (fun k : ℕ ↦ (1 / 32 : ℝ) * (1 / ((k + 1 : ℕ) : ℝ))) := by
    refine hsum.of_nonneg_of_le (fun k ↦ by positivity) fun k ↦ ?_
    have hlt := one_div_mul_lt_radiusCoeff (Nat.succ_pos k)
    linarith [show (1 / 32 : ℝ) * (1 / ((k + 1 : ℕ) : ℝ)) =
      1 / (32 * ((k + 1 : ℕ) : ℝ)) by ring]
  have hharm : Summable (fun k : ℕ ↦ (1 / ((k + 1 : ℕ) : ℝ))) := by
    simpa using hcomp.mul_left (32 : ℝ)
  have hharm0 : Summable (fun n : ℕ ↦ (n : ℝ)⁻¹) :=
    (summable_nat_add_iff 1).mp (by simpa [one_div] using hharm)
  exact Real.not_summable_one_div_natCast (by simpa [one_div] using hharm0)

private lemma harmonic_partialSum_bounds {K : ℕ} (hK : 1 ≤ K) :
    Real.log K ≤ ∑ k ∈ Finset.range K, (1 / ((k + 1 : ℕ) : ℝ)) ∧
      ∑ k ∈ Finset.range K, (1 / ((k + 1 : ℕ) : ℝ)) ≤ Real.log K + 1 := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hstep_le : ∀ k : ℕ,
      ∫ x in ((k + 1 : ℕ) : ℝ)..((k + 2 : ℕ) : ℝ), x⁻¹ ≤ 1 / ((k + 1 : ℕ) : ℝ) := by
    intro k
    have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
    have hk_le : ((k + 1 : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ (k + 1)
    have hint : IntervalIntegrable (fun x : ℝ ↦ x⁻¹) volume ((k + 1 : ℕ) : ℝ) ((k + 2 : ℕ) : ℝ) :=
      intervalIntegral.intervalIntegrable_inv (fun x hx ↦ by
        rw [uIcc_of_le hk_le] at hx; linarith [hx.1]) (by fun_prop)
    have hmono : ∫ x in ((k + 1 : ℕ) : ℝ)..((k + 2 : ℕ) : ℝ), x⁻¹ ≤
        ∫ _ in ((k + 1 : ℕ) : ℝ)..((k + 2 : ℕ) : ℝ), (1 / ((k + 1 : ℕ) : ℝ)) := by
      refine intervalIntegral.integral_mono_on hk_le hint intervalIntegrable_const fun x hx ↦ ?_
      rw [one_div]
      exact inv_anti₀ hk_pos hx.1
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    have hdiff : ((k + 2 : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ) = 1 := by push_cast; ring
    rwa [hdiff, one_mul] at hmono
  have hstep_ge : ∀ k : ℕ,
      1 / ((k + 2 : ℕ) : ℝ) ≤ ∫ x in ((k + 1 : ℕ) : ℝ)..((k + 2 : ℕ) : ℝ), x⁻¹ := by
    intro k
    have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
    have hk_le : ((k + 1 : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ (k + 1)
    have hint : IntervalIntegrable (fun x : ℝ ↦ x⁻¹) volume ((k + 1 : ℕ) : ℝ) ((k + 2 : ℕ) : ℝ) :=
      intervalIntegral.intervalIntegrable_inv (fun x hx ↦ by
        rw [uIcc_of_le hk_le] at hx; linarith [hx.1]) (by fun_prop)
    have hmono : ∫ _ in ((k + 1 : ℕ) : ℝ)..((k + 2 : ℕ) : ℝ), (1 / ((k + 2 : ℕ) : ℝ)) ≤
        ∫ x in ((k + 1 : ℕ) : ℝ)..((k + 2 : ℕ) : ℝ), x⁻¹ := by
      refine intervalIntegral.integral_mono_on hk_le intervalIntegrable_const hint fun x hx ↦ ?_
      rw [one_div]
      exact inv_anti₀ (hk_pos.trans_le hx.1) hx.2
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    have hdiff : ((k + 2 : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ) = 1 := by push_cast; ring
    rwa [hdiff, one_mul] at hmono
  have hsum_int : ∀ M : ℕ,
      ∑ k ∈ Finset.range M, ∫ x in ((k + 1 : ℕ) : ℝ)..((k + 2 : ℕ) : ℝ), x⁻¹ =
        Real.log ((M + 1 : ℕ) : ℝ) := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, ih]
      have hM1_pos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos M)
      have hM2_pos : (0 : ℝ) < ((M + 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos (M + 1))
      rw [integral_inv_of_pos hM1_pos hM2_pos, Real.log_div hM2_pos.ne' hM1_pos.ne']
      ring
  refine ⟨?_, ?_⟩
  · calc Real.log K
        ≤ Real.log ((K + 1 : ℕ) : ℝ) :=
          Real.log_le_log hK_pos (by exact_mod_cast Nat.le_succ K)
      _ = ∑ k ∈ Finset.range K, ∫ x in ((k + 1 : ℕ) : ℝ)..((k + 2 : ℕ) : ℝ), x⁻¹ :=
          (hsum_int K).symm
      _ ≤ ∑ k ∈ Finset.range K, (1 / ((k + 1 : ℕ) : ℝ)) :=
          Finset.sum_le_sum fun k _ ↦ hstep_le k
  · obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hK)
    rw [Finset.sum_range_succ']
    have hfirst : (1 : ℝ) / ((0 + 1 : ℕ) : ℝ) = 1 := by norm_num
    rw [hfirst]
    calc (∑ k ∈ Finset.range M, 1 / ((k + 1 + 1 : ℕ) : ℝ)) + 1
        ≤ (∑ k ∈ Finset.range M, ∫ x in ((k + 1 : ℕ) : ℝ)..((k + 2 : ℕ) : ℝ), x⁻¹) + 1 := by
          gcongr with k _; exact hstep_ge k
      _ = Real.log ((M + 1 : ℕ) : ℝ) + 1 := by rw [hsum_int M]

private lemma sum_inv_cube_le_two (K : ℕ) :
    ∑ k ∈ Finset.range K, (1 / (((k + 1 : ℕ) : ℝ) ^ 3)) ≤ 2 := by
  have hstep : ∀ k : ℕ, 1 / (((k + 2 : ℕ) : ℝ) ^ 3) ≤
      1 / ((k + 1 : ℕ) : ℝ) - 1 / ((k + 2 : ℕ) : ℝ) := by
    intro k
    have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    have hk2 : ((k + 2 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [hk2]
    have hpos1 : 0 < ((k + 1 : ℕ) : ℝ) := by linarith
    have hpos2 : 0 < ((k + 1 : ℕ) : ℝ) + 1 := by linarith
    have hdiff : 1 / ((k + 1 : ℕ) : ℝ) - 1 / (((k + 1 : ℕ) : ℝ) + 1) =
        1 / (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1)) := by
      field_simp [hpos1.ne', hpos2.ne']; ring
    rw [hdiff, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg ((k + 1 : ℕ) : ℝ)]
  rcases K with _ | M
  · norm_num
  · have hM : ∀ m : ℕ,
        ∑ k ∈ Finset.range m, (1 / (((k + 2 : ℕ) : ℝ) ^ 3)) ≤
          1 - 1 / ((m + 1 : ℕ) : ℝ) := by
      intro m
      induction m with
      | zero => norm_num
      | succ m ihm =>
        rw [Finset.sum_range_succ]
        have h1 := hstep m
        linarith
    rw [Finset.sum_range_succ']
    have hfirst : (1 : ℝ) / (((0 + 1 : ℕ) : ℝ) ^ 3) = 1 := by norm_num
    rw [hfirst]
    have hsub := hM M
    have hnonneg : (0 : ℝ) ≤ 1 / ((M + 1 : ℕ) : ℝ) := by positivity
    linarith

/-- Logarithmic divergence rate of the mode partial sum $\sum_{n=1}^K r_n^{(\ell)}$ at $\tau = 0$
(line 387): for every $K \ge 1$,
$\frac{1}{32} \ln K \le \sum_{n=1}^K r_n^{(\ell)} \le \frac{1}{32}(\ln K + 1) + \frac{1}{8}$. -/
theorem radiusCoeff_partialSum_bounds {K : ℕ} (hK : 1 ≤ K) :
    (1 / 32 : ℝ) * Real.log K ≤ ∑ k ∈ Finset.range K, radiusCoeff (k + 1) ∧
      ∑ k ∈ Finset.range K, radiusCoeff (k + 1) ≤
        (1 / 32 : ℝ) * (Real.log K + 1) + 1 / 8 := by
  obtain ⟨hh_lo, hh_hi⟩ := harmonic_partialSum_bounds hK
  refine ⟨?_, ?_⟩
  · calc (1 / 32 : ℝ) * Real.log K
        ≤ (1 / 32 : ℝ) * ∑ k ∈ Finset.range K, (1 / ((k + 1 : ℕ) : ℝ)) := by gcongr
      _ = ∑ k ∈ Finset.range K, (1 / (32 * ((k + 1 : ℕ) : ℝ))) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ ≤ ∑ k ∈ Finset.range K, radiusCoeff (k + 1) :=
          Finset.sum_le_sum fun k _ ↦ (one_div_mul_lt_radiusCoeff (Nat.succ_pos k)).le
  · calc ∑ k ∈ Finset.range K, radiusCoeff (k + 1)
        ≤ ∑ k ∈ Finset.range K,
            (1 / (32 * ((k + 1 : ℕ) : ℝ)) + 1 / (16 * ((k + 1 : ℕ) : ℝ) ^ 3)) :=
          Finset.sum_le_sum fun k _ ↦ radiusCoeff_le_add_cube (Nat.succ_pos k)
      _ = (1 / 32 : ℝ) * (∑ k ∈ Finset.range K, (1 / ((k + 1 : ℕ) : ℝ))) +
            (1 / 16 : ℝ) * (∑ k ∈ Finset.range K, (1 / (((k + 1 : ℕ) : ℝ) ^ 3))) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
          congr 1 <;> refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ ≤ (1 / 32 : ℝ) * (Real.log K + 1) + (1 / 16 : ℝ) * 2 := by
          gcongr
          exact sum_inv_cube_le_two K
      _ = (1 / 32 : ℝ) * (Real.log K + 1) + 1 / 8 := by ring

/-! ### Two-Time Covariance & Exact Branching-Diffusion Equality (Eqs. `L30`–`L100`) -/

/-- For every non-zero lag $\tau \ne 0$, the single-mode swarm-radius covariance series
$\sum_{k=0}^\infty r_{k+1}^{(\ell)} e^{-\lambda_{k+1}|\tau|}$ converges absolutely. -/
theorem summable_radiusCoeff_mul_exp {τ : ℝ} (hτ : τ ≠ 0) :
    Summable (fun k : ℕ ↦ radiusCoeff (k + 1) * Real.exp (-eigenvalue (k + 1) * |τ|)) := by
  have habs : 0 < |τ| := abs_pos.mpr hτ
  have hr : ‖Real.exp (-3 * |τ|)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]
    linarith
  have hgeom : Summable (fun k : ℕ ↦ (Real.exp (-3 * |τ|)) ^ (k + 1)) :=
    (summable_nat_add_iff 1).mpr (summable_geometric_of_norm_lt_one hr)
  refine hgeom.of_nonneg_of_le (fun k ↦ mul_nonneg (radiusCoeff_pos (Nat.succ_pos k)).le
      (Real.exp_pos _).le) fun k ↦ ?_
  have hc_le : radiusCoeff (k + 1) ≤ 1 := by
    have h1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    have hup := radiusCoeff_le_add_cube (Nat.succ_pos k)
    have h3 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ 3 := by nlinarith [sq_nonneg ((k + 1 : ℕ) : ℝ)]
    have ha : 1 / (32 * ((k + 1 : ℕ) : ℝ)) ≤ 1 / 32 :=
      div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
    have hb : 1 / (16 * ((k + 1 : ℕ) : ℝ) ^ 3) ≤ 1 / 16 :=
      div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
    linarith
  have hexp_le : Real.exp (-eigenvalue (k + 1) * |τ|) ≤ (Real.exp (-3 * |τ|)) ^ (k + 1) := by
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    rw [eigenvalue_def]
    have h3 : (3 : ℝ) * ((k + 1 : ℕ) : ℝ) ≤ 4 * ((k + 1 : ℕ) : ℝ) ^ 2 - 1 := by nlinarith
    nlinarith
  calc radiusCoeff (k + 1) * Real.exp (-eigenvalue (k + 1) * |τ|)
      ≤ 1 * (Real.exp (-3 * |τ|)) ^ (k + 1) :=
        mul_le_mul hc_le hexp_le (Real.exp_pos _).le zero_le_one
    _ = (Real.exp (-3 * |τ|)) ^ (k + 1) := one_mul _

/-- Branching-noise contribution $g_\ell^{(b)}(\tau)$ to the stationary two-time covariance of
the swarm radius $\ell(t)$ (Eq. `L90`). -/
@[expose] noncomputable def radiusBranchCovariance (N τ : ℝ) : ℝ :=
  (64 / (Real.pi * N)) * ∑' k : ℕ, radiusCoeff (k + 1) * Real.exp (-eigenvalue (k + 1) * |τ|)

/-- Definitional formula for `radiusBranchCovariance`. -/
lemma radiusBranchCovariance_def (N τ : ℝ) :
    radiusBranchCovariance N τ =
      (64 / (Real.pi * N)) *
        ∑' k : ℕ, radiusCoeff (k + 1) * Real.exp (-eigenvalue (k + 1) * |τ|) := rfl

/-- Brownian-diffusion contribution $g_\ell^{(d)}(\tau)$ to the stationary two-time covariance of
the swarm radius $\ell(t)$ (Eq. `L90`). -/
@[expose] noncomputable def radiusDiffusionCovariance (N τ : ℝ) : ℝ :=
  (64 / (Real.pi * N)) * ∑' k : ℕ, radiusCoeff (k + 1) * Real.exp (-eigenvalue (k + 1) * |τ|)

/-- Definitional formula for `radiusDiffusionCovariance`. -/
lemma radiusDiffusionCovariance_def (N τ : ℝ) :
    radiusDiffusionCovariance N τ =
      (64 / (Real.pi * N)) *
        ∑' k : ℕ, radiusCoeff (k + 1) * Real.exp (-eigenvalue (k + 1) * |τ|) := rfl

/-- Total stationary two-time covariance $g_\ell(\tau) = g_\ell^{(b)}(\tau) + g_\ell^{(d)}(\tau)$
of the swarm radius $\ell(t)$ (Eq. `L95`). -/
@[expose] noncomputable def radiusCovariance (N τ : ℝ) : ℝ :=
  (128 / (Real.pi * N)) * ∑' k : ℕ, radiusCoeff (k + 1) * Real.exp (-eigenvalue (k + 1) * |τ|)

/-- Definitional formula for `radiusCovariance`. -/
lemma radiusCovariance_def (N τ : ℝ) :
    radiusCovariance N τ =
      (128 / (Real.pi * N)) *
        ∑' k : ℕ, radiusCoeff (k + 1) * Real.exp (-eigenvalue (k + 1) * |τ|) := rfl

/-- Identical contributions of branching noise and Brownian diffusion to the covariance of
$\ell(t)$: $g_\ell^{(b)}(\tau) = g_\ell^{(d)}(\tau)$ (line 375). -/
theorem radiusBranchCovariance_eq_radiusDiffusionCovariance (N τ : ℝ) :
    radiusBranchCovariance N τ = radiusDiffusionCovariance N τ := rfl

/-- Additive decomposition $g_\ell(\tau) = g_\ell^{(b)}(\tau) + g_\ell^{(d)}(\tau)$ (Eqs. `L30`,
`L90`, `L95`). -/
theorem radiusCovariance_eq_add (N τ : ℝ) :
    radiusCovariance N τ = radiusBranchCovariance N τ + radiusDiffusionCovariance N τ := by
  rw [radiusCovariance_def, radiusBranchCovariance_def, radiusDiffusionCovariance_def]
  ring

/-- Doubling identity $g_\ell(\tau) = 2 g_\ell^{(b)}(\tau)$. -/
theorem radiusCovariance_eq_two_mul_branch (N τ : ℝ) :
    radiusCovariance N τ = 2 * radiusBranchCovariance N τ := by
  rw [radiusCovariance_eq_add, radiusBranchCovariance_eq_radiusDiffusionCovariance]
  ring

/-- Time-reversal symmetry $g_\ell(-\tau) = g_\ell(\tau)$. -/
@[simp] theorem radiusCovariance_neg (N τ : ℝ) :
    radiusCovariance N (-τ) = radiusCovariance N τ := by
  simp [radiusCovariance_def, abs_neg]

/-- Strict positivity $g_\ell(\tau) > 0$ for every $N > 0$ and $\tau \ne 0$. -/
theorem radiusCovariance_pos {N τ : ℝ} (hN : 0 < N) (hτ : τ ≠ 0) :
    0 < radiusCovariance N τ := by
  rw [radiusCovariance_def]
  refine mul_pos (by positivity) ((summable_radiusCoeff_mul_exp hτ).tsum_pos ?_ 0 ?_)
  · intro k
    exact mul_nonneg (radiusCoeff_pos (Nat.succ_pos k)).le (Real.exp_pos _).le
  · exact mul_pos (radiusCoeff_pos (Nat.succ_pos 0)) (Real.exp_pos _)

/-- Exact orthogonality $\mathrm{cov}(\delta\ell_{b,K}(0), \delta\ell_{d,K}(\tau)) = 0$ of
branching and diffusion swarm-radius fluctuations (Eq. `L30`). -/
theorem covariance_radiusBranchPartialSum_radiusDiffPartialSum_eq_zero {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {η χ : (ℝ × ℝ → ℝ) → Ω → ℝ}
    (hNoise : IsIndependentSpaceTimeWhiteNoisePair μ η χ) (N : ℝ) (K : ℕ) (τ : ℝ) :
    cov[radiusBranchPartialSum η N K 0, radiusDiffPartialSum χ N K τ; μ] = 0 := by
  have : IsProbabilityMeasure μ := hNoise.eta_whiteNoise.isProbabilityMeasure
  have hmode_sum : ∀ (n M : ℕ), 1 ≤ n →
      cov[radiusBranchMode η N n 0, radiusDiffPartialSum χ N M τ; μ] = 0 := by
    intro n M hn
    induction M with
    | zero =>
      have h0 : radiusDiffPartialSum χ N 0 τ = 0 := by ext ω; simp [radiusDiffPartialSum_def]
      rw [h0, covariance_zero_right]
    | succ m ihm =>
      have hm : radiusDiffPartialSum χ N (m + 1) τ =
          radiusDiffPartialSum χ N m τ + radiusDiffMode χ N (m + 1) τ := by
        ext ω; simp [radiusDiffPartialSum_def, Finset.sum_range_succ]
      have hmode_eq : radiusDiffMode χ N (m + 1) τ = χ (radiusDiffKernel N (m + 1) τ) := by
        ext ω; simp [radiusDiffMode_def]
      rw [hm, hmode_eq]
      rw [covariance_add_right (X := radiusBranchMode η N n 0)
        (hNoise.eta_whiteNoise.memLp_two (radiusBranchKernel N n 0))
        (diffPartialSum_memLp hNoise N m τ)
        (hNoise.chi_whiteNoise.memLp_two (radiusDiffKernel N (m + 1) τ)),
        ihm, zero_add]
      exact hNoise.cross_covariance_eq_zero (radiusBranchKernel_memLp_two hn 0)
        (radiusDiffKernel_memLp_two (Nat.succ_pos m) τ)
  suffices h_all : ∀ L M : ℕ,
      cov[radiusBranchPartialSum η N L 0, radiusDiffPartialSum χ N M τ; μ] = 0 from h_all K K
  intro L
  induction L with
  | zero =>
    intro M
    have h0 : radiusBranchPartialSum η N 0 0 = 0 := by ext ω; simp [radiusBranchPartialSum_def]
    rw [h0, covariance_zero_left]
  | succ L ih =>
    intro M
    have hstep : radiusBranchPartialSum η N (L + 1) 0 =
        radiusBranchPartialSum η N L 0 + radiusBranchMode η N (L + 1) 0 := by
      ext ω; simp [radiusBranchPartialSum_def, Finset.sum_range_succ]
    have hmode_eq : radiusBranchMode η N (L + 1) 0 = η (radiusBranchKernel N (L + 1) 0) := by
      ext ω; simp [radiusBranchMode_def]
    rw [hstep, hmode_eq]
    rw [covariance_add_left (Z := radiusDiffPartialSum χ N M τ)
      (branchPartialSum_memLp hNoise N L 0)
      (hNoise.eta_whiteNoise.memLp_two (radiusBranchKernel N (L + 1) 0))
      (diffPartialSum_memLp hNoise N M τ),
      ← hmode_eq, hmode_sum (L + 1) M (Nat.succ_pos L), add_zero]
    exact ih M

/-- Convergence of the finite-truncation branching-noise radius covariance to
$g_\ell^{(b)}(\tau)$ as $K \to \infty$ for every non-zero lag $\tau \ne 0$
(Eqs. `L60`, `L80`, `L90`, `L100`). -/
theorem tendsto_cov_radiusBranchPartialSum {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {η χ : (ℝ × ℝ → ℝ) → Ω → ℝ}
    (hNoise : IsIndependentSpaceTimeWhiteNoisePair μ η χ) {N : ℝ} (hN : 0 < N)
    {τ : ℝ} (hτ : τ ≠ 0) :
    Tendsto (fun K : ℕ ↦ cov[radiusBranchPartialSum η N K 0, radiusBranchPartialSum η N K τ; μ])
      atTop (nhds (radiusBranchCovariance N τ)) := by
  have hlim := tendsto_covariance_radiusBranchPartialSum hNoise hN hτ
  have heq : (8 / (Real.pi ^ 2 * N)) * ∑' n : ℕ, ∑' m : ℕ,
      (Real.exp (-eigenvalue (n + 1) * |τ|) /
        (4 * (((n + 1 : ℕ) : ℝ) ^ 2 + ((m + 1 : ℕ) : ℝ) ^ 2) - 2)) *
      (-(1 / (4 * (((n + 1 : ℕ) : ℝ) + (m + 1 : ℕ)) ^ 2 - 1)) -
        1 / (4 * (((n + 1 : ℕ) : ℝ) - (m + 1 : ℕ)) ^ 2 - 1) +
        2 / (4 * ((n + 1 : ℕ) : ℝ) ^ 2 - 1) +
        2 / (4 * ((m + 1 : ℕ) : ℝ) ^ 2 - 1) + 2) =
      radiusBranchCovariance N τ := by
    rw [radiusBranchCovariance_def, ← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    have hinner := (hasSum_radiusBranching (Nat.succ_pos n) N τ).tsum_eq
    simp only [radiusBranchingTerm_def] at hinner
    rw [← tsum_mul_left]
    simp_rw [← mul_assoc] at hinner ⊢
    rw [hinner]
  rwa [heq] at hlim

/-- Convergence of the finite-truncation Brownian-diffusion radius covariance to
$g_\ell^{(d)}(\tau)$ as $K \to \infty$ for every non-zero lag $\tau \ne 0$
(Eqs. `L60`, `L70`, `L90`, `L100`). -/
theorem tendsto_cov_radiusDiffPartialSum {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {η χ : (ℝ × ℝ → ℝ) → Ω → ℝ}
    (hNoise : IsIndependentSpaceTimeWhiteNoisePair μ η χ) {N : ℝ} (hN : 0 < N)
    {τ : ℝ} (hτ : τ ≠ 0) :
    Tendsto (fun K : ℕ ↦ cov[radiusDiffPartialSum χ N K 0, radiusDiffPartialSum χ N K τ; μ])
      atTop (nhds (radiusDiffusionCovariance N τ)) := by
  have hlim := tendsto_covariance_radiusDiffPartialSum hNoise hN hτ
  have heq : (8 / (Real.pi ^ 2 * N)) * ∑' n : ℕ, ∑' m : ℕ,
      (Real.exp (-eigenvalue (n + 1) * |τ|) /
        (4 * (((n + 1 : ℕ) : ℝ) ^ 2 + ((m + 1 : ℕ) : ℝ) ^ 2) - 2)) *
      (8 * ((n + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) *
        (1 / (4 * (((n + 1 : ℕ) : ℝ) + (m + 1 : ℕ)) ^ 2 - 1) -
          1 / (4 * (((n + 1 : ℕ) : ℝ) - (m + 1 : ℕ)) ^ 2 - 1))) =
      radiusDiffusionCovariance N τ := by
    rw [radiusDiffusionCovariance_def, ← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    have hinner := (hasSum_radiusDiffusion (Nat.succ_pos n) N τ).tsum_eq
    simp only [radiusDiffusionTerm_def] at hinner
    rw [← tsum_mul_left]
    simp_rw [← mul_assoc] at hinner ⊢
    rw [hinner]
  rwa [heq] at hlim

/-- Convergence of the total finite-truncation swarm-radius covariance to $g_\ell(\tau)$ as
$K \to \infty$ for every non-zero lag $\tau \ne 0$ (Eqs. `L30`, `L95`). -/
theorem tendsto_cov_radiusPartialSum {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {η χ : (ℝ × ℝ → ℝ) → Ω → ℝ}
    (hNoise : IsIndependentSpaceTimeWhiteNoisePair μ η χ) {N : ℝ} (hN : 0 < N)
    {τ : ℝ} (hτ : τ ≠ 0) :
    Tendsto (fun K : ℕ ↦ cov[radiusPartialSum η χ N K 0, radiusPartialSum η χ N K τ; μ])
      atTop (nhds (radiusCovariance N τ)) := by
  simp_rw [covariance_radiusPartialSum_eq_add hNoise N _ τ, radiusCovariance_eq_add]
  exact (tendsto_cov_radiusBranchPartialSum hNoise hN hτ).add
    (tendsto_cov_radiusDiffPartialSum hNoise hN hτ)

/-! ### Long-Time Exponential Decay $|\tau| \gg 1$ (line 381) -/

/-- Long-time exponential decay $g_\ell(\tau) \sim \frac{128}{\pi N} r_1^{(\ell)} e^{-3|\tau|}$
as $|\tau| \to \infty$, governed by the ground-state eigenvalue $\lambda_1 = 3$ (line 381). -/
theorem tendsto_radiusCovariance_mul_exp_three_abs {N : ℝ} (hN : N ≠ 0) :
    Tendsto (fun τ : ℝ ↦ (Real.pi * N / 128) * Real.exp (3 * |τ|) * radiusCovariance N τ)
      (Filter.comap abs atTop) (nhds (radiusCoeff 1)) := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hmaj : Tendsto
      (fun τ : ℝ ↦ Real.exp (-12 * |τ|) / (1 - Real.exp (-12 * |τ|)))
      (Filter.comap abs atTop) (nhds 0) := by
    have habs_top : Tendsto (fun τ : ℝ ↦ |τ|) (Filter.comap abs atTop) atTop :=
      tendsto_comap
    have hexp0 : Tendsto (fun τ : ℝ ↦ Real.exp (-12 * |τ|)) (Filter.comap abs atTop) (nhds 0) :=
      tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-12 : ℝ) < 0)
        |>.comp habs_top)
    have hdiv := hexp0.div ((tendsto_const_nhds (x := (1 : ℝ))).sub hexp0)
      (by norm_num : (1 : ℝ) - 0 ≠ 0)
    rwa [zero_div] at hdiv
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hmaj
  filter_upwards [preimage_mem_comap (eventually_ge_atTop (1 : ℝ))] with τ (hτ1 : 1 ≤ |τ|)
  have hτ0 : τ ≠ 0 := abs_pos.mp (by linarith)
  have hsum := summable_radiusCoeff_mul_exp hτ0
  have hsplit := hsum.sum_add_tsum_nat_add 1
  simp only [Finset.sum_range_one, zero_add, eigenvalue_one] at hsplit
  have hpref : (Real.pi * N / 128) * Real.exp (3 * |τ|) * radiusCovariance N τ =
      radiusCoeff 1 +
        ∑' j : ℕ, radiusCoeff (j + 2) * Real.exp (-(eigenvalue (j + 2) - 3) * |τ|) := by
    rw [radiusCovariance_def, ← hsplit, ← mul_assoc,
      show (Real.pi * N / 128) * Real.exp (3 * |τ|) * (128 / (Real.pi * N)) =
        Real.exp (3 * |τ|) by field_simp [hpi, hN]]
    rw [mul_add, ← tsum_mul_left]
    congr 1
    · calc Real.exp (3 * |τ|) * (radiusCoeff 1 * Real.exp (-3 * |τ|))
          = radiusCoeff 1 * (Real.exp (3 * |τ|) * Real.exp (-3 * |τ|)) := by ring
        _ = radiusCoeff 1 * Real.exp (3 * |τ| + -3 * |τ|) := by rw [← Real.exp_add]
        _ = radiusCoeff 1 := by simp
    · refine tsum_congr fun j ↦ ?_
      rw [← mul_assoc, mul_comm (Real.exp (3 * |τ|)) (radiusCoeff (j + 2)), mul_assoc,
        ← Real.exp_add]
      congr 2
      ring
  rw [hpref, add_sub_cancel_left]
  have htail_nonneg : 0 ≤
      ∑' j : ℕ, radiusCoeff (j + 2) * Real.exp (-(eigenvalue (j + 2) - 3) * |τ|) :=
    tsum_nonneg fun j ↦ mul_nonneg (radiusCoeff_pos (Nat.succ_pos _)).le (Real.exp_pos _).le
  rw [Real.norm_of_nonneg htail_nonneg]
  have hr_lt : Real.exp (-12 * |τ|) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hgeom_sum : HasSum (fun j : ℕ ↦ (Real.exp (-12 * |τ|)) ^ (j + 1))
      (Real.exp (-12 * |τ|) / (1 - Real.exp (-12 * |τ|))) := by
    have h0 := hasSum_geometric_of_lt_one (Real.exp_pos _).le hr_lt
    simpa [div_eq_mul_inv, pow_succ'] using h0.mul_left (Real.exp (-12 * |τ|))
  rw [← hgeom_sum.tsum_eq]
  have hle_j : ∀ j : ℕ,
      radiusCoeff (j + 2) * Real.exp (-(eigenvalue (j + 2) - 3) * |τ|) ≤
        (Real.exp (-12 * |τ|)) ^ (j + 1) := by
    intro j
    have hc_le : radiusCoeff (j + 2) ≤ 1 := by
      have h1 : (1 : ℝ) ≤ ((j + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (j + 1)
      have hup := radiusCoeff_le_add_cube (Nat.succ_pos (j + 1))
      have h3 : (1 : ℝ) ≤ ((j + 2 : ℕ) : ℝ) ^ 3 := by nlinarith [sq_nonneg ((j + 2 : ℕ) : ℝ)]
      have ha : 1 / (32 * ((j + 2 : ℕ) : ℝ)) ≤ 1 / 32 :=
        div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
      have hb : 1 / (16 * ((j + 2 : ℕ) : ℝ) ^ 3) ≤ 1 / 16 :=
        div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
      linarith
    have hexp_le :
        Real.exp (-(eigenvalue (j + 2) - 3) * |τ|) ≤ (Real.exp (-12 * |τ|)) ^ (j + 1) := by
      rw [← Real.exp_nat_mul, Real.exp_le_exp, eigenvalue_def]
      have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
      have hcast : ((j + 2 : ℕ) : ℝ) = (j : ℝ) + 2 := by push_cast; ring
      rw [hcast]
      have h12 : (12 : ℝ) * ((j + 1 : ℕ) : ℝ) ≤ 4 * ((j : ℝ) + 2) ^ 2 - 1 - 3 := by
        push_cast; nlinarith
      nlinarith
    calc radiusCoeff (j + 2) * Real.exp (-(eigenvalue (j + 2) - 3) * |τ|)
        ≤ 1 * (Real.exp (-12 * |τ|)) ^ (j + 1) :=
          mul_le_mul hc_le hexp_le (Real.exp_pos _).le zero_le_one
      _ = (Real.exp (-12 * |τ|)) ^ (j + 1) := one_mul _
  have hsub_sum : Summable (fun j : ℕ ↦
      radiusCoeff (j + 2) * Real.exp (-(eigenvalue (j + 2) - 3) * |τ|)) :=
    hgeom_sum.summable.of_nonneg_of_le
      (fun j ↦ mul_nonneg (radiusCoeff_pos (Nat.succ_pos _)).le (Real.exp_pos _).le) hle_j
  exact hsub_sum.tsum_le_tsum hle_j hgeom_sum.summable

/-- Long-time exponential decay $g_\ell(\tau) \sim \frac{128}{\pi N} r_1^{(\ell)} e^{-3|\tau|}$
as $\tau \to +\infty$ (line 381). -/
theorem tendsto_radiusCovariance_mul_exp_three {N : ℝ} (hN : N ≠ 0) :
    Tendsto (fun τ : ℝ ↦ (Real.pi * N / 128) * Real.exp (3 * |τ|) * radiusCovariance N τ)
      atTop (nhds (radiusCoeff 1)) :=
  (tendsto_radiusCovariance_mul_exp_three_abs hN).comp
    (tendsto_comap_iff.mpr tendsto_abs_atTop_atTop)

/-! ### Continuum Integral Approximation & $1/f$-Noise Scaling (Eqs. `L120`–`L140`) -/

/-- Exact identification $\Gamma(0, y) = E_1(y)$ for $y > 0$ between `Real.upperIncompleteGamma`
and `Real.expIntegralE1`. -/
theorem upperIncompleteGamma_zero_eq_expIntegralE1 {y : ℝ} (hy : 0 < y) :
    Real.upperIncompleteGamma 0 y = Real.expIntegralE1 y := by
  rw [Real.upperIncompleteGamma_eq_integral hy.le, Real.expIntegralE1_apply]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  have ht0 : 0 < t := hy.trans ht
  rw [zero_sub, Real.rpow_neg_one, inv_mul_eq_div]

/-- Continuum integral approximation to the swarm-radius covariance for $1/N \ll |\tau| \ll 1$
(Eq. `L120`): $\frac{2}{\pi N} e^{|\tau|} \Gamma(0, 4|\tau|)$. -/
@[expose] noncomputable def radiusIntegralApprox (N τ : ℝ) : ℝ :=
  (2 / (Real.pi * N)) * Real.exp |τ| * Real.upperIncompleteGamma 0 (4 * |τ|)

/-- Definitional formula for `radiusIntegralApprox`. -/
lemma radiusIntegralApprox_def (N τ : ℝ) :
    radiusIntegralApprox N τ =
      (2 / (Real.pi * N)) * Real.exp |τ| * Real.upperIncompleteGamma 0 (4 * |τ|) := rfl

/-- Logarithmic $1/f$-noise asymptotic of the swarm-radius covariance for
$1/N \ll |\tau| \ll 1$ (Eq. `L130`): $\frac{2}{\pi N} \ln \frac{1}{|\tau|}$. -/
@[expose] noncomputable def radiusLogAsymptotic (N τ : ℝ) : ℝ :=
  (2 / (Real.pi * N)) * Real.log (1 / |τ|)

/-- Definitional formula for `radiusLogAsymptotic`. -/
lemma radiusLogAsymptotic_def (N τ : ℝ) :
    radiusLogAsymptotic N τ = (2 / (Real.pi * N)) * Real.log (1 / |τ|) := rfl

/-- Exact change-of-variables identity $u = 4 |\tau| x^2$ transforming the continuum mode integral
into the upper incomplete Gamma approximation (Eqs. `L110` to `L120`): for every $\tau \ne 0$,
$$\int_1^\infty \frac{4}{\pi N} \frac{1}{x} e^{-(4 x^2 - 1)|\tau|}\, dx =
\frac{2}{\pi N} e^{|\tau|} \Gamma(0, 4|\tau|).$$ -/
theorem integral_Ioi_one_div_mul_exp_eq_radiusIntegralApprox (N : ℝ) {τ : ℝ} (hτ : τ ≠ 0) :
    (∫ x in Ioi (1 : ℝ), (4 / (Real.pi * N)) * (1 / x) * Real.exp (-(4 * x ^ 2 - 1) * |τ|)) =
      radiusIntegralApprox N τ := by
  have ha : 0 < |τ| := abs_pos.mpr hτ
  have h4a : 0 < 4 * |τ| := by positivity
  let f : ℝ → ℝ := fun x ↦ 4 * |τ| * x ^ 2
  let f' : ℝ → ℝ := fun x ↦ 8 * |τ| * x
  let g : ℝ → ℝ := fun u ↦ (2 / (Real.pi * N)) * Real.exp |τ| * (u ^ (-1 : ℝ) * Real.exp (-u))
  have hf' : ∀ x ∈ Ioi (1 : ℝ), HasDerivWithinAt f (f' x) (Ioi 1) x := by
    intro x _
    exact (((hasDerivAt_pow 2 x).const_mul (4 * |τ|)).hasDerivWithinAt).congr_deriv (by
      dsimp [f']; ring)
  have hinj : InjOn f (Ioi (1 : ℝ)) := by
    intro x hx y hy hxy
    have hx_pos : 0 < x := zero_lt_one.trans hx
    have hy_pos : 0 < y := zero_lt_one.trans hy
    have hsq : x ^ 2 = y ^ 2 := mul_left_cancel₀ h4a.ne' hxy
    nlinarith
  have himg : f '' Ioi (1 : ℝ) = Ioi (4 * |τ|) := by
    ext u
    simp only [mem_image, mem_Ioi]
    constructor
    · rintro ⟨x, hx, rfl⟩
      dsimp [f]
      have hx2 : 1 < x ^ 2 := by nlinarith
      nlinarith
    · intro hu
      have hu_nonneg : 0 ≤ u / (4 * |τ|) := div_nonneg (h4a.trans hu).le h4a.le
      refine ⟨Real.sqrt (u / (4 * |τ|)), ?_, ?_⟩
      · rw [← Real.sqrt_one]
        exact Real.sqrt_lt_sqrt zero_le_one ((one_lt_div h4a).mpr hu)
      · dsimp [f]
        rw [Real.sq_sqrt hu_nonneg]
        field_simp [h4a.ne']
  have hcov := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hf' hinj g
  rw [himg] at hcov
  have hupper : ∫ u in Ioi (4 * |τ|), g u = radiusIntegralApprox N τ := by
    dsimp [g]
    rw [integral_const_mul, radiusIntegralApprox_def,
      Real.upperIncompleteGamma_eq_integral h4a.le, zero_sub]
  rw [hupper] at hcov
  rw [hcov]
  refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 1 < x) ↦ ?_
  have hx_pos : 0 < x := zero_lt_one.trans hx
  have hf'_pos : 0 < f' x := by dsimp [f']; positivity
  dsimp [f, f', g]
  rw [abs_of_pos hf'_pos, Real.rpow_neg_one]
  have hexp : Real.exp |τ| * Real.exp (-(4 * |τ| * x ^ 2)) =
      Real.exp (-(4 * x ^ 2 - 1) * |τ|) := by
    rw [← Real.exp_add]
    congr 1
    ring
  symm
  calc (8 * |τ| * x) *
        ((2 / (Real.pi * N)) * Real.exp |τ| *
          ((4 * |τ| * x ^ 2)⁻¹ * Real.exp (-(4 * |τ| * x ^ 2))))
      = (8 * |τ| * x * (4 * |τ| * x ^ 2)⁻¹) * (2 / (Real.pi * N)) *
          (Real.exp |τ| * Real.exp (-(4 * |τ| * x ^ 2))) := by ring
    _ = (4 / (Real.pi * N)) * (1 / x) * Real.exp (-(4 * x ^ 2 - 1) * |τ|) := by
        rw [hexp]
        field_simp [ha.ne', hx_pos.ne']
        ring

private lemma antitoneOn_inv_mul_exp_quad {a : ℝ} (ha : 0 < a) :
    AntitoneOn (fun x : ℝ ↦ (1 / x) * Real.exp (-(4 * x ^ 2 - 1) * a)) (Ioi 0) := by
  intro x hx y hy hxy
  have hx_pos : 0 < x := hx
  have hy_pos : 0 < y := hy
  refine mul_le_mul (one_div_le_one_div_of_le hx_pos hxy) (Real.exp_le_exp.mpr ?_)
    (Real.exp_pos _).le (by positivity)
  have hsq : x ^ 2 ≤ y ^ 2 := by nlinarith
  nlinarith

private lemma riemann_sum_inv_mul_exp_bounds {a : ℝ} (ha : 0 < a) :
    0 ≤ (∑' k : ℕ, (1 / ((k + 1 : ℕ) : ℝ)) *
          Real.exp (-eigenvalue (k + 1) * a)) -
        (∫ x in Ioi (1 : ℝ), (1 / x) * Real.exp (-(4 * x ^ 2 - 1) * a)) ∧
      (∑' k : ℕ, (1 / ((k + 1 : ℕ) : ℝ)) *
          Real.exp (-eigenvalue (k + 1) * a)) -
        (∫ x in Ioi (1 : ℝ), (1 / x) * Real.exp (-(4 * x ^ 2 - 1) * a)) ≤ 1 := by
  let h : ℝ → ℝ := fun x ↦ (1 / x) * Real.exp (-(4 * x ^ 2 - 1) * a)
  have hant : AntitoneOn h (Ioi 0) := antitoneOn_inv_mul_exp_quad ha
  have hsum_h : Summable (fun k : ℕ ↦ h ((k + 1 : ℕ) : ℝ)) := by
    have hr : ‖Real.exp (-3 * a)‖ < 1 := by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]
      linarith
    have hgeom : Summable (fun k : ℕ ↦ (Real.exp (-3 * a)) ^ (k + 1)) :=
      (summable_nat_add_iff 1).mpr (summable_geometric_of_norm_lt_one hr)
    refine hgeom.of_nonneg_of_le (fun k ↦ by dsimp [h]; positivity) fun k ↦ ?_
    dsimp [h]
    have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    have hinv : 1 / ((k + 1 : ℕ) : ℝ) ≤ 1 := div_le_one_of_le₀ hk1 (by linarith)
    have hexp : Real.exp (-(4 * ((k + 1 : ℕ) : ℝ) ^ 2 - 1) * a) ≤
        (Real.exp (-3 * a)) ^ (k + 1) := by
      rw [← Real.exp_nat_mul, Real.exp_le_exp]
      have h3 : (3 : ℝ) * ((k + 1 : ℕ) : ℝ) ≤ 4 * ((k + 1 : ℕ) : ℝ) ^ 2 - 1 := by nlinarith
      nlinarith
    calc (1 / ((k + 1 : ℕ) : ℝ)) * Real.exp (-(4 * ((k + 1 : ℕ) : ℝ) ^ 2 - 1) * a)
        ≤ 1 * (Real.exp (-3 * a)) ^ (k + 1) :=
          mul_le_mul hinv hexp (Real.exp_pos _).le zero_le_one
      _ = (Real.exp (-3 * a)) ^ (k + 1) := one_mul _
  have hint_h : IntegrableOn h (Ioi 1) := by
    have hdom : IntegrableOn (fun x : ℝ ↦ Real.exp (-(3 * a) * x)) (Ioi 1) :=
      integrableOn_exp_mul_Ioi (by linarith : -(3 * a) < 0) 1
    refine hdom.mono' (Measurable.aestronglyMeasurable (by dsimp [h]; fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 1 < x)
    dsimp [h]
    rw [abs_of_nonneg (by positivity)]
    have hinv : 1 / x ≤ 1 := div_le_one_of_le₀ hx.le (by linarith)
    have hexp : Real.exp (-(4 * x ^ 2 - 1) * a) ≤ Real.exp (-(3 * a) * x) := by
      rw [Real.exp_le_exp]
      have h3x : 3 * x ≤ 4 * x ^ 2 - 1 := by nlinarith
      nlinarith
    calc (1 / x) * Real.exp (-(4 * x ^ 2 - 1) * a)
        ≤ 1 * Real.exp (-(3 * a) * x) := mul_le_mul hinv hexp (Real.exp_pos _).le zero_le_one
      _ = Real.exp (-(3 * a) * x) := one_mul _
  have hunit : ∀ k : ℕ,
      h ((k + 2 : ℕ) : ℝ) ≤ ∫ x in Ioc ((k + 1 : ℕ) : ℝ) ((k + 2 : ℕ) : ℝ), h x ∧
        ∫ x in Ioc ((k + 1 : ℕ) : ℝ) ((k + 2 : ℕ) : ℝ), h x ≤ h ((k + 1 : ℕ) : ℝ) := by
    intro k
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
    have hk_le : ((k + 1 : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ (k + 1)
    have hsub : Ioc ((k + 1 : ℕ) : ℝ) ((k + 2 : ℕ) : ℝ) ⊆ Ioi 1 := by
      intro x hx
      have h1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      exact h1.trans_lt hx.1
    have hint_k : IntegrableOn h (Ioc ((k + 1 : ℕ) : ℝ) ((k + 2 : ℕ) : ℝ)) :=
      hint_h.mono_set hsub
    have hmeas_lt : volume (Ioc ((k + 1 : ℕ) : ℝ) ((k + 2 : ℕ) : ℝ)) ≠ ⊤ :=
      measure_Ioc_lt_top.ne
    have hvol : (volume (Ioc ((k + 1 : ℕ) : ℝ) ((k + 2 : ℕ) : ℝ))).toReal = 1 := by
      rw [Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)]
      push_cast; ring
    refine ⟨?_, ?_⟩
    · have h1 := setIntegral_mono_on (integrableOn_const (hs := hmeas_lt)) hint_k
        measurableSet_Ioc fun x hx ↦ hant (hk1_pos.trans hx.1) (hk1_pos.trans_le hk_le) hx.2
      rwa [setIntegral_const, Measure.real_def, hvol, one_smul] at h1
    · have h2 := setIntegral_mono_on hint_k (integrableOn_const (hs := hmeas_lt))
        measurableSet_Ioc fun x hx ↦ hant hk1_pos (hk1_pos.trans hx.1) hx.1.le
      rwa [setIntegral_const, Measure.real_def, hvol, one_smul] at h2
  have hpart_int : ∀ K : ℕ,
      ∫ x in Ioc (1 : ℝ) ((K + 1 : ℕ) : ℝ), h x =
        ∑ k ∈ Finset.range K, ∫ x in Ioc ((k + 1 : ℕ) : ℝ) ((k + 2 : ℕ) : ℝ), h x := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_range_succ, ← ih]
      have h1_le : (1 : ℝ) ≤ ((K + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos K
      have hk_le : ((K + 1 : ℕ) : ℝ) ≤ ((K + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ (K + 1)
      have hsub : Ioc (1 : ℝ) ((K + 2 : ℕ) : ℝ) ⊆ Ioi 1 := fun x hx ↦ hx.1
      have hint_all := hint_h.mono_set hsub
      have hdisj : Disjoint (Ioc (1 : ℝ) ((K + 1 : ℕ) : ℝ))
          (Ioc ((K + 1 : ℕ) : ℝ) ((K + 2 : ℕ) : ℝ)) :=
        Set.disjoint_iff.mpr fun x ⟨hx1, hx2⟩ ↦ not_lt_of_ge hx1.2 hx2.1
      rw [← Ioc_union_Ioc_eq_Ioc h1_le hk_le,
        setIntegral_union hdisj measurableSet_Ioc
          (hint_all.mono_set (Ioc_subset_Ioc_right hk_le))
          (hint_all.mono_set (Ioc_subset_Ioc_left h1_le))]
  have htend_int : Tendsto (fun K : ℕ ↦ ∫ x in Ioc (1 : ℝ) ((K + 1 : ℕ) : ℝ), h x)
      atTop (nhds (∫ x in Ioi (1 : ℝ), h x)) := by
    have h0 := intervalIntegral_tendsto_integral_Ioi (1 : ℝ) hint_h
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    refine h0.congr fun K ↦ ?_
    have h1_le : (1 : ℝ) ≤ ((K + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos K
    exact intervalIntegral.integral_of_le h1_le
  have h_le_sum : ∫ x in Ioi (1 : ℝ), h x ≤ ∑' k : ℕ, h ((k + 1 : ℕ) : ℝ) := by
    refine le_of_tendsto_of_tendsto htend_int hsum_h.hasSum.tendsto_sum_nat ?_
    filter_upwards with K
    rw [hpart_int K]
    exact Finset.sum_le_sum fun k _ ↦ (hunit k).2
  have hsum_tail_le : ∑' k : ℕ, h ((k + 2 : ℕ) : ℝ) ≤ ∫ x in Ioi (1 : ℝ), h x := by
    have hsum2 : Summable (fun k : ℕ ↦ h ((k + 2 : ℕ) : ℝ)) :=
      (summable_nat_add_iff 1).mpr hsum_h
    refine le_of_tendsto_of_tendsto hsum2.hasSum.tendsto_sum_nat htend_int ?_
    filter_upwards with K
    rw [hpart_int K]
    exact Finset.sum_le_sum fun k _ ↦ (hunit k).1
  have hsplit_h : h ((0 + 1 : ℕ) : ℝ) + ∑' k : ℕ, h ((k + 2 : ℕ) : ℝ) =
      ∑' k : ℕ, h ((k + 1 : ℕ) : ℝ) := by
    have h0 := hsum_h.sum_add_tsum_nat_add 1
    simp only [Finset.sum_range_one] at h0
    convert h0 using 2
  have hh1_le : h ((0 + 1 : ℕ) : ℝ) ≤ 1 := by
    dsimp [h]
    have h1 : (1 : ℝ) / ((0 + 1 : ℕ) : ℝ) = 1 := by norm_num
    have h2 : -(4 * ((0 + 1 : ℕ) : ℝ) ^ 2 - 1) * a = -3 * a := by norm_num
    rw [h1, h2, one_mul]
    exact Real.exp_le_one_iff.mpr (by linarith)
  have hterm_eq : ∀ k : ℕ,
      (1 / ((k + 1 : ℕ) : ℝ)) * Real.exp (-eigenvalue (k + 1) * a) = h ((k + 1 : ℕ) : ℝ) := by
    intro k; dsimp [h]; rw [eigenvalue_def]
  simp_rw [hterm_eq]
  change 0 ≤ (∑' k : ℕ, h ((k + 1 : ℕ) : ℝ)) - ∫ x in Ioi (1 : ℝ), h x ∧
    (∑' k : ℕ, h ((k + 1 : ℕ) : ℝ)) - ∫ x in Ioi (1 : ℝ), h x ≤ 1
  refine ⟨sub_nonneg.mpr h_le_sum, ?_⟩
  linarith

/-- Non-asymptotic error bound between the exact linearized two-time covariance $g_\ell(\tau)$
and its continuum upper incomplete Gamma approximation $\frac{2}{\pi N} e^{|\tau|} \Gamma(0,
4|\tau|)$ (Eq. `L120`): for all $N > 0$ and $\tau \ne 0$,
$$0 < g_\ell(\tau) - \frac{2}{\pi N} e^{|\tau|} \Gamma(0, 4|\tau|) \le \frac{20}{\pi N}.$$ -/
theorem radiusCovariance_sub_integralApprox_bounds {N τ : ℝ} (hN : 0 < N) (hτ : τ ≠ 0) :
    0 < radiusCovariance N τ - radiusIntegralApprox N τ ∧
      radiusCovariance N τ - radiusIntegralApprox N τ ≤ 20 / (Real.pi * N) := by
  have ha : 0 < |τ| := abs_pos.mpr hτ
  have hsum_c := summable_radiusCoeff_mul_exp hτ
  have hsum_1 : Summable (fun k : ℕ ↦
      (1 / (32 * ((k + 1 : ℕ) : ℝ))) * Real.exp (-eigenvalue (k + 1) * |τ|)) := by
    refine hsum_c.of_nonneg_of_le (fun k ↦ by positivity) fun k ↦ ?_
    exact mul_le_mul_of_nonneg_right
      (one_div_mul_lt_radiusCoeff (Nat.succ_pos k)).le (Real.exp_pos _).le
  have hsum_3 : Summable (fun k : ℕ ↦
      (1 / (16 * ((k + 1 : ℕ) : ℝ) ^ 3)) * Real.exp (-eigenvalue (k + 1) * |τ|)) := by
    have hp3 : Summable (fun k : ℕ ↦ (1 / 16 : ℝ) * (1 / (((k + 1 : ℕ) : ℝ) ^ 3))) := by
      have h0 : Summable (fun n : ℕ ↦ (1 / (n : ℝ) ^ 3)) :=
        Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 3)
      exact ((summable_nat_add_iff 1).mpr h0).mul_left (1 / 16 : ℝ)
    refine hp3.of_nonneg_of_le (fun k ↦ by positivity) fun k ↦ ?_
    have hexp1 : Real.exp (-eigenvalue (k + 1) * |τ|) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (eigenvalue_pos (Nat.succ_pos k)).le) ha.le)
    calc (1 / (16 * ((k + 1 : ℕ) : ℝ) ^ 3)) * Real.exp (-eigenvalue (k + 1) * |τ|)
        ≤ (1 / (16 * ((k + 1 : ℕ) : ℝ) ^ 3)) * 1 :=
          mul_le_mul_of_nonneg_left hexp1 (by positivity)
      _ = (1 / 16 : ℝ) * (1 / (((k + 1 : ℕ) : ℝ) ^ 3)) := by ring
  have hmode_lo :
      ∑' k : ℕ, (1 / (32 * ((k + 1 : ℕ) : ℝ))) * Real.exp (-eigenvalue (k + 1) * |τ|) <
        ∑' k : ℕ, radiusCoeff (k + 1) * Real.exp (-eigenvalue (k + 1) * |τ|) := by
    refine hsum_1.tsum_lt_tsum (fun k ↦ mul_le_mul_of_nonneg_right
        (one_div_mul_lt_radiusCoeff (Nat.succ_pos k)).le (Real.exp_pos _).le)
      (mul_lt_mul_of_pos_right (one_div_mul_lt_radiusCoeff (Nat.succ_pos 0)) (Real.exp_pos _))
      hsum_c
  have hmode_hi :
      ∑' k : ℕ, radiusCoeff (k + 1) * Real.exp (-eigenvalue (k + 1) * |τ|) ≤
        (∑' k : ℕ, (1 / (32 * ((k + 1 : ℕ) : ℝ))) * Real.exp (-eigenvalue (k + 1) * |τ|)) +
          1 / 8 := by
    have hadd_sum :
        (∑' k : ℕ, (1 / (32 * ((k + 1 : ℕ) : ℝ))) * Real.exp (-eigenvalue (k + 1) * |τ|)) +
          (∑' k : ℕ, (1 / (16 * ((k + 1 : ℕ) : ℝ) ^ 3)) * Real.exp (-eigenvalue (k + 1) * |τ|)) =
        ∑' k : ℕ, ((1 / (32 * ((k + 1 : ℕ) : ℝ))) * Real.exp (-eigenvalue (k + 1) * |τ|) +
          (1 / (16 * ((k + 1 : ℕ) : ℝ) ^ 3)) * Real.exp (-eigenvalue (k + 1) * |τ|)) :=
      (hsum_1.tsum_add hsum_3).symm
    have hle1 : ∑' k : ℕ, radiusCoeff (k + 1) * Real.exp (-eigenvalue (k + 1) * |τ|) ≤
        ∑' k : ℕ, ((1 / (32 * ((k + 1 : ℕ) : ℝ))) * Real.exp (-eigenvalue (k + 1) * |τ|) +
          (1 / (16 * ((k + 1 : ℕ) : ℝ) ^ 3)) * Real.exp (-eigenvalue (k + 1) * |τ|)) := by
      refine hsum_c.tsum_le_tsum (fun k ↦ ?_) (hsum_1.add hsum_3)
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right
        (radiusCoeff_le_add_cube (Nat.succ_pos k)) (Real.exp_pos _).le
    have hcube_sum : ∑' k : ℕ, (1 / (16 * ((k + 1 : ℕ) : ℝ) ^ 3)) *
        Real.exp (-eigenvalue (k + 1) * |τ|) ≤ 1 / 8 := by
      refine le_of_tendsto_of_tendsto hsum_3.hasSum.tendsto_sum_nat tendsto_const_nhds ?_
      filter_upwards with K
      calc ∑ k ∈ Finset.range K,
            (1 / (16 * ((k + 1 : ℕ) : ℝ) ^ 3)) * Real.exp (-eigenvalue (k + 1) * |τ|)
          ≤ ∑ k ∈ Finset.range K, (1 / 16 : ℝ) * (1 / (((k + 1 : ℕ) : ℝ) ^ 3)) := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            have hexp1 : Real.exp (-eigenvalue (k + 1) * |τ|) ≤ 1 :=
              Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
                (neg_nonpos.mpr (eigenvalue_pos (Nat.succ_pos k)).le) ha.le)
            calc (1 / (16 * ((k + 1 : ℕ) : ℝ) ^ 3)) * Real.exp (-eigenvalue (k + 1) * |τ|)
                ≤ (1 / (16 * ((k + 1 : ℕ) : ℝ) ^ 3)) * 1 :=
                  mul_le_mul_of_nonneg_left hexp1 (by positivity)
              _ = (1 / 16 : ℝ) * (1 / (((k + 1 : ℕ) : ℝ) ^ 3)) := by ring
        _ = (1 / 16 : ℝ) * ∑ k ∈ Finset.range K, (1 / (((k + 1 : ℕ) : ℝ) ^ 3)) := by
            rw [Finset.mul_sum]
        _ ≤ (1 / 16 : ℝ) * 2 := by gcongr; exact sum_inv_cube_le_two K
        _ = 1 / 8 := by norm_num
    linarith
  obtain ⟨hriem_lo, hriem_hi⟩ := riemann_sum_inv_mul_exp_bounds ha
  have hint_eq : radiusIntegralApprox N τ =
      (4 / (Real.pi * N)) * ∫ x in Ioi (1 : ℝ), (1 / x) * Real.exp (-(4 * x ^ 2 - 1) * |τ|) := by
    rw [← integral_Ioi_one_div_mul_exp_eq_radiusIntegralApprox N hτ, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by ring
  have hsum1_eq : (128 / (Real.pi * N)) *
      ∑' k : ℕ, (1 / (32 * ((k + 1 : ℕ) : ℝ))) * Real.exp (-eigenvalue (k + 1) * |τ|) =
      (4 / (Real.pi * N)) *
        ∑' k : ℕ, (1 / ((k + 1 : ℕ) : ℝ)) * Real.exp (-eigenvalue (k + 1) * |τ|) := by
    have hfactor : ∀ k : ℕ,
        (1 / (32 * ((k + 1 : ℕ) : ℝ))) * Real.exp (-eigenvalue (k + 1) * |τ|) =
          (1 / 32 : ℝ) * ((1 / ((k + 1 : ℕ) : ℝ)) * Real.exp (-eigenvalue (k + 1) * |τ|)) := by
      intro k; ring
    simp_rw [hfactor]
    rw [tsum_mul_left]
    ring
  rw [radiusCovariance_def, hint_eq]
  have hpref_pos : 0 < 4 / (Real.pi * N) := by positivity
  have hpref128_pos : 0 < 128 / (Real.pi * N) := by positivity
  refine ⟨?_, ?_⟩
  · have h1 := mul_lt_mul_of_pos_left hmode_lo hpref128_pos
    rw [hsum1_eq] at h1
    have h2 : (4 / (Real.pi * N)) *
        ∫ x in Ioi (1 : ℝ), (1 / x) * Real.exp (-(4 * x ^ 2 - 1) * |τ|) ≤
        (4 / (Real.pi * N)) *
          ∑' k : ℕ, (1 / ((k + 1 : ℕ) : ℝ)) * Real.exp (-eigenvalue (k + 1) * |τ|) :=
      mul_le_mul_of_nonneg_left (sub_nonneg.mp hriem_lo) hpref_pos.le
    linarith
  · have h1 := mul_le_mul_of_nonneg_left hmode_hi hpref128_pos.le
    rw [mul_add, hsum1_eq] at h1
    have h2 : (4 / (Real.pi * N)) *
        ∑' k : ℕ, (1 / ((k + 1 : ℕ) : ℝ)) * Real.exp (-eigenvalue (k + 1) * |τ|) ≤
        (4 / (Real.pi * N)) *
          ((∫ x in Ioi (1 : ℝ), (1 / x) * Real.exp (-(4 * x ^ 2 - 1) * |τ|)) + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) hpref_pos.le
    have hconst : (4 / (Real.pi * N)) * 1 + (128 / (Real.pi * N)) * (1 / 8) =
        20 / (Real.pi * N) := by ring
    linarith

private lemma abs_expIntegralE1_sub_log_inv_le {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1 / 4) :
    |Real.expIntegralE1 (4 * a) - Real.log (1 / a)| ≤ 6 := by
  have hy0 : 0 < 4 * a := by linarith
  have hy1 : 4 * a ≤ 1 := by linarith
  rw [Real.expIntegralE1_eq_tsum hy0]
  have hlog : -Real.log (4 * a) = Real.log (1 / a) - Real.log 4 := by
    rw [one_div, Real.log_inv, Real.log_mul (by norm_num) ha0.ne']
    ring
  have hrew : -Real.eulerMascheroniConstant - Real.log (4 * a) +
      (∑' n : ℕ, (-1 : ℝ) ^ n * (4 * a) ^ (n + 1) /
        (((n + 1 : ℕ) : ℝ) * ((n + 1).factorial : ℝ))) - Real.log (1 / a) =
      -Real.eulerMascheroniConstant - Real.log 4 +
        ∑' n : ℕ, (-1 : ℝ) ^ n * (4 * a) ^ (n + 1) /
          (((n + 1 : ℕ) : ℝ) * ((n + 1).factorial : ℝ)) := by
    linarith
  rw [hrew]
  have hgamma : |Real.eulerMascheroniConstant| ≤ 1 := by
    rw [abs_of_pos (by linarith [Real.one_half_lt_eulerMascheroniConstant])]
    linarith [Real.eulerMascheroniConstant_lt_two_thirds]
  have hlog4 : |Real.log 4| ≤ 3 := by
    rw [abs_of_pos (Real.log_pos (by norm_num))]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
  have hseries : |∑' n : ℕ, (-1 : ℝ) ^ n * (4 * a) ^ (n + 1) /
      (((n + 1 : ℕ) : ℝ) * ((n + 1).factorial : ℝ))| ≤ 2 := by
    have hgeom : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    have hgeom_sum : (∑' n : ℕ, (1 / 2 : ℝ) ^ n) = 2 := by
      rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num
    have hfac : ∀ n : ℕ, (2 : ℝ) ^ n ≤ ((n + 1).factorial : ℝ) := by
      intro n
      induction n with
      | zero => norm_num
      | succ n ih =>
        rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
        have h2 : (2 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n + 2)
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) n]
    have hbound : ∀ n : ℕ,
        ‖(-1 : ℝ) ^ n * (4 * a) ^ (n + 1) /
          (((n + 1 : ℕ) : ℝ) * ((n + 1).factorial : ℝ))‖ ≤ (1 / 2 : ℝ) ^ n := by
      intro n
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_pos (pow_pos hy0 _), abs_of_pos (by positivity)]
      have hpow1 : (4 * a) ^ (n + 1) ≤ 1 := pow_le_one₀ hy0.le hy1
      have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
      calc (4 * a) ^ (n + 1) / (((n + 1 : ℕ) : ℝ) * ((n + 1).factorial : ℝ))
          ≤ 1 / (1 * (2 : ℝ) ^ n) :=
            div_le_div₀ zero_le_one hpow1 (by positivity)
              (mul_le_mul hn1 (hfac n) (by positivity) (by positivity))
        _ = (1 / 2 : ℝ) ^ n := by simp [one_div, inv_pow]
    have hnorm_sum : Summable (fun n : ℕ ↦
        ‖(-1 : ℝ) ^ n * (4 * a) ^ (n + 1) /
          (((n + 1 : ℕ) : ℝ) * ((n + 1).factorial : ℝ))‖) :=
      hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound
    calc |∑' n : ℕ, (-1 : ℝ) ^ n * (4 * a) ^ (n + 1) /
          (((n + 1 : ℕ) : ℝ) * ((n + 1).factorial : ℝ))|
        = ‖∑' n : ℕ, (-1 : ℝ) ^ n * (4 * a) ^ (n + 1) /
          (((n + 1 : ℕ) : ℝ) * ((n + 1).factorial : ℝ))‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' n : ℕ, ‖(-1 : ℝ) ^ n * (4 * a) ^ (n + 1) /
          (((n + 1 : ℕ) : ℝ) * ((n + 1).factorial : ℝ))‖ :=
          norm_tsum_le_tsum_norm hnorm_sum
      _ ≤ ∑' n : ℕ, (1 / 2 : ℝ) ^ n :=
          hnorm_sum.tsum_le_tsum hbound hgeom
      _ = 2 := hgeom_sum
  have htri1 := abs_add_le (-Real.eulerMascheroniConstant - Real.log 4)
    (∑' n : ℕ, (-1 : ℝ) ^ n * (4 * a) ^ (n + 1) /
      (((n + 1 : ℕ) : ℝ) * ((n + 1).factorial : ℝ)))
  have htri2 := abs_sub (-Real.eulerMascheroniConstant) (Real.log 4)
  rw [abs_neg] at htri2
  linarith

/-- Uniform $O(1)$ remainder bound for the $1/f$-noise logarithmic scaling (Eq. `L130`):
for every $N > 0$ and every $0 < |\tau| \le \frac{1}{4}$,
$$\left| N \cdot g_\ell(\tau) - \frac{2}{\pi} \ln \frac{1}{|\tau|} \right| \le 18.$$ -/
theorem abs_mul_radiusCovariance_sub_log_le {N τ : ℝ} (hN : 0 < N) (hτ0 : τ ≠ 0)
    (hτ1 : |τ| ≤ 1 / 4) :
    |N * radiusCovariance N τ - (2 / Real.pi) * Real.log (1 / |τ|)| ≤ 18 := by
  have ha0 : 0 < |τ| := abs_pos.mpr hτ0
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  obtain ⟨hdiff_lo, hdiff_hi⟩ := radiusCovariance_sub_integralApprox_bounds hN hτ0
  have hN_diff : |N * radiusCovariance N τ - N * radiusIntegralApprox N τ| ≤ 7 := by
    rw [← mul_sub, abs_mul, abs_of_pos hN, abs_of_pos hdiff_lo]
    calc N * (radiusCovariance N τ - radiusIntegralApprox N τ)
        ≤ N * (20 / (Real.pi * N)) := mul_le_mul_of_nonneg_left hdiff_hi hN.le
      _ = 20 / Real.pi := by field_simp [hN.ne', hpi_pos.ne']
      _ ≤ 7 := by rw [div_le_iff₀ hpi_pos]; linarith
  have hN_int : N * radiusIntegralApprox N τ =
      (2 / Real.pi) * (Real.exp |τ| * Real.expIntegralE1 (4 * |τ|)) := by
    rw [radiusIntegralApprox_def, upperIncompleteGamma_zero_eq_expIntegralE1 (by positivity)]
    field_simp [hN.ne', hpi_pos.ne']
  have he1_bound := abs_expIntegralE1_sub_log_inv_le ha0 hτ1
  have he1_pos : 0 < Real.expIntegralE1 (4 * |τ|) :=
    Real.expIntegralE1_pos (by positivity)
  have he1_le : Real.expIntegralE1 (4 * |τ|) ≤ Real.log (1 / |τ|) + 6 := by
    linarith [(abs_le.mp he1_bound).2]
  have hexp_sub : 0 ≤ Real.exp |τ| - 1 ∧ Real.exp |τ| - 1 ≤ 2 * |τ| := by
    refine ⟨sub_nonneg.mpr (Real.one_le_exp ha0.le), ?_⟩
    have h1 : 1 - |τ| ≤ Real.exp (-|τ|) := by linarith [Real.add_one_le_exp (-|τ|)]
    have h1ma : 0 < 1 - |τ| := by linarith
    have hinv : Real.exp |τ| ≤ 1 / (1 - |τ|) := by
      rw [le_div_iff₀ h1ma]
      calc Real.exp |τ| * (1 - |τ|) ≤ Real.exp |τ| * Real.exp (-|τ|) :=
            mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hfrac : 1 / (1 - |τ|) ≤ 1 + 2 * |τ| := by
      rw [div_le_iff₀ h1ma]
      nlinarith
    linarith
  have halog : |τ| * Real.log (1 / |τ|) ≤ 1 := by
    have hlog_le := Real.log_le_sub_one_of_pos (one_div_pos.mpr ha0)
    calc |τ| * Real.log (1 / |τ|)
        ≤ |τ| * (1 / |τ| - 1) := mul_le_mul_of_nonneg_left hlog_le ha0.le
      _ = 1 - |τ| := by field_simp [ha0.ne']
      _ ≤ 1 := by linarith
  have hexp_term : |(Real.exp |τ| - 1) * Real.expIntegralE1 (4 * |τ|)| ≤ 5 := by
    rw [abs_of_nonneg (mul_nonneg hexp_sub.1 he1_pos.le)]
    calc (Real.exp |τ| - 1) * Real.expIntegralE1 (4 * |τ|)
        ≤ (2 * |τ|) * (Real.log (1 / |τ|) + 6) :=
          mul_le_mul hexp_sub.2 he1_le he1_pos.le (by positivity)
      _ = 2 * (|τ| * Real.log (1 / |τ|)) + 12 * |τ| := by ring
      _ ≤ 2 * 1 + 12 * (1 / 4) := by linarith
      _ = 5 := by norm_num
  have hlog_err : |N * radiusIntegralApprox N τ - (2 / Real.pi) * Real.log (1 / |τ|)| ≤ 8 := by
    rw [hN_int, ← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < 2 / Real.pi)]
    have hsplit : Real.exp |τ| * Real.expIntegralE1 (4 * |τ|) - Real.log (1 / |τ|) =
        (Real.exp |τ| - 1) * Real.expIntegralE1 (4 * |τ|) +
          (Real.expIntegralE1 (4 * |τ|) - Real.log (1 / |τ|)) := by ring
    have htri := abs_add_le ((Real.exp |τ| - 1) * Real.expIntegralE1 (4 * |τ|))
      (Real.expIntegralE1 (4 * |τ|) - Real.log (1 / |τ|))
    rw [hsplit]
    have h2pi : (2 / Real.pi) ≤ 2 / 3 := div_le_div_of_nonneg_left zero_le_two (by norm_num) hpi.le
    calc (2 / Real.pi) * |(Real.exp |τ| - 1) * Real.expIntegralE1 (4 * |τ|) +
          (Real.expIntegralE1 (4 * |τ|) - Real.log (1 / |τ|))|
        ≤ (2 / 3) * (5 + 6) := mul_le_mul h2pi (by linarith) (abs_nonneg _) (by positivity)
      _ ≤ 8 := by norm_num
  have htri_tot := abs_add_le (N * radiusCovariance N τ - N * radiusIntegralApprox N τ)
    (N * radiusIntegralApprox N τ - (2 / Real.pi) * Real.log (1 / |τ|))
  have hsub_tot : N * radiusCovariance N τ - (2 / Real.pi) * Real.log (1 / |τ|) =
      (N * radiusCovariance N τ - N * radiusIntegralApprox N τ) +
        (N * radiusIntegralApprox N τ - (2 / Real.pi) * Real.log (1 / |τ|)) := by ring
  rw [hsub_tot]
  linarith

/-- Small-$|\tau|$ $1/f$-noise logarithmic scaling $g_\ell(\tau) \simeq \frac{2}{\pi N}
\ln \frac{1}{|\tau|}$ as $\tau \to 0$ ($\tau \ne 0$) (Eq. `L130`). -/
theorem radiusCovariance_isEquivalent_log {N : ℝ} (hN : 0 < N) :
    Tendsto (fun τ : ℝ ↦ radiusCovariance N τ / radiusLogAsymptotic N τ)
      (𝓝[≠] 0) (nhds 1) := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have habs_nhds : Tendsto (fun τ : ℝ ↦ |τ|) (𝓝[≠] 0) (𝓝[>] 0) :=
    tendsto_abs_nhdsNE_zero
  have hinv_top : Tendsto (fun τ : ℝ ↦ 1 / |τ|) (𝓝[≠] 0) atTop := by
    simp only [one_div]
    exact tendsto_inv_nhdsGT_zero.comp habs_nhds
  have hlog_top : Tendsto (fun τ : ℝ ↦ Real.log (1 / |τ|)) (𝓝[≠] 0) atTop :=
    Real.tendsto_log_atTop.comp hinv_top
  have hinv_log0 : Tendsto (fun τ : ℝ ↦ 18 / ((2 / Real.pi) * Real.log (1 / |τ|)))
      (𝓝[≠] 0) (nhds 0) := by
    simpa using (tendsto_const_nhds (x := (18 : ℝ))).div_atTop
      (hlog_top.const_mul_atTop (by positivity : 0 < 2 / Real.pi))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hinv_log0
  have hev_small : ∀ᶠ τ : ℝ in 𝓝[≠] 0, |τ| < 1 / 4 :=
    habs_nhds.eventually (nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))
  filter_upwards [self_mem_nhdsWithin, hev_small] with τ (hτ0 : τ ≠ 0) (hτ1 : |τ| < 1 / 4)
  have ha0 : 0 < |τ| := abs_pos.mpr hτ0
  have hone_lt : 1 < 1 / |τ| := (one_lt_div ha0).mpr (by linarith)
  have hlog_pos : 0 < Real.log (1 / |τ|) := Real.log_pos hone_lt
  have hden_pos : 0 < (2 / Real.pi) * Real.log (1 / |τ|) := by positivity
  rw [Real.norm_eq_abs, radiusLogAsymptotic_def]
  have hquot : radiusCovariance N τ / ((2 / (Real.pi * N)) * Real.log (1 / |τ|)) - 1 =
      (N * radiusCovariance N τ - (2 / Real.pi) * Real.log (1 / |τ|)) /
        ((2 / Real.pi) * Real.log (1 / |τ|)) := by
    field_simp [hN.ne', hpi_pos.ne', hlog_pos.ne']
  rw [hquot, abs_div, abs_of_pos hden_pos]
  exact div_le_div_of_nonneg_right (abs_mul_radiusCovariance_sub_log_le hN hτ0 hτ1.le)
    hden_pos.le

/-- Microscopic-cutoff swarm-radius variance $\mathrm{var}\,\ell(t) \simeq g_\ell(1 / N)$
obtained by evaluating the linearized covariance at the microscopic time scale $\tau = 1 / N$
(line 421, Eq. `L140`). -/
@[expose] noncomputable def radiusVarianceCutoff (N : ℝ) : ℝ :=
  radiusCovariance N (1 / N)

/-- Definitional formula for `radiusVarianceCutoff`. -/
lemma radiusVarianceCutoff_def (N : ℝ) :
    radiusVarianceCutoff N = radiusCovariance N (1 / N) := rfl

/-- Exact evaluation of the Eq. `L130` logarithmic formula at the microscopic cutoff
$\tau = 1 / N$ for $N > 0$ (Eq. `L140`):
$g_{\ell,\mathrm{log}}(1 / N) = \frac{2}{\pi} \frac{\ln N}{N}$. -/
theorem radiusLogAsymptotic_cutoff {N : ℝ} (hN : 0 < N) :
    radiusLogAsymptotic N (1 / N) = (2 / Real.pi) * (Real.log N / N) := by
  rw [radiusLogAsymptotic_def, abs_of_pos (one_div_pos.mpr hN), one_div_one_div]
  ring

/-- Asymptotic scaling of the Eq. `L130` cutoff formula as $N \to +\infty$ (Eq. `L140`). -/
theorem tendsto_radiusLogAsymptotic_cutoff :
    Tendsto (fun N : ℝ ↦ (N / Real.log N) * radiusLogAsymptotic N (1 / N))
      atTop (nhds (2 / Real.pi)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with N (hN1 : 1 < N)
  have hN : 0 < N := zero_lt_one.trans hN1
  have hlog : Real.log N ≠ 0 := (Real.log_pos hN1).ne'
  rw [radiusLogAsymptotic_cutoff hN]
  field_simp [hN.ne', hlog]

/-- Anomalous $(2 / \pi) (\ln N) / N$ scaling of the linearized swarm-radius variance under
the microscopic cutoff $\tau = 1 / N$ as $N \to +\infty$ (Eq. `L140`):
$$\lim_{N \to +\infty} \frac{N}{\ln N} g_\ell(1 / N) = \frac{2}{\pi}.$$ -/
theorem tendsto_radiusVarianceCutoff :
    Tendsto (fun N : ℝ ↦ (N / Real.log N) * radiusVarianceCutoff N)
      atTop (nhds (2 / Real.pi)) := by
  have hlog0 : Tendsto (fun N : ℝ ↦ 18 / Real.log N) atTop (nhds 0) :=
    (tendsto_const_nhds (x := (18 : ℝ))).div_atTop Real.tendsto_log_atTop
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlog0
  filter_upwards [eventually_ge_atTop (4 : ℝ)] with N (hN4 : 4 ≤ N)
  have hN : 0 < N := by linarith
  have hlog_pos : 0 < Real.log N := Real.log_pos (by linarith)
  have htau0 : (1 / N : ℝ) ≠ 0 := one_div_ne_zero hN.ne'
  have htau1 : |(1 / N : ℝ)| ≤ 1 / 4 := by
    rw [abs_of_pos (one_div_pos.mpr hN)]
    exact one_div_le_one_div_of_le (by norm_num) hN4
  have habs := abs_mul_radiusCovariance_sub_log_le hN htau0 htau1
  rw [abs_of_pos (one_div_pos.mpr hN), one_div_one_div] at habs
  have hrew : (N / Real.log N) * radiusCovariance N (1 / N) - 2 / Real.pi =
      (N * radiusCovariance N (1 / N) - (2 / Real.pi) * Real.log N) / Real.log N := by
    field_simp [hN.ne', hlog_pos.ne']
  rw [Real.norm_eq_abs, radiusVarianceCutoff_def, hrew, abs_div, abs_of_pos hlog_pos]
  exact div_le_div_of_nonneg_right habs hlog_pos.le

end Papers.arxiv_2106_11619
