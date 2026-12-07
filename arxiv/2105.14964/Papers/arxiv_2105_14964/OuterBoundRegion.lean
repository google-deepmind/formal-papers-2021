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

public import Papers.arxiv_2105_14964.ChannelModel
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Outer Bound Rate Formulas, Rate Region, and Section IV Comparisons

This module formalizes the single-user and sum-rate outer bound expressions $U_1$, $U_2$, and
$U_{\mathrm{sum}}$ (Equations (7)–(9)), the closed convex rate region
$\mathcal{R}_{\mathrm{OB}}$, the sharper circular-Gaussian sum-rate bound
$U_{\mathrm{sum}}^{\mathrm{sharp}}$, the algebraic redundancy $U_1 + U_2 \le U_{\mathrm{sum}}$
for $P_1, P_2 \ge 0$, and the analytical Section IV comparisons with the Yousefi–Kramer linear
AWGN upper bound and the memoryless interference-as-noise (IAN) rate under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2105_14964.quadGainFactor2`, `Papers.arxiv_2105_14964.quadGainFactor4`:
  quadratic power amplification factors with coefficients $2$ and $4$ on $|g|^2 P^2$.
* `Papers.arxiv_2105_14964.outerBoundU1`, `Papers.arxiv_2105_14964.outerBoundU2`,
  `Papers.arxiv_2105_14964.outerBoundUSum`,
  `Papers.arxiv_2105_14964.outerBoundUSum_eq_quadGainFactor4`,
  `Papers.arxiv_2105_14964.outerBoundRegion`,
  `Papers.arxiv_2105_14964.nonnegOuterBoundRegion`: Theorem 1 rate formulas and region.
* `Papers.arxiv_2105_14964.sharperSumBound`,
  `Papers.arxiv_2105_14964.sharperSumBound_eq_quadGainFactor2`,
  `Papers.arxiv_2105_14964.sharperSumBound_lt_outerBoundUSum`,
  `Papers.arxiv_2105_14964.outerBoundU1_add_outerBoundU2_le_outerBoundUSum`,
  `Papers.arxiv_2105_14964.outerBoundU1_add_outerBoundU2_lt_outerBoundUSum`: sharper
  circular-Gaussian sum-rate formula retaining coefficient $2$ and redundancy of Equation (9).
* `Papers.arxiv_2105_14964.linearAwgnBound`,
  `Papers.arxiv_2105_14964.interferenceAsNoiseRate`,
  `Papers.arxiv_2105_14964.linearAwgnBound_le_outerBoundU1_iff`,
  `Papers.arxiv_2105_14964.tendsto_outerBoundU1_symmetric_atTop`,
  `Papers.arxiv_2105_14964.tendsto_interferenceAsNoiseRate_symmetric_zero`,
  `Papers.arxiv_2105_14964.dominantFaceMidpoint`, `Papers.arxiv_2105_14964.pentagonRegion`,
  `Papers.arxiv_2105_14964.linearBoxRegion`, `Papers.arxiv_2105_14964.excludedRedTriangle`,
  `Papers.arxiv_2105_14964.excludedGrayRegion`: Section IV analytical rate-region geometry.

## Source correspondence

* Section III, Theorem 1, Equations (7)–(9) and Appendix A line 300:
  `quadGainFactor2`, `quadGainFactor4`, `outerBoundU1`, `outerBoundU2`, `outerBoundUSum`,
  `outerBoundUSum_eq_quadGainFactor4`, `outerBoundRegion`, `nonnegOuterBoundRegion`.
* Section IV, Figures 2–3 (`\label{fig:OBsnr}`, lines 185–195):
  `linearAwgnBound`, `interferenceAsNoiseRate`, `tendsto_outerBoundU1_symmetric_atTop`,
  `tendsto_interferenceAsNoiseRate_symmetric_zero`, `dominantFaceMidpoint`, `pentagonRegion`,
  `linearBoxRegion`, `excludedRedTriangle`, `excludedGrayRegion`.

## Formalization Notes

* The formula $U_{\mathrm{sum}}$ (Equation (9)) uses coefficient $4$ via `quadGainFactor4`,
  which is strictly larger than the circular-Gaussian sum-rate formula `sharperSumBound`
  (`sharperSumBound_lt_outerBoundUSum`). Furthermore, by AM-GM on $2^{U_1}$ and $2^{U_2}$,
  $U_1 + U_2 < U_{\mathrm{sum}}$ holds strictly for every nonlinear channel with $P_1, P_2 > 0$
  and $\sigma \ne 0$ (`outerBoundU1_add_outerBoundU2_lt_outerBoundUSum`), so Equation (9) is
  algebraically redundant on the first quadrant (`nonnegOuterBoundRegion_eq_linearBoxRegion`).
* As formally disproved in `Papers.arxiv_2105_14964.Theorem1Refutation`, the operational
  capacity region `capacityRegion` of channel (5)–(6) is not contained in `outerBoundRegion` in
  general.
-/

public section

namespace Papers.arxiv_2105_14964

open Filter Topology
open scoped Real

noncomputable section

/-! ### Quadratic Gain Factors and Equations (7)–(9) -/

/-- Effective quadratic power amplification factor $1 + 2 g^R P + 2 |g|^2 P^2$ appearing in the
single-user formulas $U_1$ and $U_2$ under a fourth-moment ratio $\mathbb{E}[|W|^4] = 2 P^2$. -/
def quadGainFactor2 (g : ℂ) (P : ℝ) : ℝ :=
  1 + 2 * g.re * P + 2 * ‖g‖ ^ 2 * P ^ 2

/-- Definitional unfolding of `quadGainFactor2`. -/
theorem quadGainFactor2_def (g : ℂ) (P : ℝ) :
    quadGainFactor2 g P = 1 + 2 * g.re * P + 2 * ‖g‖ ^ 2 * P ^ 2 := by rfl

/-- Effective quadratic power amplification factor $1 + 2 g^R P + 4 |g|^2 P^2$ appearing in the
4D sum-rate covariance trace expression in Appendix A. -/
def quadGainFactor4 (g : ℂ) (P : ℝ) : ℝ :=
  1 + 2 * g.re * P + 4 * ‖g‖ ^ 2 * P ^ 2

/-- Definitional unfolding of `quadGainFactor4`. -/
theorem quadGainFactor4_def (g : ℂ) (P : ℝ) :
    quadGainFactor4 g P = 1 + 2 * g.re * P + 4 * ‖g‖ ^ 2 * P ^ 2 := by rfl

/-- At zero XPM coupling $g = 0$, `quadGainFactor2` equals $1$. -/
@[simp, grind =]
theorem quadGainFactor2_zero_left (P : ℝ) : quadGainFactor2 0 P = 1 := by simp [quadGainFactor2]

/-- At zero interfering power $P = 0$, `quadGainFactor2` equals $1$. -/
@[simp, grind =]
theorem quadGainFactor2_zero_right (g : ℂ) : quadGainFactor2 g 0 = 1 := by simp [quadGainFactor2]

/-- At zero XPM coupling $g = 0$, `quadGainFactor4` equals $1$. -/
@[simp, grind =]
theorem quadGainFactor4_zero_left (P : ℝ) : quadGainFactor4 0 P = 1 := by simp [quadGainFactor4]

/-- At zero interfering power $P = 0$, `quadGainFactor4` equals $1$. -/
@[simp, grind =]
theorem quadGainFactor4_zero_right (g : ℂ) : quadGainFactor4 g 0 = 1 := by simp [quadGainFactor4]

/-- Completing-the-square identity for `quadGainFactor2`. -/
theorem quadGainFactor2_eq_half_add_sq (g : ℂ) (P : ℝ) :
    quadGainFactor2 g P =
      (1 : ℝ) / 2 + 2 * (g.re * P + 1 / 2) ^ 2 + 2 * (g.im * P) ^ 2 := by
  unfold quadGainFactor2
  have hg : ‖g‖ ^ 2 = g.re ^ 2 + g.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [hg]; ring

/-- Universal positive lower bound $1/2 \le \mathrm{quadGainFactor2}\, g\, P$. -/
theorem half_le_quadGainFactor2 (g : ℂ) (P : ℝ) : (1 : ℝ) / 2 ≤ quadGainFactor2 g P := by
  rw [quadGainFactor2_eq_half_add_sq]
  have h1 : 0 ≤ 2 * (g.re * P + 1 / 2) ^ 2 := by positivity
  have h2 : 0 ≤ 2 * (g.im * P) ^ 2 := by positivity
  linarith

/-- `quadGainFactor2 g P` is strictly positive for all $g \in \mathbb{C}$ and $P \in \mathbb{R}$. -/
theorem quadGainFactor2_pos (g : ℂ) (P : ℝ) : 0 < quadGainFactor2 g P :=
  lt_of_lt_of_le (by norm_num) (half_le_quadGainFactor2 g P)

/-- `quadGainFactor2 g P` is nonnegative for all $g \in \mathbb{C}$ and $P \in \mathbb{R}$. -/
theorem quadGainFactor2_nonneg (g : ℂ) (P : ℝ) : 0 ≤ quadGainFactor2 g P :=
  le_of_lt (quadGainFactor2_pos g P)

/-- Completing-the-square identity for `quadGainFactor4`. -/
theorem quadGainFactor4_eq_three_fourths_add_sq (g : ℂ) (P : ℝ) :
    quadGainFactor4 g P =
      (3 : ℝ) / 4 + (2 * g.re * P + 1 / 2) ^ 2 + 4 * (g.im * P) ^ 2 := by
  unfold quadGainFactor4
  have hg : ‖g‖ ^ 2 = g.re ^ 2 + g.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [hg]; ring

/-- Universal positive lower bound $3/4 \le \mathrm{quadGainFactor4}\, g\, P$. -/
theorem three_fourths_le_quadGainFactor4 (g : ℂ) (P : ℝ) :
    (3 : ℝ) / 4 ≤ quadGainFactor4 g P := by
  rw [quadGainFactor4_eq_three_fourths_add_sq]
  have h1 : 0 ≤ (2 * g.re * P + 1 / 2) ^ 2 := by positivity
  have h2 : 0 ≤ 4 * (g.im * P) ^ 2 := by positivity
  linarith

/-- `quadGainFactor4 g P` is strictly positive for all $g \in \mathbb{C}$ and $P \in \mathbb{R}$. -/
theorem quadGainFactor4_pos (g : ℂ) (P : ℝ) : 0 < quadGainFactor4 g P :=
  lt_of_lt_of_le (by norm_num) (three_fourths_le_quadGainFactor4 g P)

/-- `quadGainFactor4 g P` is nonnegative for all $g \in \mathbb{C}$ and $P \in \mathbb{R}$. -/
theorem quadGainFactor4_nonneg (g : ℂ) (P : ℝ) : 0 ≤ quadGainFactor4 g P :=
  le_of_lt (quadGainFactor4_pos g P)

/-- Exact difference between `quadGainFactor4` and `quadGainFactor2`. -/
theorem quadGainFactor4_sub_quadGainFactor2 (g : ℂ) (P : ℝ) :
    quadGainFactor4 g P - quadGainFactor2 g P = 2 * ‖g‖ ^ 2 * P ^ 2 := by
  unfold quadGainFactor4 quadGainFactor2; ring

/-- `quadGainFactor2 g P` is bounded above by `quadGainFactor4 g P`. -/
theorem quadGainFactor2_le_quadGainFactor4 (g : ℂ) (P : ℝ) :
    quadGainFactor2 g P ≤ quadGainFactor4 g P := by
  have hdiff : 0 ≤ quadGainFactor4 g P - quadGainFactor2 g P := by
    rw [quadGainFactor4_sub_quadGainFactor2]; positivity
  linarith

/-- Individual rate expression $U_1$ (Equation (7), in bits per channel use) for user 1:
$U_1 \triangleq \log_2(1 + (1 + 2 g_{(x)}^R P_2 + 2 |g_{(x)}|^2 P_2^2) P_1 / (2 \sigma^2))$. -/
def outerBoundU1 (g_x : ℂ) (P₁ P₂ σ : ℝ) : ℝ :=
  Real.logb 2 (1 + quadGainFactor2 g_x P₂ * P₁ / (2 * σ ^ 2))

/-- Definitional unfolding of `outerBoundU1`. -/
theorem outerBoundU1_def (g_x : ℂ) (P₁ P₂ σ : ℝ) :
    outerBoundU1 g_x P₁ P₂ σ =
      Real.logb 2 (1 + quadGainFactor2 g_x P₂ * P₁ / (2 * σ ^ 2)) := by rfl

/-- Individual rate expression $U_2$ (Equation (8), in bits per channel use) for user 2:
$U_2 \triangleq \log_2(1 + (1 + 2 g_{(w)}^R P_1 + 2 |g_{(w)}|^2 P_1^2) P_2 / (2 \sigma^2))$. -/
def outerBoundU2 (g_w : ℂ) (P₁ P₂ σ : ℝ) : ℝ :=
  Real.logb 2 (1 + quadGainFactor2 g_w P₁ * P₂ / (2 * σ ^ 2))

/-- Definitional unfolding of `outerBoundU2`. -/
theorem outerBoundU2_def (g_w : ℂ) (P₁ P₂ σ : ℝ) :
    outerBoundU2 g_w P₁ P₂ σ =
      Real.logb 2 (1 + quadGainFactor2 g_w P₁ * P₂ / (2 * σ ^ 2)) := by rfl

/-- Sum-rate expression $U_{\mathrm{sum}}$ (Equation (9), in bits per channel use):
$U_{\mathrm{sum}} \triangleq 2 \log_2((2^{U_1} + 2^{U_2}) / 2 + (|g_{(x)}|^2 P_2^2 P_1 +
|g_{(w)}|^2 P_1^2 P_2) / (2 \sigma^2))$. -/
def outerBoundUSum (g_x g_w : ℂ) (P₁ P₂ σ : ℝ) : ℝ :=
  2 * Real.logb 2
    ((2 ^ outerBoundU1 g_x P₁ P₂ σ + 2 ^ outerBoundU2 g_w P₁ P₂ σ) / 2 +
      (‖g_x‖ ^ 2 * P₂ ^ 2 * P₁ + ‖g_w‖ ^ 2 * P₁ ^ 2 * P₂) / (2 * σ ^ 2))

/-- Definitional unfolding of `outerBoundUSum`. -/
theorem outerBoundUSum_def (g_x g_w : ℂ) (P₁ P₂ σ : ℝ) :
    outerBoundUSum g_x g_w P₁ P₂ σ =
      2 * Real.logb 2
        ((2 ^ outerBoundU1 g_x P₁ P₂ σ + 2 ^ outerBoundU2 g_w P₁ P₂ σ) / 2 +
          (‖g_x‖ ^ 2 * P₂ ^ 2 * P₁ + ‖g_w‖ ^ 2 * P₁ ^ 2 * P₂) / (2 * σ ^ 2)) := by rfl

/-- User-swap symmetry between $U_2$ and $U_1$. -/
theorem outerBoundU2_eq_outerBoundU1 (g_w : ℂ) (P₁ P₂ σ : ℝ) :
    outerBoundU2 g_w P₁ P₂ σ = outerBoundU1 g_w P₂ P₁ σ := by rfl

/-- User-swap symmetry of $U_{\mathrm{sum}}$. -/
theorem outerBoundUSum_symm (g_x g_w : ℂ) (P₁ P₂ σ : ℝ) :
    outerBoundUSum g_x g_w P₁ P₂ σ = outerBoundUSum g_w g_x P₂ P₁ σ := by
  unfold outerBoundUSum
  rw [outerBoundU2_eq_outerBoundU1 g_w P₁ P₂ σ, outerBoundU2_eq_outerBoundU1 g_x P₂ P₁ σ]
  congr 2; ring

/-- When $g_{(x)} = 0$, $U_1$ reduces to the linear AWGN bound $\log_2(1 + P_1 / (2 \sigma^2))$. -/
@[simp, grind =]
theorem outerBoundU1_zero_gain (P₁ P₂ σ : ℝ) :
    outerBoundU1 0 P₁ P₂ σ = Real.logb 2 (1 + P₁ / (2 * σ ^ 2)) := by simp [outerBoundU1]

/-- When $g_{(w)} = 0$, $U_2$ reduces to the linear AWGN bound $\log_2(1 + P_2 / (2 \sigma^2))$. -/
@[simp, grind =]
theorem outerBoundU2_zero_gain (P₁ P₂ σ : ℝ) :
    outerBoundU2 0 P₁ P₂ σ = Real.logb 2 (1 + P₂ / (2 * σ ^ 2)) := by simp [outerBoundU2]

/-- At zero user-1 transmit power $P_1 = 0$, $U_1$ vanishes. -/
@[simp, grind =]
theorem outerBoundU1_zero_power (g_x : ℂ) (P₂ σ : ℝ) : outerBoundU1 g_x 0 P₂ σ = 0 := by
  simp [outerBoundU1]

/-- At zero user-2 transmit power $P_2 = 0$, $U_2$ vanishes. -/
@[simp, grind =]
theorem outerBoundU2_zero_power (g_w : ℂ) (P₁ σ : ℝ) : outerBoundU2 g_w P₁ 0 σ = 0 := by
  simp [outerBoundU2]

/-- For $P_1 \ge 0$, exponentiating $U_1$ base $2$ recovers
$2^{U_1} = 1 + (1 + 2 g_{(x)}^R P_2 + 2 |g_{(x)}|^2 P_2^2) P_1 / (2 \sigma^2)$. -/
theorem rpow_two_outerBoundU1 {g_x : ℂ} {P₁ P₂ σ : ℝ} (hP₁ : 0 ≤ P₁) :
    (2 : ℝ) ^ outerBoundU1 g_x P₁ P₂ σ =
      1 + quadGainFactor2 g_x P₂ * P₁ / (2 * σ ^ 2) := by
  unfold outerBoundU1
  have hq : 0 ≤ quadGainFactor2 g_x P₂ * P₁ / (2 * σ ^ 2) := by
    have := quadGainFactor2_nonneg g_x P₂; positivity
  exact Real.rpow_logb two_pos (by norm_num) (by linarith)

/-- For $P_2 \ge 0$, exponentiating $U_2$ base $2$ recovers
$2^{U_2} = 1 + (1 + 2 g_{(w)}^R P_1 + 2 |g_{(w)}|^2 P_1^2) P_2 / (2 \sigma^2)$. -/
theorem rpow_two_outerBoundU2 {g_w : ℂ} {P₁ P₂ σ : ℝ} (hP₂ : 0 ≤ P₂) :
    (2 : ℝ) ^ outerBoundU2 g_w P₁ P₂ σ =
      1 + quadGainFactor2 g_w P₁ * P₂ / (2 * σ ^ 2) :=
  rpow_two_outerBoundU1 hP₂

/-- Nonnegativity of $U_1$ for $P_1 \ge 0$. -/
theorem outerBoundU1_nonneg {g_x : ℂ} {P₁ P₂ σ : ℝ} (hP₁ : 0 ≤ P₁) :
    0 ≤ outerBoundU1 g_x P₁ P₂ σ := by
  unfold outerBoundU1
  have hq : 0 ≤ quadGainFactor2 g_x P₂ * P₁ / (2 * σ ^ 2) := by
    have := quadGainFactor2_nonneg g_x P₂; positivity
  exact Real.logb_nonneg (by norm_num) (by linarith)

/-- Nonnegativity of $U_2$ for $P_2 \ge 0$. -/
theorem outerBoundU2_nonneg {g_w : ℂ} {P₁ P₂ σ : ℝ} (hP₂ : 0 ≤ P₂) :
    0 ≤ outerBoundU2 g_w P₁ P₂ σ :=
  outerBoundU1_nonneg hP₂

/-- Nonnegativity of $U_{\mathrm{sum}}$ for $P_1, P_2 \ge 0$. -/
theorem outerBoundUSum_nonneg {g_x g_w : ℂ} {P₁ P₂ σ : ℝ}
    (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) :
    0 ≤ outerBoundUSum g_x g_w P₁ P₂ σ := by
  unfold outerBoundUSum
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ outerBoundU1 g_x P₁ P₂ σ := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num) (outerBoundU1_nonneg hP₁)
  have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ outerBoundU2 g_w P₁ P₂ σ := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num) (outerBoundU2_nonneg hP₂)
  have hextra : 0 ≤ (‖g_x‖ ^ 2 * P₂ ^ 2 * P₁ + ‖g_w‖ ^ 2 * P₁ ^ 2 * P₂) / (2 * σ ^ 2) := by
    positivity
  have hlog : 0 ≤ Real.logb 2
      ((2 ^ outerBoundU1 g_x P₁ P₂ σ + 2 ^ outerBoundU2 g_w P₁ P₂ σ) / 2 +
        (‖g_x‖ ^ 2 * P₂ ^ 2 * P₁ + ‖g_w‖ ^ 2 * P₁ ^ 2 * P₂) / (2 * σ ^ 2)) :=
    Real.logb_nonneg (by norm_num) (by linarith)
  linarith

/-- Equivalence between the 4D covariance trace formula with `quadGainFactor4` and Equation (9):
$U_{\mathrm{sum}} = 2 \log_2(1 + (\mathrm{quadGainFactor4}\, g_{(x)}\, P_2 \cdot P_1 +
\mathrm{quadGainFactor4}\, g_{(w)}\, P_1 \cdot P_2) / (4 \sigma^2))$. -/
theorem outerBoundUSum_eq_quadGainFactor4 {g_x g_w : ℂ} {P₁ P₂ σ : ℝ}
    (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) (hσ : σ ≠ 0) :
    outerBoundUSum g_x g_w P₁ P₂ σ =
      2 * Real.logb 2
        (1 + (quadGainFactor4 g_x P₂ * P₁ + quadGainFactor4 g_w P₁ * P₂) / (4 * σ ^ 2)) := by
  unfold outerBoundUSum
  rw [rpow_two_outerBoundU1 hP₁, rpow_two_outerBoundU2 hP₂]
  congr 2
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  unfold quadGainFactor2 quadGainFactor4
  field_simp [hσ2]
  ring

/-- Outer bound region $\mathcal{R}_{\mathrm{OB}}(g_{(x)}, g_{(w)}, P_1, P_2, \sigma) \subset
\mathbb{R}^2$ defined by Equations (7)–(9): $R_1 \le U_1$, $R_2 \le U_2$, and
$R_1 + R_2 \le U_{\mathrm{sum}}$. -/
def outerBoundRegion (g_x g_w : ℂ) (P₁ P₂ σ : ℝ) : Set (ℝ × ℝ) :=
  {R | R.1 ≤ outerBoundU1 g_x P₁ P₂ σ ∧
    R.2 ≤ outerBoundU2 g_w P₁ P₂ σ ∧
    R.1 + R.2 ≤ outerBoundUSum g_x g_w P₁ P₂ σ}

/-- Membership characterization for `outerBoundRegion`. -/
@[simp, grind =]
theorem mem_outerBoundRegion_iff (g_x g_w : ℂ) (P₁ P₂ σ : ℝ) (R : ℝ × ℝ) :
    R ∈ outerBoundRegion g_x g_w P₁ P₂ σ ↔
      R.1 ≤ outerBoundU1 g_x P₁ P₂ σ ∧
        R.2 ≤ outerBoundU2 g_w P₁ P₂ σ ∧
        R.1 + R.2 ≤ outerBoundUSum g_x g_w P₁ P₂ σ := by rfl

/-- First-quadrant outer bound region restricting `outerBoundRegion` to
$(R_1, R_2) \in \mathbb{R}_{\ge 0}^2$. -/
def nonnegOuterBoundRegion (g_x g_w : ℂ) (P₁ P₂ σ : ℝ) : Set (ℝ × ℝ) :=
  {R | 0 ≤ R.1 ∧ 0 ≤ R.2} ∩ outerBoundRegion g_x g_w P₁ P₂ σ

/-- Membership characterization for `nonnegOuterBoundRegion`. -/
@[simp, grind =]
theorem mem_nonnegOuterBoundRegion_iff (g_x g_w : ℂ) (P₁ P₂ σ : ℝ) (R : ℝ × ℝ) :
    R ∈ nonnegOuterBoundRegion g_x g_w P₁ P₂ σ ↔
      (0 ≤ R.1 ∧ 0 ≤ R.2) ∧
        R.1 ≤ outerBoundU1 g_x P₁ P₂ σ ∧
          R.2 ≤ outerBoundU2 g_w P₁ P₂ σ ∧
          R.1 + R.2 ≤ outerBoundUSum g_x g_w P₁ P₂ σ := by rfl

/-- `nonnegOuterBoundRegion` is a subset of `outerBoundRegion`. -/
theorem nonnegOuterBoundRegion_subset_outerBoundRegion (g_x g_w : ℂ) (P₁ P₂ σ : ℝ) :
    nonnegOuterBoundRegion g_x g_w P₁ P₂ σ ⊆ outerBoundRegion g_x g_w P₁ P₂ σ :=
  Set.inter_subset_right

/-- For $P_1, P_2 \ge 0$, $(0, 0) \in \mathcal{R}_{\mathrm{OB}}$. -/
theorem zero_mem_outerBoundRegion {g_x g_w : ℂ} {P₁ P₂ σ : ℝ}
    (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) :
    (0 : ℝ × ℝ) ∈ outerBoundRegion g_x g_w P₁ P₂ σ := by
  simp only [mem_outerBoundRegion_iff, Prod.fst_zero, Prod.snd_zero, add_zero]
  exact ⟨outerBoundU1_nonneg hP₁, outerBoundU2_nonneg hP₂, outerBoundUSum_nonneg hP₁ hP₂⟩

/-- For $P_1, P_2 \ge 0$, $(0, 0)$ belongs to `nonnegOuterBoundRegion`. -/
theorem zero_mem_nonnegOuterBoundRegion {g_x g_w : ℂ} {P₁ P₂ σ : ℝ}
    (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) :
    (0 : ℝ × ℝ) ∈ nonnegOuterBoundRegion g_x g_w P₁ P₂ σ :=
  ⟨⟨le_rfl, le_rfl⟩, zero_mem_outerBoundRegion hP₁ hP₂⟩

/-- `outerBoundRegion` is a closed subset of $\mathbb{R}^2$. -/
theorem isClosed_outerBoundRegion (g_x g_w : ℂ) (P₁ P₂ σ : ℝ) :
    IsClosed (outerBoundRegion g_x g_w P₁ P₂ σ) := by
  have h1 : IsClosed {R : ℝ × ℝ | R.1 ≤ outerBoundU1 g_x P₁ P₂ σ} :=
    isClosed_le continuous_fst continuous_const
  have h2 : IsClosed {R : ℝ × ℝ | R.2 ≤ outerBoundU2 g_w P₁ P₂ σ} :=
    isClosed_le continuous_snd continuous_const
  have h3 : IsClosed {R : ℝ × ℝ | R.1 + R.2 ≤ outerBoundUSum g_x g_w P₁ P₂ σ} :=
    isClosed_le (continuous_fst.add continuous_snd) continuous_const
  exact h1.inter (h2.inter h3)

/-- `outerBoundRegion` is a convex subset of $\mathbb{R}^2$. -/
theorem convex_outerBoundRegion (g_x g_w : ℂ) (P₁ P₂ σ : ℝ) :
    Convex ℝ (outerBoundRegion g_x g_w P₁ P₂ σ) := by
  intro x hx y hy a b ha hb hab
  simp only [mem_outerBoundRegion_iff] at hx hy ⊢
  rcases hx with ⟨hx1, hx2, hx3⟩
  rcases hy with ⟨hy1, hy2, hy3⟩
  refine ⟨?_, ?_, ?_⟩
  · calc
      (a • x + b • y).1 = a * x.1 + b * y.1 := by rfl
      _ ≤ a * outerBoundU1 g_x P₁ P₂ σ + b * outerBoundU1 g_x P₁ P₂ σ :=
        add_le_add (mul_le_mul_of_nonneg_left hx1 ha) (mul_le_mul_of_nonneg_left hy1 hb)
      _ = (a + b) * outerBoundU1 g_x P₁ P₂ σ := by ring
      _ = outerBoundU1 g_x P₁ P₂ σ := by rw [hab, one_mul]
  · calc
      (a • x + b • y).2 = a * x.2 + b * y.2 := by rfl
      _ ≤ a * outerBoundU2 g_w P₁ P₂ σ + b * outerBoundU2 g_w P₁ P₂ σ :=
        add_le_add (mul_le_mul_of_nonneg_left hx2 ha) (mul_le_mul_of_nonneg_left hy2 hb)
      _ = (a + b) * outerBoundU2 g_w P₁ P₂ σ := by ring
      _ = outerBoundU2 g_w P₁ P₂ σ := by rw [hab, one_mul]
  · calc
      (a • x + b • y).1 + (a • x + b • y).2 = a * (x.1 + x.2) + b * (y.1 + y.2) := by
        change (a * x.1 + b * y.1) + (a * x.2 + b * y.2) = _; ring
      _ ≤ a * outerBoundUSum g_x g_w P₁ P₂ σ + b * outerBoundUSum g_x g_w P₁ P₂ σ :=
        add_le_add (mul_le_mul_of_nonneg_left hx3 ha) (mul_le_mul_of_nonneg_left hy3 hb)
      _ = (a + b) * outerBoundUSum g_x g_w P₁ P₂ σ := by ring
      _ = outerBoundUSum g_x g_w P₁ P₂ σ := by rw [hab, one_mul]

/-- `nonnegOuterBoundRegion` is a closed subset of $\mathbb{R}^2$. -/
theorem isClosed_nonnegOuterBoundRegion (g_x g_w : ℂ) (P₁ P₂ σ : ℝ) :
    IsClosed (nonnegOuterBoundRegion g_x g_w P₁ P₂ σ) :=
  ((isClosed_le continuous_const continuous_fst).inter
    (isClosed_le continuous_const continuous_snd)).inter
    (isClosed_outerBoundRegion g_x g_w P₁ P₂ σ)

/-- `nonnegOuterBoundRegion` is a convex subset of $\mathbb{R}^2$. -/
theorem convex_nonnegOuterBoundRegion (g_x g_w : ℂ) (P₁ P₂ σ : ℝ) :
    Convex ℝ (nonnegOuterBoundRegion g_x g_w P₁ P₂ σ) := by
  refine Convex.inter ?_ (convex_outerBoundRegion g_x g_w P₁ P₂ σ)
  intro x hx y hy a b ha hb _
  rcases hx with ⟨hx1, hx2⟩
  rcases hy with ⟨hy1, hy2⟩
  exact ⟨by change 0 ≤ a * x.1 + b * y.1; positivity,
    by change 0 ≤ a * x.2 + b * y.2; positivity⟩

/-! ### Sharper Circular-Gaussian Sum-Rate Formula -/

/-- Sharper sum-rate formula $U_{\mathrm{sum}}^{\mathrm{sharp}} = 2 \log_2((2^{U_1} + 2^{U_2})/2)$
retaining the exact circular-Gaussian fourth-moment coefficient $2$ (`quadGainFactor2`) instead of
the relaxed coefficient $4$ (`quadGainFactor4`). -/
def sharperSumBound (g_x g_w : ℂ) (P₁ P₂ σ : ℝ) : ℝ :=
  2 * Real.logb 2 ((2 ^ outerBoundU1 g_x P₁ P₂ σ + 2 ^ outerBoundU2 g_w P₁ P₂ σ) / 2)

/-- Definitional unfolding of `sharperSumBound`. -/
theorem sharperSumBound_def (g_x g_w : ℂ) (P₁ P₂ σ : ℝ) :
    sharperSumBound g_x g_w P₁ P₂ σ =
      2 * Real.logb 2 ((2 ^ outerBoundU1 g_x P₁ P₂ σ + 2 ^ outerBoundU2 g_w P₁ P₂ σ) / 2) := by rfl

/-- Representation of `sharperSumBound` in terms of `quadGainFactor2`. -/
theorem sharperSumBound_eq_quadGainFactor2 {g_x g_w : ℂ} {P₁ P₂ σ : ℝ}
    (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) (hσ : σ ≠ 0) :
    sharperSumBound g_x g_w P₁ P₂ σ =
      2 * Real.logb 2
        (1 + (quadGainFactor2 g_x P₂ * P₁ + quadGainFactor2 g_w P₁ * P₂) / (4 * σ ^ 2)) := by
  unfold sharperSumBound
  rw [rpow_two_outerBoundU1 hP₁, rpow_two_outerBoundU2 hP₂]
  congr 2
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  field_simp [hσ2]
  ring

/-- `sharperSumBound` is always at most `outerBoundUSum` for $P_1, P_2 \ge 0$. -/
theorem sharperSumBound_le_outerBoundUSum {g_x g_w : ℂ} {P₁ P₂ σ : ℝ}
    (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) :
    sharperSumBound g_x g_w P₁ P₂ σ ≤ outerBoundUSum g_x g_w P₁ P₂ σ := by
  rw [sharperSumBound_def, outerBoundUSum_def]
  have h1 : (0 : ℝ) < (2 ^ outerBoundU1 g_x P₁ P₂ σ + 2 ^ outerBoundU2 g_w P₁ P₂ σ) / 2 := by
    positivity
  have hextra : 0 ≤ (‖g_x‖ ^ 2 * P₂ ^ 2 * P₁ + ‖g_w‖ ^ 2 * P₁ ^ 2 * P₂) / (2 * σ ^ 2) := by
    positivity
  exact mul_le_mul_of_nonneg_left
    (Real.logb_le_logb_of_le one_lt_two h1 (by linarith)) (by norm_num)

/-- Whenever $P_1, P_2 > 0$, $\sigma \ne 0$, and $g_{(x)} \ne 0 \vee g_{(w)} \ne 0$,
`sharperSumBound` is strictly smaller than `outerBoundUSum`. -/
theorem sharperSumBound_lt_outerBoundUSum {g_x g_w : ℂ} {P₁ P₂ σ : ℝ}
    (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) (hσ : σ ≠ 0) (hg : g_x ≠ 0 ∨ g_w ≠ 0) :
    sharperSumBound g_x g_w P₁ P₂ σ < outerBoundUSum g_x g_w P₁ P₂ σ := by
  rw [sharperSumBound_def, outerBoundUSum_def]
  have h1 : (0 : ℝ) < (2 ^ outerBoundU1 g_x P₁ P₂ σ + 2 ^ outerBoundU2 g_w P₁ P₂ σ) / 2 := by
    positivity
  have hnum_pos : 0 < ‖g_x‖ ^ 2 * P₂ ^ 2 * P₁ + ‖g_w‖ ^ 2 * P₁ ^ 2 * P₂ := by
    rcases hg with hgx | hgw
    · have hgx' : 0 < ‖g_x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hgx)
      have hterm1 : 0 < ‖g_x‖ ^ 2 * P₂ ^ 2 * P₁ := by positivity
      have hterm2 : 0 ≤ ‖g_w‖ ^ 2 * P₁ ^ 2 * P₂ := by positivity
      linarith
    · have hgw' : 0 < ‖g_w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hgw)
      have hterm1 : 0 ≤ ‖g_x‖ ^ 2 * P₂ ^ 2 * P₁ := by positivity
      have hterm2 : 0 < ‖g_w‖ ^ 2 * P₁ ^ 2 * P₂ := by positivity
      linarith
  have hσ2 : 0 < 2 * σ ^ 2 := by positivity
  have hextra : 0 < (‖g_x‖ ^ 2 * P₂ ^ 2 * P₁ + ‖g_w‖ ^ 2 * P₁ ^ 2 * P₂) / (2 * σ ^ 2) :=
    div_pos hnum_pos hσ2
  have hlog := Real.logb_lt_logb one_lt_two h1 (lt_add_of_pos_right _ hextra)
  linarith

/-- By AM-GM on $2^{U_1} > 0$ and $2^{U_2} > 0$, $U_1 + U_2 \le U_{\mathrm{sum}}^{\mathrm{sharp}}$
holds unconditionally. -/
theorem outerBoundU1_add_outerBoundU2_le_sharperSumBound
    (g_x g_w : ℂ) (P₁ P₂ σ : ℝ) :
    outerBoundU1 g_x P₁ P₂ σ + outerBoundU2 g_w P₁ P₂ σ ≤
      sharperSumBound g_x g_w P₁ P₂ σ := by
  rw [sharperSumBound_def]
  set u₁ := outerBoundU1 g_x P₁ P₂ σ
  set u₂ := outerBoundU2 g_w P₁ P₂ σ
  set a : ℝ := (2 : ℝ) ^ (u₁ / 2)
  set b : ℝ := (2 : ℝ) ^ (u₂ / 2)
  have ha2 : a ^ 2 = (2 : ℝ) ^ u₁ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1; norm_num
  have hb2 : b ^ 2 = (2 : ℝ) ^ u₂ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1; norm_num
  have hab : a * b = (2 : ℝ) ^ ((u₁ + u₂) / 2) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1; ring
  have hamgm : (2 : ℝ) ^ ((u₁ + u₂) / 2) ≤ ((2 : ℝ) ^ u₁ + (2 : ℝ) ^ u₂) / 2 := by
    rw [← hab, ← ha2, ← hb2]
    nlinarith [sq_nonneg (a - b)]
  have hlog := Real.logb_le_logb_of_le one_lt_two (by positivity) hamgm
  rw [Real.logb_rpow (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)] at hlog
  linarith

/-- For $P_1, P_2 \ge 0$, $U_1 + U_2 \le U_{\mathrm{sum}}$, so the sum-rate inequality (9) never
cuts off any point of the rectangle $(-\infty, U_1] \times (-\infty, U_2]$. -/
theorem outerBoundU1_add_outerBoundU2_le_outerBoundUSum {g_x g_w : ℂ} {P₁ P₂ σ : ℝ}
    (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) :
    outerBoundU1 g_x P₁ P₂ σ + outerBoundU2 g_w P₁ P₂ σ ≤
      outerBoundUSum g_x g_w P₁ P₂ σ :=
  (outerBoundU1_add_outerBoundU2_le_sharperSumBound g_x g_w P₁ P₂ σ).trans
    (sharperSumBound_le_outerBoundUSum hP₁ hP₂)

/-- On every non-degenerate nonlinear channel ($P_1, P_2 > 0$, $\sigma \ne 0$, and
$g_{(x)} \ne 0 \vee g_{(w)} \ne 0$), $U_1 + U_2 < U_{\mathrm{sum}}$ holds strictly. -/
theorem outerBoundU1_add_outerBoundU2_lt_outerBoundUSum {g_x g_w : ℂ} {P₁ P₂ σ : ℝ}
    (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) (hσ : σ ≠ 0) (hg : g_x ≠ 0 ∨ g_w ≠ 0) :
    outerBoundU1 g_x P₁ P₂ σ + outerBoundU2 g_w P₁ P₂ σ <
      outerBoundUSum g_x g_w P₁ P₂ σ :=
  (outerBoundU1_add_outerBoundU2_le_sharperSumBound g_x g_w P₁ P₂ σ).trans_lt
    (sharperSumBound_lt_outerBoundUSum hP₁ hP₂ hσ hg)

/-! ### Section IV: Linear AWGN Bound, Memoryless IAN Rate, and Pentagonal Geometry -/

/-- Yousefi–Kramer single-user linear AWGN capacity upper bound
$C_{\mathrm{lin}}(P_1, \sigma) = \log_2(1 + P_1 / (2 \sigma^2))$. -/
def linearAwgnBound (P₁ σ : ℝ) : ℝ :=
  Real.logb 2 (1 + P₁ / (2 * σ ^ 2))

/-- Definitional unfolding of `linearAwgnBound`. -/
theorem linearAwgnBound_def (P₁ σ : ℝ) :
    linearAwgnBound P₁ σ = Real.logb 2 (1 + P₁ / (2 * σ ^ 2)) := by rfl

/-- For nonnegative transmit power $P_1 \ge 0$, `linearAwgnBound P₁ σ` is nonnegative. -/
theorem linearAwgnBound_nonneg {P₁ σ : ℝ} (hP₁ : 0 ≤ P₁) :
    0 ≤ linearAwgnBound P₁ σ :=
  Real.logb_nonneg one_lt_two (le_add_of_nonneg_right (by positivity))

/-- Exact characterization of when `linearAwgnBound P₁ σ ≤ outerBoundU1 g_x P₁ P₂ σ` for
$P_1, P_2 > 0$ and $\sigma \ne 0$: the inequality holds iff $g_{(x)}^R + |g_{(x)}|^2 P_2 \ge 0$. -/
theorem linearAwgnBound_le_outerBoundU1_iff {g_x : ℂ} {P₁ P₂ σ : ℝ}
    (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) (hσ : σ ≠ 0) :
    linearAwgnBound P₁ σ ≤ outerBoundU1 g_x P₁ P₂ σ ↔ 0 ≤ g_x.re + ‖g_x‖ ^ 2 * P₂ := by
  rw [linearAwgnBound_def, outerBoundU1_def]
  unfold Real.logb
  have hσ2 : 0 < 2 * σ ^ 2 := by positivity
  have h1 : 0 < 1 + P₁ / (2 * σ ^ 2) := by positivity
  have h2 : 0 < 1 + quadGainFactor2 g_x P₂ * P₁ / (2 * σ ^ 2) := by
    have := quadGainFactor2_pos g_x P₂; positivity
  rw [div_le_div_iff_of_pos_right (Real.log_pos one_lt_two), Real.log_le_log_iff h1 h2,
    add_le_add_iff_left, div_le_div_iff_of_pos_right hσ2]
  have hdiff :
      quadGainFactor2 g_x P₂ * P₁ - P₁ = (2 * P₁ * P₂) * (g_x.re + ‖g_x‖ ^ 2 * P₂) := by
    rw [quadGainFactor2_def]; ring
  have h2P : 0 < 2 * P₁ * P₂ := by positivity
  constructor
  · intro h
    exact nonneg_of_mul_nonneg_right (by linarith) h2P
  · intro h
    have h0 : 0 ≤ (2 * P₁ * P₂) * (g_x.re + ‖g_x‖ ^ 2 * P₂) := mul_nonneg (le_of_lt h2P) h
    linarith

/-- Memoryless-XPM Gaussian interference-as-noise (IAN) rate expression
$\log_2(1 + P_1 / (2 \sigma^2 + 2 |g_{(x)}|^2 P_2^2 P_1))$ obtained by treating the zero-lag XPM
term $g_{(x)} |W_k|^2 X_k$ (with variance $2 |g_{(x)}|^2 P_2^2 P_1$ for circular-Gaussian inputs)
as independent additive noise, corresponding to the qualitative high-power vanishing comparison in
Section IV. -/
def interferenceAsNoiseRate (g_x : ℂ) (P₁ P₂ σ : ℝ) : ℝ :=
  Real.logb 2 (1 + P₁ / (2 * σ ^ 2 + 2 * ‖g_x‖ ^ 2 * P₂ ^ 2 * P₁))

/-- Definitional unfolding of `interferenceAsNoiseRate`. -/
theorem interferenceAsNoiseRate_def (g_x : ℂ) (P₁ P₂ σ : ℝ) :
    interferenceAsNoiseRate g_x P₁ P₂ σ =
      Real.logb 2 (1 + P₁ / (2 * σ ^ 2 + 2 * ‖g_x‖ ^ 2 * P₂ ^ 2 * P₁)) := by rfl

/-- At zero XPM coupling $g_{(x)} = 0$, `interferenceAsNoiseRate` reduces to `linearAwgnBound`. -/
@[simp, grind =]
theorem interferenceAsNoiseRate_zero_gain (P₁ P₂ σ : ℝ) :
    interferenceAsNoiseRate 0 P₁ P₂ σ = linearAwgnBound P₁ σ := by
  simp [interferenceAsNoiseRate, linearAwgnBound]

/-- For $P_1 \ge 0$, `interferenceAsNoiseRate` is nonnegative. -/
theorem interferenceAsNoiseRate_nonneg {g_x : ℂ} {P₁ P₂ σ : ℝ} (hP₁ : 0 ≤ P₁) :
    0 ≤ interferenceAsNoiseRate g_x P₁ P₂ σ :=
  Real.logb_nonneg one_lt_two (le_add_of_nonneg_right (by positivity))

/-- For $P_1 \ge 0$ and $\sigma \ne 0$, `interferenceAsNoiseRate` is at most `linearAwgnBound`. -/
theorem interferenceAsNoiseRate_le_linearAwgnBound {g_x : ℂ} {P₁ P₂ σ : ℝ}
    (hP₁ : 0 ≤ P₁) (hσ : σ ≠ 0) :
    interferenceAsNoiseRate g_x P₁ P₂ σ ≤ linearAwgnBound P₁ σ := by
  unfold interferenceAsNoiseRate linearAwgnBound
  have hσ2 : 0 < 2 * σ ^ 2 := by positivity
  have hdiv :
      P₁ / (2 * σ ^ 2 + 2 * ‖g_x‖ ^ 2 * P₂ ^ 2 * P₁) ≤ P₁ / (2 * σ ^ 2) :=
    div_le_div_of_nonneg_left hP₁ hσ2 (le_add_of_nonneg_right (by positivity))
  have hpos : 0 < 1 + P₁ / (2 * σ ^ 2 + 2 * ‖g_x‖ ^ 2 * P₂ ^ 2 * P₁) := by positivity
  exact Real.logb_le_logb_of_le one_lt_two hpos (by linarith)

/-- High-power unbounded growth of $U_1$ in the symmetric regime $P_1 = P_2 = P$: for any
$g_{(x)} \in \mathbb{C}$ and $\sigma > 0$,
$\lim_{P \to \infty} U_1(g_{(x)}, P, P, \sigma) = +\infty$. -/
theorem tendsto_outerBoundU1_symmetric_atTop (g_x : ℂ) {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (fun P ↦ outerBoundU1 g_x P P σ) atTop atTop := by
  have hσ2 : 0 < 4 * σ ^ 2 := by positivity
  have h_lin : Tendsto (fun P : ℝ ↦ 1 + P / (4 * σ ^ 2)) atTop atTop :=
    tendsto_atTop_add_const_left atTop 1 (tendsto_id.atTop_div_const hσ2)
  have h_log : Tendsto (fun P : ℝ ↦ Real.logb 2 (1 + P / (4 * σ ^ 2))) atTop atTop :=
    (Real.tendsto_logb_atTop one_lt_two).comp h_lin
  refine tendsto_atTop_mono' atTop ?_ h_log
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with P hP
  rw [outerBoundU1_def]
  have hhalf : (1 : ℝ) / 2 ≤ quadGainFactor2 g_x P := half_le_quadGainFactor2 g_x P
  have hle : P / (4 * σ ^ 2) ≤ quadGainFactor2 g_x P * P / (2 * σ ^ 2) := by
    have hmul : (1 : ℝ) / 2 * P ≤ quadGainFactor2 g_x P * P :=
      mul_le_mul_of_nonneg_right hhalf hP
    calc
      P / (4 * σ ^ 2) = ((1 : ℝ) / 2 * P) / (2 * σ ^ 2) := by ring
      _ ≤ quadGainFactor2 g_x P * P / (2 * σ ^ 2) :=
        div_le_div_of_nonneg_right hmul (by linarith)
  have hpos : 0 < 1 + P / (4 * σ ^ 2) := by positivity
  exact Real.logb_le_logb_of_le one_lt_two hpos (by linarith)

/-- High-power vanishing of the memoryless IAN rate in the symmetric regime $P_1 = P_2 = P$: for
any $g_{(x)} \ne 0$ and $\sigma > 0$,
$\lim_{P \to \infty} R_{\mathrm{IAN}}(g_{(x)}, P, P, \sigma) = 0$. -/
theorem tendsto_interferenceAsNoiseRate_symmetric_zero {g_x : ℂ} {σ : ℝ}
    (hg : g_x ≠ 0) (hσ : 0 < σ) :
    Tendsto (fun P ↦ interferenceAsNoiseRate g_x P P σ) atTop (nhds 0) := by
  have hg2 : 0 < 2 * ‖g_x‖ ^ 2 := by
    have := sq_pos_of_pos (norm_pos_iff.mpr hg); positivity
  have hσ2 : 0 < 2 * σ ^ 2 := by positivity
  have h_upper : Tendsto (fun P : ℝ ↦ (1 / (2 * ‖g_x‖ ^ 2)) * P⁻¹ / Real.log 2)
      atTop (nhds 0) := by
    have h1 := tendsto_inv_atTop_zero.const_mul (1 / (2 * ‖g_x‖ ^ 2))
    rw [mul_zero] at h1
    have h2 := h1.div_const (Real.log 2)
    rw [zero_div] at h2
    exact h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_upper ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with P hP
    exact interferenceAsNoiseRate_nonneg (le_trans zero_le_one hP)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with P hP
    unfold interferenceAsNoiseRate
    have hP_pos : 0 < P := lt_of_lt_of_le zero_lt_one hP
    have hdiv_nonneg : 0 ≤ P / (2 * σ ^ 2 + 2 * ‖g_x‖ ^ 2 * P ^ 2 * P) := by positivity
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hlog_le :
        Real.logb 2 (1 + P / (2 * σ ^ 2 + 2 * ‖g_x‖ ^ 2 * P ^ 2 * P)) ≤
          (P / (2 * σ ^ 2 + 2 * ‖g_x‖ ^ 2 * P ^ 2 * P)) / Real.log 2 := by
      unfold Real.logb
      exact div_le_div_of_nonneg_right
        (by linarith [Real.log_le_sub_one_of_pos (by linarith :
          0 < 1 + P / (2 * σ ^ 2 + 2 * ‖g_x‖ ^ 2 * P ^ 2 * P))])
        hlog2.le
    have hfrac_le :
        P / (2 * σ ^ 2 + 2 * ‖g_x‖ ^ 2 * P ^ 2 * P) ≤ (1 / (2 * ‖g_x‖ ^ 2)) * P⁻¹ := by
      have hden1 : 2 * ‖g_x‖ ^ 2 * P ^ 2 ≤ 2 * ‖g_x‖ ^ 2 * P ^ 2 * P :=
        le_mul_of_one_le_right (by positivity) hP
      have hden2 : 2 * ‖g_x‖ ^ 2 * P ^ 2 ≤ 2 * σ ^ 2 + 2 * ‖g_x‖ ^ 2 * P ^ 2 * P := by
        linarith
      have hstep :
          P / (2 * σ ^ 2 + 2 * ‖g_x‖ ^ 2 * P ^ 2 * P) ≤ P / (2 * ‖g_x‖ ^ 2 * P ^ 2) :=
        div_le_div_of_nonneg_left (le_of_lt hP_pos) (by positivity) hden2
      have hsimp : P / (2 * ‖g_x‖ ^ 2 * P ^ 2) = (1 / (2 * ‖g_x‖ ^ 2)) * P⁻¹ := by
        field_simp [ne_of_gt hP_pos, ne_of_gt hg2]
      linarith
    exact le_trans hlog_le (div_le_div_of_nonneg_right hfrac_le hlog2.le)

/-- When user 1 operates at $R_1 = U_1$ inside `outerBoundRegion`, user 2 is constrained to
$R_2 \le U_{\mathrm{sum}} - U_1$. -/
theorem rate2_le_sub_of_rate1_eq_outerBoundU1 {g_x g_w : ℂ} {P₁ P₂ σ R₂ : ℝ}
    (hmem : (outerBoundU1 g_x P₁ P₂ σ, R₂) ∈ outerBoundRegion g_x g_w P₁ P₂ σ) :
    R₂ ≤ outerBoundUSum g_x g_w P₁ P₂ σ - outerBoundU1 g_x P₁ P₂ σ := by
  rw [mem_outerBoundRegion_iff] at hmem
  linarith [hmem.2.2]

/-- Symmetric trade-off when user 2 operates at $R_2 = U_2$ inside `outerBoundRegion`. -/
theorem rate1_le_sub_of_rate2_eq_outerBoundU2 {g_x g_w : ℂ} {P₁ P₂ σ R₁ : ℝ}
    (hmem : (R₁, outerBoundU2 g_w P₁ P₂ σ) ∈ outerBoundRegion g_x g_w P₁ P₂ σ) :
    R₁ ≤ outerBoundUSum g_x g_w P₁ P₂ σ - outerBoundU2 g_w P₁ P₂ σ := by
  rw [mem_outerBoundRegion_iff] at hmem
  linarith [hmem.2.2]

/-- Equal-rate operating point $(U_{\mathrm{sum}}/2, U_{\mathrm{sum}}/2)$ at the midpoint of the
dominant sum-rate face of a symmetric pentagonal region (Section IV, line 192). -/
def dominantFaceMidpoint (U_sum : ℝ) : ℝ × ℝ :=
  (U_sum / 2, U_sum / 2)

/-- Definitional unfolding of `dominantFaceMidpoint`. -/
theorem dominantFaceMidpoint_def (U_sum : ℝ) :
    dominantFaceMidpoint U_sum = (U_sum / 2, U_sum / 2) := by rfl

/-- The dominant-face midpoint coincides with the arithmetic mean of the two symmetric corner points
$(U, U_{\mathrm{sum}} - U)$ and $(U_{\mathrm{sum}} - U, U)$. -/
theorem dominantFaceMidpoint_eq_avg (U U_sum : ℝ) :
    dominantFaceMidpoint U_sum = ((U + (U_sum - U)) / 2, (U + (U_sum - U)) / 2) := by
  unfold dominantFaceMidpoint; ext <;> ring

/-- Parameterized first-quadrant pentagonal region
$\{(R_1, R_2) \in \mathbb{R}_{\ge 0}^2 \mid R_1 \le U_1, R_2 \le U_2,
R_1 + R_2 \le U_{\mathrm{sum}}\}$. -/
def pentagonRegion (U₁ U₂ U_sum : ℝ) : Set (ℝ × ℝ) :=
  {R | (0 ≤ R.1 ∧ 0 ≤ R.2) ∧ R.1 ≤ U₁ ∧ R.2 ≤ U₂ ∧ R.1 + R.2 ≤ U_sum}

/-- For a symmetric parameterized pentagonal region `pentagonRegion U U U_sum` with
$0 \le U_{\mathrm{sum}} \le 2 U$, the dominant-face midpoint
$(U_{\mathrm{sum}}/2, U_{\mathrm{sum}}/2)$ lies in `pentagonRegion U U U_sum`. -/
theorem dominantFaceMidpoint_mem_pentagonRegion {U U_sum : ℝ}
    (hUsum_nonneg : 0 ≤ U_sum) (hUsum_le : U_sum ≤ 2 * U) :
    dominantFaceMidpoint U_sum ∈ pentagonRegion U U U_sum := by
  rw [pentagonRegion, dominantFaceMidpoint_def]
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith, by linarith⟩

/-- Parameterized first-quadrant rectangular region $[0, L_1] \times [0, L_2]$. -/
def linearBoxRegion (L₁ L₂ : ℝ) : Set (ℝ × ℝ) :=
  {R | 0 ≤ R.1 ∧ 0 ≤ R.2 ∧ R.1 ≤ L₁ ∧ R.2 ≤ L₂}

/-- Because `outerBoundU1 + outerBoundU2 ≤ outerBoundUSum` for all $P_1, P_2 \ge 0$, the sum-rate
inequality (9) is algebraically redundant over Equations (7)–(8) on the first quadrant, so
`nonnegOuterBoundRegion` coincides with the rectangle $[0, U_1] \times [0, U_2]$. -/
theorem nonnegOuterBoundRegion_eq_linearBoxRegion {g_x g_w : ℂ} {P₁ P₂ σ : ℝ}
    (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) :
    nonnegOuterBoundRegion g_x g_w P₁ P₂ σ =
      linearBoxRegion (outerBoundU1 g_x P₁ P₂ σ) (outerBoundU2 g_w P₁ P₂ σ) := by
  ext R
  simp only [mem_nonnegOuterBoundRegion_iff, linearBoxRegion, Set.mem_ofPred_eq]
  have hsum := outerBoundU1_add_outerBoundU2_le_outerBoundUSum (g_x := g_x) (g_w := g_w)
    (σ := σ) hP₁ hP₂
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4, _⟩; exact ⟨h1, h2, h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨⟨h1, h2⟩, h3, h4, by linarith⟩

/-- Red-shaded triangular region $\{(R_1, R_2) \in [0, L]^2 \mid R_1 + R_2 > U_{\mathrm{sum}}\}$
inside the Yousefi–Kramer single-user linear box excluded by the sum-rate inequality
$R_1 + R_2 \le U_{\mathrm{sum}}$ (Section IV, Figure 3). -/
def excludedRedTriangle (L U_sum : ℝ) : Set (ℝ × ℝ) :=
  {R | R ∈ linearBoxRegion L L ∧ U_sum < R.1 + R.2}

/-- Gray-shaded region $\{(R_1, R_2) \in \mathrm{pentagonRegion}(U, U, U_{\mathrm{sum}}) \mid
R_1 > L \vee R_2 > L\}$ inside the pentagon already excluded by the Yousefi–Kramer linear bound
$R_1, R_2 \le L$ (Section IV, Figure 3). -/
def excludedGrayRegion (U U_sum L : ℝ) : Set (ℝ × ℝ) :=
  {R | R ∈ pentagonRegion U U U_sum ∧ (L < R.1 ∨ L < R.2)}

/-- Symbolic characterization of the Figure 3 comparison regions:
(1) when $0 \le L$ and $U_{\mathrm{sum}} < 2 L$, the red excluded triangle is nonempty and contains
$(L, L)$;
(2) when $0 \le L < U \le U_{\mathrm{sum}} \le 2 U$, the gray excluded region is nonempty and
contains both corner points $(U, U_{\mathrm{sum}} - U)$ and $(U_{\mathrm{sum}} - U, U)$;
(3) when $U \le L$, the gray excluded region is empty. -/
theorem excludedRegions_geometry {U U_sum L : ℝ} :
    (0 ≤ L → U_sum < 2 * L → (L, L) ∈ excludedRedTriangle L U_sum) ∧
    (0 ≤ L → L < U → U ≤ U_sum → U_sum ≤ 2 * U →
      (U, U_sum - U) ∈ excludedGrayRegion U U_sum L ∧
        (U_sum - U, U) ∈ excludedGrayRegion U U_sum L) ∧
    (U ≤ L → excludedGrayRegion U U_sum L = ∅) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hL hlt
    exact ⟨⟨hL, hL, le_rfl, le_rfl⟩, by linarith⟩
  · intro hL hLU hUU hU2
    exact ⟨⟨⟨⟨by linarith, by linarith⟩, le_rfl, by linarith, by linarith⟩, Or.inl hLU⟩,
      ⟨⟨⟨by linarith, by linarith⟩, by linarith, le_rfl, by linarith⟩, Or.inr hLU⟩⟩
  · intro hUL
    ext R
    simp only [excludedGrayRegion, pentagonRegion, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
      iff_false, not_and, not_or, not_lt]
    intro h
    exact ⟨le_trans h.2.1 hUL, le_trans h.2.2.1 hUL⟩

end

end Papers.arxiv_2105_14964
