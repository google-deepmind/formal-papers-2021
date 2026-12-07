module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sina Rezaei Aghdam, Ehsan Amid, Marija
   Furdek, Alexandre Graell i Amat, "Privacy-Preserving Wireless Federated Learning Exploiting
   Inherent Hardware Impairments", arXiv:2102.10639 (v2), https://arxiv.org/abs/2102.10639.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_10639.EffectiveNoise
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Privacy-Loss Quadratic Expansion, Round Sensitivity, and Privacy Tail Condition

This module formalizes the privacy-loss decomposition, roundwise sensitivity bound, cumulative
privacy SNR, and totalized Gaussian tail predicates of Section III in Sina Rezaei Aghdam, Ehsan
Amid, Marija Furdek, and Alexandre Graell i Amat (`arXiv:2102.10639v2`).

## Main declarations

- `Papers.«arxiv-2102.10639».log_prod_roundGaussianDensity_ratio_eq_sum`,
  `multivariateGaussianPDFReal_isotropic_prefactor`,
  `multivariateGaussianPDFReal_isotropic_dim_two_ne_printed`,
  `log_multivariateGaussianPDFReal_ratio_eq`,
  `log_multivariateGaussianPDFReal_ratio_sub_eq`,
  `log_multivariateGaussianPDFReal_ratio_eq17_sign_mismatch`,
  `privacyLossSum`, `sum_log_roundGaussianDensity_ratio_eq_privacyLossSum`,
  `log_prod_multivariateGaussianPDFReal_ratio_eq_privacyLossSum`: product-to-sum logarithm
  identity, $d$-dimensional isotropic Gaussian normalizing prefactor and $d = 2$ counterexample,
  and exact log-likelihood ratio quadratic expansion under both $\boldsymbol{\mu}' -
  \boldsymbol{\mu}''$ and $\boldsymbol{\mu}'' - \boldsymbol{\mu}'$.
- `Papers.«arxiv-2102.10639».roundSensitivity`, `flRoundMeanDiff_norm_le`: roundwise sensitivity
  $\Delta^{(t)} = 2 \max_k \sqrt{\rho_k^{(t)}} \lvert h_k^{(t)} \rvert$ and triangle-inequality
  bound across all `DeviceAdjacentDatasets`.
- `Papers.«arxiv-2102.10639».cumulativePrivacySNR`, `privacyViolationTailIntegral`,
  `privacyViolationTailIntegral_eq_two_mul_gaussianQ`, `IsPrivacyTailBounded`,
  `IsPrivacyTailBoundedLe`, `isPrivacyTailBounded_iff_tailIntegral`: cumulative squared privacy
  SNR $\nu$, Gaussian tail integral representation, and totalized strict/non-strict privacy tail
  predicates.

## Source correspondence

From `CAMAD_v1.tex` (`arXiv:2102.10639v2`,
Section III, compiled Eqs. (14)–(18) and (21)–(24)):

- Eqs. (14)–(17) (`\label{eq:PLoss_2}`, `\label{eq:ConditionalPDF}`, `\label{eq:PLoss_3}`,
  `\label{vt}`, lines 344–368): `log_prod_roundGaussianDensity_ratio_eq_sum`,
  `multivariateGaussianPDFReal_isotropic_prefactor`,
  `multivariateGaussianPDFReal_isotropic_dim_two_ne_printed`,
  `log_multivariateGaussianPDFReal_ratio_eq`, `log_multivariateGaussianPDFReal_ratio_sub_eq`,
  `log_multivariateGaussianPDFReal_ratio_eq17_sign_mismatch`, `privacyLossSum`,
  `sum_log_roundGaussianDensity_ratio_eq_privacyLossSum`,
  `log_prod_multivariateGaussianPDFReal_ratio_eq_privacyLossSum`.
- Eq. (18) (`\label{eq:v_norm}`, lines 370–373): `roundSensitivity`, `roundSensitivity_def`,
  `roundSensitivity_nonneg`, `two_mul_sqrt_mul_hAbs_le_roundSensitivity`, `flRoundMeanDiff_norm_le`.
- Eqs. (21)–(24) (`\label{eq:bound_expression}`, `\label{eq:s}`, `\label{eq:DPcondition}`,
  `\label{eq:nu}`, lines 387–402): `cumulativePrivacySNR`, `privacyViolationTailIntegral`,
  `privacyViolationTailIntegral_eq_two_mul_gaussianQ`, `IsPrivacyTailBounded`,
  `IsPrivacyTailBoundedLe`, `isPrivacyTailBounded_iff_tailIntegral`.

## Formalization notes

- **Eq. (15) (`\label{eq:ConditionalPDF}`, line 351)**: writes normalizing constant
  $(\sigma^{(t)} \sqrt{2\pi})^{-1}$ instead of $(\sigma^{(t)} \sqrt{2\pi})^{-d}$ on $\mathbb{R}^d$
  (`multivariateGaussianPDFReal_isotropic_prefactor`,
  `multivariateGaussianPDFReal_isotropic_dim_two_ne_printed`); the normalizing constant cancels
  identically in Eq. (16) (`log_multivariateGaussianPDFReal_ratio_eq`).
- **Eqs. (16)–(17) (`\label{eq:PLoss_3}`, `\label{vt}`, lines 361–368)**: Eq. (17) defines
  $\boldsymbol{v}^{(t)} = \boldsymbol{\mu}''^{(t)} - \boldsymbol{\mu}'^{(t)}$, whereas Eq. (16)
  expands with $\boldsymbol{w}_{\mathrm{eff}}^{(t)} + \boldsymbol{v}^{(t)}$ and
  $+2\langle \boldsymbol{w}_{\mathrm{eff}}^{(t)}, \boldsymbol{v}^{(t)} \rangle$, which requires
  $\boldsymbol{v}^{(t)} = \boldsymbol{\mu}'^{(t)} - \boldsymbol{\mu}''^{(t)}$
  (`log_multivariateGaussianPDFReal_ratio_eq`, `log_multivariateGaussianPDFReal_ratio_sub_eq`,
  `log_multivariateGaussianPDFReal_ratio_eq17_sign_mismatch`).
-/

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2102_10639

public section

/-! ### Conditional Gaussian density ratio and privacy loss $\Gamma$ -/

section PrivacyLossDecomposition

private lemma inv_smul_one_matrix {d : ℕ} {c : ℝ} (hc : c ≠ 0) :
    (c • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ = c⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hc, one_smul]

/-- Product-to-sum logarithm identity for positive round conditional densities (Eq. (14)):
$$\ln \prod_{t=0}^{T-1} \frac{p_t}{q_t} = \sum_{t=0}^{T-1} \ln \frac{p_t}{q_t}.$$ -/
theorem log_prod_roundGaussianDensity_ratio_eq_sum {T : ℕ} (p q : Fin T → ℝ)
    (hp : ∀ t, 0 < p t) (hq : ∀ t, 0 < q t) :
    Real.log (∏ t : Fin T, p t / q t) = ∑ t : Fin T, Real.log (p t / q t) :=
  Real.log_prod fun t _ ↦ div_ne_zero (hp t).ne' (hq t).ne'

/-- Exact $d$-dimensional isotropic Gaussian density formula (correcting Eq. (15)'s normalizing
prefactor $(\sigma \sqrt{2\pi})^{-1}$ to $(\sigma \sqrt{2\pi})^{-d}$): for $\sigma > 0$,
$$p_{\mathcal{N}(\boldsymbol{\mu}, \sigma^2 \mathbf{I}_d)}(\boldsymbol{y}) =
(\sigma \sqrt{2\pi})^{-d} \exp\!\left(-\frac{\lVert \boldsymbol{y} - \boldsymbol{\mu}
\rVert^2}{2\sigma^2}\right).$$ -/
theorem multivariateGaussianPDFReal_isotropic_prefactor {d : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (μ y : EuclideanSpace ℝ (Fin d)) :
    TauCeti.Probability.multivariateGaussianPDFReal μ
        ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) y =
      (σ * Real.sqrt (2 * Real.pi))⁻¹ ^ d * Real.exp (-‖y - μ‖ ^ 2 / (2 * σ ^ 2)) := by
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
  dsimp only
  have hσ2 : σ ^ 2 ≠ 0 := (sq_pos_of_pos hσ).ne'
  have hdet : ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)).det = (σ ^ 2) ^ d := by
    rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
  have hpref :
      (2 * Real.pi) ^ (-(Fintype.card (Fin d) : ℝ) / 2) *
          ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)).det ^ (-(1 : ℝ) / 2) =
        (σ * Real.sqrt (2 * Real.pi))⁻¹ ^ d := by
    rw [Fintype.card_fin, hdet]
    have h2π : (2 * Real.pi) ^ (-(d : ℝ) / 2) = (Real.sqrt (2 * Real.pi))⁻¹ ^ d := by
      have hnonneg : 0 ≤ 2 * Real.pi := by positivity
      calc
        (2 * Real.pi) ^ (-(d : ℝ) / 2)
          = (2 * Real.pi) ^ ((-(1 / 2 : ℝ)) * (d : ℝ)) := by congr 1; ring
        _ = ((2 * Real.pi) ^ (-(1 / 2 : ℝ))) ^ (d : ℝ) := Real.rpow_mul hnonneg _ _
        _ = ((Real.sqrt (2 * Real.pi))⁻¹) ^ (d : ℝ) := by
              rw [Real.rpow_neg hnonneg, ← Real.sqrt_eq_rpow]
        _ = (Real.sqrt (2 * Real.pi))⁻¹ ^ d := Real.rpow_natCast _ d
    have hσ_pref : ((σ ^ 2) ^ d) ^ (-(1 : ℝ) / 2) = σ⁻¹ ^ d := by
      have hpow_swap : (σ ^ 2) ^ d = (σ ^ d) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]
      rw [hpow_swap]
      have hpos_pow : 0 < σ ^ d := pow_pos hσ d
      calc
        ((σ ^ d) ^ 2) ^ (-(1 : ℝ) / 2)
          = ((σ ^ d) ^ (2 : ℝ)) ^ (-(1 : ℝ) / 2) := by rw [Real.rpow_two]
        _ = (σ ^ d) ^ ((2 : ℝ) * (-(1 : ℝ) / 2)) :=
              (Real.rpow_mul hpos_pow.le _ _).symm
        _ = (σ ^ d) ^ (-1 : ℝ) := by norm_num
        _ = (σ ^ d)⁻¹ := Real.rpow_neg_one _
        _ = σ⁻¹ ^ d := (inv_pow σ d).symm
    rw [h2π, hσ_pref, mul_inv, mul_pow, mul_comm (σ⁻¹ ^ d)]
  have hquad : ⟪y - μ, (((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹).toEuclideanLin (y - μ)⟫ =
      ‖y - μ‖ ^ 2 / σ ^ 2 := by
    have htoId :
        Matrix.toEuclideanLin (1 : Matrix (Fin d) (Fin d) ℝ) (y - μ) = y - μ := by
      ext x
      change ((1 : Matrix (Fin d) (Fin d) ℝ).mulVec (y - μ).ofLp) x = (y - μ).ofLp x
      rw [Matrix.one_mulVec]
    rw [inv_smul_one_matrix hσ2, map_smul, LinearMap.smul_apply, htoId,
      inner_smul_right, real_inner_self_eq_norm_sq, inv_mul_eq_div]
  rw [hpref, hquad]
  congr 2
  ring

/-- Concrete $d = 2$ counterexample to Eq. (15)'s scalar normalizing constant
$(\sigma^{(t)} \sqrt{2\pi})^{-1}$: at $d = 2$, $\sigma = 1$, $\boldsymbol{\mu} = \boldsymbol{y}
= \mathbf{0}$, the true density equals $(2\pi)^{-1} \neq (2\pi)^{-1/2}$. -/
theorem multivariateGaussianPDFReal_isotropic_dim_two_ne_printed :
    TauCeti.Probability.multivariateGaussianPDFReal (0 : EuclideanSpace ℝ (Fin 2))
        ((1 : ℝ) ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 ≠
      ((1 : ℝ) * Real.sqrt (2 * Real.pi))⁻¹ *
        Real.exp (-‖(0 : EuclideanSpace ℝ (Fin 2)) - 0‖ ^ 2 / (2 * (1 : ℝ) ^ 2)) := by
  rw [multivariateGaussianPDFReal_isotropic_prefactor zero_lt_one]
  simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    neg_zero, zero_div, Real.exp_zero, mul_one, one_mul]
  have hgt : (1 : ℝ) < Real.sqrt (2 * Real.pi) := by
    rw [Real.lt_sqrt (by norm_num)]
    linarith [Real.pi_gt_three]
  have hne : (Real.sqrt (2 * Real.pi))⁻¹ ≠ 1 := ne_of_lt (inv_lt_one_of_one_lt₀ hgt)
  intro heq
  have hsq : (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ =
      (Real.sqrt (2 * Real.pi))⁻¹ * 1 := by
    simpa [sq] using heq
  exact hne (mul_left_cancel₀ (inv_ne_zero (by positivity)) hsq)

/-- Log-likelihood ratio of two $d$-dimensional isotropic Gaussians with common variance
$\sigma^2 > 0$ and means $\boldsymbol{\mu}', \boldsymbol{\mu}''$: writing
$\boldsymbol{w} = \boldsymbol{y} - \boldsymbol{\mu}'$ and
$\boldsymbol{v} = \boldsymbol{\mu}' - \boldsymbol{\mu}''$,
$$\ln \frac{p_{\mathcal{N}(\boldsymbol{\mu}', \sigma^2 \mathbf{I}_d)}(\boldsymbol{y})}
{p_{\mathcal{N}(\boldsymbol{\mu}'', \sigma^2 \mathbf{I}_d)}(\boldsymbol{y})} =
\frac{\lVert \boldsymbol{v} \rVert^2 + 2 \langle \boldsymbol{w}, \boldsymbol{v} \rangle}
{2 \sigma^2}.$$ -/
theorem log_multivariateGaussianPDFReal_ratio_eq {d : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (μ' μ'' y : EuclideanSpace ℝ (Fin d)) :
    Real.log (TauCeti.Probability.multivariateGaussianPDFReal μ'
        ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) y /
      TauCeti.Probability.multivariateGaussianPDFReal μ''
        ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) y) =
      (‖μ' - μ''‖ ^ 2 + 2 * ⟪y - μ', μ' - μ''⟫) / (2 * σ ^ 2) := by
  let S : Matrix (Fin d) (Fin d) ℝ := (σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)
  have hσ2 : σ ^ 2 ≠ 0 := (sq_pos_of_pos hσ).ne'
  have hdet_pos : 0 < S.det := by
    dsimp [S]
    rw [Matrix.det_smul, Matrix.det_one, mul_one]
    exact pow_pos (sq_pos_of_pos hσ) _
  have hpref_ne :
      (2 * Real.pi) ^ (-(Fintype.card (Fin d) : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) ≠ 0 := by
    refine mul_ne_zero (Real.rpow_pos_of_pos (by positivity) _).ne'
      (Real.rpow_pos_of_pos hdet_pos _).ne'
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def,
    TauCeti.Probability.multivariateGaussianPDFReal_def]
  dsimp only
  change Real.log ((_ * Real.exp _) / (_ * Real.exp _)) = _
  rw [mul_div_mul_left _ _ hpref_ne, ← Real.exp_sub, Real.log_exp]
  have htoId : ∀ u : EuclideanSpace ℝ (Fin d),
      Matrix.toEuclideanLin (1 : Matrix (Fin d) (Fin d) ℝ) u = u := fun u ↦ by
    ext x
    change ((1 : Matrix (Fin d) (Fin d) ℝ).mulVec u.ofLp) x = u.ofLp x
    rw [Matrix.one_mulVec]
  have hquad : ∀ u : EuclideanSpace ℝ (Fin d),
      ⟪u, (Matrix.toEuclideanLin ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹) u⟫ =
        (σ ^ 2)⁻¹ * ‖u‖ ^ 2 := fun u ↦ by
    rw [inv_smul_one_matrix hσ2, map_smul, LinearMap.smul_apply, htoId,
      inner_smul_right, real_inner_self_eq_norm_sq]
  rw [hquad (y - μ'), hquad (y - μ'')]
  have hdiff_vec : y - μ'' = (y - μ') + (μ' - μ'') := by abel
  have hnorm_expand :
      ‖(y - μ') + (μ' - μ'')‖ ^ 2 =
        ‖y - μ'‖ ^ 2 + 2 * ⟪y - μ', μ' - μ''⟫ + ‖μ' - μ''‖ ^ 2 := by
    rw [norm_add_sq_real]
  rw [hdiff_vec, hnorm_expand]
  field_simp [hσ2]
  ring

/-- Log-density ratio expressed in terms of Eq. (17)'s signed difference
$\boldsymbol{v}_{\mathrm{printed}} = \boldsymbol{\mu}'' - \boldsymbol{\mu}'$ and
$\boldsymbol{w} = \boldsymbol{y} - \boldsymbol{\mu}'$: the inner-product cross term has a minus
sign $-2 \langle \boldsymbol{w}, \boldsymbol{v}_{\mathrm{printed}} \rangle$. -/
theorem log_multivariateGaussianPDFReal_ratio_sub_eq {d : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (μ' μ'' y : EuclideanSpace ℝ (Fin d)) :
    Real.log (TauCeti.Probability.multivariateGaussianPDFReal μ'
        ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) y /
      TauCeti.Probability.multivariateGaussianPDFReal μ''
        ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) y) =
      (‖μ'' - μ'‖ ^ 2 - 2 * ⟪y - μ', μ'' - μ'⟫) / (2 * σ ^ 2) := by
  rw [log_multivariateGaussianPDFReal_ratio_eq hσ μ' μ'' y]
  have hsub : μ' - μ'' = -(μ'' - μ') := by abel
  rw [hsub, norm_neg, inner_neg_right]
  ring

/-- Concrete witness refuting Eq. (16)'s `+` cross-term formula when paired with Eq. (17)'s
choice $\boldsymbol{v}_{\mathrm{printed}} = \boldsymbol{\mu}'' - \boldsymbol{\mu}'$: at
$d = 1, \sigma = 1, \boldsymbol{\mu}' = 0, \boldsymbol{\mu}'' = e_0, \boldsymbol{y} = e_0$,
the actual log-density ratio equals $-1/2$, whereas
$(\lVert \boldsymbol{v}_{\mathrm{printed}} \rVert^2 + 2 \langle \boldsymbol{y} - \boldsymbol{\mu}',
\boldsymbol{v}_{\mathrm{printed}} \rangle) / (2\sigma^2) = 3/2$. -/
theorem log_multivariateGaussianPDFReal_ratio_eq17_sign_mismatch :
    let μ' : EuclideanSpace ℝ (Fin 1) := 0
    let μ'' : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let y : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let vPrinted : EuclideanSpace ℝ (Fin 1) := μ'' - μ'
    let actual := Real.log (TauCeti.Probability.multivariateGaussianPDFReal μ'
        ((1 : ℝ) ^ 2 • (1 : Matrix (Fin 1) (Fin 1) ℝ)) y /
      TauCeti.Probability.multivariateGaussianPDFReal μ''
        ((1 : ℝ) ^ 2 • (1 : Matrix (Fin 1) (Fin 1) ℝ)) y)
    let printedFormula := (‖vPrinted‖ ^ 2 + 2 * ⟪y - μ', vPrinted⟫) / (2 * (1 : ℝ) ^ 2)
    actual = -1 / 2 ∧ printedFormula = 3 / 2 ∧ actual ≠ printedFormula := by
  intro μ' μ'' y vPrinted actual printedFormula
  have hact : actual = -1 / 2 := by
    dsimp [actual]
    rw [log_multivariateGaussianPDFReal_ratio_sub_eq zero_lt_one μ' μ'' y]
    have hn : ‖vPrinted‖ = 1 := by
      dsimp [vPrinted, μ'', μ']
      rw [sub_zero, PiLp.norm_single, norm_one]
    have hi : ⟪y - μ', vPrinted⟫ = 1 := by
      dsimp [vPrinted, μ'', μ', y]
      rw [sub_zero, real_inner_self_eq_norm_sq, PiLp.norm_single, norm_one, one_pow]
    dsimp [vPrinted] at hn hi
    rw [hn, hi]
    norm_num
  have hpr : printedFormula = 3 / 2 := by
    dsimp [printedFormula, vPrinted]
    have hn : ‖μ'' - μ'‖ = 1 := by
      dsimp [μ'', μ']
      rw [sub_zero, PiLp.norm_single, norm_one]
    have hi : ⟪y - μ', μ'' - μ'⟫ = 1 := by
      dsimp [μ'', μ', y]
      rw [sub_zero, real_inner_self_eq_norm_sq, PiLp.norm_single, norm_one, one_pow]
    rw [hn, hi]
    norm_num
  refine ⟨hact, hpr, ?_⟩
  linarith

/-- Multi-round privacy loss quadratic sum
$\Gamma = \sum_{t=0}^{T-1} \frac{\lVert \boldsymbol{v}^{(t)} \rVert^2 +
2 \langle \boldsymbol{w}_{\mathrm{eff}}^{(t)}, \boldsymbol{v}^{(t)} \rangle}{2(\sigma^{(t)})^2}$. -/
@[expose] noncomputable def privacyLossSum {T d : ℕ} (σ : Fin T → ℝ)
    (v w : Fin T → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ t : Fin T, (‖v t‖ ^ 2 + 2 * ⟪w t, v t⟫) / (2 * (σ t) ^ 2)

/-- Unfolding formula for `privacyLossSum`. -/
lemma privacyLossSum_def {T d : ℕ} (σ : Fin T → ℝ)
    (v w : Fin T → EuclideanSpace ℝ (Fin d)) :
    privacyLossSum σ v w =
      ∑ t : Fin T, (‖v t‖ ^ 2 + 2 * ⟪w t, v t⟫) / (2 * (σ t) ^ 2) := rfl

/-- $T$-round decomposition of the log-likelihood ratio of conditional Gaussian densities into
`privacyLossSum`. -/
theorem sum_log_roundGaussianDensity_ratio_eq_privacyLossSum {T d : ℕ}
    {σ : Fin T → ℝ} (hσ : ∀ t, 0 < σ t)
    (μ' μ'' y : Fin T → EuclideanSpace ℝ (Fin d)) :
    ∑ t : Fin T,
        Real.log (TauCeti.Probability.multivariateGaussianPDFReal (μ' t)
            (((σ t) ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) (y t) /
          TauCeti.Probability.multivariateGaussianPDFReal (μ'' t)
            (((σ t) ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) (y t)) =
      privacyLossSum σ (fun t ↦ μ' t - μ'' t) (fun t ↦ y t - μ' t) := by
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  exact log_multivariateGaussianPDFReal_ratio_eq (hσ t) (μ' t) (μ'' t) (y t)

/-- Combined Eqs. (14)--(17) identity for product Gaussian densities:
$$\ln \prod_{t=0}^{T-1} \frac{p_{\mathcal{N}(\boldsymbol{\mu}'^{(t)}, (\sigma^{(t)})^2
\mathbf{I}_d)}(\boldsymbol{y}^{(t)})}{p_{\mathcal{N}(\boldsymbol{\mu}''^{(t)},
(\sigma^{(t)})^2 \mathbf{I}_d)}(\boldsymbol{y}^{(t)})} =
\mathrm{privacyLossSum}\,\sigma\,(\boldsymbol{\mu}' - \boldsymbol{\mu}'')\,
(\boldsymbol{y} - \boldsymbol{\mu}').$$ -/
theorem log_prod_multivariateGaussianPDFReal_ratio_eq_privacyLossSum {T d : ℕ}
    {σ : Fin T → ℝ} (hσ : ∀ t, 0 < σ t)
    (μ' μ'' y : Fin T → EuclideanSpace ℝ (Fin d)) :
    Real.log (∏ t : Fin T,
      TauCeti.Probability.multivariateGaussianPDFReal (μ' t)
          (((σ t) ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) (y t) /
        TauCeti.Probability.multivariateGaussianPDFReal (μ'' t)
          (((σ t) ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) (y t)) =
      privacyLossSum σ (fun t ↦ μ' t - μ'' t) (fun t ↦ y t - μ' t) := by
  have hdet : ∀ t : Fin T, 0 < (((σ t) ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)).det := fun t ↦ by
    rw [Matrix.det_smul, Matrix.det_one, mul_one]
    exact pow_pos (sq_pos_of_pos (hσ t)) _
  rw [log_prod_roundGaussianDensity_ratio_eq_sum _ _
    (fun t ↦ TauCeti.Probability.multivariateGaussianPDFReal_pos (hdet t) (μ' t) (y t))
    (fun t ↦ TauCeti.Probability.multivariateGaussianPDFReal_pos (hdet t) (μ'' t) (y t)),
    sum_log_roundGaussianDensity_ratio_eq_privacyLossSum hσ μ' μ'' y]

end PrivacyLossDecomposition

/-! ### Roundwise $\ell_2$-sensitivity $\Delta^{(t)}$ -/

section SensitivityBound

/-- Roundwise sensitivity bound
$\Delta^{(t)} = 2 \max_k \sqrt{\rho_k^{(t)}} \lvert h_k^{(t)} \rvert$. -/
@[expose] noncomputable def roundSensitivity {K T : ℕ}
    (C : FadingUplinkChannel K T) (t : Fin T) : ℝ :=
  2 * Finset.fold max 0 (fun k : Fin K ↦ Real.sqrt (C.ρ t k) * C.hAbs t k) Finset.univ

/-- Unfolding formula for `roundSensitivity`. -/
lemma roundSensitivity_def {K T : ℕ} (C : FadingUplinkChannel K T) (t : Fin T) :
    roundSensitivity C t =
      2 * Finset.fold max 0 (fun k : Fin K ↦ Real.sqrt (C.ρ t k) * C.hAbs t k) Finset.univ := rfl

/-- Nonnegativity of $\Delta^{(t)} \ge 0$. -/
lemma roundSensitivity_nonneg {K T : ℕ} (C : FadingUplinkChannel K T) (t : Fin T) :
    0 ≤ roundSensitivity C t := by
  refine mul_nonneg (by norm_num) ?_
  induction (Finset.univ : Finset (Fin K)) using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.fold_insert ha]
    exact le_max_of_le_right ih

/-- For every device $k$, $2 \sqrt{\rho_k^{(t)}} \lvert h_k^{(t)} \rvert \le \Delta^{(t)}$. -/
lemma two_mul_sqrt_mul_hAbs_le_roundSensitivity {K T : ℕ} (C : FadingUplinkChannel K T)
    (t : Fin T) (k : Fin K) :
    2 * (Real.sqrt (C.ρ t k) * C.hAbs t k) ≤ roundSensitivity C t := by
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have hmem : ∀ s : Finset (Fin K), k ∈ s →
      Real.sqrt (C.ρ t k) * C.hAbs t k ≤
        Finset.fold max 0 (fun j ↦ Real.sqrt (C.ρ t j) * C.hAbs t j) s := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro hk; simp at hk
    | @insert a s ha ih =>
      intro hk
      rw [Finset.fold_insert ha]
      rcases Finset.mem_insert.mp hk with rfl | hks
      · exact le_max_left _ _
      · exact le_max_of_le_right (ih hks)
  exact hmem Finset.univ (Finset.mem_univ k)

private lemma norm_weighted_gradient_le {d : ℕ} {ρ_kt h_kt : ℝ}
    (hρ : 0 ≤ ρ_kt) (hh : 0 ≤ h_kt) (g : EuclideanSpace ℝ (Fin d)) :
    ‖(amplitudeScale ρ_kt ‖g‖ * h_kt) • g‖ ≤ Real.sqrt ρ_kt * h_kt := by
  by_cases hg : g = 0
  · simp [hg, mul_nonneg (Real.sqrt_nonneg _) hh]
  · rw [mul_smul, norm_smul, norm_smul, amplitudeScale_def,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg hh]
    have hmul : Real.sqrt (ρ_kt / ‖g‖ ^ 2) * (h_kt * ‖g‖) =
        (amplitudeScale ρ_kt ‖g‖ * ‖g‖) * h_kt := by
      rw [amplitudeScale_def]
      ring
    rw [hmul, amplitudeScale_mul_norm hρ (norm_pos_iff.mpr hg)]

/-- Triangle-inequality sensitivity bound: for any device-adjacent datasets
$\mathcal{B}', \mathcal{B}''$ and any local-dataset-respecting gradient map `gSeq`,
$$\lVert \boldsymbol{v}^{(t)} \rVert =
\lVert \boldsymbol{\mu}^{(t)}(\mathcal{B}') - \boldsymbol{\mu}^{(t)}(\mathcal{B}'') \rVert
\le \Delta^{(t)}.$$ -/
theorem flRoundMeanDiff_norm_le {K T d : ℕ} {Sample : Type*}
    (C : FadingUplinkChannel K T)
    (gSeq : (Fin K → Finset Sample) → ∀ t : Fin T,
      (Fin t → EuclideanSpace ℝ (Fin d)) → Fin K → EuclideanSpace ℝ (Fin d))
    (hgLocal : ∀ (D' D'' : Fin K → Finset Sample) (t : Fin T)
      (hist : Fin t → EuclideanSpace ℝ (Fin d)) (k : Fin K),
      D' k = D'' k → gSeq D' t hist k = gSeq D'' t hist k)
    {D' D'' : Fin K → Finset Sample} (hAdj : DeviceAdjacentDatasets D' D'')
    (t : Fin T) (hist : Fin t → EuclideanSpace ℝ (Fin d)) :
    ‖flRoundMean C gSeq D' t hist - flRoundMean C gSeq D'' t hist‖ ≤ roundSensitivity C t := by
  obtain ⟨i, hRest, _, _⟩ := hAdj
  rw [flRoundMean_def, flRoundMean_def, ← Finset.sum_sub_distrib]
  have hsingle :
      (∑ k : Fin K,
        ((amplitudeScale (C.ρ t k) ‖gSeq D' t hist k‖ * C.hAbs t k) • gSeq D' t hist k -
         (amplitudeScale (C.ρ t k) ‖gSeq D'' t hist k‖ * C.hAbs t k) • gSeq D'' t hist k)) =
      (amplitudeScale (C.ρ t i) ‖gSeq D' t hist i‖ * C.hAbs t i) • gSeq D' t hist i -
        (amplitudeScale (C.ρ t i) ‖gSeq D'' t hist i‖ * C.hAbs t i) • gSeq D'' t hist i := by
    refine Finset.sum_eq_single i (fun k _ hki ↦ ?_) (fun hi ↦ absurd (Finset.mem_univ i) hi)
    rw [hgLocal D' D'' t hist k (hRest k hki), sub_self]
  rw [hsingle]
  calc
    ‖(amplitudeScale (C.ρ t i) ‖gSeq D' t hist i‖ * C.hAbs t i) • gSeq D' t hist i -
        (amplitudeScale (C.ρ t i) ‖gSeq D'' t hist i‖ * C.hAbs t i) • gSeq D'' t hist i‖
      ≤ ‖(amplitudeScale (C.ρ t i) ‖gSeq D' t hist i‖ * C.hAbs t i) • gSeq D' t hist i‖ +
          ‖(amplitudeScale (C.ρ t i) ‖gSeq D'' t hist i‖ * C.hAbs t i) • gSeq D'' t hist i‖ :=
        norm_sub_le _ _
    _ ≤ Real.sqrt (C.ρ t i) * C.hAbs t i + Real.sqrt (C.ρ t i) * C.hAbs t i :=
        add_le_add
          (norm_weighted_gradient_le (C.hρ_nonneg t i) (C.hhAbs_nonneg t i) _)
          (norm_weighted_gradient_le (C.hρ_nonneg t i) (C.hhAbs_nonneg t i) _)
    _ = 2 * (Real.sqrt (C.ρ t i) * C.hAbs t i) := by ring
    _ ≤ roundSensitivity C t := two_mul_sqrt_mul_hAbs_le_roundSensitivity C t i

end SensitivityBound

/-! ### Cumulative privacy SNR $\nu$ and totalized privacy tail bounds -/

section PrivacyCondition

/-- Cumulative squared signal-to-noise ratio
$\nu = \sum_{t=0}^{T-1} (\Delta^{(t)} / \sigma^{(t)})^2$. -/
@[expose] noncomputable def cumulativePrivacySNR {K T : ℕ} (C : FadingUplinkChannel K T) : ℝ :=
  ∑ t : Fin T, (roundSensitivity C t / effectiveNoiseStd C t) ^ 2

/-- Unfolding formula for `cumulativePrivacySNR`. -/
lemma cumulativePrivacySNR_def {K T : ℕ} (C : FadingUplinkChannel K T) :
    cumulativePrivacySNR C =
      ∑ t : Fin T, (roundSensitivity C t / effectiveNoiseStd C t) ^ 2 := rfl

/-- Nonnegativity of $\nu \ge 0$. -/
lemma cumulativePrivacySNR_nonneg {K T : ℕ} (C : FadingUplinkChannel K T) :
    0 ≤ cumulativePrivacySNR C :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Integral tail expression
$\frac{2}{\sqrt{2 \pi \nu}} \int_{\varepsilon - \nu/2}^{\infty} \exp(-z^2 / (2\nu)) \, \mathrm{d}z$
for the Gaussian privacy violation upper bound. -/
@[expose] noncomputable def privacyViolationTailIntegral (ν ε : ℝ) : ℝ :=
  (2 / Real.sqrt (2 * Real.pi * ν)) *
    ∫ z in Set.Ioi (ε - ν / 2), Real.exp (-z ^ 2 / (2 * ν))

/-- Unfolding formula for `privacyViolationTailIntegral`. -/
lemma privacyViolationTailIntegral_def (ν ε : ℝ) :
    privacyViolationTailIntegral ν ε =
      (2 / Real.sqrt (2 * Real.pi * ν)) *
        ∫ z in Set.Ioi (ε - ν / 2), Real.exp (-z ^ 2 / (2 * ν)) := rfl

/-- Equivalence between `privacyViolationTailIntegral ν ε` and the Gaussian $Q$-function expression
$2 Q(\varepsilon / \sqrt{\nu} - \sqrt{\nu}/2)$ for $\nu > 0$. -/
theorem privacyViolationTailIntegral_eq_two_mul_gaussianQ {ν : ℝ} (hν : 0 < ν) (ε : ℝ) :
    privacyViolationTailIntegral ν ε =
      2 * gaussianQ (ε / Real.sqrt ν - Real.sqrt ν / 2) := by
  have hsqrt_pos : 0 < Real.sqrt ν := Real.sqrt_pos.mpr hν
  have hsq : Real.sqrt ν ^ 2 = ν := Real.sq_sqrt hν.le
  have harg : (ε - ν / 2) / Real.sqrt ν = ε / Real.sqrt ν - Real.sqrt ν / 2 := by
    calc
      (ε - ν / 2) / Real.sqrt ν = ε / Real.sqrt ν - ν / (2 * Real.sqrt ν) := by ring
      _ = ε / Real.sqrt ν - (Real.sqrt ν ^ 2) / (2 * Real.sqrt ν) := by rw [hsq]
      _ = ε / Real.sqrt ν - Real.sqrt ν / 2 := by field_simp [hsqrt_pos.ne']
  have hq := two_mul_gaussianQ_scaled_tail_eq (ν := ν) hν (ε - ν / 2)
  rw [harg] at hq
  exact hq

/-- Strict Gaussian privacy tail bound for an uplink channel `C`: when $\nu > 0$, requires
$2 Q(\varepsilon / \sqrt{\nu} - \sqrt{\nu}/2) < \delta$, and at $\nu \le 0$ (e.g. zero transmit
power, where $\lim_{\nu \to 0^+} 2 Q(\varepsilon/\sqrt{\nu} - \sqrt{\nu}/2) = 0$ for
$\varepsilon > 0$) requires $\max(1 - e^\varepsilon, 0) < \delta$. -/
@[expose] def IsPrivacyTailBounded {K T : ℕ} (C : FadingUplinkChannel K T) (ε δ : ℝ) : Prop :=
  if cumulativePrivacySNR C ≤ 0 then max (1 - Real.exp ε) 0 < δ
  else 2 * gaussianQ (ε / Real.sqrt (cumulativePrivacySNR C) -
    Real.sqrt (cumulativePrivacySNR C) / 2) < δ

/-- Non-strict ($\le \delta$) counterpart of `IsPrivacyTailBounded` used by constrained power
optimization where the supremum of feasible amplitudes attains equality $= \delta$. -/
@[expose] def IsPrivacyTailBoundedLe {K T : ℕ} (C : FadingUplinkChannel K T) (ε δ : ℝ) : Prop :=
  if cumulativePrivacySNR C ≤ 0 then max (1 - Real.exp ε) 0 ≤ δ
  else 2 * gaussianQ (ε / Real.sqrt (cumulativePrivacySNR C) -
    Real.sqrt (cumulativePrivacySNR C) / 2) ≤ δ

/-- Unconditional characterization of `IsPrivacyTailBounded`. -/
lemma isPrivacyTailBounded_iff {K T : ℕ} (C : FadingUplinkChannel K T) (ε δ : ℝ) :
    IsPrivacyTailBounded C ε δ ↔
      if cumulativePrivacySNR C ≤ 0 then max (1 - Real.exp ε) 0 < δ
      else 2 * gaussianQ (ε / Real.sqrt (cumulativePrivacySNR C) -
        Real.sqrt (cumulativePrivacySNR C) / 2) < δ := Iff.rfl

/-- Unconditional characterization of `IsPrivacyTailBoundedLe`. -/
lemma isPrivacyTailBoundedLe_iff {K T : ℕ} (C : FadingUplinkChannel K T) (ε δ : ℝ) :
    IsPrivacyTailBoundedLe C ε δ ↔
      if cumulativePrivacySNR C ≤ 0 then max (1 - Real.exp ε) 0 ≤ δ
      else 2 * gaussianQ (ε / Real.sqrt (cumulativePrivacySNR C) -
        Real.sqrt (cumulativePrivacySNR C) / 2) ≤ δ := Iff.rfl

/-- Characterization of `IsPrivacyTailBounded` when $\nu > 0$. -/
@[simp] lemma isPrivacyTailBounded_iff_of_pos {K T : ℕ} {C : FadingUplinkChannel K T}
    (hν : 0 < cumulativePrivacySNR C) (ε δ : ℝ) :
    IsPrivacyTailBounded C ε δ ↔
      2 * gaussianQ (ε / Real.sqrt (cumulativePrivacySNR C) -
        Real.sqrt (cumulativePrivacySNR C) / 2) < δ := by
  simp [IsPrivacyTailBounded, not_le.mpr hν]

/-- Characterization of `IsPrivacyTailBounded` when $\nu \le 0$. -/
@[simp] lemma isPrivacyTailBounded_iff_of_nonpos {K T : ℕ} {C : FadingUplinkChannel K T}
    (hν : cumulativePrivacySNR C ≤ 0) (ε δ : ℝ) :
    IsPrivacyTailBounded C ε δ ↔ max (1 - Real.exp ε) 0 < δ := by
  simp [IsPrivacyTailBounded, hν]

/-- Characterization of `IsPrivacyTailBoundedLe` when $\nu > 0$. -/
@[simp] lemma isPrivacyTailBoundedLe_iff_of_pos {K T : ℕ} {C : FadingUplinkChannel K T}
    (hν : 0 < cumulativePrivacySNR C) (ε δ : ℝ) :
    IsPrivacyTailBoundedLe C ε δ ↔
      2 * gaussianQ (ε / Real.sqrt (cumulativePrivacySNR C) -
        Real.sqrt (cumulativePrivacySNR C) / 2) ≤ δ := by
  simp [IsPrivacyTailBoundedLe, not_le.mpr hν]

/-- Characterization of `IsPrivacyTailBoundedLe` when $\nu \le 0$. -/
@[simp] lemma isPrivacyTailBoundedLe_iff_of_nonpos {K T : ℕ} {C : FadingUplinkChannel K T}
    (hν : cumulativePrivacySNR C ≤ 0) (ε δ : ℝ) :
    IsPrivacyTailBoundedLe C ε δ ↔ max (1 - Real.exp ε) 0 ≤ δ := by
  simp [IsPrivacyTailBoundedLe, hν]

/-- Strict privacy tail bound implies the non-strict privacy tail bound. -/
lemma IsPrivacyTailBounded.le {K T : ℕ} {C : FadingUplinkChannel K T} {ε δ : ℝ}
    (h : IsPrivacyTailBounded C ε δ) : IsPrivacyTailBoundedLe C ε δ := by
  unfold IsPrivacyTailBounded IsPrivacyTailBoundedLe at *
  split_ifs at h ⊢ <;> exact le_of_lt h

/-- When $\nu > 0$, `IsPrivacyTailBounded C ε δ` is equivalent to the Gaussian tail integral
inequality $\frac{2}{\sqrt{2\pi\nu}} \int_{\varepsilon - \nu/2}^\infty e^{-z^2/(2\nu)} \,
\mathrm{d}z < \delta$. -/
theorem isPrivacyTailBounded_iff_tailIntegral {K T : ℕ} {C : FadingUplinkChannel K T}
    (hν : 0 < cumulativePrivacySNR C) (ε δ : ℝ) :
    IsPrivacyTailBounded C ε δ ↔
      privacyViolationTailIntegral (cumulativePrivacySNR C) ε < δ := by
  rw [isPrivacyTailBounded_iff_of_pos hν, privacyViolationTailIntegral_eq_two_mul_gaussianQ hν ε]

end PrivacyCondition

end

end Papers.arxiv_2102_10639
