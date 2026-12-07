module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Long Kong, Steven Kisseleff, Symeon Chatzinotas, Björn Ottersten, and Melike Erol-Kantarci,
"Effective Rate of RIS-aided Networks with Location and Phase Estimation Uncertainty",
arXiv:2112.08985 (v2), https://arxiv.org/abs/2112.08985. Original paper copyright (c) 2021 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2112_08985.MeijerGTransforms
public import Papers.arxiv_2112_08985.SystemModel

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.Bochner.FundThmCalculus

/-!
# Destination SNR Probability Density Function under Location and Phase Uncertainty

Formalization of Proposition 1 (Section II, Eq. (3)  and Eq. (8)) and the
fixed-distance SNR density of Remark 1 (Section III, Eq. (14) ) from Kong,
Kisseleff, Chatzinotas, Ottersten, and Erol-Kantarci, *Effective Rate of RIS-aided Networks with
Location and Phase Estimation Uncertainty* (`arXiv:2112.08985v2`).

## Main declarations

* `Papers.arxiv_2112_08985.cascadedGainPDF_eq_meijerG0220`: exact identity expressing the
  cascaded RIS fading PDF $f_X(x)$ in terms of Meijer's $G_{0,2}^{2,0}(x/4 \mid - ; L-1, 0)$
  (Eq. (5) step `(a)`, ).
* `Papers.arxiv_2112_08985.destinationSNRIntegralPDF`,
  `Papers.arxiv_2112_08985.destinationSNRPDF`,
  `Papers.arxiv_2112_08985.destinationSNRIntegralPDF_eq_destinationSNRPDF`: marginal integral
  representation (Eq. (8)) and closed-form Meijer-$G_{1,3}^{2,1}$ representation (Eq. (3),
  ) of the destination SNR density $f_D(\gamma)$, and Proposition 1 proving their
  equivalence for all $0 \le R_1 \le R_2$ (including the circular-disc limit $R_1 = 0$).
* `Papers.arxiv_2112_08985.destinationSNRPDF_pos`,
  `Papers.arxiv_2112_08985.destinationSNRPDF_nonneg`,
  `Papers.arxiv_2112_08985.integrableOn_destinationSNRPDF`,
  `Papers.arxiv_2112_08985.integral_destinationSNRPDF`,
  `Papers.arxiv_2112_08985.tendsto_destinationSNRPDF_nhdsGT_zero`: strict positivity,
  nonnegativity, integrability, unit normalization $\int_0^\infty f_D(\gamma) d\gamma = 1$, and
  small-SNR limit of $f_D(\gamma)$ for $0 \le R_1 < R_2$.
* `Papers.arxiv_2112_08985.fixedDistanceSNRPDF`,
  `Papers.arxiv_2112_08985.fixedDistanceSNRPDF_eq_meijerG0220`,
  `Papers.arxiv_2112_08985.fixedDistanceSNRPDF_pos`,
  `Papers.arxiv_2112_08985.fixedDistanceSNRPDF_nonneg`,
  `Papers.arxiv_2112_08985.integrableOn_fixedDistanceSNRPDF`,
  `Papers.arxiv_2112_08985.integral_fixedDistanceSNRPDF`: fixed-distance phase-error-only
  destination SNR PDF $f_D(\gamma) = \bar{\gamma}^{-1} f_X(\gamma / \bar{\gamma})$ (Remark 1,
  Eq. (14) ), its Meijer-$G_{0,2}^{2,0}$ representation, positivity, and
  unit normalization.

## Source correspondence

* `ER_RIS_WCNC.tex`:
  - Section II, Proposition 1, Eq. (3) (lines 109–127) and proof steps Eq. (5)
    (lines 134–141) and Eq. (8) (lines 151–156):
    `Papers.arxiv_2112_08985.cascadedGainPDF_eq_meijerG0220`,
    `Papers.arxiv_2112_08985.destinationSNRIntegralPDF`,
    `Papers.arxiv_2112_08985.destinationSNRPDF`,
    `Papers.arxiv_2112_08985.destinationSNRIntegralPDF_eq_destinationSNRPDF`,
    `Papers.arxiv_2112_08985.destinationSNRPDF_pos`,
    `Papers.arxiv_2112_08985.integral_destinationSNRPDF`.
  - Section III, Proof of Remark 1, Eq. (14) (lines 222–226):
    `Papers.arxiv_2112_08985.fixedDistanceSNRPDF`,
    `Papers.arxiv_2112_08985.fixedDistanceSNRPDF_eq_meijerG0220`,
    `Papers.arxiv_2112_08985.integral_fixedDistanceSNRPDF`.

## Formalization Notes

None (see `README.md#formalization-notes` for Remark 2).
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped Topology Real

namespace Papers.arxiv_2112_08985

/-! ### 1. Meijer-$G_{0,2}^{2,0}$ Representation of the Cascaded Fading PDF -/

/-- Exact representation of the cascaded RIS fading PDF `cascadedGainPDF L x` in terms of Meijer's
$G_{0,2}^{2,0}(x/4 \mid - ; L-1, 0)$ for all $x \in \mathbb{R}$:
$f_X(x) = \frac{1}{4 \Gamma(L)} G_{0,2}^{2,0}(x/4 \mid - ; L-1, 0)$. -/
theorem cascadedGainPDF_eq_meijerG0220 (L x : ℝ) :
    cascadedGainPDF L x = (1 / (4 * Real.Gamma L)) * meijerG0220 (L - 1) 0 (x / 4) := by
  by_cases hx : 0 < x
  · rw [cascadedGainPDF_of_pos hx, rpow_sqrt_mul_besselK_eq_meijerG0220 hx]
  · have hx0 : x ≤ 0 := not_lt.mp hx
    have hx4 : x / 4 ≤ 0 := div_nonpos_of_nonpos_of_nonneg hx0 (by norm_num)
    rw [cascadedGainPDF_of_nonpos hx0, meijerG0220_of_nonpos hx4, mul_zero]

/-- Integrability of `y ↦ y ^ (α - 1) * meijerG0220 b₁ b₂ (c * y)` on `(0, ∞)` for `-b₁ < α`,
`-b₂ < α`, and `0 < c`. -/
theorem integrableOn_Ioi_rpow_mul_meijerG0220_mul {α b₁ b₂ c : ℝ} (h₁ : -b₁ < α) (h₂ : -b₂ < α)
    (hc : 0 < c) :
    IntegrableOn (fun y : ℝ ↦ y ^ (α - 1) * meijerG0220 b₁ b₂ (c * y)) (Ioi 0) := by
  have hsub : (fun y : ℝ ↦ c * y) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext x; simp only [mem_image, mem_Ioi]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ mul_pos hc hy,
      fun hx ↦ ⟨x / c, div_pos hx hc, mul_div_cancel₀ x hc.ne'⟩⟩
  have hderiv : ∀ y : ℝ, HasDerivWithinAt (fun t : ℝ ↦ c * t) c (Ioi 0) y := fun y ↦
    (((hasDerivAt_id y).const_mul c).congr_deriv (by ring)).hasDerivWithinAt
  have hinj : InjOn (fun t : ℝ ↦ c * t) (Ioi 0) := fun _ _ _ _ heq ↦ mul_left_cancel₀ hc.ne' heq
  have hint := integrableOn_rpow_mul_meijerG0220 h₁ h₂
  rw [← hsub, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (fun y _ ↦ hderiv y) hinj] at hint
  refine IntegrableOn.congr_fun (hint.const_mul (c ^ α)⁻¹)
    (fun y (hy : 0 < y) ↦ ?_) measurableSet_Ioi
  rw [smul_eq_mul, abs_of_pos hc, Real.mul_rpow hc.le hy.le]
  have hpow : c * c ^ (α - 1) = c ^ α := by
    rw [mul_comm, ← Real.rpow_add_one hc.ne', sub_add_cancel]
  calc (c ^ α)⁻¹ * (c * (c ^ (α - 1) * y ^ (α - 1) * meijerG0220 b₁ b₂ (c * y)))
      = (c ^ α)⁻¹ * ((c * c ^ (α - 1)) * (y ^ (α - 1) * meijerG0220 b₁ b₂ (c * y))) := by ring
    _ = y ^ (α - 1) * meijerG0220 b₁ b₂ (c * y) := by
        rw [hpow, inv_mul_cancel_left₀ (Real.rpow_pos_of_pos hc α).ne']

/-! ### 2. Proposition 1: Destination SNR PDF under Location and Phase Uncertainty -/

/-- Marginal integral representation of the destination SNR probability density function
$f_D(\gamma) = \frac{1}{\bar{\gamma}} \int_{R_1^\delta}^{R_2^\delta}
y f_X\left(\frac{\gamma y}{\bar{\gamma}}\right) f_Y(y) \, dy$ for $\gamma > 0$ (and $0$ for
$\gamma \le 0$), corresponding to $\gamma_D = \bar{\gamma} X / Y$. -/
def destinationSNRIntegralPDF (L δ γBar R₁ R₂ γ : ℝ) : ℝ :=
  if 0 < γ then
    (1 / γBar) * ∫ y in Icc (R₁ ^ δ) (R₂ ^ δ),
      y * cascadedGainPDF L (γ * y / γBar) * pathLossPDF R₁ R₂ δ y
  else 0

/-- Definitional unfolding of `destinationSNRIntegralPDF`. -/
theorem destinationSNRIntegralPDF_def (L δ γBar R₁ R₂ γ : ℝ) :
    destinationSNRIntegralPDF L δ γBar R₁ R₂ γ =
      if 0 < γ then
        (1 / γBar) * ∫ y in Icc (R₁ ^ δ) (R₂ ^ δ),
          y * cascadedGainPDF L (γ * y / γBar) * pathLossPDF R₁ R₂ δ y
      else 0 := by rfl

@[simp, grind =]
theorem destinationSNRIntegralPDF_of_pos {L δ γBar R₁ R₂ γ : ℝ} (hγ : 0 < γ) :
    destinationSNRIntegralPDF L δ γBar R₁ R₂ γ =
      (1 / γBar) * ∫ y in Icc (R₁ ^ δ) (R₂ ^ δ),
        y * cascadedGainPDF L (γ * y / γBar) * pathLossPDF R₁ R₂ δ y := by
  rw [destinationSNRIntegralPDF_def, ite_eq_left hγ]

@[simp, grind =]
theorem destinationSNRIntegralPDF_of_nonpos {L δ γBar R₁ R₂ γ : ℝ} (hγ : γ ≤ 0) :
    destinationSNRIntegralPDF L δ γBar R₁ R₂ γ = 0 := by
  rw [destinationSNRIntegralPDF_def, ite_eq_right (not_lt.mpr hγ)]

/-- Closed-form Meijer-$G_{1,3}^{2,1}$ expression for the destination SNR probability density
function $f_D(\gamma)$ under location and phase estimation uncertainty for $\gamma > 0$ (and $0$
for $\gamma \le 0$). With $\alpha = 1 + 2/\delta$, the upper parameter is $1 - \alpha = -2/\delta$
and the third lower parameter is $-\alpha = -1 - 2/\delta$. -/
def destinationSNRPDF (L δ γBar R₁ R₂ γ : ℝ) : ℝ :=
  if 0 < γ then
    (1 / (2 * δ * γBar * Real.Gamma L * (R₂ ^ 2 - R₁ ^ 2))) *
      (R₂ ^ (2 + δ) * meijerG1321 (1 + 2 / δ) (L - 1) 0 (R₂ ^ δ * γ / (4 * γBar)) -
        R₁ ^ (2 + δ) * meijerG1321 (1 + 2 / δ) (L - 1) 0 (R₁ ^ δ * γ / (4 * γBar)))
  else 0

/-- Definitional unfolding of `destinationSNRPDF`. -/
theorem destinationSNRPDF_def (L δ γBar R₁ R₂ γ : ℝ) :
    destinationSNRPDF L δ γBar R₁ R₂ γ =
      if 0 < γ then
        (1 / (2 * δ * γBar * Real.Gamma L * (R₂ ^ 2 - R₁ ^ 2))) *
          (R₂ ^ (2 + δ) * meijerG1321 (1 + 2 / δ) (L - 1) 0 (R₂ ^ δ * γ / (4 * γBar)) -
            R₁ ^ (2 + δ) * meijerG1321 (1 + 2 / δ) (L - 1) 0 (R₁ ^ δ * γ / (4 * γBar)))
      else 0 := by rfl

@[simp, grind =]
theorem destinationSNRPDF_of_pos {L δ γBar R₁ R₂ γ : ℝ} (hγ : 0 < γ) :
    destinationSNRPDF L δ γBar R₁ R₂ γ =
      (1 / (2 * δ * γBar * Real.Gamma L * (R₂ ^ 2 - R₁ ^ 2))) *
        (R₂ ^ (2 + δ) * meijerG1321 (1 + 2 / δ) (L - 1) 0 (R₂ ^ δ * γ / (4 * γBar)) -
          R₁ ^ (2 + δ) * meijerG1321 (1 + 2 / δ) (L - 1) 0 (R₁ ^ δ * γ / (4 * γBar))) := by
  rw [destinationSNRPDF_def, ite_eq_left hγ]

@[simp, grind =]
theorem destinationSNRPDF_of_nonpos {L δ γBar R₁ R₂ γ : ℝ} (hγ : γ ≤ 0) :
    destinationSNRPDF L δ γBar R₁ R₂ γ = 0 := by
  rw [destinationSNRPDF_def, ite_eq_right (not_lt.mpr hγ)]

/-- Measurability of `destinationSNRPDF L δ γBar R₁ R₂`. -/
@[fun_prop]
theorem measurable_destinationSNRPDF (L δ γBar R₁ R₂ : ℝ) :
    Measurable (destinationSNRPDF L δ γBar R₁ R₂) := by
  unfold destinationSNRPDF
  exact Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const

private lemma destinationSNRPDF_eq_integral_meijerG0220 {L δ γBar R₁ R₂ γ : ℝ} (hL : 0 < L)
    (hδ : 0 < δ) (hγBar : 0 < γBar) (hR₁ : 0 ≤ R₁) (hR : R₁ ≤ R₂) (hγ : 0 < γ) :
    destinationSNRPDF L δ γBar R₁ R₂ γ =
      (1 / (2 * δ * γBar * Real.Gamma L * (R₂ ^ 2 - R₁ ^ 2))) *
        ∫ y in Icc (R₁ ^ δ) (R₂ ^ δ),
          y ^ ((1 + 2 / δ) - 1) * meijerG0220 (L - 1) 0 ((γ / (4 * γBar)) * y) := by
  have hR₂ : 0 ≤ R₂ := hR₁.trans hR
  have hR₁δ : 0 ≤ R₁ ^ δ := Real.rpow_nonneg hR₁ δ
  have hle : R₁ ^ δ ≤ R₂ ^ δ := Real.rpow_le_rpow hR₁ hR hδ.le
  have hc : 0 < γ / (4 * γBar) := div_pos hγ (mul_pos (by norm_num) hγBar)
  have h1 : -(L - 1) < 1 + 2 / δ := by
    have : 0 < 2 / δ := div_pos two_pos hδ
    linarith
  have h2 : -(0 : ℝ) < 1 + 2 / δ := by
    have : 0 < 2 / δ := div_pos two_pos hδ
    linarith
  have hα : 0 < 1 + 2 / δ := by
    have : 0 < 2 / δ := div_pos two_pos hδ
    linarith
  rw [destinationSNRPDF_of_pos hγ, integral_Icc_rpow_mul_meijerG0220 h1 h2 hα hc hR₁δ hle]
  have hpow₁ : (R₁ ^ δ) ^ (1 + 2 / δ) = R₁ ^ (2 + δ) := by
    rw [← Real.rpow_mul hR₁]; congr 1; field_simp [hδ.ne']; ring
  have hpow₂ : (R₂ ^ δ) ^ (1 + 2 / δ) = R₂ ^ (2 + δ) := by
    rw [← Real.rpow_mul hR₂]; congr 1; field_simp [hδ.ne']; ring
  have harg₁ : (γ / (4 * γBar)) * R₁ ^ δ = R₁ ^ δ * γ / (4 * γBar) := by ring
  have harg₂ : (γ / (4 * γBar)) * R₂ ^ δ = R₂ ^ δ * γ / (4 * γBar) := by ring
  rw [hpow₁, hpow₂, harg₁, harg₂]

/-- Equivalence of the marginal integral representation `destinationSNRIntegralPDF` and the
closed-form Meijer-$G_{1,3}^{2,1}$ representation `destinationSNRPDF` for $0 < L$, $0 < \delta$,
$0 < \bar{\gamma}$, and $0 \le R_1 \le R_2$. -/
theorem destinationSNRIntegralPDF_eq_destinationSNRPDF {L δ γBar R₁ R₂ : ℝ} (hL : 0 < L)
    (hδ : 0 < δ) (hγBar : 0 < γBar) (hR₁ : 0 ≤ R₁) (hR : R₁ ≤ R₂) (γ : ℝ) :
    destinationSNRIntegralPDF L δ γBar R₁ R₂ γ = destinationSNRPDF L δ γBar R₁ R₂ γ := by
  by_cases hγ : 0 < γ
  · have hR₁δ : 0 ≤ R₁ ^ δ := Real.rpow_nonneg hR₁ δ
    rw [destinationSNRIntegralPDF_of_pos hγ,
      destinationSNRPDF_eq_integral_meijerG0220 hL hδ hγBar hR₁ hR hγ]
    have hcongr : (∫ y in Icc (R₁ ^ δ) (R₂ ^ δ),
        y * cascadedGainPDF L (γ * y / γBar) * pathLossPDF R₁ R₂ δ y) =
        (1 / (2 * δ * Real.Gamma L * (R₂ ^ 2 - R₁ ^ 2))) *
          ∫ y in Icc (R₁ ^ δ) (R₂ ^ δ),
            y ^ ((1 + 2 / δ) - 1) * meijerG0220 (L - 1) 0 ((γ / (4 * γBar)) * y) := by
      rw [← integral_const_mul, integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc]
      refine setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ ?_
      have hy_pos : 0 < y := hR₁δ.trans_lt hy.1
      rw [pathLossPDF_of_mem ⟨hy.1.le, hy.2⟩, cascadedGainPDF_eq_meijerG0220]
      have hy_pow : y * y ^ (2 / δ - 1) = y ^ ((1 + 2 / δ) - 1) := by
        have ha := (Real.rpow_add hy_pos 1 (2 / δ - 1)).symm
        rw [Real.rpow_one, ← add_sub_assoc] at ha; exact ha
      have harg : (γ * y / γBar) / 4 = (γ / (4 * γBar)) * y := by ring
      have hconst : (1 / (4 * Real.Gamma L)) * (2 / (δ * (R₂ ^ 2 - R₁ ^ 2))) =
          1 / (2 * δ * Real.Gamma L * (R₂ ^ 2 - R₁ ^ 2)) := by
        rw [div_mul_div_comm, show (1 : ℝ) * 2 = 2 * 1 by ring,
          show 4 * Real.Gamma L * (δ * (R₂ ^ 2 - R₁ ^ 2)) =
            2 * (2 * δ * Real.Gamma L * (R₂ ^ 2 - R₁ ^ 2)) by ring,
          mul_div_mul_left _ _ two_ne_zero]
      rw [harg]
      calc y * (1 / (4 * Real.Gamma L) * meijerG0220 (L - 1) 0 (γ / (4 * γBar) * y)) *
              (2 * y ^ (2 / δ - 1) / (δ * (R₂ ^ 2 - R₁ ^ 2)))
          = ((1 / (4 * Real.Gamma L)) * (2 / (δ * (R₂ ^ 2 - R₁ ^ 2)))) *
              ((y * y ^ (2 / δ - 1)) * meijerG0220 (L - 1) 0 (γ / (4 * γBar) * y)) := by ring
        _ = 1 / (2 * δ * Real.Gamma L * (R₂ ^ 2 - R₁ ^ 2)) *
              (y ^ (1 + 2 / δ - 1) * meijerG0220 (L - 1) 0 (γ / (4 * γBar) * y)) := by
            rw [hconst, hy_pow]
    rw [hcongr, ← mul_assoc, one_div_mul_one_div]
    congr 2; ring
  · have hγ0 : γ ≤ 0 := not_lt.mp hγ
    rw [destinationSNRIntegralPDF_of_nonpos hγ0, destinationSNRPDF_of_nonpos hγ0]

/-- Strict positivity of the destination SNR density $f_D(\gamma) > 0$ for $0 < L$, $0 < \delta$,
$0 < \bar{\gamma}$, $0 \le R_1 < R_2$, and $\gamma > 0$. -/
theorem destinationSNRPDF_pos {L δ γBar R₁ R₂ γ : ℝ} (hL : 0 < L) (hδ : 0 < δ)
    (hγBar : 0 < γBar) (hR₁ : 0 ≤ R₁) (hR : R₁ < R₂) (hγ : 0 < γ) :
    0 < destinationSNRPDF L δ γBar R₁ R₂ γ := by
  have hR₁δ : 0 ≤ R₁ ^ δ := Real.rpow_nonneg hR₁ δ
  have hlt : R₁ ^ δ < R₂ ^ δ := Real.rpow_lt_rpow hR₁ hR hδ
  have hsq : 0 < R₂ ^ 2 - R₁ ^ 2 := by nlinarith
  have hc : 0 < γ / (4 * γBar) := div_pos hγ (mul_pos (by norm_num) hγBar)
  have h1 : -(L - 1) < 1 + 2 / δ := by
    have : 0 < 2 / δ := div_pos two_pos hδ
    linarith
  have h2 : -(0 : ℝ) < 1 + 2 / δ := by
    have : 0 < 2 / δ := div_pos two_pos hδ
    linarith
  rw [destinationSNRPDF_eq_integral_meijerG0220 hL hδ hγBar hR₁ hR.le hγ,
    integral_Icc_eq_integral_Ioc]
  refine mul_pos
    (one_div_pos.mpr (mul_pos (mul_pos (mul_pos (mul_pos two_pos hδ) hγBar)
      (Real.Gamma_pos_of_pos hL)) hsq)) ?_
  rw [setIntegral_pos_iff_support_of_nonneg_ae]
  · have hsub : Ioc (R₁ ^ δ) (R₂ ^ δ) ⊆ Function.support
        (fun y : ℝ ↦ y ^ ((1 + 2 / δ) - 1) * meijerG0220 (L - 1) 0 ((γ / (4 * γBar)) * y)) := by
      intro y hy
      have hy_pos : 0 < y := hR₁δ.trans_lt hy.1
      exact (mul_pos (Real.rpow_pos_of_pos hy_pos _)
        (meijerG0220_pos (mul_pos hc hy_pos))).ne'
    rw [inter_eq_self_of_subset_right hsub, Real.volume_Ioc]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hlt)
  · exact eventually_of_mem (self_mem_ae_restrict measurableSet_Ioc) fun y hy ↦
      mul_nonneg (Real.rpow_nonneg (hR₁δ.trans_lt hy.1).le _) (meijerG0220_nonneg (L - 1) 0 _)
  · exact (integrableOn_Ioi_rpow_mul_meijerG0220_mul h1 h2 hc).mono_set
      (fun _ hy ↦ hR₁δ.trans_lt hy.1)

/-- Nonnegativity of the destination SNR density $f_D(\gamma) \ge 0$ for $0 < L$, $0 < \delta$,
$0 < \bar{\gamma}$, $0 \le R_1 < R_2$, and all $\gamma \in \mathbb{R}$. -/
theorem destinationSNRPDF_nonneg {L δ γBar R₁ R₂ : ℝ} (hL : 0 < L) (hδ : 0 < δ)
    (hγBar : 0 < γBar) (hR₁ : 0 ≤ R₁) (hR : R₁ < R₂) (γ : ℝ) :
    0 ≤ destinationSNRPDF L δ γBar R₁ R₂ γ := by
  by_cases hγ : 0 < γ
  · exact (destinationSNRPDF_pos hL hδ hγBar hR₁ hR hγ).le
  · rw [destinationSNRPDF_of_nonpos (not_lt.mp hγ)]

private lemma integrableOn_and_integral_comp_meijerG1321 {L δ c : ℝ} (hL : 0 < L) (hδ : 0 < δ)
    (hc : 0 < c) :
    IntegrableOn (fun γ : ℝ ↦ meijerG1321 (1 + 2 / δ) (L - 1) 0 (c * γ)) (Ioi 0) ∧
      (∫ γ in Ioi (0 : ℝ), meijerG1321 (1 + 2 / δ) (L - 1) 0 (c * γ) =
        δ * Real.Gamma L / (2 * c)) := by
  have h1 : -(L - 1) < (1 : ℝ) := by linarith
  have h2 : -(0 : ℝ) < (1 : ℝ) := by norm_num
  have hα : (1 : ℝ) < 1 + 2 / δ := by
    have : 0 < 2 / δ := div_pos two_pos hδ
    linarith
  have hsub : (fun x : ℝ ↦ c * x) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext y; simp only [mem_image, mem_Ioi]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ mul_pos hc hx,
      fun hy ↦ ⟨y / c, div_pos hy hc, mul_div_cancel₀ y hc.ne'⟩⟩
  have hderiv : ∀ x : ℝ, HasDerivWithinAt (fun t : ℝ ↦ c * t) c (Ioi 0) x := fun x ↦
    (((hasDerivAt_id x).const_mul c).congr_deriv (by ring)).hasDerivWithinAt
  have hinj : InjOn (fun t : ℝ ↦ c * t) (Ioi 0) := fun _ _ _ _ h ↦ mul_left_cancel₀ hc.ne' h
  have hint_z : IntegrableOn (meijerG1321 (1 + 2 / δ) (L - 1) 0) (Ioi 0) :=
    IntegrableOn.congr_fun (integrableOn_rpow_mul_meijerG1321 h1 h2 hα)
      (fun z _ ↦ by rw [sub_self, Real.rpow_zero, one_mul]) measurableSet_Ioi
  have hint_c : IntegrableOn
      (fun γ : ℝ ↦ |c| • meijerG1321 (1 + 2 / δ) (L - 1) 0 (c * γ)) (Ioi 0) := by
    rw [← integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
      (fun x _ ↦ hderiv x) hinj, hsub]
    exact hint_z
  have hint : IntegrableOn (fun γ : ℝ ↦ meijerG1321 (1 + 2 / δ) (L - 1) 0 (c * γ)) (Ioi 0) :=
    IntegrableOn.congr_fun (hint_c.const_mul c⁻¹)
      (fun γ _ ↦ by rw [smul_eq_mul, abs_of_pos hc, inv_mul_cancel_left₀ hc.ne'])
      measurableSet_Ioi
  have heq := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun x _ ↦ hderiv x) hinj (meijerG1321 (1 + 2 / δ) (L - 1) 0)
  rw [hsub] at heq
  have hm := mellin_meijerG1321 h1 h2 hα
  have hm' : ∫ z in Ioi (0 : ℝ), meijerG1321 (1 + 2 / δ) (L - 1) 0 z =
      Real.Gamma (L - 1 + 1) * Real.Gamma (0 + 1) / (1 + 2 / δ - 1) := by
    rw [← hm]
    refine setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ ?_
    rw [sub_self, Real.rpow_zero, one_mul]
  have hrhs : ∫ γ in Ioi (0 : ℝ), |c| • meijerG1321 (1 + 2 / δ) (L - 1) 0 (c * γ) =
      c * ∫ γ in Ioi (0 : ℝ), meijerG1321 (1 + 2 / δ) (L - 1) 0 (c * γ) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun γ _ ↦ ?_
    rw [smul_eq_mul, abs_of_pos hc]
  rw [hm', hrhs, sub_add_cancel, zero_add, Real.Gamma_one, mul_one,
    add_sub_cancel_left] at heq
  refine ⟨hint, ?_⟩
  have hval : c * ∫ γ in Ioi (0 : ℝ), meijerG1321 (1 + 2 / δ) (L - 1) 0 (c * γ) =
      δ * Real.Gamma L / 2 := by
    rw [← heq]; field_simp [hδ.ne']
  calc ∫ γ in Ioi (0 : ℝ), meijerG1321 (1 + 2 / δ) (L - 1) 0 (c * γ)
      = (c * ∫ γ in Ioi (0 : ℝ), meijerG1321 (1 + 2 / δ) (L - 1) 0 (c * γ)) / c :=
        (mul_div_cancel_left₀ _ hc.ne').symm
    _ = δ * Real.Gamma L / (2 * c) := by rw [hval, div_div]

/-- Integrability of the destination SNR density $f_D$ on $(0, \infty)$ for $0 < L$, $0 < \delta$,
$0 < \bar{\gamma}$, and $0 \le R_1 < R_2$. -/
theorem integrableOn_destinationSNRPDF {L δ γBar R₁ R₂ : ℝ} (hL : 0 < L) (hδ : 0 < δ)
    (hγBar : 0 < γBar) (hR₁ : 0 ≤ R₁) (hR : R₁ < R₂) :
    IntegrableOn (destinationSNRPDF L δ γBar R₁ R₂) (Ioi 0) := by
  have hR₂ : 0 < R₂ := hR₁.trans_lt hR
  have hc₂ : 0 < R₂ ^ δ / (4 * γBar) :=
    div_pos (Real.rpow_pos_of_pos hR₂ δ) (mul_pos (by norm_num) hγBar)
  have hint₂ := ((integrableOn_and_integral_comp_meijerG1321 hL hδ hc₂).1).const_mul (R₂ ^ (2 + δ))
  rcases eq_or_lt_of_le hR₁ with rfl | hR₁pos
  · have hmul := hint₂.const_mul (1 / (2 * δ * γBar * Real.Gamma L * (R₂ ^ 2 - 0 ^ 2)))
    refine IntegrableOn.congr_fun hmul (fun γ (hγ : 0 < γ) ↦ ?_) measurableSet_Ioi
    rw [destinationSNRPDF_of_pos hγ, Real.zero_rpow (by positivity), zero_mul, sub_zero,
      show R₂ ^ δ * γ / (4 * γBar) = (R₂ ^ δ / (4 * γBar)) * γ by ring]
  · have hc₁ : 0 < R₁ ^ δ / (4 * γBar) :=
      div_pos (Real.rpow_pos_of_pos hR₁pos δ) (mul_pos (by norm_num) hγBar)
    have hint₁ :=
      ((integrableOn_and_integral_comp_meijerG1321 hL hδ hc₁).1).const_mul (R₁ ^ (2 + δ))
    have hdiff := (hint₂.sub hint₁).const_mul
      (1 / (2 * δ * γBar * Real.Gamma L * (R₂ ^ 2 - R₁ ^ 2)))
    refine IntegrableOn.congr_fun hdiff (fun γ (hγ : 0 < γ) ↦ ?_) measurableSet_Ioi
    rw [destinationSNRPDF_of_pos hγ,
      show R₂ ^ δ * γ / (4 * γBar) = (R₂ ^ δ / (4 * γBar)) * γ by ring,
      show R₁ ^ δ * γ / (4 * γBar) = (R₁ ^ δ / (4 * γBar)) * γ by ring]
    rfl

/-- Unit normalization of the destination SNR density:
$\int_0^\infty f_D(\gamma) \, d\gamma = 1$ for $0 < L$, $0 < \delta$, $0 < \bar{\gamma}$, and
$0 \le R_1 < R_2$. -/
theorem integral_destinationSNRPDF {L δ γBar R₁ R₂ : ℝ} (hL : 0 < L) (hδ : 0 < δ)
    (hγBar : 0 < γBar) (hR₁ : 0 ≤ R₁) (hR : R₁ < R₂) :
    ∫ γ in Ioi (0 : ℝ), destinationSNRPDF L δ γBar R₁ R₂ γ = 1 := by
  have hR₂ : 0 < R₂ := hR₁.trans_lt hR
  have hsq : R₂ ^ 2 - R₁ ^ 2 ≠ 0 := (sub_pos.mpr (by nlinarith)).ne'
  have hG : Real.Gamma L ≠ 0 := (Real.Gamma_pos_of_pos hL).ne'
  have hR₂δ : 0 < R₂ ^ δ := Real.rpow_pos_of_pos hR₂ δ
  have hc₂ : 0 < R₂ ^ δ / (4 * γBar) := div_pos hR₂δ (mul_pos (by norm_num) hγBar)
  have h2 := integrableOn_and_integral_comp_meijerG1321 hL hδ hc₂
  have hpow₂ : R₂ ^ (2 + δ) = R₂ ^ 2 * R₂ ^ δ := by
    rw [Real.rpow_add hR₂, Real.rpow_two]
  rcases eq_or_lt_of_le hR₁ with rfl | hR₁pos
  · have hcongr : (∫ γ in Ioi (0 : ℝ), destinationSNRPDF L δ γBar 0 R₂ γ) =
        (1 / (2 * δ * γBar * Real.Gamma L * (R₂ ^ 2 - 0 ^ 2))) *
          ∫ γ in Ioi (0 : ℝ),
            R₂ ^ (2 + δ) * meijerG1321 (1 + 2 / δ) (L - 1) 0 ((R₂ ^ δ / (4 * γBar)) * γ) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun γ (hγ : 0 < γ) ↦ ?_
      rw [destinationSNRPDF_of_pos hγ, Real.zero_rpow (by positivity), zero_mul, sub_zero,
        show R₂ ^ δ * γ / (4 * γBar) = (R₂ ^ δ / (4 * γBar)) * γ by ring]
    rw [hcongr, integral_const_mul, h2.2, hpow₂]
    field_simp [hδ.ne', hγBar.ne', hG, hsq, hR₂δ.ne']
    ring
  · have hR₁δ : 0 < R₁ ^ δ := Real.rpow_pos_of_pos hR₁pos δ
    have hc₁ : 0 < R₁ ^ δ / (4 * γBar) := div_pos hR₁δ (mul_pos (by norm_num) hγBar)
    have h1 := integrableOn_and_integral_comp_meijerG1321 hL hδ hc₁
    have hcongr : (∫ γ in Ioi (0 : ℝ), destinationSNRPDF L δ γBar R₁ R₂ γ) =
        (1 / (2 * δ * γBar * Real.Gamma L * (R₂ ^ 2 - R₁ ^ 2))) *
          ∫ γ in Ioi (0 : ℝ),
            (R₂ ^ (2 + δ) * meijerG1321 (1 + 2 / δ) (L - 1) 0 ((R₂ ^ δ / (4 * γBar)) * γ) -
              R₁ ^ (2 + δ) * meijerG1321 (1 + 2 / δ) (L - 1) 0 ((R₁ ^ δ / (4 * γBar)) * γ)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun γ (hγ : 0 < γ) ↦ ?_
      rw [destinationSNRPDF_of_pos hγ,
        show R₂ ^ δ * γ / (4 * γBar) = (R₂ ^ δ / (4 * γBar)) * γ by ring,
        show R₁ ^ δ * γ / (4 * γBar) = (R₁ ^ δ / (4 * γBar)) * γ by ring]
    rw [hcongr, integral_sub (h2.1.const_mul _) (h1.1.const_mul _),
      integral_const_mul, integral_const_mul, h2.2, h1.2]
    have hpow₁ : R₁ ^ (2 + δ) = R₁ ^ 2 * R₁ ^ δ := by
      rw [Real.rpow_add hR₁pos, Real.rpow_two]
    rw [hpow₁, hpow₂]
    field_simp [hδ.ne', hγBar.ne', hG, hsq, hR₁δ.ne', hR₂δ.ne']
    ring

/-- Small-SNR limit of the destination SNR density $f_D(\gamma)$ as $\gamma \to 0^+$ for $1 < L$,
$0 < \delta$, $0 \le R_1$, and $0 < R_2$:
$$\lim_{\gamma \to 0^+} f_D(\gamma) =
  \frac{R_2^{2+\delta} - R_1^{2+\delta}}{(2\delta + 4)(L - 1)\bar{\gamma}(R_2^2 - R_1^2)}.$$ -/
theorem tendsto_destinationSNRPDF_nhdsGT_zero {L δ γBar R₁ R₂ : ℝ} (hL : 1 < L) (hδ : 0 < δ)
    (hγBar : 0 < γBar) (hR₁ : 0 ≤ R₁) (hR₂ : 0 < R₂) :
    Tendsto (destinationSNRPDF L δ γBar R₁ R₂) (𝓝[>] 0)
      (𝓝 ((R₂ ^ (2 + δ) - R₁ ^ (2 + δ)) /
        ((2 * δ + 4) * (L - 1) * γBar * (R₂ ^ 2 - R₁ ^ 2)))) := by
  have hL1 : 0 < L - 1 := sub_pos.mpr hL
  have hα : 0 < 1 + 2 / δ := by
    have : 0 < 2 / δ := div_pos two_pos hδ
    linarith
  have hscale : ∀ R : ℝ, 0 < R →
      Tendsto (fun γ : ℝ ↦ R ^ δ * γ / (4 * γBar)) (𝓝[>] 0) (𝓝[>] 0) := by
    intro R hR
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hcont : Continuous (fun γ : ℝ ↦ R ^ δ * γ / (4 * γBar)) := by fun_prop
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with γ hγ
      exact div_pos (mul_pos (Real.rpow_pos_of_pos hR δ) hγ) (mul_pos (by norm_num) hγBar)
  have hlim₂ := ((tendsto_meijerG1321_nhdsGT_zero hα hL1).comp (hscale R₂ hR₂)).const_mul
    (R₂ ^ (2 + δ))
  have hG : Real.Gamma L = (L - 1) * Real.Gamma (L - 1) := by
    conv_lhs => rw [show L = (L - 1) + 1 by ring, Real.Gamma_add_one hL1.ne']
  have hG1 : Real.Gamma (L - 1) ≠ 0 := (Real.Gamma_pos_of_pos hL1).ne'
  rcases eq_or_lt_of_le hR₁ with rfl | hR₁pos
  · have hlim := hlim₂.const_mul (1 / (2 * δ * γBar * Real.Gamma L * (R₂ ^ 2 - 0 ^ 2)))
    have hval : (1 / (2 * δ * γBar * Real.Gamma L * (R₂ ^ 2 - 0 ^ 2))) *
        (R₂ ^ (2 + δ) * (Real.Gamma (L - 1) / (1 + 2 / δ))) =
        (R₂ ^ (2 + δ) - (0 : ℝ) ^ (2 + δ)) /
          ((2 * δ + 4) * (L - 1) * γBar * (R₂ ^ 2 - 0 ^ 2)) := by
      rw [hG, Real.zero_rpow (by positivity)]
      field_simp [hδ.ne', hG1, hL1.ne', hα.ne']
      ring
    rw [hval] at hlim
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with γ hγ
    rw [destinationSNRPDF_of_pos hγ, Real.zero_rpow (by positivity), zero_mul, sub_zero]
    rfl
  · have hlim₁ := ((tendsto_meijerG1321_nhdsGT_zero hα hL1).comp (hscale R₁ hR₁pos)).const_mul
      (R₁ ^ (2 + δ))
    have hlim := (hlim₂.sub hlim₁).const_mul
      (1 / (2 * δ * γBar * Real.Gamma L * (R₂ ^ 2 - R₁ ^ 2)))
    have hval : (1 / (2 * δ * γBar * Real.Gamma L * (R₂ ^ 2 - R₁ ^ 2))) *
        (R₂ ^ (2 + δ) * (Real.Gamma (L - 1) / (1 + 2 / δ)) -
          R₁ ^ (2 + δ) * (Real.Gamma (L - 1) / (1 + 2 / δ))) =
        (R₂ ^ (2 + δ) - R₁ ^ (2 + δ)) /
          ((2 * δ + 4) * (L - 1) * γBar * (R₂ ^ 2 - R₁ ^ 2)) := by
      rw [hG]
      field_simp [hδ.ne', hG1, hL1.ne', hα.ne']
      ring
    rw [hval] at hlim
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with γ hγ
    exact (destinationSNRPDF_of_pos hγ).symm

/-! ### 3. Remark 1 (Eq. (14)): Fixed-Distance Phase-Error-Only SNR PDF -/

/-- Destination SNR probability density function under phase estimation error alone with fixed
distances $d_{SR}$ and $d_{RD}$: $f_D(\gamma) = \frac{1}{\bar{\gamma}} f_X(\gamma / \bar{\gamma})$
(Remark 1, Eq. (14) ). -/
def fixedDistanceSNRPDF (L γBar γ : ℝ) : ℝ :=
  (1 / γBar) * cascadedGainPDF L (γ / γBar)

/-- Definitional unfolding of `fixedDistanceSNRPDF`. -/
theorem fixedDistanceSNRPDF_def (L γBar γ : ℝ) :
    fixedDistanceSNRPDF L γBar γ = (1 / γBar) * cascadedGainPDF L (γ / γBar) := by rfl

/-- Measurability of `fixedDistanceSNRPDF L γBar`. -/
@[fun_prop]
theorem measurable_fixedDistanceSNRPDF (L γBar : ℝ) :
    Measurable (fixedDistanceSNRPDF L γBar) := by
  unfold fixedDistanceSNRPDF
  exact measurable_const.mul ((measurable_cascadedGainPDF L).comp (measurable_id.div_const γBar))

/-- Meijer-$G_{0,2}^{2,0}$ representation of `fixedDistanceSNRPDF`:
$f_D(\gamma) = \frac{1}{4 \bar{\gamma} \Gamma(L)}
G_{0,2}^{2,0}(\gamma / (4 \bar{\gamma}) \mid - ; L-1, 0)$. -/
theorem fixedDistanceSNRPDF_eq_meijerG0220 (L γBar γ : ℝ) :
    fixedDistanceSNRPDF L γBar γ =
      (1 / (4 * γBar * Real.Gamma L)) * meijerG0220 (L - 1) 0 (γ / (4 * γBar)) := by
  rw [fixedDistanceSNRPDF_def, cascadedGainPDF_eq_meijerG0220, div_div, ← mul_assoc,
    one_div_mul_one_div, mul_comm γBar 4, mul_assoc, mul_left_comm γBar 4 (Real.Gamma L)]

/-- Strict positivity of `fixedDistanceSNRPDF` for $0 < L$, $0 < \bar{\gamma}$, and $0 < \gamma$. -/
theorem fixedDistanceSNRPDF_pos {L γBar γ : ℝ} (hL : 0 < L) (hγBar : 0 < γBar) (hγ : 0 < γ) :
    0 < fixedDistanceSNRPDF L γBar γ := by
  rw [fixedDistanceSNRPDF_def]
  exact mul_pos (one_div_pos.mpr hγBar) (cascadedGainPDF_pos hL (div_pos hγ hγBar))

/-- Nonnegativity of `fixedDistanceSNRPDF` for $0 < L$, $0 < \bar{\gamma}$, and all
$\gamma \in \mathbb{R}$. -/
theorem fixedDistanceSNRPDF_nonneg {L γBar : ℝ} (hL : 0 < L) (hγBar : 0 < γBar) (γ : ℝ) :
    0 ≤ fixedDistanceSNRPDF L γBar γ := by
  rw [fixedDistanceSNRPDF_def]
  exact mul_nonneg (one_div_nonneg.mpr hγBar.le) (cascadedGainPDF_nonneg hL)

/-- Integrability of `fixedDistanceSNRPDF L γBar` on $(0, \infty)$ for $0 < L$ and
$0 < \bar{\gamma}$. -/
theorem integrableOn_fixedDistanceSNRPDF {L γBar : ℝ} (hL : 0 < L) (hγBar : 0 < γBar) :
    IntegrableOn (fixedDistanceSNRPDF L γBar) (Ioi 0) := by
  have hsub : (fun x : ℝ ↦ γBar⁻¹ * x) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext y; simp only [mem_image, mem_Ioi]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ mul_pos (inv_pos.mpr hγBar) hx,
      fun hy ↦ ⟨γBar * y, mul_pos hγBar hy, inv_mul_cancel_left₀ hγBar.ne' y⟩⟩
  have hderiv : ∀ x : ℝ, HasDerivWithinAt (fun t : ℝ ↦ γBar⁻¹ * t) γBar⁻¹ (Ioi 0) x := fun x ↦
    (((hasDerivAt_id x).const_mul γBar⁻¹).congr_deriv (by ring)).hasDerivWithinAt
  have hinj : InjOn (fun t : ℝ ↦ γBar⁻¹ * t) (Ioi 0) :=
    fun _ _ _ _ h ↦ mul_left_cancel₀ (inv_ne_zero hγBar.ne') h
  have hint := integrableOn_cascadedGainPDF hL
  rw [← hsub, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (fun x _ ↦ hderiv x) hinj] at hint
  refine IntegrableOn.congr_fun hint (fun γ _ ↦ ?_) measurableSet_Ioi
  dsimp only [fixedDistanceSNRPDF]
  rw [smul_eq_mul, abs_of_pos (inv_pos.mpr hγBar), one_div, div_eq_inv_mul]

/-- Unit normalization of `fixedDistanceSNRPDF`: $\int_0^\infty f_D(\gamma) d\gamma = 1$ for
$0 < L$ and $0 < \bar{\gamma}$. -/
theorem integral_fixedDistanceSNRPDF {L γBar : ℝ} (hL : 0 < L) (hγBar : 0 < γBar) :
    ∫ γ in Ioi (0 : ℝ), fixedDistanceSNRPDF L γBar γ = 1 := by
  have hsub : (fun x : ℝ ↦ γBar⁻¹ * x) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext y; simp only [mem_image, mem_Ioi]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ mul_pos (inv_pos.mpr hγBar) hx,
      fun hy ↦ ⟨γBar * y, mul_pos hγBar hy, inv_mul_cancel_left₀ hγBar.ne' y⟩⟩
  have hderiv : ∀ x : ℝ, HasDerivWithinAt (fun t : ℝ ↦ γBar⁻¹ * t) γBar⁻¹ (Ioi 0) x := fun x ↦
    (((hasDerivAt_id x).const_mul γBar⁻¹).congr_deriv (by ring)).hasDerivWithinAt
  have hinj : InjOn (fun t : ℝ ↦ γBar⁻¹ * t) (Ioi 0) :=
    fun _ _ _ _ h ↦ mul_left_cancel₀ (inv_ne_zero hγBar.ne') h
  have heq := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun x _ ↦ hderiv x) hinj (cascadedGainPDF L)
  rw [hsub, integral_cascadedGainPDF hL] at heq
  rw [heq]
  refine setIntegral_congr_fun measurableSet_Ioi fun γ _ ↦ ?_
  dsimp only [fixedDistanceSNRPDF]
  rw [smul_eq_mul, abs_of_pos (inv_pos.mpr hγBar), one_div, div_eq_inv_mul]

end Papers.arxiv_2112_08985

end
