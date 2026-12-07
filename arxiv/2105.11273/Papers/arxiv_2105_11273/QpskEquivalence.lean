module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bingli Jiao, Mingxi Yin, Yuli Yang,
   "Application of Opportunistic Bit to Multilevel Codes", arXiv:2105.11273 (v2),
   https://arxiv.org/abs/2105.11273. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_11273.AsymptoticGain
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Axis-Aligned QPSK Multilevel Coding Derivation and $45^\circ$ Rotation Equivalence

This module formalizes the axis-aligned QPSK constellation and multilevel coding (MLC) analysis
from Section II-B (lines 260-278, Equation `(eq_QMI_L)`, and Equation `(2-7)`) of Bingli Jiao,
Mingxi Yin, and Yuli Yang, *"Application of Opportunistic Bit to Multilevel Codes"*
(`arXiv:2105.11273v2`):

* Axis-aligned QPSK constellation $\{(\pm\sqrt{\gamma}, 0), (0, \pm\sqrt{\gamma})\}$ with average
  symbol energy $\gamma$ and unit-variance complex AWGN $W_2 \sim \mathcal{CN}(0, 1)$.
* First-principles derivation of the low-level mutual information integral
  $I_{LQ}(\gamma)$ matching Equation `(eq_QMI_L)`, the high-level conditional mutual information
  $I_B(2\gamma)$, and the QPSK MLC chain rule $I_{\mathrm{QPSK}}(\gamma) = I_{LQ}(\gamma) +
  I_B(2\gamma)$.
* Area-preserving $45^\circ$ orthogonal rotation equivalence showing that axis-aligned QPSK MLC
  has the exact same total mutual information $2 I_B(\gamma)$ as conventional product-BPSK QPSK
  (Section II-B, line 260), yielding $I_{LQ}(\gamma) + I_B(2\gamma) = 2 I_B(\gamma)$.
* Exact 2D-to-1D gain doubling identity $D_T(\gamma) = 2 \Delta I_{\mathrm{1D}}(\gamma)$.

## Main declarations

* `Papers.arxiv_2105_11273.qpskAxisSymbol`,
  `Papers.arxiv_2105_11273.qpskAxisSymbol_avgEnergy`: Axis-aligned QPSK constellation and
  average symbol energy.
* `Papers.arxiv_2105_11273.qpskAxisCondPDF`,
  `Papers.arxiv_2105_11273.qpskAxisLowCondPDF`,
  `Papers.arxiv_2105_11273.qpskAxisMarginalPDF`: Conditional and marginal 2D AWGN densities.
* `Papers.arxiv_2105_11273.qpskAxisLowMI_integral`,
  `Papers.arxiv_2105_11273.qpskAxisHighCondMI_integral`,
  `Papers.arxiv_2105_11273.qpskAxisTotalMI_integral`: Shannon mutual information integrals.
* `Papers.arxiv_2105_11273.qpskAxisLowMI_integral_eq_qpskLowMutualInfo`,
  `Papers.arxiv_2105_11273.qpskAxisHighCondMI_integral_eq_bpsk`,
  `Papers.arxiv_2105_11273.qpskAxisTotalMI_integral_eq_add`: First-principles QPSK MLC
  derivations and chain rule.
* `Papers.arxiv_2105_11273.qpskAxisTotalMI_integral_eq_two_mul_bpsk`,
  `Papers.arxiv_2105_11273.qpskLowMutualInfo_add_bpsk_two_mul`,
  `Papers.arxiv_2105_11273.mutualInfoDiff2D_eq_two_mul_mutualInfoDiff1D`: $45^\circ$ rotation
  equivalence and exact 2D-to-1D OB-MLC gain doubling.
-/

@[expose] public section

namespace Papers.arxiv_2105_11273

open MeasureTheory ProbabilityTheory Real
open scoped NNReal

/-! ### Axis-Aligned QPSK Constellation and 2D AWGN Densities -/

/-- Axis-aligned QPSK constellation point in $\mathbb{R}^2 \simeq \mathbb{C}$ indexed by low-level
axis-selection bit $b_0 \in \{0, 1\}$ and high-level sign bit $b_1 \in \{0, 1\}$:
$(0,0) \mapsto (\sqrt{\gamma}, 0)$, $(0,1) \mapsto (-\sqrt{\gamma}, 0)$,
$(1,0) \mapsto (0, \sqrt{\gamma})$, $(1,1) \mapsto (0, -\sqrt{\gamma})$. -/
noncomputable def qpskAxisSymbol (γ : ℝ) (b0 b1 : Fin 2) : ℝ × ℝ :=
  if b0 = 0 then (bpskSymbol (√γ) b1, 0) else (0, bpskSymbol (√γ) b1)

theorem qpskAxisSymbol_def (γ : ℝ) (b0 b1 : Fin 2) :
    qpskAxisSymbol γ b0 b1 =
      if b0 = 0 then (bpskSymbol (√γ) b1, 0) else (0, bpskSymbol (√γ) b1) := rfl

@[simp]
theorem qpskAxisSymbol_zero_zero (γ : ℝ) : qpskAxisSymbol γ 0 0 = (√γ, 0) := by
  simp [qpskAxisSymbol, bpskSymbol_zero]

@[simp]
theorem qpskAxisSymbol_zero_one (γ : ℝ) : qpskAxisSymbol γ 0 1 = (-√γ, 0) := by
  simp [qpskAxisSymbol, bpskSymbol_one]

@[simp]
theorem qpskAxisSymbol_one_zero (γ : ℝ) : qpskAxisSymbol γ 1 0 = (0, √γ) := by
  simp [qpskAxisSymbol, bpskSymbol_zero]

@[simp]
theorem qpskAxisSymbol_one_one (γ : ℝ) : qpskAxisSymbol γ 1 1 = (0, -√γ) := by
  simp [qpskAxisSymbol, bpskSymbol_one]

/-- Every axis-aligned QPSK symbol has squared Euclidean norm $\gamma$ for $\gamma \ge 0$. -/
theorem qpskAxisSymbol_sq_sum {γ : ℝ} (hγ : 0 ≤ γ) (b0 b1 : Fin 2) :
    (qpskAxisSymbol γ b0 b1).1 ^ 2 + (qpskAxisSymbol γ b0 b1).2 ^ 2 = γ := by
  fin_cases b0 <;> fin_cases b1 <;> simp [Real.sq_sqrt hγ]

/-- The average symbol energy of the axis-aligned QPSK constellation equals $\gamma$ for
$\gamma \ge 0$. -/
theorem qpskAxisSymbol_avgEnergy {γ : ℝ} (hγ : 0 ≤ γ) :
    (1 / 4 : ℝ) * ∑ b0 : Fin 2, ∑ b1 : Fin 2,
      ((qpskAxisSymbol γ b0 b1).1 ^ 2 + (qpskAxisSymbol γ b0 b1).2 ^ 2) = γ := by
  simp only [qpskAxisSymbol_sq_sum hγ, Fin.sum_univ_two]
  ring

/-- Conditional 2D AWGN output density $p(z \mid b_0, b_1)$ for axis-aligned QPSK under unit
complex Gaussian noise $W_2 \sim \mathcal{CN}(0, 1)$ (independent $\mathcal{N}(0, 1/2)$
components). -/
noncomputable def qpskAxisCondPDF (γ : ℝ) (b0 b1 : Fin 2) (z : ℝ × ℝ) : ℝ :=
  gaussianPDFReal (qpskAxisSymbol γ b0 b1).1 (1 / 2 : ℝ≥0) z.1 *
    gaussianPDFReal (qpskAxisSymbol γ b0 b1).2 (1 / 2 : ℝ≥0) z.2

theorem qpskAxisCondPDF_def (γ : ℝ) (b0 b1 : Fin 2) (z : ℝ × ℝ) :
    qpskAxisCondPDF γ b0 b1 z =
      gaussianPDFReal (qpskAxisSymbol γ b0 b1).1 (1 / 2 : ℝ≥0) z.1 *
        gaussianPDFReal (qpskAxisSymbol γ b0 b1).2 (1 / 2 : ℝ≥0) z.2 := rfl

theorem qpskAxisCondPDF_pos (γ : ℝ) (b0 b1 : Fin 2) (z : ℝ × ℝ) :
    0 < qpskAxisCondPDF γ b0 b1 z :=
  mul_pos (gaussianPDFReal_pos _ _ _ half_nnreal_ne_zero)
    (gaussianPDFReal_pos _ _ _ half_nnreal_ne_zero)

/-- Low-level conditional density $p(z \mid b_0) = \frac{1}{2} \sum_{b_1 \in \{0,1\}}
p(z \mid b_0, b_1)$ for axis-aligned QPSK MLC. -/
noncomputable def qpskAxisLowCondPDF (γ : ℝ) (b0 : Fin 2) (z : ℝ × ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ b1 : Fin 2, qpskAxisCondPDF γ b0 b1 z

theorem qpskAxisLowCondPDF_def (γ : ℝ) (b0 : Fin 2) (z : ℝ × ℝ) :
    qpskAxisLowCondPDF γ b0 z = (1 / 2 : ℝ) * ∑ b1 : Fin 2, qpskAxisCondPDF γ b0 b1 z := rfl

theorem qpskAxisLowCondPDF_pos (γ : ℝ) (b0 : Fin 2) (z : ℝ × ℝ) :
    0 < qpskAxisLowCondPDF γ b0 z := by
  rw [qpskAxisLowCondPDF_def, Fin.sum_univ_two]
  have h0 := qpskAxisCondPDF_pos γ b0 0 z
  have h1 := qpskAxisCondPDF_pos γ b0 1 z
  linarith

/-- Marginal 2D output density $p(z) = \frac{1}{4} \sum_{b_0, b_1} p(z \mid b_0, b_1)$ for
equiprobable axis-aligned QPSK transmission. -/
noncomputable def qpskAxisMarginalPDF (γ : ℝ) (z : ℝ × ℝ) : ℝ :=
  (1 / 4 : ℝ) * ∑ b0 : Fin 2, ∑ b1 : Fin 2, qpskAxisCondPDF γ b0 b1 z

theorem qpskAxisMarginalPDF_def (γ : ℝ) (z : ℝ × ℝ) :
    qpskAxisMarginalPDF γ z =
      (1 / 4 : ℝ) * ∑ b0 : Fin 2, ∑ b1 : Fin 2, qpskAxisCondPDF γ b0 b1 z := rfl

theorem qpskAxisMarginalPDF_eq_avg_low (γ : ℝ) (z : ℝ × ℝ) :
    qpskAxisMarginalPDF γ z = (1 / 2 : ℝ) * ∑ b0 : Fin 2, qpskAxisLowCondPDF γ b0 z := by
  simp only [qpskAxisMarginalPDF_def, qpskAxisLowCondPDF_def, Fin.sum_univ_two]
  ring

theorem qpskAxisMarginalPDF_pos (γ : ℝ) (z : ℝ × ℝ) :
    0 < qpskAxisMarginalPDF γ z := by
  rw [qpskAxisMarginalPDF_eq_avg_low, Fin.sum_univ_two]
  have h0 := qpskAxisLowCondPDF_pos γ 0 z
  have h1 := qpskAxisLowCondPDF_pos γ 1 z
  linarith

/-! ### Shannon Mutual Information Integrals for QPSK MLC -/

/-- Low-level Shannon mutual information integral $I(b_0; Z)$ of axis-aligned QPSK MLC. -/
noncomputable def qpskAxisLowMI_integral (γ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ b0 : Fin 2,
    ∫ z : ℝ × ℝ,
      qpskAxisLowCondPDF γ b0 z *
        logb 2 (qpskAxisLowCondPDF γ b0 z / qpskAxisMarginalPDF γ z)

theorem qpskAxisLowMI_integral_def (γ : ℝ) :
    qpskAxisLowMI_integral γ =
      (1 / 2 : ℝ) * ∑ b0 : Fin 2,
        ∫ z : ℝ × ℝ,
          qpskAxisLowCondPDF γ b0 z *
            logb 2 (qpskAxisLowCondPDF γ b0 z / qpskAxisMarginalPDF γ z) := rfl

/-- High-level conditional Shannon mutual information integral $I(b_1; Z \mid b_0)$ of
axis-aligned QPSK MLC. -/
noncomputable def qpskAxisHighCondMI_integral (γ : ℝ) : ℝ :=
  (1 / 4 : ℝ) * ∑ b0 : Fin 2, ∑ b1 : Fin 2,
    ∫ z : ℝ × ℝ,
      qpskAxisCondPDF γ b0 b1 z *
        logb 2 (qpskAxisCondPDF γ b0 b1 z / qpskAxisLowCondPDF γ b0 z)

theorem qpskAxisHighCondMI_integral_def (γ : ℝ) :
    qpskAxisHighCondMI_integral γ =
      (1 / 4 : ℝ) * ∑ b0 : Fin 2, ∑ b1 : Fin 2,
        ∫ z : ℝ × ℝ,
          qpskAxisCondPDF γ b0 b1 z *
            logb 2 (qpskAxisCondPDF γ b0 b1 z / qpskAxisLowCondPDF γ b0 z) := rfl

/-- Total Shannon mutual information integral $I(b_0, b_1; Z)$ of axis-aligned QPSK. -/
noncomputable def qpskAxisTotalMI_integral (γ : ℝ) : ℝ :=
  (1 / 4 : ℝ) * ∑ b0 : Fin 2, ∑ b1 : Fin 2,
    ∫ z : ℝ × ℝ,
      qpskAxisCondPDF γ b0 b1 z *
        logb 2 (qpskAxisCondPDF γ b0 b1 z / qpskAxisMarginalPDF γ z)

theorem qpskAxisTotalMI_integral_def (γ : ℝ) :
    qpskAxisTotalMI_integral γ =
      (1 / 4 : ℝ) * ∑ b0 : Fin 2, ∑ b1 : Fin 2,
        ∫ z : ℝ × ℝ,
          qpskAxisCondPDF γ b0 b1 z *
            logb 2 (qpskAxisCondPDF γ b0 b1 z / qpskAxisMarginalPDF γ z) := rfl

/-! ### Private Gaussian Density, Shifting, and 1D BPSK Helpers -/

private theorem logb_two_two : logb 2 2 = 1 := by
  rw [logb, div_self (log_pos one_lt_two).ne']

private theorem gaussianPDFReal_half_eq (μ x : ℝ) :
    gaussianPDFReal μ (1 / 2 : ℝ≥0) x = (√π)⁻¹ * gaussianKernel x μ := by
  rw [gaussianPDFReal, gaussianKernel_def]
  have h1 : (2 : ℝ) * π * ((1 / 2 : ℝ≥0) : ℝ) = π := by push_cast; ring
  have h2 : (2 : ℝ) * ((1 / 2 : ℝ≥0) : ℝ) = 1 := by push_cast; ring
  rw [h1, h2, div_one]

private theorem gaussianPDFReal_half_shift (μ w : ℝ) :
    gaussianPDFReal μ (1 / 2 : ℝ≥0) (μ + w) = gaussianPDFReal 0 (1 / 2 : ℝ≥0) w := by
  rw [gaussianPDFReal_half_eq, gaussianPDFReal_half_eq, gaussianKernel_def, gaussianKernel_def]
  congr 2
  ring

private theorem integral_gaussianPDFReal_half (μ : ℝ) :
    (∫ x : ℝ, gaussianPDFReal μ (1 / 2 : ℝ≥0) x) = 1 := by
  have h := integral_add_left_eq_self (μ := (volume : Measure ℝ))
    (fun x ↦ gaussianPDFReal μ (1 / 2 : ℝ≥0) x) μ
  rw [← h]
  simp_rw [gaussianPDFReal_half_shift]
  have he := expectHalfGaussian_eq_integral_pdf (fun _ ↦ (1 : ℝ))
  simp only [mul_one, expectHalfGaussian_const] at he
  exact he.symm

private theorem integral_gaussianPDFReal_half_shift (μ : ℝ) (f : ℝ → ℝ) :
    (∫ x : ℝ, gaussianPDFReal μ (1 / 2 : ℝ≥0) x * f x) =
      expectHalfGaussian (fun w ↦ f (μ + w)) := by
  rw [expectHalfGaussian_eq_integral_pdf,
    ← integral_add_left_eq_self (μ := (volume : Measure ℝ))
      (fun x ↦ gaussianPDFReal μ (1 / 2 : ℝ≥0) x * f x) μ]
  congr 1 with w
  rw [gaussianPDFReal_half_shift]

private theorem integrable_gaussianPDFReal_half_iff (μ : ℝ) (f : ℝ → ℝ) :
    Integrable (fun x ↦ gaussianPDFReal μ (1 / 2 : ℝ≥0) x * f x) ↔
      Integrable (fun w ↦ f (μ + w)) stdHalfGaussian := by
  rw [stdHalfGaussian_def, gaussianReal_of_var_ne_zero 0 half_nnreal_ne_zero,
    integrable_withDensity_iff (measurable_gaussianPDF _ _)
      (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)]
  simp only [toReal_gaussianPDF]
  have hshift :
      Integrable (fun x ↦ gaussianPDFReal μ (1 / 2 : ℝ≥0) x * f x) ↔
        Integrable (fun w ↦ gaussianPDFReal μ (1 / 2 : ℝ≥0) (μ + w) * f (μ + w)) :=
    ((measurePreserving_add_left (volume : Measure ℝ) μ).integrable_comp_emb
      (MeasurableEquiv.addLeft μ).measurableEmbedding).symm
  rw [hshift]
  refine integrable_congr (ae_of_all _ fun w ↦ ?_)
  dsimp only
  rw [gaussianPDFReal_half_shift, mul_comm]

private theorem prodHalfGaussian_eq_withDensity :
    stdHalfGaussian.prod stdHalfGaussian =
      volume.withDensity (fun p : ℝ × ℝ ↦
        gaussianPDF 0 (1 / 2 : ℝ≥0) p.1 * gaussianPDF 0 (1 / 2 : ℝ≥0) p.2) := by
  have hm : Measurable (fun p : ℝ × ℝ ↦
      gaussianPDF 0 (1 / 2 : ℝ≥0) p.1 * gaussianPDF 0 (1 / 2 : ℝ≥0) p.2) :=
    ((measurable_gaussianPDF _ _).comp measurable_fst).mul
      ((measurable_gaussianPDF _ _).comp measurable_snd)
  have hsigma : SigmaFinite (volume.withDensity (fun p : ℝ × ℝ ↦
      gaussianPDF 0 (1 / 2 : ℝ≥0) p.1 * gaussianPDF 0 (1 / 2 : ℝ≥0) p.2)) :=
    SigmaFinite.withDensity_of_ne_top (ae_of_all _ fun p ↦
      (ENNReal.mul_lt_top gaussianPDF_lt_top gaussianPDF_lt_top).ne)
  refine Measure.prod_eq fun s t hs ht ↦ ?_
  rw [withDensity_apply _ (hs.prod ht), Measure.volume_eq_prod ℝ ℝ,
    setLIntegral_prod _ hm.aemeasurable,
    stdHalfGaussian_def, gaussianReal_of_var_ne_zero 0 half_nnreal_ne_zero,
    withDensity_apply _ hs, withDensity_apply _ ht,
    ← lintegral_mul_const _ (measurable_gaussianPDF _ _)]
  congr 1 with x
  rw [← lintegral_const_mul _ (measurable_gaussianPDF _ _)]

private theorem integral_qpsk_shift_eq_expectComplexGaussian (μ : ℝ × ℝ) (f : ℝ × ℝ → ℝ) :
    (∫ z : ℝ × ℝ,
        (gaussianPDFReal μ.1 (1 / 2 : ℝ≥0) z.1 * gaussianPDFReal μ.2 (1 / 2 : ℝ≥0) z.2) * f z) =
      expectComplexGaussian (fun w ↦ f (μ.1 + w.re, μ.2 + w.im)) := by
  let e : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) :=
    { toFun := fun p ↦ (μ.1 + p.1, μ.2 + p.2)
      invFun := fun p ↦ (-μ.1 + p.1, -μ.2 + p.2)
      left_inv := fun p ↦ by ext <;> dsimp <;> ring
      right_inv := fun p ↦ by ext <;> dsimp <;> ring
      measurable_toFun := by dsimp; fun_prop
      measurable_invFun := by dsimp; fun_prop }
  have hmp : MeasurePreserving e volume volume := by
    have heq : (e : ℝ × ℝ → ℝ × ℝ) =
        ((MeasurableEquiv.addLeft μ.1).prodCongr (MeasurableEquiv.addLeft μ.2) :
          ℝ × ℝ → ℝ × ℝ) := by
      ext p <;> rfl
    rw [Measure.volume_eq_prod ℝ ℝ, heq]
    exact (measurePreserving_add_left volume μ.1).prod (measurePreserving_add_left volume μ.2)
  have hshift := hmp.integral_comp' (fun z : ℝ × ℝ ↦
    (gaussianPDFReal μ.1 (1 / 2 : ℝ≥0) z.1 * gaussianPDFReal μ.2 (1 / 2 : ℝ≥0) z.2) * f z)
  rw [← hshift, expectComplexGaussian_eq_integral_prod, prodHalfGaussian_eq_withDensity]
  have hm : Measurable (fun p : ℝ × ℝ ↦
      gaussianPDF 0 (1 / 2 : ℝ≥0) p.1 * gaussianPDF 0 (1 / 2 : ℝ≥0) p.2) :=
    ((measurable_gaussianPDF _ _).comp measurable_fst).mul
      ((measurable_gaussianPDF _ _).comp measurable_snd)
  have hlt : ∀ᵐ p : ℝ × ℝ ∂volume,
      gaussianPDF 0 (1 / 2 : ℝ≥0) p.1 * gaussianPDF 0 (1 / 2 : ℝ≥0) p.2 < ⊤ :=
    ae_of_all _ fun p ↦ ENNReal.mul_lt_top gaussianPDF_lt_top gaussianPDF_lt_top
  rw [integral_withDensity_eq_integral_toReal_smul hm hlt]
  congr 1 with w
  rw [smul_eq_mul, ENNReal.toReal_mul, toReal_gaussianPDF, toReal_gaussianPDF]
  simp only [e, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, gaussianPDFReal_half_shift]

private theorem integrable_qpsk_shift_iff (μ : ℝ × ℝ) (f : ℝ × ℝ → ℝ) :
    Integrable (fun z : ℝ × ℝ ↦
        (gaussianPDFReal μ.1 (1 / 2 : ℝ≥0) z.1 * gaussianPDFReal μ.2 (1 / 2 : ℝ≥0) z.2) * f z) ↔
      Integrable (fun w : ℝ × ℝ ↦ f (μ.1 + w.1, μ.2 + w.2))
        (stdHalfGaussian.prod stdHalfGaussian) := by
  have hm : Measurable (fun p : ℝ × ℝ ↦
      gaussianPDF 0 (1 / 2 : ℝ≥0) p.1 * gaussianPDF 0 (1 / 2 : ℝ≥0) p.2) :=
    ((measurable_gaussianPDF _ _).comp measurable_fst).mul
      ((measurable_gaussianPDF _ _).comp measurable_snd)
  have hlt : ∀ᵐ p : ℝ × ℝ ∂volume,
      gaussianPDF 0 (1 / 2 : ℝ≥0) p.1 * gaussianPDF 0 (1 / 2 : ℝ≥0) p.2 < ⊤ :=
    ae_of_all _ fun p ↦ ENNReal.mul_lt_top gaussianPDF_lt_top gaussianPDF_lt_top
  rw [prodHalfGaussian_eq_withDensity, integrable_withDensity_iff hm hlt]
  let e : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) :=
    { toFun := fun p ↦ (μ.1 + p.1, μ.2 + p.2)
      invFun := fun p ↦ (-μ.1 + p.1, -μ.2 + p.2)
      left_inv := fun p ↦ by ext <;> dsimp <;> ring
      right_inv := fun p ↦ by ext <;> dsimp <;> ring
      measurable_toFun := by dsimp; fun_prop
      measurable_invFun := by dsimp; fun_prop }
  have hmp : MeasurePreserving e volume volume := by
    have heq : (e : ℝ × ℝ → ℝ × ℝ) =
        ((MeasurableEquiv.addLeft μ.1).prodCongr (MeasurableEquiv.addLeft μ.2) :
          ℝ × ℝ → ℝ × ℝ) := by
      ext p <;> rfl
    rw [Measure.volume_eq_prod ℝ ℝ, heq]
    exact (measurePreserving_add_left volume μ.1).prod (measurePreserving_add_left volume μ.2)
  have hshift :
      Integrable (fun z : ℝ × ℝ ↦
          (gaussianPDFReal μ.1 (1 / 2 : ℝ≥0) z.1 * gaussianPDFReal μ.2 (1 / 2 : ℝ≥0) z.2) * f z) ↔
        Integrable (fun w : ℝ × ℝ ↦
          (gaussianPDFReal μ.1 (1 / 2 : ℝ≥0) (μ.1 + w.1) *
            gaussianPDFReal μ.2 (1 / 2 : ℝ≥0) (μ.2 + w.2)) * f (μ.1 + w.1, μ.2 + w.2)) :=
    (hmp.integrable_comp_emb e.measurableEmbedding).symm
  rw [hshift]
  refine integrable_congr (ae_of_all _ fun w ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_mul, toReal_gaussianPDF, toReal_gaussianPDF,
    gaussianPDFReal_half_shift, gaussianPDFReal_half_shift, mul_comm]

/-! #### General 1D BPSK Half-Variance Mutual Information Helpers -/

private noncomputable def bpskHalfAvgPDF (a x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (gaussianPDFReal a (1 / 2 : ℝ≥0) x + gaussianPDFReal (-a) (1 / 2 : ℝ≥0) x)

private theorem bpskHalfAvgPDF_pos (a x : ℝ) : 0 < bpskHalfAvgPDF a x := by
  unfold bpskHalfAvgPDF
  have h1 := gaussianPDFReal_pos a (1 / 2 : ℝ≥0) x half_nnreal_ne_zero
  have h2 := gaussianPDFReal_pos (-a) (1 / 2 : ℝ≥0) x half_nnreal_ne_zero
  linarith

private theorem log_bpskHalf_pos_shift {a : ℝ} (ha : 0 ≤ a) (w : ℝ) :
    logb 2 (gaussianPDFReal a (1 / 2 : ℝ≥0) (a + w) / bpskHalfAvgPDF a (a + w)) =
      logb 2 2 - bpskIntegrand (2 * a ^ 2) w := by
  unfold bpskHalfAvgPDF
  rw [bpskIntegrand_def]
  rw [gaussianPDFReal_half_eq, gaussianPDFReal_half_eq]
  have hsqrt : √(2 * (2 * a ^ 2)) = 2 * a := by
    have h1 : (2 : ℝ) * (2 * a ^ 2) = (2 * a) ^ 2 := by ring
    rw [h1, Real.sqrt_sq (by linarith)]
  have hk1 : gaussianKernel (a + w) a = gaussianKernel w 0 := by
    simp only [gaussianKernel_def]; congr 2; ring
  have hk2 : gaussianKernel (a + w) (-a) = gaussianKernel w (-√(2 * (2 * a ^ 2))) := by
    rw [hsqrt]; simp only [gaussianKernel_def]; congr 2; ring
  rw [hk1, hk2]
  have hc : (√π)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_ne_zero'.mpr Real.pi_pos)
  have hk0 : 0 < gaussianKernel w 0 := gaussianKernel_pos w 0
  have hkn : 0 ≤ gaussianKernel w (-√(2 * (2 * a ^ 2))) := gaussianKernel_nonneg _ _
  have hden : 1 + gaussianKernel w (-√(2 * (2 * a ^ 2))) / gaussianKernel w 0 ≠ 0 := by
    have := div_nonneg hkn hk0.le
    linarith
  have hratio :
      (√π)⁻¹ * gaussianKernel w 0 /
        ((1 / 2 : ℝ) * ((√π)⁻¹ * gaussianKernel w 0 +
          (√π)⁻¹ * gaussianKernel w (-√(2 * (2 * a ^ 2))))) =
        2 / (1 + gaussianKernel w (-√(2 * (2 * a ^ 2))) / gaussianKernel w 0) := by
    have hsum : gaussianKernel w 0 + gaussianKernel w (-√(2 * (2 * a ^ 2))) ≠ 0 := by linarith
    field_simp [hc, hk0.ne', hsum]
  rw [hratio, logb_div two_ne_zero hden]

private theorem log_bpskHalf_neg_shift {a : ℝ} (ha : 0 ≤ a) (w : ℝ) :
    logb 2 (gaussianPDFReal (-a) (1 / 2 : ℝ≥0) (-a + w) / bpskHalfAvgPDF a (-a + w)) =
      logb 2 2 - bpskIntegrand (2 * a ^ 2) (-w) := by
  have hsymm : ∀ μ x : ℝ,
      gaussianPDFReal μ (1 / 2 : ℝ≥0) (-x) = gaussianPDFReal (-μ) (1 / 2 : ℝ≥0) x := by
    intro μ x
    rw [gaussianPDFReal_half_eq, gaussianPDFReal_half_eq, gaussianKernel_def, gaussianKernel_def]
    congr 2; ring
  have hx : -a + w = -(a + (-w)) := by ring
  have hpos := log_bpskHalf_pos_shift ha (-w)
  unfold bpskHalfAvgPDF at hpos ⊢
  rw [hx, hsymm (-a), hsymm a, neg_neg,
    add_comm (gaussianPDFReal (-a) (1 / 2 : ℝ≥0) (a + -w))]
  exact hpos

private theorem integrable_bpskHalf_pos {a : ℝ} (ha : 0 ≤ a) :
    Integrable (fun x : ℝ ↦
      gaussianPDFReal a (1 / 2 : ℝ≥0) x *
        logb 2 (gaussianPDFReal a (1 / 2 : ℝ≥0) x / bpskHalfAvgPDF a x)) := by
  rw [integrable_gaussianPDFReal_half_iff]
  have hEq :
      (fun w ↦ logb 2 (gaussianPDFReal a (1 / 2 : ℝ≥0) (a + w) / bpskHalfAvgPDF a (a + w))) =
        fun w ↦ logb 2 2 - bpskIntegrand (2 * a ^ 2) w :=
    funext (log_bpskHalf_pos_shift ha)
  rw [hEq]
  exact (integrable_const _).sub (integrable_stdHalfGaussian_bpskIntegrand _)

private theorem integrable_bpskHalf_neg {a : ℝ} (ha : 0 ≤ a) :
    Integrable (fun x : ℝ ↦
      gaussianPDFReal (-a) (1 / 2 : ℝ≥0) x *
        logb 2 (gaussianPDFReal (-a) (1 / 2 : ℝ≥0) x / bpskHalfAvgPDF a x)) := by
  rw [integrable_gaussianPDFReal_half_iff]
  have hEq :
      (fun w ↦ logb 2 (gaussianPDFReal (-a) (1 / 2 : ℝ≥0) (-a + w) /
          bpskHalfAvgPDF a (-a + w))) =
        fun w ↦ logb 2 2 - bpskIntegrand (2 * a ^ 2) (-w) :=
    funext (log_bpskHalf_neg_shift ha)
  rw [hEq]
  refine (integrable_const _).sub ?_
  have hneg : Integrable (fun w ↦ bpskIntegrand (2 * a ^ 2) (-w)) stdHalfGaussian := by
    have hcont : Continuous (fun w ↦ bpskIntegrand (2 * a ^ 2) (-w)) := by
      simp_rw [bpskIntegrand_def, gaussianKernel_def]
      refine Continuous.logb (continuous_const.add ?_) (fun w ↦ ?_)
      · exact Continuous.div (by fun_prop) (by fun_prop) (fun w ↦ by positivity)
      · have : 0 ≤ exp (-(-w - -√(2 * (2 * a ^ 2))) ^ 2) / exp (-(-w - 0) ^ 2) := by positivity
        linarith
    refine integrable_stdHalfGaussian_quad_bound.mono' hcont.aestronglyMeasurable ?_
    filter_upwards with w
    rw [Real.norm_of_nonneg (bpskIntegrand_nonneg _ (-w))]
    simpa [neg_sq] using bpskIntegrand_le_bound (2 * a ^ 2) (-w)
  exact hneg

private theorem integral_bpskHalf_pos {a : ℝ} (ha : 0 ≤ a) :
    (∫ x : ℝ, gaussianPDFReal a (1 / 2 : ℝ≥0) x *
        logb 2 (gaussianPDFReal a (1 / 2 : ℝ≥0) x / bpskHalfAvgPDF a x)) =
      bpskMutualInfo (2 * a ^ 2) := by
  rw [integral_gaussianPDFReal_half_shift, bpskMutualInfo_def]
  have hEq :
      (fun w ↦ logb 2 (gaussianPDFReal a (1 / 2 : ℝ≥0) (a + w) / bpskHalfAvgPDF a (a + w))) =
        fun w ↦ logb 2 2 - bpskIntegrand (2 * a ^ 2) w :=
    funext (log_bpskHalf_pos_shift ha)
  rw [hEq, expectHalfGaussian_def,
    integral_sub (integrable_const _) (integrable_stdHalfGaussian_bpskIntegrand _)]
  simp [expectHalfGaussian_def, Measure.real]

private theorem integral_bpskHalf_neg {a : ℝ} (ha : 0 ≤ a) :
    (∫ x : ℝ, gaussianPDFReal (-a) (1 / 2 : ℝ≥0) x *
        logb 2 (gaussianPDFReal (-a) (1 / 2 : ℝ≥0) x / bpskHalfAvgPDF a x)) =
      bpskMutualInfo (2 * a ^ 2) := by
  rw [integral_gaussianPDFReal_half_shift, bpskMutualInfo_def]
  have hEq :
      (fun w ↦ logb 2 (gaussianPDFReal (-a) (1 / 2 : ℝ≥0) (-a + w) /
          bpskHalfAvgPDF a (-a + w))) =
        fun w ↦ logb 2 2 - bpskIntegrand (2 * a ^ 2) (-w) :=
    funext (log_bpskHalf_neg_shift ha)
  rw [hEq, expectHalfGaussian_neg (fun w ↦ logb 2 2 - bpskIntegrand (2 * a ^ 2) w),
    expectHalfGaussian_def,
    integral_sub (integrable_const _) (integrable_stdHalfGaussian_bpskIntegrand _)]
  simp [expectHalfGaussian_def, Measure.real]

/-! ### First-Principles Derivation of $I_{LQ}(\gamma)$, High-Level $I_B(2\gamma)$,
  and Chain Rule -/

private theorem qpskAxisCondPDF_eq_kernel (γ : ℝ) (b0 b1 : Fin 2) (z : ℝ × ℝ) :
    qpskAxisCondPDF γ b0 b1 z =
      ((√π)⁻¹ * (√π)⁻¹) *
        complexGaussianKernel ⟨z.1, z.2⟩
          ⟨(qpskAxisSymbol γ b0 b1).1, (qpskAxisSymbol γ b0 b1).2⟩ := by
  rw [qpskAxisCondPDF_def, gaussianPDFReal_half_eq, gaussianPDFReal_half_eq,
    complexGaussianKernel_eq_mul]
  ring

private theorem complexGaussianKernel_shift (s t w : ℝ × ℝ) :
    complexGaussianKernel ⟨s.1 + w.1, s.2 + w.2⟩ ⟨t.1, t.2⟩ =
      complexGaussianKernel ⟨w.1, w.2⟩ ⟨t.1 - s.1, t.2 - s.2⟩ := by
  simp only [complexGaussianKernel_def]
  congr 2
  ring

private theorem qpskAxisLow_logRatio_shift (γ : ℝ) (b0 b1 : Fin 2) (w : ℝ × ℝ) :
    logb 2 (qpskAxisLowCondPDF γ b0 (qpskAxisSymbol γ b0 b1 + w) /
        qpskAxisMarginalPDF γ (qpskAxisSymbol γ b0 b1 + w)) =
      1 - (if b0 = 0 then
            if b1 = 0 then qpskLowIntegrand1 γ ⟨w.1, w.2⟩
            else qpskLowIntegrand2 γ ⟨w.1, w.2⟩
          else
            if b1 = 0 then qpskLowIntegrand3 γ ⟨w.1, w.2⟩
            else qpskLowIntegrand4 γ ⟨w.1, w.2⟩) := by
  have hc : (√π)⁻¹ * (√π)⁻¹ ≠ 0 := by
    have := inv_ne_zero (Real.sqrt_ne_zero'.mpr Real.pi_pos)
    exact mul_ne_zero this this
  have hlog_split : ∀ {u v : ℝ}, 0 < u → 0 < v →
      logb 2 (u / ((1 / 2 : ℝ) * (u + v))) = 1 - logb 2 (1 + v / u) := by
    intro u v hu hv
    have hden : 1 + v / u ≠ 0 := by
      have := div_pos hv hu
      linarith
    have hEq : u / ((1 / 2 : ℝ) * (u + v)) = 2 / (1 + v / u) := by
      have huv : u + v ≠ 0 := by linarith
      field_simp [hu.ne', huv]
    rw [hEq, logb_div two_ne_zero hden, logb_two_two]
  fin_cases b0 <;> fin_cases b1
  · dsimp only [Fin.zero_eta, Fin.isValue, ite_true]
    rw [qpskAxisMarginalPDF_eq_avg_low, Fin.sum_univ_two,
      hlog_split (qpskAxisLowCondPDF_pos γ 0 _) (qpskAxisLowCondPDF_pos γ 1 _),
      qpskLowIntegrand1_def]
    congr 1
    simp only [qpskAxisLowCondPDF_def, Fin.sum_univ_two, Fin.isValue,
      qpskAxisCondPDF_eq_kernel, qpskAxisSymbol_zero_zero, qpskAxisSymbol_zero_one,
      qpskAxisSymbol_one_zero, qpskAxisSymbol_one_one, Prod.fst_add, Prod.snd_add]
    have hsub : ∀ t1 t2 : ℝ,
        complexGaussianKernel ⟨√γ + w.1, 0 + w.2⟩ ⟨t1, t2⟩ =
          complexGaussianKernel ⟨w.1, w.2⟩ ⟨t1 - √γ, t2 - 0⟩ :=
      fun t1 t2 ↦ complexGaussianKernel_shift (√γ, 0) (t1, t2) w
    simp_rw [hsub]
    congr 2
    have h0 : (⟨√γ - √γ, 0 - 0⟩ : ℂ) = 0 := by apply Complex.ext <;> simp
    have h1 : (⟨-√γ - √γ, 0 - 0⟩ : ℂ) = ⟨-2 * √γ, 0⟩ := by apply Complex.ext <;> simp; ring
    have h2 : (⟨0 - √γ, √γ - 0⟩ : ℂ) = ⟨-√γ, √γ⟩ := by apply Complex.ext <;> simp
    have h3 : (⟨0 - √γ, -√γ - 0⟩ : ℂ) = ⟨-√γ, -√γ⟩ := by apply Complex.ext <;> simp
    rw [h0, h1, h2, h3]
    have hd : complexGaussianKernel ⟨w.1, w.2⟩ 0 +
        complexGaussianKernel ⟨w.1, w.2⟩ ⟨-2 * √γ, 0⟩ ≠ 0 := by
      have := complexGaussianKernel_pos ⟨w.1, w.2⟩ 0
      have := complexGaussianKernel_pos ⟨w.1, w.2⟩ ⟨-2 * √γ, 0⟩
      linarith
    field_simp [hc, hd]
  · dsimp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, ite_true, ite_false]
    rw [qpskAxisMarginalPDF_eq_avg_low, Fin.sum_univ_two,
      hlog_split (qpskAxisLowCondPDF_pos γ 0 _) (qpskAxisLowCondPDF_pos γ 1 _),
      qpskLowIntegrand2_def]
    congr 1
    simp only [qpskAxisLowCondPDF_def, Fin.sum_univ_two, Fin.isValue,
      qpskAxisCondPDF_eq_kernel, qpskAxisSymbol_zero_zero, qpskAxisSymbol_zero_one,
      qpskAxisSymbol_one_zero, qpskAxisSymbol_one_one, Prod.fst_add, Prod.snd_add]
    have hsub : ∀ t1 t2 : ℝ,
        complexGaussianKernel ⟨-√γ + w.1, 0 + w.2⟩ ⟨t1, t2⟩ =
          complexGaussianKernel ⟨w.1, w.2⟩ ⟨t1 - -√γ, t2 - 0⟩ :=
      fun t1 t2 ↦ complexGaussianKernel_shift (-√γ, 0) (t1, t2) w
    simp_rw [hsub]
    congr 2
    have h0 : (⟨√γ - -√γ, 0 - 0⟩ : ℂ) = ⟨2 * √γ, 0⟩ := by apply Complex.ext <;> simp; ring
    have h1 : (⟨-√γ - -√γ, 0 - 0⟩ : ℂ) = 0 := by apply Complex.ext <;> simp
    have h2 : (⟨0 - -√γ, √γ - 0⟩ : ℂ) = ⟨√γ, √γ⟩ := by apply Complex.ext <;> simp
    have h3 : (⟨0 - -√γ, -√γ - 0⟩ : ℂ) = ⟨√γ, -√γ⟩ := by apply Complex.ext <;> simp
    rw [h0, h1, h2, h3]
    have hd : complexGaussianKernel ⟨w.1, w.2⟩ ⟨2 * √γ, 0⟩ +
        complexGaussianKernel ⟨w.1, w.2⟩ 0 ≠ 0 := by
      have := complexGaussianKernel_pos ⟨w.1, w.2⟩ ⟨2 * √γ, 0⟩
      have := complexGaussianKernel_pos ⟨w.1, w.2⟩ 0
      linarith
    field_simp [hc, hd]
  · dsimp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, ite_true, ite_false]
    rw [qpskAxisMarginalPDF_eq_avg_low, Fin.sum_univ_two, add_comm (qpskAxisLowCondPDF γ 0 _),
      hlog_split (qpskAxisLowCondPDF_pos γ 1 _) (qpskAxisLowCondPDF_pos γ 0 _),
      qpskLowIntegrand3_def]
    congr 1
    simp only [qpskAxisLowCondPDF_def, Fin.sum_univ_two, Fin.isValue,
      qpskAxisCondPDF_eq_kernel, qpskAxisSymbol_zero_zero, qpskAxisSymbol_zero_one,
      qpskAxisSymbol_one_zero, qpskAxisSymbol_one_one, Prod.fst_add, Prod.snd_add]
    have hsub : ∀ t1 t2 : ℝ,
        complexGaussianKernel ⟨0 + w.1, √γ + w.2⟩ ⟨t1, t2⟩ =
          complexGaussianKernel ⟨w.1, w.2⟩ ⟨t1 - 0, t2 - √γ⟩ :=
      fun t1 t2 ↦ complexGaussianKernel_shift (0, √γ) (t1, t2) w
    simp_rw [hsub]
    congr 2
    have h0 : (⟨√γ - 0, 0 - √γ⟩ : ℂ) = ⟨√γ, -√γ⟩ := by apply Complex.ext <;> simp
    have h1 : (⟨-√γ - 0, 0 - √γ⟩ : ℂ) = ⟨-√γ, -√γ⟩ := by apply Complex.ext <;> simp
    have h2 : (⟨0 - 0, √γ - √γ⟩ : ℂ) = 0 := by apply Complex.ext <;> simp
    have h3 : (⟨0 - 0, -√γ - √γ⟩ : ℂ) = ⟨0, -2 * √γ⟩ := by apply Complex.ext <;> simp; ring
    rw [h0, h1, h2, h3]
    have hd : complexGaussianKernel ⟨w.1, w.2⟩ 0 +
        complexGaussianKernel ⟨w.1, w.2⟩ ⟨0, -2 * √γ⟩ ≠ 0 := by
      have := complexGaussianKernel_pos ⟨w.1, w.2⟩ 0
      have := complexGaussianKernel_pos ⟨w.1, w.2⟩ ⟨0, -2 * √γ⟩
      linarith
    field_simp [hc, hd]
  · dsimp only [Fin.mk_one, Fin.isValue, ite_false]
    rw [qpskAxisMarginalPDF_eq_avg_low, Fin.sum_univ_two, add_comm (qpskAxisLowCondPDF γ 0 _),
      hlog_split (qpskAxisLowCondPDF_pos γ 1 _) (qpskAxisLowCondPDF_pos γ 0 _),
      qpskLowIntegrand4_def]
    congr 1
    simp only [qpskAxisLowCondPDF_def, Fin.sum_univ_two, Fin.isValue,
      qpskAxisCondPDF_eq_kernel, qpskAxisSymbol_zero_zero, qpskAxisSymbol_zero_one,
      qpskAxisSymbol_one_zero, qpskAxisSymbol_one_one, Prod.fst_add, Prod.snd_add]
    have hsub : ∀ t1 t2 : ℝ,
        complexGaussianKernel ⟨0 + w.1, -√γ + w.2⟩ ⟨t1, t2⟩ =
          complexGaussianKernel ⟨w.1, w.2⟩ ⟨t1 - 0, t2 - -√γ⟩ :=
      fun t1 t2 ↦ complexGaussianKernel_shift (0, -√γ) (t1, t2) w
    simp_rw [hsub]
    congr 2
    have h0 : (⟨√γ - 0, 0 - -√γ⟩ : ℂ) = ⟨√γ, √γ⟩ := by apply Complex.ext <;> simp
    have h1 : (⟨-√γ - 0, 0 - -√γ⟩ : ℂ) = ⟨-√γ, √γ⟩ := by apply Complex.ext <;> simp
    have h2 : (⟨0 - 0, √γ - -√γ⟩ : ℂ) = ⟨0, 2 * √γ⟩ := by apply Complex.ext <;> simp; ring
    have h3 : (⟨0 - 0, -√γ - -√γ⟩ : ℂ) = 0 := by apply Complex.ext <;> simp
    rw [h0, h1, h2, h3]
    have hd : complexGaussianKernel ⟨w.1, w.2⟩ ⟨0, 2 * √γ⟩ +
        complexGaussianKernel ⟨w.1, w.2⟩ 0 ≠ 0 := by
      have := complexGaussianKernel_pos ⟨w.1, w.2⟩ ⟨0, 2 * √γ⟩
      have := complexGaussianKernel_pos ⟨w.1, w.2⟩ 0
      linarith
    field_simp [hc, hd]

private theorem integrable_qpskLowIntegrand_pair (γ : ℝ) (b0 b1 : Fin 2) :
    Integrable (fun p : ℝ × ℝ ↦
      if b0 = 0 then
        if b1 = 0 then qpskLowIntegrand1 γ ⟨p.1, p.2⟩
        else qpskLowIntegrand2 γ ⟨p.1, p.2⟩
      else
        if b1 = 0 then qpskLowIntegrand3 γ ⟨p.1, p.2⟩
        else qpskLowIntegrand4 γ ⟨p.1, p.2⟩) (stdHalfGaussian.prod stdHalfGaussian) := by
  have hcont_kern : ∀ a : ℂ, Continuous (fun p : ℝ × ℝ ↦ complexGaussianKernel ⟨p.1, p.2⟩ a) := by
    intro a
    simp_rw [complexGaussianKernel_def]
    fun_prop
  have hcont_log : ∀ a b c d : ℂ,
      Continuous (fun p : ℝ × ℝ ↦
        logb 2 (1 + (complexGaussianKernel ⟨p.1, p.2⟩ a + complexGaussianKernel ⟨p.1, p.2⟩ b) /
          (complexGaussianKernel ⟨p.1, p.2⟩ c + complexGaussianKernel ⟨p.1, p.2⟩ d))) := by
    intro a b c d
    refine Continuous.logb (continuous_const.add ?_) (fun p ↦ ?_)
    · exact ((hcont_kern a).add (hcont_kern b)).div ((hcont_kern c).add (hcont_kern d))
        (fun p ↦ (add_pos (complexGaussianKernel_pos _ _) (complexGaussianKernel_pos _ _)).ne')
    · have := div_pos (add_pos (complexGaussianKernel_pos ⟨p.1, p.2⟩ a)
          (complexGaussianKernel_pos ⟨p.1, p.2⟩ b))
        (add_pos (complexGaussianKernel_pos ⟨p.1, p.2⟩ c) (complexGaussianKernel_pos ⟨p.1, p.2⟩ d))
      linarith
  fin_cases b0 <;> fin_cases b1
  · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte]
    refine integrable_prodHalfGaussian_quadBound2D.mono'
      (hcont_log _ _ _ _).aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_of_nonneg (qpskLowIntegrand1_nonneg γ ⟨p.1, p.2⟩)]
    exact qpskLowIntegrand1_le_quadBound2D γ p
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    refine integrable_prodHalfGaussian_quadBound2D.mono'
      (hcont_log _ _ _ _).aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_of_nonneg (qpskLowIntegrand2_nonneg γ ⟨p.1, p.2⟩)]
    exact qpskLowIntegrand2_le_quadBound2D γ p
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    refine integrable_prodHalfGaussian_quadBound2D.mono'
      (hcont_log _ _ _ _).aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_of_nonneg (qpskLowIntegrand3_nonneg γ ⟨p.1, p.2⟩)]
    exact qpskLowIntegrand3_le_quadBound2D γ p
  · simp only [Fin.mk_one, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    refine integrable_prodHalfGaussian_quadBound2D.mono'
      (hcont_log _ _ _ _).aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_of_nonneg (qpskLowIntegrand4_nonneg γ ⟨p.1, p.2⟩)]
    exact qpskLowIntegrand4_le_quadBound2D γ p

private theorem integrable_qpskAxisCondPDF_mul_lowLog (γ : ℝ) (b0 b1 : Fin 2) :
    Integrable (fun z : ℝ × ℝ ↦
      qpskAxisCondPDF γ b0 b1 z *
        logb 2 (qpskAxisLowCondPDF γ b0 z / qpskAxisMarginalPDF γ z)) := by
  simp_rw [qpskAxisCondPDF_def]
  rw [integrable_qpsk_shift_iff]
  have hEq :
      (fun w : ℝ × ℝ ↦
        logb 2 (qpskAxisLowCondPDF γ b0 ((qpskAxisSymbol γ b0 b1).1 + w.1,
            (qpskAxisSymbol γ b0 b1).2 + w.2) /
          qpskAxisMarginalPDF γ ((qpskAxisSymbol γ b0 b1).1 + w.1,
            (qpskAxisSymbol γ b0 b1).2 + w.2))) =
        fun w : ℝ × ℝ ↦
          1 - (if b0 = 0 then
                if b1 = 0 then qpskLowIntegrand1 γ ⟨w.1, w.2⟩
                else qpskLowIntegrand2 γ ⟨w.1, w.2⟩
              else
                if b1 = 0 then qpskLowIntegrand3 γ ⟨w.1, w.2⟩
                else qpskLowIntegrand4 γ ⟨w.1, w.2⟩) := by
    ext w
    exact qpskAxisLow_logRatio_shift γ b0 b1 w
  rw [hEq]
  exact (integrable_const _).sub (integrable_qpskLowIntegrand_pair γ b0 b1)

/-- **Derivation of Equation `(eq_QMI_L)` (Section II-B, lines 263-271)**:
For $\gamma \ge 0$, the low-level Shannon mutual information integral of axis-aligned QPSK MLC
equals the complex Gaussian expectation formula $I_{LQ}(\gamma)$. -/
theorem qpskAxisLowMI_integral_eq_qpskLowMutualInfo (γ : ℝ) :
    qpskAxisLowMI_integral γ = qpskLowMutualInfo γ := by
  have hterm : ∀ b0 b1 : Fin 2,
      (∫ z : ℝ × ℝ, qpskAxisCondPDF γ b0 b1 z *
          logb 2 (qpskAxisLowCondPDF γ b0 z / qpskAxisMarginalPDF γ z)) =
        1 - expectComplexGaussian
          (if b0 = 0 then
            if b1 = 0 then qpskLowIntegrand1 γ else qpskLowIntegrand2 γ
          else
            if b1 = 0 then qpskLowIntegrand3 γ else qpskLowIntegrand4 γ) := by
    intro b0 b1
    simp_rw [qpskAxisCondPDF_def]
    rw [integral_qpsk_shift_eq_expectComplexGaussian]
    have hEq :
        (fun w : ℂ ↦
          logb 2 (qpskAxisLowCondPDF γ b0 ((qpskAxisSymbol γ b0 b1).1 + w.re,
              (qpskAxisSymbol γ b0 b1).2 + w.im) /
            qpskAxisMarginalPDF γ ((qpskAxisSymbol γ b0 b1).1 + w.re,
              (qpskAxisSymbol γ b0 b1).2 + w.im))) =
          fun w : ℂ ↦
            1 - (if b0 = 0 then
                  if b1 = 0 then qpskLowIntegrand1 γ w else qpskLowIntegrand2 γ w
                else
                  if b1 = 0 then qpskLowIntegrand3 γ w else qpskLowIntegrand4 γ w) := by
      ext w
      exact qpskAxisLow_logRatio_shift γ b0 b1 (w.re, w.im)
    rw [hEq, expectComplexGaussian_eq_integral_prod]
    have hint : Integrable (fun p : ℝ × ℝ ↦
        (if b0 = 0 then
          if b1 = 0 then qpskLowIntegrand1 γ else qpskLowIntegrand2 γ
        else
          if b1 = 0 then qpskLowIntegrand3 γ else qpskLowIntegrand4 γ) ⟨p.1, p.2⟩)
        (stdHalfGaussian.prod stdHalfGaussian) := by
      fin_cases b0 <;> fin_cases b1 <;>
        [simpa using integrable_qpskLowIntegrand_pair γ 0 0;
         simpa using integrable_qpskLowIntegrand_pair γ 0 1;
         simpa using integrable_qpskLowIntegrand_pair γ 1 0;
         simpa using integrable_qpskLowIntegrand_pair γ 1 1]
    have hsub := integral_sub (integrable_const (1 : ℝ)) hint
    have hrew :
        (fun p : ℝ × ℝ ↦
          1 - (if b0 = 0 then
                if b1 = 0 then qpskLowIntegrand1 γ ⟨p.1, p.2⟩
                else qpskLowIntegrand2 γ ⟨p.1, p.2⟩
              else
                if b1 = 0 then qpskLowIntegrand3 γ ⟨p.1, p.2⟩
                else qpskLowIntegrand4 γ ⟨p.1, p.2⟩)) =
          fun p : ℝ × ℝ ↦
            1 - (if b0 = 0 then
                  if b1 = 0 then qpskLowIntegrand1 γ else qpskLowIntegrand2 γ
                else
                  if b1 = 0 then qpskLowIntegrand3 γ else qpskLowIntegrand4 γ) ⟨p.1, p.2⟩ := by
      fin_cases b0 <;> fin_cases b1 <;> rfl
    rw [hrew, hsub]
    simp [expectComplexGaussian_eq_integral_prod, Measure.real]
  have havg : ∀ b0 : Fin 2,
      (∫ z : ℝ × ℝ, qpskAxisLowCondPDF γ b0 z *
          logb 2 (qpskAxisLowCondPDF γ b0 z / qpskAxisMarginalPDF γ z)) =
        (1 / 2 : ℝ) *
          ((∫ z : ℝ × ℝ, qpskAxisCondPDF γ b0 0 z *
              logb 2 (qpskAxisLowCondPDF γ b0 z / qpskAxisMarginalPDF γ z)) +
            ∫ z : ℝ × ℝ, qpskAxisCondPDF γ b0 1 z *
              logb 2 (qpskAxisLowCondPDF γ b0 z / qpskAxisMarginalPDF γ z)) := by
    intro b0
    rw [← integral_add (integrable_qpskAxisCondPDF_mul_lowLog γ b0 0)
        (integrable_qpskAxisCondPDF_mul_lowLog γ b0 1), ← integral_const_mul]
    congr 1 with z
    simp only [qpskAxisLowCondPDF_def, Fin.sum_univ_two]
    ring
  rw [qpskAxisLowMI_integral_def, Fin.sum_univ_two, havg 0, havg 1,
    hterm 0 0, hterm 0 1, hterm 1 0, hterm 1 1, qpskLowMutualInfo_def]
  simp only [Fin.reduceEq, ↓reduceIte]
  ring

private theorem qpskAxisHigh_integrand_eq (γ : ℝ) (b0 b1 : Fin 2) (z : ℝ × ℝ) :
    qpskAxisCondPDF γ b0 b1 z * logb 2 (qpskAxisCondPDF γ b0 b1 z / qpskAxisLowCondPDF γ b0 z) =
      if b0 = 0 then
        (gaussianPDFReal (bpskSymbol (√γ) b1) (1 / 2 : ℝ≥0) z.1 *
          logb 2 (gaussianPDFReal (bpskSymbol (√γ) b1) (1 / 2 : ℝ≥0) z.1 /
            bpskHalfAvgPDF (√γ) z.1)) * gaussianPDFReal 0 (1 / 2 : ℝ≥0) z.2
      else
        gaussianPDFReal 0 (1 / 2 : ℝ≥0) z.1 *
          (gaussianPDFReal (bpskSymbol (√γ) b1) (1 / 2 : ℝ≥0) z.2 *
            logb 2 (gaussianPDFReal (bpskSymbol (√γ) b1) (1 / 2 : ℝ≥0) z.2 /
              bpskHalfAvgPDF (√γ) z.2)) := by
  fin_cases b0 <;> fin_cases b1
  · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte]
    have h2 : gaussianPDFReal 0 (1 / 2 : ℝ≥0) z.2 ≠ 0 :=
      (gaussianPDFReal_pos 0 (1 / 2 : ℝ≥0) z.2 half_nnreal_ne_zero).ne'
    simp only [qpskAxisCondPDF_def, qpskAxisLowCondPDF_def, Fin.sum_univ_two, Fin.isValue,
      qpskAxisSymbol_zero_zero, qpskAxisSymbol_zero_one, bpskSymbol_zero, bpskHalfAvgPDF]
    have hfac :
        (1 / 2 : ℝ) * (gaussianPDFReal (√γ) (1 / 2 : ℝ≥0) z.1 *
            gaussianPDFReal 0 (1 / 2 : ℝ≥0) z.2 +
          gaussianPDFReal (-√γ) (1 / 2 : ℝ≥0) z.1 * gaussianPDFReal 0 (1 / 2 : ℝ≥0) z.2) =
          ((1 / 2 : ℝ) * (gaussianPDFReal (√γ) (1 / 2 : ℝ≥0) z.1 +
            gaussianPDFReal (-√γ) (1 / 2 : ℝ≥0) z.1)) * gaussianPDFReal 0 (1 / 2 : ℝ≥0) z.2 := by
      ring
    rw [hfac, mul_div_mul_right _ _ h2]
    ring
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, ↓reduceIte]
    have h2 : gaussianPDFReal 0 (1 / 2 : ℝ≥0) z.2 ≠ 0 :=
      (gaussianPDFReal_pos 0 (1 / 2 : ℝ≥0) z.2 half_nnreal_ne_zero).ne'
    simp only [qpskAxisCondPDF_def, qpskAxisLowCondPDF_def, Fin.sum_univ_two, Fin.isValue,
      qpskAxisSymbol_zero_zero, qpskAxisSymbol_zero_one, bpskSymbol_one, bpskHalfAvgPDF]
    have hfac :
        (1 / 2 : ℝ) * (gaussianPDFReal (√γ) (1 / 2 : ℝ≥0) z.1 *
            gaussianPDFReal 0 (1 / 2 : ℝ≥0) z.2 +
          gaussianPDFReal (-√γ) (1 / 2 : ℝ≥0) z.1 * gaussianPDFReal 0 (1 / 2 : ℝ≥0) z.2) =
          ((1 / 2 : ℝ) * (gaussianPDFReal (√γ) (1 / 2 : ℝ≥0) z.1 +
            gaussianPDFReal (-√γ) (1 / 2 : ℝ≥0) z.1)) * gaussianPDFReal 0 (1 / 2 : ℝ≥0) z.2 := by
      ring
    rw [hfac, mul_div_mul_right _ _ h2]
    ring
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    have h1 : gaussianPDFReal 0 (1 / 2 : ℝ≥0) z.1 ≠ 0 :=
      (gaussianPDFReal_pos 0 (1 / 2 : ℝ≥0) z.1 half_nnreal_ne_zero).ne'
    simp only [qpskAxisCondPDF_def, qpskAxisLowCondPDF_def, Fin.sum_univ_two, Fin.isValue,
      qpskAxisSymbol_one_zero, qpskAxisSymbol_one_one, bpskSymbol_zero, bpskHalfAvgPDF]
    have hfac :
        (1 / 2 : ℝ) * (gaussianPDFReal 0 (1 / 2 : ℝ≥0) z.1 *
            gaussianPDFReal (√γ) (1 / 2 : ℝ≥0) z.2 +
          gaussianPDFReal 0 (1 / 2 : ℝ≥0) z.1 * gaussianPDFReal (-√γ) (1 / 2 : ℝ≥0) z.2) =
          gaussianPDFReal 0 (1 / 2 : ℝ≥0) z.1 *
            ((1 / 2 : ℝ) * (gaussianPDFReal (√γ) (1 / 2 : ℝ≥0) z.2 +
              gaussianPDFReal (-√γ) (1 / 2 : ℝ≥0) z.2)) := by
      ring
    rw [hfac, mul_div_mul_left _ _ h1]
    ring
  · simp only [Fin.mk_one, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    have h1 : gaussianPDFReal 0 (1 / 2 : ℝ≥0) z.1 ≠ 0 :=
      (gaussianPDFReal_pos 0 (1 / 2 : ℝ≥0) z.1 half_nnreal_ne_zero).ne'
    simp only [qpskAxisCondPDF_def, qpskAxisLowCondPDF_def, Fin.sum_univ_two, Fin.isValue,
      qpskAxisSymbol_one_zero, qpskAxisSymbol_one_one, bpskSymbol_one, bpskHalfAvgPDF]
    have hfac :
        (1 / 2 : ℝ) * (gaussianPDFReal 0 (1 / 2 : ℝ≥0) z.1 *
            gaussianPDFReal (√γ) (1 / 2 : ℝ≥0) z.2 +
          gaussianPDFReal 0 (1 / 2 : ℝ≥0) z.1 * gaussianPDFReal (-√γ) (1 / 2 : ℝ≥0) z.2) =
          gaussianPDFReal 0 (1 / 2 : ℝ≥0) z.1 *
            ((1 / 2 : ℝ) * (gaussianPDFReal (√γ) (1 / 2 : ℝ≥0) z.2 +
              gaussianPDFReal (-√γ) (1 / 2 : ℝ≥0) z.2)) := by
      ring
    rw [hfac, mul_div_mul_left _ _ h1]
    ring

private theorem integrable_qpskAxisCondPDF_mul_highLog {γ : ℝ} (b0 b1 : Fin 2) :
    Integrable (fun z : ℝ × ℝ ↦
      qpskAxisCondPDF γ b0 b1 z *
        logb 2 (qpskAxisCondPDF γ b0 b1 z / qpskAxisLowCondPDF γ b0 z)) := by
  have hsq : 0 ≤ √γ := Real.sqrt_nonneg γ
  rw [Measure.volume_eq_prod ℝ ℝ]
  have hfun := funext (qpskAxisHigh_integrand_eq γ b0 b1)
  rw [hfun]
  fin_cases b0 <;> fin_cases b1
  · simpa [bpskSymbol_zero] using
      (integrable_bpskHalf_pos hsq).mul_prod (integrable_gaussianPDFReal 0 (1 / 2 : ℝ≥0))
  · simpa [bpskSymbol_one] using
      (integrable_bpskHalf_neg hsq).mul_prod (integrable_gaussianPDFReal 0 (1 / 2 : ℝ≥0))
  · simpa [bpskSymbol_zero] using
      (integrable_gaussianPDFReal 0 (1 / 2 : ℝ≥0)).mul_prod (integrable_bpskHalf_pos hsq)
  · simpa [bpskSymbol_one] using
      (integrable_gaussianPDFReal 0 (1 / 2 : ℝ≥0)).mul_prod (integrable_bpskHalf_neg hsq)

/-- **High-Level QPSK MLC Mutual Information (Section II-B, line 274)**:
For $\gamma \ge 0$, conditioning on the axis-selection bit $b_0$ leaves a 1D BPSK channel of
amplitude $\sqrt{\gamma}$ and noise variance $1/2$ (SNR $2\gamma$), so
$I(b_1; Z \mid b_0) = I_B(2\gamma)$. -/
theorem qpskAxisHighCondMI_integral_eq_bpsk {γ : ℝ} (hγ : 0 ≤ γ) :
    qpskAxisHighCondMI_integral γ = bpskMutualInfo (2 * γ) := by
  have hsq : 0 ≤ √γ := Real.sqrt_nonneg γ
  have hterm : ∀ b0 b1 : Fin 2,
      (∫ z : ℝ × ℝ, qpskAxisCondPDF γ b0 b1 z *
          logb 2 (qpskAxisCondPDF γ b0 b1 z / qpskAxisLowCondPDF γ b0 z)) =
        bpskMutualInfo (2 * γ) := by
    intro b0 b1
    have hfun := funext (qpskAxisHigh_integrand_eq γ b0 b1)
    rw [hfun, Measure.volume_eq_prod ℝ ℝ]
    fin_cases b0 <;> fin_cases b1
    · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, bpskSymbol_zero]
      rw [integral_prod_mul (f := fun x ↦ gaussianPDFReal (√γ) (1 / 2 : ℝ≥0) x *
          logb 2 (gaussianPDFReal (√γ) (1 / 2 : ℝ≥0) x / bpskHalfAvgPDF (√γ) x))
          (g := fun y ↦ gaussianPDFReal 0 (1 / 2 : ℝ≥0) y),
        integral_bpskHalf_pos hsq, integral_gaussianPDFReal_half, Real.sq_sqrt hγ, mul_one]
    · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, ↓reduceIte, bpskSymbol_one]
      rw [integral_prod_mul (f := fun x ↦ gaussianPDFReal (-√γ) (1 / 2 : ℝ≥0) x *
          logb 2 (gaussianPDFReal (-√γ) (1 / 2 : ℝ≥0) x / bpskHalfAvgPDF (√γ) x))
          (g := fun y ↦ gaussianPDFReal 0 (1 / 2 : ℝ≥0) y),
        integral_bpskHalf_neg hsq, integral_gaussianPDFReal_half, Real.sq_sqrt hγ, mul_one]
    · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceEq, ↓reduceIte, bpskSymbol_zero]
      rw [integral_prod_mul (f := fun x ↦ gaussianPDFReal 0 (1 / 2 : ℝ≥0) x)
          (g := fun y ↦ gaussianPDFReal (√γ) (1 / 2 : ℝ≥0) y *
            logb 2 (gaussianPDFReal (√γ) (1 / 2 : ℝ≥0) y / bpskHalfAvgPDF (√γ) y)),
        integral_bpskHalf_pos hsq, integral_gaussianPDFReal_half, Real.sq_sqrt hγ, one_mul]
    · simp only [Fin.mk_one, Fin.isValue, Fin.reduceEq, ↓reduceIte, bpskSymbol_one]
      rw [integral_prod_mul (f := fun x ↦ gaussianPDFReal 0 (1 / 2 : ℝ≥0) x)
          (g := fun y ↦ gaussianPDFReal (-√γ) (1 / 2 : ℝ≥0) y *
            logb 2 (gaussianPDFReal (-√γ) (1 / 2 : ℝ≥0) y / bpskHalfAvgPDF (√γ) y)),
        integral_bpskHalf_neg hsq, integral_gaussianPDFReal_half, Real.sq_sqrt hγ, one_mul]
  rw [qpskAxisHighCondMI_integral_def]
  simp_rw [hterm, Fin.sum_univ_two]
  ring

/-- **QPSK MLC Chain Rule (Section II-B, lines 260-275)**:
For $\gamma \ge 0$, the total Shannon mutual information of axis-aligned QPSK decomposes into the
sum of its low-level and high-level mutual informations:
$I(b_0, b_1; Z) = I_{LQ}(\gamma) + I_B(2\gamma)$. -/
theorem qpskAxisTotalMI_integral_eq_add {γ : ℝ} (hγ : 0 ≤ γ) :
    qpskAxisTotalMI_integral γ = qpskLowMutualInfo γ + bpskMutualInfo (2 * γ) := by
  rw [← qpskAxisLowMI_integral_eq_qpskLowMutualInfo γ,
    ← qpskAxisHighCondMI_integral_eq_bpsk hγ]
  have hsplit : ∀ b0 b1 : Fin 2,
      (∫ z : ℝ × ℝ, qpskAxisCondPDF γ b0 b1 z *
          logb 2 (qpskAxisCondPDF γ b0 b1 z / qpskAxisMarginalPDF γ z)) =
        (∫ z : ℝ × ℝ, qpskAxisCondPDF γ b0 b1 z *
            logb 2 (qpskAxisLowCondPDF γ b0 z / qpskAxisMarginalPDF γ z)) +
          ∫ z : ℝ × ℝ, qpskAxisCondPDF γ b0 b1 z *
            logb 2 (qpskAxisCondPDF γ b0 b1 z / qpskAxisLowCondPDF γ b0 z) := by
    intro b0 b1
    have hfun :
        (fun z : ℝ × ℝ ↦ qpskAxisCondPDF γ b0 b1 z *
            logb 2 (qpskAxisCondPDF γ b0 b1 z / qpskAxisMarginalPDF γ z)) =
          fun z : ℝ × ℝ ↦
            qpskAxisCondPDF γ b0 b1 z *
              logb 2 (qpskAxisLowCondPDF γ b0 z / qpskAxisMarginalPDF γ z) +
            qpskAxisCondPDF γ b0 b1 z *
              logb 2 (qpskAxisCondPDF γ b0 b1 z / qpskAxisLowCondPDF γ b0 z) := by
      ext z
      have h1 := div_pos (qpskAxisLowCondPDF_pos γ b0 z) (qpskAxisMarginalPDF_pos γ z)
      have h2 := div_pos (qpskAxisCondPDF_pos γ b0 b1 z) (qpskAxisLowCondPDF_pos γ b0 z)
      have hprod :
          qpskAxisCondPDF γ b0 b1 z / qpskAxisMarginalPDF γ z =
            (qpskAxisLowCondPDF γ b0 z / qpskAxisMarginalPDF γ z) *
              (qpskAxisCondPDF γ b0 b1 z / qpskAxisLowCondPDF γ b0 z) := by
        have hl := (qpskAxisLowCondPDF_pos γ b0 z).ne'
        have hm := (qpskAxisMarginalPDF_pos γ z).ne'
        field_simp [hl, hm]
      rw [hprod, logb_mul h1.ne' h2.ne', mul_add]
    rw [hfun, integral_add (integrable_qpskAxisCondPDF_mul_lowLog γ b0 b1)
      (integrable_qpskAxisCondPDF_mul_highLog b0 b1)]
  have havg : ∀ b0 : Fin 2,
      (1 / 2 : ℝ) *
          ((∫ z : ℝ × ℝ, qpskAxisCondPDF γ b0 0 z *
              logb 2 (qpskAxisLowCondPDF γ b0 z / qpskAxisMarginalPDF γ z)) +
            ∫ z : ℝ × ℝ, qpskAxisCondPDF γ b0 1 z *
              logb 2 (qpskAxisLowCondPDF γ b0 z / qpskAxisMarginalPDF γ z)) =
        ∫ z : ℝ × ℝ, qpskAxisLowCondPDF γ b0 z *
          logb 2 (qpskAxisLowCondPDF γ b0 z / qpskAxisMarginalPDF γ z) := by
    intro b0
    rw [← integral_add (integrable_qpskAxisCondPDF_mul_lowLog γ b0 0)
        (integrable_qpskAxisCondPDF_mul_lowLog γ b0 1), ← integral_const_mul]
    congr 1 with z
    simp only [qpskAxisLowCondPDF_def, Fin.sum_univ_two]
    ring
  rw [qpskAxisTotalMI_integral_def, qpskAxisLowMI_integral_def, qpskAxisHighCondMI_integral_def]
  simp_rw [hsplit]
  conv_lhs => rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  conv_rhs => rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  rw [← havg 0, ← havg 1]
  ring

/-! ### $45^\circ$ Orthogonal Rotation Equivalence and Exact 2D-to-1D Gain Doubling -/

private noncomputable def rot45InvLinear : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) where
  toFun p := ((p.1 + p.2) / √2, (-p.1 + p.2) / √2)
  map_add' p q := by ext <;> dsimp <;> ring
  map_smul' c p := by ext <;> dsimp <;> ring

private noncomputable def rot45Linear : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) where
  toFun p := ((p.1 - p.2) / √2, (p.1 + p.2) / √2)
  map_add' p q := by ext <;> dsimp <;> ring
  map_smul' c p := by ext <;> dsimp <;> ring

private theorem rot45Inv_rot45 (p : ℝ × ℝ) : rot45InvLinear (rot45Linear p) = p := by
  have h2 : (√2) ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have h2ne : √2 ≠ 0 := Real.sqrt_ne_zero'.mpr zero_lt_two
  ext
  · dsimp [rot45InvLinear, rot45Linear]
    field_simp [h2ne]
    calc
      p.1 - p.2 + (p.1 + p.2) = p.1 * 2 := by ring
      _ = p.1 * √2 ^ 2 := by rw [h2]
  · dsimp [rot45InvLinear, rot45Linear]
    field_simp [h2ne]
    calc
      -(p.1 - p.2) + (p.1 + p.2) = p.2 * 2 := by ring
      _ = p.2 * √2 ^ 2 := by rw [h2]

private theorem rot45_rot45Inv (p : ℝ × ℝ) : rot45Linear (rot45InvLinear p) = p := by
  have h2 : (√2) ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have h2ne : √2 ≠ 0 := Real.sqrt_ne_zero'.mpr zero_lt_two
  ext
  · dsimp [rot45InvLinear, rot45Linear]
    field_simp [h2ne]
    calc
      p.1 + p.2 - (-p.1 + p.2) = p.1 * 2 := by ring
      _ = p.1 * √2 ^ 2 := by rw [h2]
  · dsimp [rot45InvLinear, rot45Linear]
    field_simp [h2ne]
    calc
      p.1 + p.2 + (-p.1 + p.2) = p.2 * 2 := by ring
      _ = p.2 * √2 ^ 2 := by rw [h2]

private theorem rot45InvPi_det :
    LinearMap.det
      ((LinearEquiv.finTwoArrow ℝ ℝ).symm.toLinearMap.comp
        (rot45InvLinear.comp (LinearEquiv.finTwoArrow ℝ ℝ).toLinearMap)) = 1 := by
  let b : Module.Basis (Fin 2) ℝ (Fin 2 → ℝ) := Pi.basisFun ℝ (Fin 2)
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
  have hr00 :
      LinearMap.toMatrix b b
        ((LinearEquiv.finTwoArrow ℝ ℝ).symm.toLinearMap.comp
          (rot45InvLinear.comp (LinearEquiv.finTwoArrow ℝ ℝ).toLinearMap)) 0 0 = 1 / √2 := by
    simp [b, rot45InvLinear, LinearEquiv.finTwoArrow]
  have hr10 :
      LinearMap.toMatrix b b
        ((LinearEquiv.finTwoArrow ℝ ℝ).symm.toLinearMap.comp
          (rot45InvLinear.comp (LinearEquiv.finTwoArrow ℝ ℝ).toLinearMap)) 1 0 = -1 / √2 := by
    simp [b, rot45InvLinear, LinearEquiv.finTwoArrow]
  have hr01 :
      LinearMap.toMatrix b b
        ((LinearEquiv.finTwoArrow ℝ ℝ).symm.toLinearMap.comp
          (rot45InvLinear.comp (LinearEquiv.finTwoArrow ℝ ℝ).toLinearMap)) 0 1 = 1 / √2 := by
    simp [b, rot45InvLinear, LinearEquiv.finTwoArrow]
  have hr11 :
      LinearMap.toMatrix b b
        ((LinearEquiv.finTwoArrow ℝ ℝ).symm.toLinearMap.comp
          (rot45InvLinear.comp (LinearEquiv.finTwoArrow ℝ ℝ).toLinearMap)) 1 1 = 1 / √2 := by
    simp [b, rot45InvLinear, LinearEquiv.finTwoArrow]
  rw [hr00, hr10, hr01, hr11]
  have h2 : (√2) ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have h2ne : √2 ≠ 0 := Real.sqrt_ne_zero'.mpr zero_lt_two
  field_simp [h2ne]
  linarith

private theorem integral_comp_rot45Inv (f : ℝ × ℝ → ℝ) :
    (∫ w : ℝ × ℝ, f (rot45InvLinear w)) = ∫ z : ℝ × ℝ, f z := by
  let Lpi : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    (LinearEquiv.finTwoArrow ℝ ℝ).symm.toLinearMap.comp
      (rot45InvLinear.comp (LinearEquiv.finTwoArrow ℝ ℝ).toLinearMap)
  have hLpi_map : Measure.map Lpi volume = volume := by
    have hdet : LinearMap.det Lpi ≠ 0 := by
      rw [rot45InvPi_det]
      exact one_ne_zero
    have h := Real.map_linearMap_volume_pi_eq_smul_volume_pi hdet
    rw [rot45InvPi_det] at h
    simpa using h
  have hpi : MeasurePreserving (MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ ℝ)) volume volume :=
    volume_preserving_piFinTwo (fun _ : Fin 2 ↦ ℝ)
  have hcont_inv : Continuous rot45InvLinear := by
    change Continuous (fun p : ℝ × ℝ ↦ ((p.1 + p.2) / √2, (-p.1 + p.2) / √2))
    fun_prop
  have hcont_fwd : Continuous rot45Linear := by
    change Continuous (fun p : ℝ × ℝ ↦ ((p.1 - p.2) / √2, (p.1 + p.2) / √2))
    fun_prop
  let e : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) :=
    { toFun := rot45InvLinear
      invFun := rot45Linear
      left_inv := rot45_rot45Inv
      right_inv := rot45Inv_rot45
      measurable_toFun := hcont_inv.measurable
      measurable_invFun := hcont_fwd.measurable }
  have hcomp_eq : (e : ℝ × ℝ → ℝ × ℝ) ∘ MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ ℝ) =
      MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ ℝ) ∘ Lpi := by
    ext x <;> rfl
  have hmap_comp :
      Measure.map ((e : ℝ × ℝ → ℝ × ℝ) ∘ MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ ℝ)) volume =
        volume := by
    rw [hcomp_eq, ← Measure.map_map (MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ ℝ)).measurable
      (by fun_prop), hLpi_map, hpi.map_eq]
  have hmap : Measure.map e volume = volume := by
    rw [← Measure.map_map e.measurable (MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ ℝ)).measurable,
      hpi.map_eq] at hmap_comp
    exact hmap_comp
  have hmp : MeasurePreserving e volume volume := ⟨e.measurable, hmap⟩
  exact hmp.integral_comp' f

private theorem gaussianPDFReal_prod_rot45Inv (μ w : ℝ × ℝ) :
    gaussianPDFReal μ.1 (1 / 2 : ℝ≥0) (rot45InvLinear w).1 *
        gaussianPDFReal μ.2 (1 / 2 : ℝ≥0) (rot45InvLinear w).2 =
      gaussianPDFReal (rot45Linear μ).1 (1 / 2 : ℝ≥0) w.1 *
        gaussianPDFReal (rot45Linear μ).2 (1 / 2 : ℝ≥0) w.2 := by
  rw [gaussianPDFReal_half_eq, gaussianPDFReal_half_eq, gaussianPDFReal_half_eq,
    gaussianPDFReal_half_eq, gaussianKernel_def, gaussianKernel_def, gaussianKernel_def,
    gaussianKernel_def]
  have hmul : ∀ a b c d : ℝ, (√π)⁻¹ * exp a * ((√π)⁻¹ * exp b) =
      (√π)⁻¹ * (√π)⁻¹ * exp (a + b) := fun a b _ _ ↦ by rw [exp_add]; ring
  rw [hmul _ _ 0 0, hmul _ _ 0 0]
  congr 2
  dsimp [rot45InvLinear, rot45Linear]
  set s : ℝ := √2
  have hs2 : s ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hsne : s ≠ 0 := Real.sqrt_ne_zero'.mpr zero_lt_two
  field_simp [hsne]
  linear_combination (w.1 ^ 2 + w.2 ^ 2 - μ.1 ^ 2 - μ.2 ^ 2) * hs2

private noncomputable def qpskRotCenter (γ : ℝ) (b0 b1 : Fin 2) : ℝ × ℝ :=
  let a := √(γ / 2)
  if b0 = 0 then
    if b1 = 0 then (a, a) else (-a, -a)
  else
    if b1 = 0 then (-a, a) else (a, -a)

private theorem rot45_qpskAxisSymbol {γ : ℝ} (hγ : 0 ≤ γ) (b0 b1 : Fin 2) :
    rot45Linear (qpskAxisSymbol γ b0 b1) = qpskRotCenter γ b0 b1 := by
  have hdiv : √γ / √2 = √(γ / 2) := (Real.sqrt_div hγ 2).symm
  fin_cases b0 <;> fin_cases b1 <;>
    simp only [qpskAxisSymbol_zero_zero, qpskAxisSymbol_zero_one, qpskAxisSymbol_one_zero,
      qpskAxisSymbol_one_one, qpskRotCenter, rot45Linear, LinearMap.coe_mk, AddHom.coe_mk,
      Fin.zero_eta, Fin.mk_one, Fin.isValue] <;>
    ext <;> dsimp <;> rw [← hdiv] <;> ring

private theorem qpskAxisCondPDF_rot45Inv {γ : ℝ} (hγ : 0 ≤ γ) (b0 b1 : Fin 2) (w : ℝ × ℝ) :
    qpskAxisCondPDF γ b0 b1 (rot45InvLinear w) =
      gaussianPDFReal (qpskRotCenter γ b0 b1).1 (1 / 2 : ℝ≥0) w.1 *
        gaussianPDFReal (qpskRotCenter γ b0 b1).2 (1 / 2 : ℝ≥0) w.2 := by
  rw [qpskAxisCondPDF_def, gaussianPDFReal_prod_rot45Inv, rot45_qpskAxisSymbol hγ]

private theorem qpskAxisMarginalPDF_rot45Inv {γ : ℝ} (hγ : 0 ≤ γ) (w : ℝ × ℝ) :
    qpskAxisMarginalPDF γ (rot45InvLinear w) =
      bpskHalfAvgPDF (√(γ / 2)) w.1 * bpskHalfAvgPDF (√(γ / 2)) w.2 := by
  simp only [qpskAxisMarginalPDF_def, Fin.sum_univ_two, Fin.isValue,
    qpskAxisCondPDF_rot45Inv hγ, qpskRotCenter, Fin.reduceEq, ↓reduceIte, bpskHalfAvgPDF]
  ring

private theorem integrable_bpskHalf_signed {a : ℝ} (ha : 0 ≤ a) (s : Bool) :
    Integrable (fun x : ℝ ↦
      gaussianPDFReal (if s then a else -a) (1 / 2 : ℝ≥0) x *
        logb 2 (gaussianPDFReal (if s then a else -a) (1 / 2 : ℝ≥0) x /
          bpskHalfAvgPDF a x)) := by
  cases s
  · simpa using integrable_bpskHalf_neg ha
  · simpa using integrable_bpskHalf_pos ha

private theorem integral_bpskHalf_signed {a : ℝ} (ha : 0 ≤ a) (s : Bool) :
    (∫ x : ℝ, gaussianPDFReal (if s then a else -a) (1 / 2 : ℝ≥0) x *
        logb 2 (gaussianPDFReal (if s then a else -a) (1 / 2 : ℝ≥0) x /
          bpskHalfAvgPDF a x)) =
      bpskMutualInfo (2 * a ^ 2) := by
  cases s
  · simpa using integral_bpskHalf_neg ha
  · simpa using integral_bpskHalf_pos ha

private theorem qpskRotCenter_fst_eq (γ : ℝ) (b0 b1 : Fin 2) :
    (qpskRotCenter γ b0 b1).1 =
      if decide (b0 = b1) then √(γ / 2) else -√(γ / 2) := by
  fin_cases b0 <;> fin_cases b1 <;> simp [qpskRotCenter]

private theorem qpskRotCenter_snd_eq (γ : ℝ) (b0 b1 : Fin 2) :
    (qpskRotCenter γ b0 b1).2 =
      if decide (b1 = 0) then √(γ / 2) else -√(γ / 2) := by
  fin_cases b0 <;> fin_cases b1 <;> simp [qpskRotCenter]

/-- **QPSK MLC = Conventional QPSK via $45^\circ$ Orthogonal Rotation (Section II-B, line 260)**:
Rotating the 2D output plane by $45^\circ$ maps the axis-aligned QPSK constellation bijectively onto
the product-BPSK constellation $\{(\pm\sqrt{\gamma/2}, \pm\sqrt{\gamma/2})\}$ while preserving
Lebesgue measure and the isotropic $\mathcal{CN}(0,1)$ noise distribution, so the total mutual
information equals $2 I_B(\gamma)$. -/
theorem qpskAxisTotalMI_integral_eq_two_mul_bpsk {γ : ℝ} (hγ : 0 ≤ γ) :
    qpskAxisTotalMI_integral γ = 2 * bpskMutualInfo γ := by
  set a : ℝ := √(γ / 2)
  have ha : 0 ≤ a := Real.sqrt_nonneg (γ / 2)
  have h2a2 : 2 * a ^ 2 = γ := by
    rw [Real.sq_sqrt (by linarith)]
    ring
  have hterm : ∀ b0 b1 : Fin 2,
      (∫ z : ℝ × ℝ, qpskAxisCondPDF γ b0 b1 z *
          logb 2 (qpskAxisCondPDF γ b0 b1 z / qpskAxisMarginalPDF γ z)) =
        2 * bpskMutualInfo γ := by
    intro b0 b1
    rw [← integral_comp_rot45Inv]
    let c := qpskRotCenter γ b0 b1
    let f1 : ℝ → ℝ := fun x ↦
      gaussianPDFReal c.1 (1 / 2 : ℝ≥0) x *
        logb 2 (gaussianPDFReal c.1 (1 / 2 : ℝ≥0) x / bpskHalfAvgPDF a x)
    let f2 : ℝ → ℝ := fun y ↦
      gaussianPDFReal c.2 (1 / 2 : ℝ≥0) y *
        logb 2 (gaussianPDFReal c.2 (1 / 2 : ℝ≥0) y / bpskHalfAvgPDF a y)
    have hfun :
        (fun w : ℝ × ℝ ↦ qpskAxisCondPDF γ b0 b1 (rot45InvLinear w) *
            logb 2 (qpskAxisCondPDF γ b0 b1 (rot45InvLinear w) /
              qpskAxisMarginalPDF γ (rot45InvLinear w))) =
          fun w : ℝ × ℝ ↦
            f1 w.1 * gaussianPDFReal c.2 (1 / 2 : ℝ≥0) w.2 +
              gaussianPDFReal c.1 (1 / 2 : ℝ≥0) w.1 * f2 w.2 := by
      ext w
      rw [qpskAxisCondPDF_rot45Inv hγ, qpskAxisMarginalPDF_rot45Inv hγ, mul_div_mul_comm]
      have h1 := div_pos (gaussianPDFReal_pos c.1 (1 / 2 : ℝ≥0) w.1 half_nnreal_ne_zero)
        (bpskHalfAvgPDF_pos a w.1)
      have h2 := div_pos (gaussianPDFReal_pos c.2 (1 / 2 : ℝ≥0) w.2 half_nnreal_ne_zero)
        (bpskHalfAvgPDF_pos a w.2)
      rw [logb_mul h1.ne' h2.ne']
      simp only [f1, f2, c, a]
      ring
    have hf1_eq :
        f1 = fun x : ℝ ↦
          gaussianPDFReal (if decide (b0 = b1) then a else -a) (1 / 2 : ℝ≥0) x *
            logb 2 (gaussianPDFReal (if decide (b0 = b1) then a else -a) (1 / 2 : ℝ≥0) x /
              bpskHalfAvgPDF a x) := by
      ext x
      simp only [f1, c, qpskRotCenter_fst_eq, a]
    have hf2_eq :
        f2 = fun y : ℝ ↦
          gaussianPDFReal (if decide (b1 = 0) then a else -a) (1 / 2 : ℝ≥0) y *
            logb 2 (gaussianPDFReal (if decide (b1 = 0) then a else -a) (1 / 2 : ℝ≥0) y /
              bpskHalfAvgPDF a y) := by
      ext y
      simp only [f2, c, qpskRotCenter_snd_eq, a]
    have hf1_int : Integrable f1 := by
      rw [hf1_eq]
      exact integrable_bpskHalf_signed ha (decide (b0 = b1))
    have hf2_int : Integrable f2 := by
      rw [hf2_eq]
      exact integrable_bpskHalf_signed ha (decide (b1 = 0))
    have hf1_val : (∫ x : ℝ, f1 x) = bpskMutualInfo γ := by
      rw [hf1_eq, integral_bpskHalf_signed ha (decide (b0 = b1)), h2a2]
    have hf2_val : (∫ y : ℝ, f2 y) = bpskMutualInfo γ := by
      rw [hf2_eq, integral_bpskHalf_signed ha (decide (b1 = 0)), h2a2]
    rw [hfun, Measure.volume_eq_prod ℝ ℝ,
      integral_add (hf1_int.mul_prod (integrable_gaussianPDFReal c.2 (1 / 2 : ℝ≥0)))
        ((integrable_gaussianPDFReal c.1 (1 / 2 : ℝ≥0)).mul_prod hf2_int),
      integral_prod_mul, integral_prod_mul, hf1_val, hf2_val,
      integral_gaussianPDFReal_half, integral_gaussianPDFReal_half]
    ring
  rw [qpskAxisTotalMI_integral_def]
  simp_rw [hterm, Fin.sum_univ_two]
  ring

/-- **QPSK MLC Conservation Identity (Section II-B, line 260 & Equation `(eq_QMI_L)`)**:
For every $\gamma \ge 0$, the sum of the QPSK MLC low-level and high-level mutual informations
equals the conventional QPSK mutual information:
$$I_{LQ}(\gamma) + I_B(2\gamma) = 2 I_B(\gamma).$$ -/
theorem qpskLowMutualInfo_add_bpsk_two_mul {γ : ℝ} (hγ : 0 ≤ γ) :
    qpskLowMutualInfo γ + bpskMutualInfo (2 * γ) = 2 * bpskMutualInfo γ := by
  rw [← qpskAxisTotalMI_integral_eq_add hγ, qpskAxisTotalMI_integral_eq_two_mul_bpsk hγ]

/-- **Exact 2D-to-1D OB-MLC Gain Doubling (Section II-B, Equation `(2-7)`)**:
For every $\gamma \ge 0$, the 2D mutual information difference $D_T(\gamma) = 2 I_o(\gamma) -
I_{LQ}(\gamma)$ between 2D OB-MLC and QPSK is exactly twice the 1D mutual information difference
$\Delta I_{\mathrm{1D}}(\gamma) = I_{\mathrm{OB-MLC,1D}}(\gamma) - I_B(\gamma)$ between 1D
OB-MLC and BPSK:
$$D_T(\gamma) = 2 \Delta I_{\mathrm{1D}}(\gamma).$$ -/
theorem mutualInfoDiff2D_eq_two_mul_mutualInfoDiff1D {γ : ℝ} (hγ : 0 ≤ γ) :
    mutualInfoDiff2D γ = 2 * mutualInfoDiff1D γ := by
  have hq := qpskLowMutualInfo_add_bpsk_two_mul hγ
  rw [mutualInfoDiff2D_def, mutualInfoDiff1D_def]
  linarith

end Papers.arxiv_2105_11273
