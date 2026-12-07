module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nelson Faustino, "On fractional
   semidiscrete Dirac operators of L\'evy-Leblond type", arXiv:2105.00355,
   https://arxiv.org/abs/2105.00355, DOI: https://doi.org/10.1002/mana.202100234. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_00355.SemigroupHeat
public import Papers.arxiv_2105_00355.SpaceFractionalDirac
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Wiener $\ell_1$ Fractional Kernels, Semigroup Properties, and Lévy Subordination

Wiener $\ell_1(h\mathbb{Z}^n)$ convolution kernels for the fractional discrete Laplacian
$(-\Delta_h)^\sigma$ and the analytic fractional semigroup $\exp(-t e^{i\theta}(-\Delta_h)^\alpha)$,
$\ell_1$ preservation and Fourier multiplier identities, semigroup and $\ell_2$ contraction
properties, commutation with spatial Dirac, Laplacian, and Clifford operators, and the Lévy
stable subordination scaling identity from Section 4.1 of Nelson Faustino, *On fractional
semidiscrete Dirac operators of Lévy-Leblond type* (`arXiv:2105.00355v2`), under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2105_00355.fracLapKernel`, `summable_norm_fracLapKernel`,
  `discreteFourierPeriodic_fracLapKernel`, `fractionalLaplacian_eq_scalarConv_fracLapKernel`,
  `summable_norm_fractionalLaplacian`, `discreteFourier_fractionalLaplacian`: $\ell_1$ fractional
  Laplacian kernel $K_\sigma$ ($0 < \sigma < 1$) and $\ell_1$/Fourier calculus of
  $(-\Delta_h)^\sigma$ for all $\sigma \ge 0$.
* `Papers.arxiv_2105_00355.fracLapKernelPow`, `fracSemigroupKernel`,
  `summable_norm_fracSemigroupKernel`, `discreteFourierPeriodic_fracSemigroupKernel`,
  `fractionalSemigroup_eq_scalarConv_fracSemigroupKernel`, `summable_norm_fractionalSemigroup`,
  `discreteFourier_fractionalSemigroup`: $\ell_1$ fractional semigroup kernel $E_{\alpha, z}$ and
  $\ell_1$/Fourier calculus of $\exp(-t e^{i\theta}(-\Delta_h)^\alpha)$ for $0 < \alpha \le 1$.
* `Papers.arxiv_2105_00355.fractionalSemigroup_zero_t`, `fractionalSemigroup_add`,
  `memLp_fractionalSemigroup`, `discreteFourierL2Equiv_fractionalSemigroup`,
  `norm_toLp_fractionalSemigroup_le`, `discreteDiracSpatial_fractionalSemigroup`,
  `discreteDirac_fractionalSemigroup`, `discreteLaplacian_fractionalSemigroup`,
  `wittComp_fractionalSemigroup`, `wittF_mul_fractionalSemigroup`,
  `wittFDag_mul_fractionalSemigroup`: semigroup, $\ell_2$ contraction, and commutation properties.
* `Papers.arxiv_2105_00355.levy_subordination_symbol`,
  `levy_subordination_symbol_of_nonneg`: Lévy stable subordination scaling identity linking
  $e^{-t e^{i\theta}(d_h(\xi)^2)^\alpha}$ and $e^{-r e^{i\theta/\alpha} d_h(\xi)^2}$.

## Source correspondence

* Section 4.1 (`LevyLeblond_Preprint.tex:687-734`): `fracLapKernel`, `fracSemigroupKernel`,
  `fractionalSemigroup_zero_t`, `fractionalSemigroup_add`, `memLp_fractionalSemigroup`,
  `levy_subordination_symbol`, `levy_subordination_symbol_of_nonneg`.

## Formalization Notes

None.
-/

public section
open scoped ComplexConjugate Topology ENNReal NNReal ContDiff
namespace Papers.arxiv_2105_00355

open MeasureTheory Filter Set

private abbrev Rn (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev ClN (n : ℕ) := ClComplex n n
private abbrev ClS (n : ℕ) := ClComplex (n + 1) (n + 1)
private abbrev Lat (n : ℕ) (h : ℝ) := latticeSubgroup n h

private noncomputable abbrev fPhase {n : ℕ} {h : ℝ} (x : Lat n h) (ξ : Rn n) : ℂ :=
  Complex.exp (Complex.I * (@inner ℝ (Rn n) _ (x : Rn n) ξ : ℂ))

private lemma norm_fPhase {n : ℕ} {h : ℝ} (x : Lat n h) (ξ : Rn n) : ‖fPhase x ξ‖ = 1 := by
  rw [fPhase, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]

private lemma norm_invPhase {n : ℕ} {h : ℝ} (x : Lat n h) (ξ : Rn n) :
    ‖Complex.exp (-Complex.I * (@inner ℝ (Rn n) _ (x : Rn n) ξ : ℂ))‖ = 1 := by
  rw [show -Complex.I * (@inner ℝ (Rn n) _ (x : Rn n) ξ : ℂ) =
      ((-(@inner ℝ (Rn n) _ (x : Rn n) ξ : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma continuous_laplacianSymbol {n : ℕ} (h : ℝ) :
    Continuous (laplacianSymbol h : Rn n → ℝ) := by
  rw [show (laplacianSymbol h : Rn n → ℝ) =
      fun ξ ↦ ∑ j : Fin n, (4 / h ^ 2) * Real.sin (h * ξ.ofLp j / 2) ^ 2 from
    funext (laplacianSymbol_def h)]
  fun_prop

private lemma two_pi_rpow_cancel (n : ℕ) :
    (((2 * Real.pi) ^ ((n : ℝ) / 2) : ℝ) : ℂ) *
      (((2 * Real.pi) ^ (-((n : ℝ) / 2)) : ℝ) : ℂ) = 1 := by
  rw [← Complex.ofReal_mul, ← Real.rpow_add Real.two_pi_pos, add_neg_cancel, Real.rpow_zero,
    Complex.ofReal_one]

/-! ### 1. Wiener $\ell_1$ Fractional Laplacian Kernel $K_\sigma$ ($0 < \sigma < 1$) -/

/-- Wiener $\ell_1(h\mathbb{Z}^n)$ convolution kernel
$K_\sigma(x) = \int_0^\infty g_{-\sigma}(s)\,(K(x, s) - \delta_0(x)/h^n)\,ds$
representing $(-\Delta_h)^\sigma$ for $0 < \sigma < 1$. -/
noncomputable def fracLapKernel {n : ℕ} (h σ : ℝ) (x : latticeSubgroup n h) : ℂ :=
  ∫ s in Ioi (0 : ℝ),
    gelfandShilov (-σ) s • (discreteHeatKernel h (s : ℂ) x - scalarUnit h x)

/-- Unfolding equation for `fracLapKernel`. -/
theorem fracLapKernel_def {n : ℕ} (h σ : ℝ) (x : latticeSubgroup n h) :
    fracLapKernel h σ x = ∫ s in Ioi (0 : ℝ),
      gelfandShilov (-σ) s • (discreteHeatKernel h (s : ℂ) x - scalarUnit h x) := by rfl

@[simp, grind =] theorem fracLapKernel_apply {n : ℕ} (h σ : ℝ) (x : latticeSubgroup n h) :
    fracLapKernel h σ x = ∫ s in Ioi (0 : ℝ),
      gelfandShilov (-σ) s • (discreteHeatKernel h (s : ℂ) x - scalarUnit h x) := by rfl

private lemma continuous_discreteHeatKernel_ofReal {n : ℕ} (h : ℝ) (x : Lat n h) :
    Continuous (fun s : ℝ ↦ discreteHeatKernel h (s : ℂ) x) := by
  let _ : IsFiniteMeasure (volume.restrict (brillouinZone n h)) :=
    instIsFiniteMeasureRestrictBrillouinZone n h
  rw [show (fun s : ℝ ↦ discreteHeatKernel h (s : ℂ) x) = fun s : ℝ ↦
      (((2 * Real.pi) ^ (-(n : ℝ)) : ℝ) : ℂ) * ∫ ξ in brillouinZone n h,
        Complex.exp (-(s : ℂ) * (laplacianSymbol h ξ : ℂ)) *
          Complex.exp (-Complex.I * (@inner ℝ (Rn n) _ (x : Rn n) ξ : ℂ)) from
    funext fun s ↦ discreteHeatKernel_def h (s : ℂ) x]
  refine continuous_const.mul (continuous_iff_continuousAt.mpr fun s₀ ↦ ?_)
  let M : ℝ := 4 * (n : ℝ) / h ^ 2
  refine continuousAt_of_dominated (bound := fun _ : Rn n ↦ Real.exp ((|s₀| + 1) * M)) ?_ ?_
    (integrable_const _) ?_
  · refine Filter.Eventually.of_forall fun s ↦ ?_
    exact ((Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_laplacianSymbol h)))).mul
      (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id))))
      ).aestronglyMeasurable
  · filter_upwards [Metric.ball_mem_nhds s₀ zero_lt_one] with s hs
    refine Filter.Eventually.of_forall fun ξ ↦ ?_
    have hs_abs : |s| ≤ |s₀| + 1 := by
      have h1 : |s - s₀| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hs
      linarith [abs_sub_abs_le_abs_sub s s₀]
    rw [norm_mul, norm_invPhase, mul_one, Complex.norm_exp]
    refine Real.exp_le_exp.mpr ?_
    have hre : (-(s : ℂ) * (laplacianSymbol h ξ : ℂ)).re = -s * laplacianSymbol h ξ := by
      rw [← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [hre]
    calc -s * laplacianSymbol h ξ ≤ |s| * laplacianSymbol h ξ :=
          mul_le_mul_of_nonneg_right (neg_le_abs s) (laplacianSymbol_nonneg h ξ)
      _ ≤ (|s₀| + 1) * M := mul_le_mul hs_abs (laplacianSymbol_le h ξ)
          (laplacianSymbol_nonneg h ξ) (by positivity)
  · refine Filter.Eventually.of_forall fun ξ ↦ ?_
    exact ((Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.neg).mul continuous_const)).mul continuous_const).continuousAt

private lemma integrableOn_gelfandShilov_min_bound {n : ℕ} {h σ : ℝ} (hh : 0 < h)
    (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    IntegrableOn (fun s : ℝ ↦
      (h ^ n)⁻¹ * |gelfandShilov (-σ) s| * min 2 (4 * (n : ℝ) * s / h ^ 2)) (Ioi 0) := by
  let A : ℝ := 4 * (n : ℝ) / h ^ 2
  have hA : 0 ≤ A := by positivity
  let cΓ : ℝ := |Real.Gamma (-σ)|⁻¹
  have hmeas : AEStronglyMeasurable (fun s : ℝ ↦
      (h ^ n)⁻¹ * |gelfandShilov (-σ) s| * min 2 (4 * (n : ℝ) * s / h ^ 2))
      (volume.restrict (Ioi 0)) :=
    ((continuous_const.aestronglyMeasurable.mul
      (measurable_gelfandShilov (-σ)).norm.aestronglyMeasurable).mul
      (continuous_const.min
        ((continuous_const.mul continuous_id).div_const _)).aestronglyMeasurable)
  have hsplit : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  rw [hsplit]
  refine IntegrableOn.union ?_ ?_
  · have hr1 : IntegrableOn (fun s : ℝ ↦ ((h ^ n)⁻¹ * cΓ * A) * s ^ (-σ)) (Ioc 0 1) := by
      have hi : IntervalIntegrable (fun s : ℝ ↦ s ^ (-σ)) volume 0 1 :=
        intervalIntegral.intervalIntegrable_rpow' (by linarith)
      exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hi).const_mul _
    refine hr1.mono' (hmeas.mono_measure (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hs0 : 0 < s := hs.1
    rw [Real.norm_of_nonneg (by positivity), gelfandShilov_of_pos hs0, abs_div,
      abs_of_pos (Real.rpow_pos_of_pos hs0 _)]
    have hmin : min 2 (4 * (n : ℝ) * s / h ^ 2) ≤ A * s :=
      (min_le_right _ _).trans_eq (by dsimp [A]; ring)
    have hpow : s ^ (-σ - 1) * s = s ^ (-σ) := by
      conv_lhs => rhs; rw [← Real.rpow_one s]
      rw [← Real.rpow_add hs0]; congr 1; ring
    calc (h ^ n)⁻¹ * (s ^ (-σ - 1) / |Real.Gamma (-σ)|) * min 2 (4 * (n : ℝ) * s / h ^ 2)
        ≤ (h ^ n)⁻¹ * (s ^ (-σ - 1) / |Real.Gamma (-σ)|) * (A * s) :=
          mul_le_mul_of_nonneg_left hmin (by positivity)
      _ = ((h ^ n)⁻¹ * cΓ * A) * (s ^ (-σ - 1) * s) := by dsimp [cΓ]; ring
      _ = ((h ^ n)⁻¹ * cΓ * A) * s ^ (-σ) := by rw [hpow]
  · have hr2 : IntegrableOn (fun s : ℝ ↦ ((h ^ n)⁻¹ * cΓ * 2) * s ^ (-σ - 1)) (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul _
    refine hr2.mono'
      (hmeas.mono_measure (Measure.restrict_mono (Ioi_subset_Ioi zero_le_one) le_rfl)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs0 : 0 < s := lt_trans zero_lt_one hs
    rw [Real.norm_of_nonneg (by positivity), gelfandShilov_of_pos hs0, abs_div,
      abs_of_pos (Real.rpow_pos_of_pos hs0 _)]
    calc (h ^ n)⁻¹ * (s ^ (-σ - 1) / |Real.Gamma (-σ)|) * min 2 (4 * (n : ℝ) * s / h ^ 2)
        ≤ (h ^ n)⁻¹ * (s ^ (-σ - 1) / |Real.Gamma (-σ)|) * 2 :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
      _ = ((h ^ n)⁻¹ * cΓ * 2) * s ^ (-σ - 1) := by dsimp [cΓ]; ring

private lemma fracLapKernel_integrable_and_summable {n : ℕ} {h σ : ℝ} (hh : 0 < h)
    (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    (∀ x : Lat n h, IntegrableOn (fun s : ℝ ↦
      gelfandShilov (-σ) s • (discreteHeatKernel h (s : ℂ) x - scalarUnit h x)) (Ioi 0)) ∧
    Summable (fun x : Lat n h ↦ ∫ s in Ioi (0 : ℝ),
      ‖gelfandShilov (-σ) s • (discreteHeatKernel h (s : ℂ) x - scalarUnit h x)‖) := by
  let g : Lat n h → ℝ → ℂ := fun x s ↦
    gelfandShilov (-σ) s • (discreteHeatKernel h (s : ℂ) x - scalarUnit h x)
  let B : ℝ → ℝ := fun s ↦ (h ^ n)⁻¹ * |gelfandShilov (-σ) s| * min 2 (4 * (n : ℝ) * s / h ^ 2)
  have hB : IntegrableOn B (Ioi 0) := integrableOn_gelfandShilov_min_bound hh hσ0 hσ1
  have hsum_s (s : ℝ) (hs : 0 < s) : Summable (fun x : Lat n h ↦ ‖g x s‖) ∧
      (∑' x : Lat n h, ‖g x s‖) ≤ B s := by
    have hsm : Summable (fun x : Lat n h ↦ ‖g x s‖) :=
      ((summable_norm_discreteHeatKernel_sub_scalarUnit hh (s : ℂ)).mul_left
        ‖gelfandShilov (-σ) s‖).congr fun x ↦ (norm_smul _ _).symm
    refine ⟨hsm, ?_⟩
    have hbd := tsum_norm_discreteHeatKernel_sub_scalarUnit_le (n := n) hh hs.le
    have hhn_pos : 0 < h ^ n := pow_pos hh n
    have hts : (∑' x : Lat n h, ‖discreteHeatKernel h (s : ℂ) x - scalarUnit h x‖) ≤
        (h ^ n)⁻¹ * min 2 (4 * (n : ℝ) * s / h ^ 2) := by
      rw [tsum_mul_left] at hbd
      exact (le_inv_mul_iff₀ hhn_pos).mpr hbd
    calc ∑' x : Lat n h, ‖g x s‖
        = |gelfandShilov (-σ) s| *
            ∑' x : Lat n h, ‖discreteHeatKernel h (s : ℂ) x - scalarUnit h x‖ := by
          simp_rw [g, norm_smul, Real.norm_eq_abs, tsum_mul_left]
      _ ≤ |gelfandShilov (-σ) s| * ((h ^ n)⁻¹ * min 2 (4 * (n : ℝ) * s / h ^ 2)) :=
          mul_le_mul_of_nonneg_left hts (abs_nonneg _)
      _ = B s := by dsimp [B]; ring
  have hg_meas (x : Lat n h) : AEStronglyMeasurable (g x) (volume.restrict (Ioi 0)) :=
    (measurable_gelfandShilov (-σ)).aestronglyMeasurable.smul
      ((continuous_discreteHeatKernel_ofReal h x).sub continuous_const).aestronglyMeasurable
  have hg_int (x : Lat n h) : IntegrableOn (g x) (Ioi 0) := by
    refine hB.mono' (hg_meas x) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact ((hsum_s s hs).1.le_tsum x fun _ _ ↦ norm_nonneg _).trans (hsum_s s hs).2
  refine ⟨hg_int, ?_⟩
  have hcount : Countable (Lat n h) :=
    Function.Injective.countable (latticeEquiv n hh).symm.injective
  have hlt : (∑' x : Lat n h, ENNReal.ofReal (∫ s in Ioi (0 : ℝ), ‖g x s‖)) < ⊤ := by
    have heq (x : Lat n h) :
        ENNReal.ofReal (∫ s in Ioi (0 : ℝ), ‖g x s‖) =
          ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal ‖g x s‖ :=
      MeasureTheory.ofReal_integral_eq_lintegral_ofReal (hg_int x).norm
        (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
    simp_rw [heq]
    rw [← MeasureTheory.lintegral_tsum fun x ↦ (hg_meas x).norm.aemeasurable.ennreal_ofReal]
    have hB_nn : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ B s := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hs0 : 0 < s := hs
      dsimp [B]
      exact mul_nonneg (mul_nonneg (inv_nonneg.mpr (pow_nonneg hh.le n)) (abs_nonneg _))
        (le_min (by norm_num) (by positivity))
    refine lt_of_le_of_lt (MeasureTheory.lintegral_mono_ae ?_)
      ((MeasureTheory.hasFiniteIntegral_iff_ofReal hB_nn).mp hB.hasFiniteIntegral)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) (hsum_s s hs).1]
    exact ENNReal.ofReal_le_ofReal (hsum_s s hs).2
  exact ENNReal.summable_toReal hlt.ne |>.congr fun x ↦
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)

/-- $\ell_1$ norm summability of `fracLapKernel h σ` for $h > 0$ and $0 < \sigma < 1$. -/
theorem summable_norm_fracLapKernel {n : ℕ} {h σ : ℝ} (hh : 0 < h) (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    Summable (fun x : latticeSubgroup n h ↦ ‖fracLapKernel h σ x‖) :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun _ ↦ norm_integral_le_integral_norm _)
    (fracLapKernel_integrable_and_summable hh hσ0 hσ1).2

/-- Periodic discrete Fourier transform of `fracLapKernel h σ` for $h > 0$ and $0 < \sigma < 1$:
$\mathcal{F}_{h,\mathrm{per}}(K_\sigma)(\xi) = (2\pi)^{-n/2} (d_h(\xi)^2)^\sigma$. -/
theorem discreteFourierPeriodic_fracLapKernel {n : ℕ} {h σ : ℝ} (hh : 0 < h) (hσ0 : 0 < σ)
    (hσ1 : σ < 1) (ξ : EuclideanSpace ℝ (Fin n)) :
    discreteFourierPeriodic h (fracLapKernel h σ) ξ =
      (((2 * Real.pi) ^ (-((n : ℝ) / 2)) : ℝ) : ℂ) * ((laplacianSymbol h ξ ^ σ : ℝ) : ℂ) := by
  obtain ⟨hg_int, hg_sum⟩ := fracLapKernel_integrable_and_summable hh hσ0 hσ1
  let F : Lat n h → ℝ → ℂ := fun x s ↦
    fPhase x ξ * (gelfandShilov (-σ) s • (discreteHeatKernel h (s : ℂ) x - scalarUnit h x))
  have hF_int (x : Lat n h) : IntegrableOn (F x) (Ioi 0) := (hg_int x).const_mul (fPhase x ξ)
  have hF_sum : Summable (fun x : Lat n h ↦ ∫ s in Ioi (0 : ℝ), ‖F x s‖) :=
    hg_sum.congr fun x ↦ setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by
      dsimp [F]; rw [norm_mul (fPhase x ξ), norm_fPhase, one_mul]
  let c : ℂ := ((h ^ n / (2 * Real.pi) ^ ((n : ℝ) / 2) : ℝ) : ℂ)
  rw [discreteFourierPeriodic_def]
  change c * ∑' x : Lat n h, fPhase x ξ * fracLapKernel h σ x = _
  have hterm (x : Lat n h) : fPhase x ξ * fracLapKernel h σ x = ∫ s in Ioi (0 : ℝ), F x s := by
    rw [fracLapKernel_def, ← integral_const_mul]
  simp_rw [hterm]
  rw [MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum, ← integral_const_mul]
  have hslice (s : ℝ) :
      c * (∑' x : Lat n h, F x s) =
        (((2 * Real.pi) ^ (-((n : ℝ) / 2)) : ℝ) : ℂ) *
          ((gelfandShilov (-σ) s * (Real.exp (-s * laplacianSymbol h ξ) - 1) : ℝ) : ℂ) := by
    have hK_sum := summable_exp_inner_smul_of_summable_norm
      (summable_norm_discreteHeatKernel hh (s : ℂ)) ξ
    have hU_sum := summable_exp_inner_smul_of_summable_norm (summable_norm_scalarUnit h) ξ
    simp only [smul_eq_mul] at hK_sum hU_sum
    have hpull : (∑' x : Lat n h, F x s) = (gelfandShilov (-σ) s : ℂ) *
        ((∑' x : Lat n h, fPhase x ξ * discreteHeatKernel h (s : ℂ) x) -
          ∑' x : Lat n h, fPhase x ξ * scalarUnit h x) := by
      have heq : (fun x : Lat n h ↦ F x s) = fun x ↦ (gelfandShilov (-σ) s : ℂ) *
          (fPhase x ξ * discreteHeatKernel h (s : ℂ) x - fPhase x ξ * scalarUnit h x) := by
        ext x; dsimp [F]; ring
      rw [heq, tsum_mul_left, hK_sum.tsum_sub hU_sum]
    have hdiff : c * ((∑' x : Lat n h, fPhase x ξ * discreteHeatKernel h (s : ℂ) x) -
        ∑' x : Lat n h, fPhase x ξ * scalarUnit h x) =
        discreteFourierPeriodic h (discreteHeatKernel h (s : ℂ)) ξ -
          discreteFourierPeriodic h (scalarUnit h) ξ := by
      rw [mul_sub, discreteFourierPeriodic_def, discreteFourierPeriodic_def]; rfl
    rw [hpull, mul_left_comm, hdiff, discreteFourierPeriodic_discreteHeatKernel hh (s : ℂ) ξ,
      discreteFourierPeriodic_scalarUnit hh ξ, Complex.ofReal_mul, Complex.ofReal_sub,
      Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_one]
    ring
  simp_rw [hslice]
  have hof := Complex.ofRealCLM.integral_comp_comm
    (integrableOn_gelfandShilov_neg_exp_sub_one hσ0 hσ1 (laplacianSymbol_nonneg h ξ))
  rw [integral_const_mul, show (∫ a in Ioi (0 : ℝ),
      ((gelfandShilov (-σ) a * (Real.exp (-a * laplacianSymbol h ξ) - 1) : ℝ) : ℂ)) =
      ((∫ a in Ioi (0 : ℝ), gelfandShilov (-σ) a * (Real.exp (-a * laplacianSymbol h ξ) - 1) : ℝ) :
        ℂ) from hof,
    ← rpow_eq_integral_gelfandShilov_exp_sub_one hσ0 hσ1 (laplacianSymbol_nonneg h ξ)]

/-- Scalar convolution representation $(-\Delta_h)^\sigma \Phi = K_\sigma \star_h \Phi$ for
$0 < \sigma < 1$, $h > 0$, and $\Phi \in \ell_1(h\mathbb{Z}^n; E)$. -/
theorem fractionalLaplacian_eq_scalarConv_fracLapKernel {n : ℕ} {h σ : ℝ} (hh : 0 < h)
    (hσ0 : 0 < σ) (hσ1 : σ < 1) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E] {Φ : latticeSubgroup n h → E}
    (hΦ : Summable (fun x : latticeSubgroup n h ↦ ‖Φ x‖)) (x : latticeSubgroup n h) :
    fractionalLaplacian h σ Φ x = scalarConv h (fracLapKernel h σ) Φ x := by
  have hK := summable_norm_fracLapKernel (n := n) hh hσ0 hσ1
  rw [← discreteFourierInv_discreteFourier_l1 hh (summable_norm_scalarConv h hK hΦ) x,
    fractionalLaplacian_def]
  refine discreteFourierInv_congr_ae ?_ x
  filter_upwards [ae_restrict_mem (measurableSet_brillouinZone n h)] with ξ hξ
  rw [discreteFourier_scalarConv h hK hΦ ξ, discreteFourier_of_mem (fracLapKernel h σ) hξ,
    discreteFourier_of_mem Φ hξ, discreteFourierPeriodic_fracLapKernel hh hσ0 hσ1 ξ, ← smul_assoc,
    smul_eq_mul, ← mul_assoc, two_pi_rpow_cancel n, one_mul]

private theorem fractionalLaplacian_l1_and_fourier_nat_add {n : ℕ} {h r : ℝ} (hh : 0 < h)
    (hr0 : 0 ≤ r) (hr1 : r < 1) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E] {Φ : Lat n h → E}
    (hΦ : Summable (fun x ↦ ‖Φ x‖)) (m : ℕ) :
    Summable (fun x : Lat n h ↦ ‖fractionalLaplacian h ((m : ℝ) + r) Φ x‖) ∧
      ∀ ξ : Rn n, discreteFourier h (fractionalLaplacian h ((m : ℝ) + r) Φ) ξ =
        ((laplacianSymbol h ξ ^ ((m : ℝ) + r) : ℝ) : ℂ) • discreteFourier h Φ ξ := by
  induction m with
  | zero =>
    rw [Nat.cast_zero, zero_add]
    rcases eq_or_lt_of_le hr0 with rfl | hr_pos
    · have heq : fractionalLaplacian h 0 Φ = Φ := funext (fractionalLaplacian_zero hh hΦ)
      rw [heq]; refine ⟨hΦ, fun ξ ↦ by simp⟩
    · have hK := summable_norm_fracLapKernel (n := n) hh hr_pos hr1
      have heq : fractionalLaplacian h r Φ = scalarConv h (fracLapKernel h r) Φ :=
        funext (fractionalLaplacian_eq_scalarConv_fracLapKernel hh hr_pos hr1 hΦ)
      rw [heq]; refine ⟨summable_norm_scalarConv h hK hΦ, fun ξ ↦ ?_⟩
      by_cases hξ : ξ ∈ brillouinZone n h
      · rw [discreteFourier_scalarConv h hK hΦ ξ, discreteFourier_of_mem (fracLapKernel h r) hξ,
          discreteFourierPeriodic_fracLapKernel hh hr_pos hr1 ξ, ← smul_assoc, smul_eq_mul,
          ← mul_assoc, two_pi_rpow_cancel n, one_mul]
      · simp [discreteFourier_of_notMem, hξ]
  | succ m ih =>
    obtain ⟨hΨ_sum, hΨ_F⟩ := ih
    let Ψ : Lat n h → E := fractionalLaplacian h ((m : ℝ) + r) Φ
    have hneg_sum : Summable (fun x : Lat n h ↦ ‖-discreteLaplacian h Ψ x‖) := by
      simpa only [norm_neg] using summable_discreteLaplacian hΨ_sum
    have hneg_F (ξ : Rn n) : discreteFourier h (fun x ↦ -discreteLaplacian h Ψ x) ξ =
        ((laplacianSymbol h ξ ^ (((m + 1 : ℕ) : ℝ) + r) : ℝ) : ℂ) • discreteFourier h Φ ξ := by
      rw [discreteFourier_neg_discreteLaplacian h hΨ_sum ξ, hΨ_F ξ, smul_smul,
        ← Complex.ofReal_mul]
      congr 2
      rcases eq_or_lt_of_le (laplacianSymbol_nonneg h ξ) with h0 | hpos
      · rw [← h0, zero_mul, Real.zero_rpow (by positivity)]
      · conv_lhs => lhs; rw [← Real.rpow_one (laplacianSymbol h ξ)]
        rw [← Real.rpow_add hpos]; congr 1; push_cast; ring
    have heq : fractionalLaplacian h (((m + 1 : ℕ) : ℝ) + r) Φ =
        fun x ↦ -discreteLaplacian h Ψ x := funext fun x ↦ by
      rw [← discreteFourierInv_discreteFourier_l1 hh hneg_sum x, fractionalLaplacian_def]
      exact (discreteFourierInv_congr_ae (Filter.Eventually.of_forall hneg_F) x).symm
    rw [heq]; exact ⟨hneg_sum, hneg_F⟩

/-- $\ell_1$ norm summability of $(-\Delta_h)^\sigma \Phi$ for ALL $\sigma \ge 0$, $h > 0$,
and $\Phi \in \ell_1(h\mathbb{Z}^n; E)$. -/
theorem summable_norm_fractionalLaplacian {n : ℕ} {h σ : ℝ} (hh : 0 < h) (hσ : 0 ≤ σ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] [CompleteSpace E] {Φ : latticeSubgroup n h → E}
    (hΦ : Summable (fun x : latticeSubgroup n h ↦ ‖Φ x‖)) :
    Summable (fun x : latticeSubgroup n h ↦ ‖fractionalLaplacian h σ Φ x‖) := by
  let m : ℕ := Nat.floor σ
  let r : ℝ := σ - (m : ℝ)
  have hmr : (m : ℝ) + r = σ := by dsimp [r]; ring
  rw [← hmr]
  exact (fractionalLaplacian_l1_and_fourier_nat_add hh (sub_nonneg.mpr (Nat.floor_le hσ))
    (sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one σ)) hΦ m).1

/-- Discrete Fourier multiplier identity
$\mathcal{F}_h((-\Delta_h)^\sigma \Phi)(\xi) = (d_h(\xi)^2)^\sigma \mathcal{F}_h \Phi(\xi)$
for ALL $\sigma \ge 0$, $h > 0$, $\Phi \in \ell_1(h\mathbb{Z}^n; E)$, and $\xi \in \mathbb{R}^n$. -/
theorem discreteFourier_fractionalLaplacian {n : ℕ} {h σ : ℝ} (hh : 0 < h) (hσ : 0 ≤ σ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] [CompleteSpace E] {Φ : latticeSubgroup n h → E}
    (hΦ : Summable (fun x : latticeSubgroup n h ↦ ‖Φ x‖)) (ξ : EuclideanSpace ℝ (Fin n)) :
    discreteFourier h (fractionalLaplacian h σ Φ) ξ =
      ((laplacianSymbol h ξ ^ σ : ℝ) : ℂ) • discreteFourier h Φ ξ := by
  let m : ℕ := Nat.floor σ
  let r : ℝ := σ - (m : ℝ)
  have hmr : (m : ℝ) + r = σ := by dsimp [r]; ring
  rw [← hmr]
  exact (fractionalLaplacian_l1_and_fourier_nat_add hh (sub_nonneg.mpr (Nat.floor_le hσ))
    (sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one σ)) hΦ m).2 ξ

/-! ### 2. Wiener $\ell_1$ Fractional Semigroup Kernel $E_{\alpha, z}$ ($0 < \alpha \le 1$) -/

/-- Iterated discrete convolution powers $K_\alpha^{\star m}$ in the Wiener $\ell_1(h\mathbb{Z}^n)$
algebra, starting from `scalarUnit h` at $m = 0$. -/
noncomputable def fracLapKernelPow {n : ℕ} (h α : ℝ) : ℕ → latticeSubgroup n h → ℂ
  | 0 => scalarUnit h
  | m + 1 => scalarConv h (fracLapKernel h α) (fracLapKernelPow h α m)

@[simp, grind =] theorem fracLapKernelPow_zero {n : ℕ} (h α : ℝ) (x : latticeSubgroup n h) :
    fracLapKernelPow h α 0 x = scalarUnit h x := by rfl

@[simp, grind =] theorem fracLapKernelPow_succ {n : ℕ} (h α : ℝ) (m : ℕ)
    (x : latticeSubgroup n h) :
    fracLapKernelPow h α (m + 1) x =
      scalarConv h (fracLapKernel h α) (fracLapKernelPow h α m) x := by rfl

/-- $\ell_1$ norm summability of `fracLapKernelPow h α m` for $h > 0$ and $0 < \alpha < 1$. -/
theorem summable_norm_fracLapKernelPow {n : ℕ} {h α : ℝ} (hh : 0 < h) (hα0 : 0 < α)
    (hα1 : α < 1) (m : ℕ) :
    Summable (fun x : latticeSubgroup n h ↦ ‖fracLapKernelPow h α m x‖) := by
  induction m with
  | zero => exact summable_norm_scalarUnit h
  | succ m ih => exact summable_norm_scalarConv h (summable_norm_fracLapKernel hh hα0 hα1) ih

/-- Weighted $\ell_1(h\mathbb{Z}^n)$ submultiplicativity bound
$\sum_x h^n \|K_\alpha^{\star m}(x)\| \le (\sum_x h^n \|K_\alpha(x)\|)^m$. -/
theorem tsum_mul_norm_fracLapKernelPow_le {n : ℕ} {h α : ℝ} (hh : 0 < h) (hα0 : 0 < α)
    (hα1 : α < 1) (m : ℕ) :
    (∑' x : latticeSubgroup n h, h ^ n * ‖fracLapKernelPow h α m x‖) ≤
      (∑' x : latticeSubgroup n h, h ^ n * ‖fracLapKernel h α x‖) ^ m := by
  induction m with
  | zero =>
    rw [pow_zero]
    exact (tsum_norm_scalarUnit (n := n) hh).le
  | succ m ih =>
    calc (∑' x : Lat n h, h ^ n * ‖fracLapKernelPow h α (m + 1) x‖)
        ≤ (∑' z : Lat n h, h ^ n * ‖fracLapKernel h α z‖) *
            (∑' y : Lat n h, h ^ n * ‖fracLapKernelPow h α m y‖) :=
          tsum_mul_norm_scalarConv_le hh.le (summable_norm_fracLapKernel hh hα0 hα1)
            (summable_norm_fracLapKernelPow hh hα0 hα1 m)
      _ ≤ (∑' z : Lat n h, h ^ n * ‖fracLapKernel h α z‖) *
            (∑' x : Lat n h, h ^ n * ‖fracLapKernel h α x‖) ^ m :=
          mul_le_mul_of_nonneg_left ih (tsum_nonneg fun _ ↦ by positivity)
      _ = (∑' x : Lat n h, h ^ n * ‖fracLapKernel h α x‖) ^ (m + 1) := by rw [pow_succ']

/-- Periodic discrete Fourier transform of `fracLapKernelPow h α m`:
$\mathcal{F}_{h,\mathrm{per}}(K_\alpha^{\star m})(\xi) = (2\pi)^{-n/2} (d_h(\xi)^2)^{\alpha m}$. -/
theorem discreteFourierPeriodic_fracLapKernelPow {n : ℕ} {h α : ℝ} (hh : 0 < h) (hα0 : 0 < α)
    (hα1 : α < 1) (m : ℕ) (ξ : EuclideanSpace ℝ (Fin n)) :
    discreteFourierPeriodic h (fracLapKernelPow h α m) ξ =
      (((2 * Real.pi) ^ (-((n : ℝ) / 2)) : ℝ) : ℂ) *
        (((laplacianSymbol h ξ ^ α : ℝ) : ℂ) ^ m) := by
  induction m with
  | zero =>
    rw [pow_zero, mul_one]
    exact discreteFourierPeriodic_scalarUnit hh ξ
  | succ m ih =>
    change discreteFourierPeriodic h (scalarConv h (fracLapKernel h α) (fracLapKernelPow h α m)) ξ =
      _
    rw [discreteFourierPeriodic_scalarConv h (summable_norm_fracLapKernel hh hα0 hα1)
      (summable_norm_fracLapKernelPow hh hα0 hα1 m) ξ,
      discreteFourierPeriodic_fracLapKernel hh hα0 hα1 ξ, ih]
    simp only [smul_eq_mul]
    calc (((2 * Real.pi) ^ ((n : ℝ) / 2) : ℝ) : ℂ) *
          ((((2 * Real.pi) ^ (-((n : ℝ) / 2)) : ℝ) : ℂ) * ((laplacianSymbol h ξ ^ α : ℝ) : ℂ) *
            ((((2 * Real.pi) ^ (-((n : ℝ) / 2)) : ℝ) : ℂ) *
              ((laplacianSymbol h ξ ^ α : ℝ) : ℂ) ^ m))
        = ((((2 * Real.pi) ^ ((n : ℝ) / 2) : ℝ) : ℂ) *
            (((2 * Real.pi) ^ (-((n : ℝ) / 2)) : ℝ) : ℂ)) *
          ((((2 * Real.pi) ^ (-((n : ℝ) / 2)) : ℝ) : ℂ) *
            (((laplacianSymbol h ξ ^ α : ℝ) : ℂ) * ((laplacianSymbol h ξ ^ α : ℝ) : ℂ) ^ m)) := by
            ring
      _ = (((2 * Real.pi) ^ (-((n : ℝ) / 2)) : ℝ) : ℂ) *
            ((laplacianSymbol h ξ ^ α : ℝ) : ℂ) ^ (m + 1) := by
          rw [two_pi_rpow_cancel n, one_mul, pow_succ']

/-- Wiener $\ell_1(h\mathbb{Z}^n)$ convolution kernel $E_{\alpha, z}$ with Fourier symbol
$(2\pi)^{-n/2} \exp(z (d_h(\xi)^2)^\alpha)$ for $0 < \alpha \le 1$ and $z \in \mathbb{C}$. -/
noncomputable def fracSemigroupKernel {n : ℕ} (h α : ℝ) (z : ℂ) (x : latticeSubgroup n h) : ℂ :=
  if α = 1 then discreteHeatKernel h (-z) x
  else ∑' m : ℕ, (z ^ m / (m.factorial : ℂ)) * fracLapKernelPow h α m x

/-- Unfolding equation for `fracSemigroupKernel`. -/
theorem fracSemigroupKernel_def {n : ℕ} (h α : ℝ) (z : ℂ) (x : latticeSubgroup n h) :
    fracSemigroupKernel h α z x =
      if α = 1 then discreteHeatKernel h (-z) x
      else ∑' m : ℕ, (z ^ m / (m.factorial : ℂ)) * fracLapKernelPow h α m x := by rfl

@[simp, grind =] theorem fracSemigroupKernel_one {n : ℕ} (h : ℝ) (z : ℂ)
    (x : latticeSubgroup n h) :
    fracSemigroupKernel h 1 z x = discreteHeatKernel h (-z) x := by
  simp [fracSemigroupKernel_def]

theorem fracSemigroupKernel_of_ne_one {n : ℕ} {h α : ℝ} (hα : α ≠ 1) (z : ℂ)
    (x : latticeSubgroup n h) :
    fracSemigroupKernel h α z x =
      ∑' m : ℕ, (z ^ m / (m.factorial : ℂ)) * fracLapKernelPow h α m x := by
  rw [fracSemigroupKernel_def]; exact ite_eq_right_iff.mpr fun h1 ↦ absurd h1 hα

private lemma summable_prod_fracSemigroupKernel_series {n : ℕ} {h α : ℝ} (hh : 0 < h)
    (hα0 : 0 < α) (hα1 : α < 1) (z : ℂ) :
    Summable (fun p : ℕ × Lat n h ↦
      ‖(z ^ p.1 / (p.1.factorial : ℂ)) * fracLapKernelPow h α p.1 p.2‖) := by
  let M : ℝ := ∑' x : Lat n h, h ^ n * ‖fracLapKernel h α x‖
  have hM : 0 ≤ M := tsum_nonneg fun _ ↦ by positivity
  have hhn_pos : 0 < h ^ n := pow_pos hh n
  rw [summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)]
  refine ⟨fun m ↦ ?_, ?_⟩
  · exact ((summable_norm_fracLapKernelPow hh hα0 hα1 m).mul_left
      ‖z ^ m / (m.factorial : ℂ)‖).congr fun x ↦ (norm_mul _ _).symm
  · refine Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
      ((Real.summable_pow_div_factorial (‖z‖ * M)).mul_left (h ^ n)⁻¹)
    have hpow := tsum_mul_norm_fracLapKernelPow_le (n := n) hh hα0 hα1 m
    rw [tsum_mul_left] at hpow
    have hts : (∑' x : Lat n h, ‖fracLapKernelPow h α m x‖) ≤ (h ^ n)⁻¹ * M ^ m :=
      (le_inv_mul_iff₀ hhn_pos).mpr hpow
    calc (∑' x : Lat n h, ‖(z ^ m / (m.factorial : ℂ)) * fracLapKernelPow h α m x‖)
        = (‖z‖ ^ m / (m.factorial : ℝ)) * ∑' x : Lat n h, ‖fracLapKernelPow h α m x‖ := by
          simp_rw [norm_mul, norm_div, norm_pow, Complex.norm_natCast, tsum_mul_left]
      _ ≤ (‖z‖ ^ m / (m.factorial : ℝ)) * ((h ^ n)⁻¹ * M ^ m) :=
          mul_le_mul_of_nonneg_left hts (by positivity)
      _ = (h ^ n)⁻¹ * ((‖z‖ * M) ^ m / (m.factorial : ℝ)) := by rw [mul_pow]; ring

/-- $\ell_1$ norm summability of `fracSemigroupKernel h α z` for $h > 0$, $0 < \alpha \le 1$,
and all $z \in \mathbb{C}$. -/
theorem summable_norm_fracSemigroupKernel {n : ℕ} {h α : ℝ} (hh : 0 < h) (hα0 : 0 < α)
    (hα1 : α ≤ 1) (z : ℂ) :
    Summable (fun x : latticeSubgroup n h ↦ ‖fracSemigroupKernel h α z x‖) := by
  rcases eq_or_lt_of_le hα1 with rfl | hα_lt
  · simpa only [fracSemigroupKernel_one] using summable_norm_discreteHeatKernel hh (-z)
  · have hprod := summable_prod_fracSemigroupKernel_series (n := n) hh hα0 hα_lt z
    have hswap := (Equiv.prodComm (Lat n h) ℕ).summable_iff.mpr hprod
    obtain ⟨hslice, hiter⟩ := (summable_prod_of_nonneg fun _ ↦ norm_nonneg _).mp hswap
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun x ↦ ?_) hiter
    rw [fracSemigroupKernel_of_ne_one hα_lt.ne]
    exact norm_tsum_le_tsum_norm (hslice x)

/-- Periodic discrete Fourier transform of `fracSemigroupKernel h α z` for $h > 0$,
$0 < \alpha \le 1$, and all $z \in \mathbb{C}$:
$\mathcal{F}_{h,\mathrm{per}}(E_{\alpha, z})(\xi) = (2\pi)^{-n/2} \exp(z (d_h(\xi)^2)^\alpha)$. -/
theorem discreteFourierPeriodic_fracSemigroupKernel {n : ℕ} {h α : ℝ} (hh : 0 < h) (hα0 : 0 < α)
    (hα1 : α ≤ 1) (z : ℂ) (ξ : EuclideanSpace ℝ (Fin n)) :
    discreteFourierPeriodic h (fracSemigroupKernel h α z) ξ =
      (((2 * Real.pi) ^ (-((n : ℝ) / 2)) : ℝ) : ℂ) *
        Complex.exp (z * ((laplacianSymbol h ξ ^ α : ℝ) : ℂ)) := by
  rcases eq_or_lt_of_le hα1 with rfl | hα_lt
  · have h1 : fracSemigroupKernel (n := n) h 1 z = discreteHeatKernel h (-z) :=
      funext (fracSemigroupKernel_one h z)
    rw [h1, Real.rpow_one, discreteFourierPeriodic_discreteHeatKernel hh (-z) ξ, neg_neg]
  · let F : ℕ × Lat n h → ℂ := fun p ↦
      fPhase p.2 ξ * ((z ^ p.1 / (p.1.factorial : ℂ)) * fracLapKernelPow h α p.1 p.2)
    have hF_norm : Summable (fun p : ℕ × Lat n h ↦ ‖F p‖) :=
      (summable_prod_fracSemigroupKernel_series (n := n) hh hα0 hα_lt z).congr fun p ↦ by
        dsimp [F]; rw [norm_mul (fPhase p.2 ξ), norm_fPhase, one_mul]
    have hF : Summable F := Summable.of_norm hF_norm
    let c : ℂ := ((h ^ n / (2 * Real.pi) ^ ((n : ℝ) / 2) : ℝ) : ℂ)
    have hswap : (∑' x : Lat n h, ∑' m : ℕ, F (m, x)) = ∑' m : ℕ, ∑' x : Lat n h, F (m, x) := by
      have h1 : (∑' m : ℕ, ∑' x : Lat n h, F (m, x)) = ∑' p : ℕ × Lat n h, F p :=
        hF.tsum_prod.symm
      have h2 : (∑' x : Lat n h, ∑' m : ℕ, F (m, x)) = ∑' p : ℕ × Lat n h, F p := by
        have hFs := (Equiv.prodComm (Lat n h) ℕ).summable_iff.mpr hF
        exact hFs.tsum_prod.symm.trans ((Equiv.prodComm (Lat n h) ℕ).tsum_eq F)
      exact h2.trans h1.symm
    rw [discreteFourierPeriodic_def]
    change c * ∑' x : Lat n h, fPhase x ξ * fracSemigroupKernel h α z x = _
    have hinner1 (x : Lat n h) :
        fPhase x ξ * fracSemigroupKernel h α z x = ∑' m : ℕ, F (m, x) := by
      rw [fracSemigroupKernel_of_ne_one hα_lt.ne, ← tsum_mul_left]
    simp_rw [hinner1]
    rw [hswap, ← tsum_mul_left]
    have hterm (m : ℕ) : c * ∑' x : Lat n h, F (m, x) =
        (((2 * Real.pi) ^ (-((n : ℝ) / 2)) : ℝ) : ℂ) *
          ((z * ((laplacianSymbol h ξ ^ α : ℝ) : ℂ)) ^ m / (m.factorial : ℂ)) := by
      have hinner : (fun x : Lat n h ↦ F (m, x)) = fun x ↦
          (z ^ m / (m.factorial : ℂ)) * (fPhase x ξ * fracLapKernelPow h α m x) := by
        ext x; dsimp [F]; ring
      rw [hinner, tsum_mul_left, mul_left_comm]
      have hdf : c * ∑' x : Lat n h, fPhase x ξ * fracLapKernelPow h α m x =
          discreteFourierPeriodic h (fracLapKernelPow h α m) ξ := by
        rw [discreteFourierPeriodic_def]; rfl
      rw [hdf, discreteFourierPeriodic_fracLapKernelPow hh hα0 hα_lt m ξ, mul_pow]; ring
    simp_rw [hterm]
    rw [tsum_mul_left, Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]

/-- Scalar convolution representation
$\exp(-t e^{i\theta}(-\Delta_h)^\alpha)\Phi = E_{\alpha, -t e^{i\theta}} \star_h \Phi$
for $h > 0$, $0 < \alpha \le 1$, $\theta, t \in \mathbb{R}$, and $\Phi \in \ell_1$. -/
theorem fractionalSemigroup_eq_scalarConv_fracSemigroupKernel {n : ℕ} {h α : ℝ} (hh : 0 < h)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (θ t : ℝ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E] {Φ : latticeSubgroup n h → E}
    (hΦ : Summable (fun x : latticeSubgroup n h ↦ ‖Φ x‖)) (x : latticeSubgroup n h) :
    fractionalSemigroup h α θ t Φ x =
      scalarConv h (fracSemigroupKernel h α (-(t : ℂ) * Complex.exp (Complex.I * θ))) Φ x := by
  let z : ℂ := -(t : ℂ) * Complex.exp (Complex.I * θ)
  have hK := summable_norm_fracSemigroupKernel (n := n) hh hα0 hα1 z
  rw [← discreteFourierInv_discreteFourier_l1 hh (summable_norm_scalarConv h hK hΦ) x,
    fractionalSemigroup_def]
  refine discreteFourierInv_congr_ae ?_ x
  filter_upwards [ae_restrict_mem (measurableSet_brillouinZone n h)] with ξ hξ
  rw [discreteFourier_scalarConv h hK hΦ ξ,
    discreteFourier_of_mem (fracSemigroupKernel h α z) hξ,
    discreteFourier_of_mem Φ hξ,
    discreteFourierPeriodic_fracSemigroupKernel hh hα0 hα1 z ξ,
    ← smul_assoc, smul_eq_mul, ← mul_assoc, two_pi_rpow_cancel n, one_mul]

/-- $\ell_1$ norm summability of $\exp(-t e^{i\theta}(-\Delta_h)^\alpha)\Phi$ for ALL
$0 < \alpha \le 1$, $h > 0$, $\theta, t \in \mathbb{R}$, and $\Phi \in \ell_1(h\mathbb{Z}^n; E)$. -/
theorem summable_norm_fractionalSemigroup {n : ℕ} {h α : ℝ} (hh : 0 < h) (hα0 : 0 < α)
    (hα1 : α ≤ 1) (θ t : ℝ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E] {Φ : latticeSubgroup n h → E}
    (hΦ : Summable (fun x : latticeSubgroup n h ↦ ‖Φ x‖)) :
    Summable (fun x : latticeSubgroup n h ↦ ‖fractionalSemigroup h α θ t Φ x‖) := by
  have heq : fractionalSemigroup h α θ t Φ =
      scalarConv h (fracSemigroupKernel h α (-(t : ℂ) * Complex.exp (Complex.I * θ))) Φ :=
    funext (fractionalSemigroup_eq_scalarConv_fracSemigroupKernel hh hα0 hα1 θ t hΦ)
  rw [heq]
  exact summable_norm_scalarConv h (summable_norm_fracSemigroupKernel (n := n) hh hα0 hα1 _) hΦ

/-- Discrete Fourier multiplier identity
$\mathcal{F}_h(\exp(-t e^{i\theta}(-\Delta_h)^\alpha)\Phi)(\xi) =
e^{-t e^{i\theta}(d_h(\xi)^2)^\alpha} \mathcal{F}_h \Phi(\xi)$
for ALL $0 < \alpha \le 1$, $h > 0$, $\theta, t \in \mathbb{R}$, $\Phi \in \ell_1$, and
$\xi \in \mathbb{R}^n$. -/
theorem discreteFourier_fractionalSemigroup {n : ℕ} {h α : ℝ} (hh : 0 < h) (hα0 : 0 < α)
    (hα1 : α ≤ 1) (θ t : ℝ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E] {Φ : latticeSubgroup n h → E}
    (hΦ : Summable (fun x : latticeSubgroup n h ↦ ‖Φ x‖)) (ξ : EuclideanSpace ℝ (Fin n)) :
    discreteFourier h (fractionalSemigroup h α θ t Φ) ξ =
      Complex.exp (-(t : ℂ) * Complex.exp (Complex.I * θ) * (laplacianSymbol h ξ ^ α : ℝ)) •
        discreteFourier h Φ ξ := by
  let z : ℂ := -(t : ℂ) * Complex.exp (Complex.I * θ)
  have hK := summable_norm_fracSemigroupKernel (n := n) hh hα0 hα1 z
  have heq : fractionalSemigroup h α θ t Φ = scalarConv h (fracSemigroupKernel h α z) Φ :=
    funext (fractionalSemigroup_eq_scalarConv_fracSemigroupKernel hh hα0 hα1 θ t hΦ)
  rw [heq, discreteFourier_scalarConv h hK hΦ ξ]
  by_cases hξ : ξ ∈ brillouinZone n h
  · rw [discreteFourier_of_mem (fracSemigroupKernel h α z) hξ,
      discreteFourierPeriodic_fracSemigroupKernel hh hα0 hα1 z ξ,
      ← smul_assoc, smul_eq_mul, ← mul_assoc, two_pi_rpow_cancel n, one_mul]
  · simp [discreteFourier_of_notMem, hξ]

/-! ### 3. Semigroup Law, $\ell_2$ Contraction, and Operator Commutation -/

/-- Initial-time identity $\exp(-0 \cdot e^{i\theta}(-\Delta_h)^\alpha)\Phi = \Phi$ for
$\Phi \in \ell_1(h\mathbb{Z}^n; E)$ and $h > 0$. -/
theorem fractionalSemigroup_zero_t {n : ℕ} {h : ℝ} (hh : 0 < h) (α θ : ℝ) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
    [CompleteSpace E] {Φ : latticeSubgroup n h → E}
    (hΦ : Summable (fun x : latticeSubgroup n h ↦ ‖Φ x‖)) (x : latticeSubgroup n h) :
    fractionalSemigroup h α θ 0 Φ x = Φ x := by
  rw [fractionalSemigroup_def]
  simp only [Complex.ofReal_zero, neg_zero, zero_mul, Complex.exp_zero, one_smul]
  exact discreteFourierInv_discreteFourier_l1 hh hΦ x

/-- Semigroup property $S(t_1 + t_2)\Phi = S(t_1)(S(t_2)\Phi)$ on $\ell_1(h\mathbb{Z}^n; E)$ for
$h > 0$ and $0 < \alpha \le 1$. -/
theorem fractionalSemigroup_add {n : ℕ} {h α : ℝ} (hh : 0 < h) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (θ t₁ t₂ : ℝ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] [CompleteSpace E] {Φ : latticeSubgroup n h → E}
    (hΦ : Summable (fun x : latticeSubgroup n h ↦ ‖Φ x‖)) (x : latticeSubgroup n h) :
    fractionalSemigroup h α θ (t₁ + t₂) Φ x =
      fractionalSemigroup h α θ t₁ (fractionalSemigroup h α θ t₂ Φ) x := by
  rw [fractionalSemigroup_def, fractionalSemigroup_def]
  refine discreteFourierInv_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_) x
  rw [discreteFourier_fractionalSemigroup hh hα0 hα1 θ t₂ hΦ ξ, smul_smul, ← Complex.exp_add]
  congr 2; push_cast; ring

private lemma norm_cexp_fractionalSymbol_le {n : ℕ} {h α : ℝ} (hα : 0 ≤ α) (θ t : ℝ)
    (ξ : Rn n) :
    ‖Complex.exp (-(t : ℂ) * Complex.exp (Complex.I * θ) * (laplacianSymbol h ξ ^ α : ℝ))‖ ≤
      Real.exp (|t| * (4 * (n : ℝ) / h ^ 2) ^ α) := by
  rw [Complex.norm_exp]; refine Real.exp_le_exp.mpr ?_
  have hre : (-(t : ℂ) * Complex.exp (Complex.I * θ) * (laplacianSymbol h ξ ^ α : ℝ)).re =
      -(t * Real.cos θ) * laplacianSymbol h ξ ^ α := by
    simp [mul_comm Complex.I, Complex.exp_mul_I, Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  rw [hre]
  refine (le_abs_self _).trans ?_
  rw [abs_mul, abs_neg, abs_mul,
    abs_of_nonneg (Real.rpow_nonneg (laplacianSymbol_nonneg h ξ) α)]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one θ) (abs_nonneg t))
    (Real.rpow_le_rpow (laplacianSymbol_nonneg h ξ) (laplacianSymbol_le h ξ) hα)
    (Real.rpow_nonneg (laplacianSymbol_nonneg h ξ) α) (by positivity)).trans_eq (by ring)

private lemma norm_cexp_fractionalSymbol_le_one {n : ℕ} {h α : ℝ} (hα1 : α ≤ 1)
    {θ t : ℝ} (hθ : |θ| ≤ α * Real.pi / 2) (ht : 0 ≤ t) (ξ : Rn n) :
    ‖Complex.exp (-(t : ℂ) * Complex.exp (Complex.I * θ) * (laplacianSymbol h ξ ^ α : ℝ))‖ ≤ 1 := by
  rw [Complex.norm_exp, Real.exp_le_one_iff]
  have hre : (-(t : ℂ) * Complex.exp (Complex.I * θ) * (laplacianSymbol h ξ ^ α : ℝ)).re =
      -(t * Real.cos θ) * laplacianSymbol h ξ ^ α := by
    simp [mul_comm Complex.I, Complex.exp_mul_I, Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  rw [hre]
  have hθ_le : |θ| ≤ Real.pi / 2 :=
    hθ.trans (by nlinarith [Real.pi_pos])
  have hcos : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc (abs_le.mp hθ_le)
  have hpow : 0 ≤ laplacianSymbol h ξ ^ α := Real.rpow_nonneg (laplacianSymbol_nonneg h ξ) α
  nlinarith [mul_nonneg ht hcos]

private lemma memLp_fractionalSemigroup_fourier {n : ℕ} {h α : ℝ} (hα : 0 ≤ α) (θ t : ℝ)
    {Φ : Lat n h → ClN n} (hΦ : Summable (fun x ↦ ‖Φ x‖)) :
    MemLp (fun ξ ↦
      Complex.exp (-(t : ℂ) * Complex.exp (Complex.I * θ) * (laplacianSymbol h ξ ^ α : ℝ)) •
        discreteFourier h Φ ξ) 2 (volume.restrict (brillouinZone n h)) := by
  let _ : IsFiniteMeasure (volume.restrict (brillouinZone n h)) :=
    instIsFiniteMeasureRestrictBrillouinZone n h
  let D : ℝ := |h ^ n / (2 * Real.pi) ^ ((n : ℝ) / 2)| * ∑' y : Lat n h, ‖Φ y‖
  have hF_meas :
      AEStronglyMeasurable (discreteFourier h Φ) (volume.restrict (brillouinZone n h)) := by
    rw [show discreteFourier h Φ = fun ξ ↦ @ite _ (ξ ∈ brillouinZone n h)
        (Classical.propDecidable _) (discreteFourierPeriodic h Φ ξ) 0 from
      funext (discreteFourier_def h Φ)]
    exact (StronglyMeasurable.ite (measurableSet_brillouinZone n h)
      (continuous_discreteFourierPeriodic_of_summable h hΦ).stronglyMeasurable
      stronglyMeasurable_const).aestronglyMeasurable
  have hm_cont : Continuous (fun ξ : Rn n ↦
      Complex.exp (-(t : ℂ) * Complex.exp (Complex.I * θ) * (laplacianSymbol h ξ ^ α : ℝ))) :=
    Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      ((continuous_laplacianSymbol h).rpow_const fun _ ↦ Or.inr hα)))
  refine MemLp.of_bound (hm_cont.aestronglyMeasurable.smul hF_meas)
    (Real.exp (|t| * (4 * (n : ℝ) / h ^ 2) ^ α) * D) ?_
  filter_upwards [ae_restrict_mem (measurableSet_brillouinZone n h)] with ξ hξ
  rw [norm_smul]
  have hF_bd : ‖discreteFourier h Φ ξ‖ ≤ D := by
    rw [discreteFourier_of_mem Φ hξ, discreteFourierPeriodic_def, norm_smul, Complex.norm_real,
      Real.norm_eq_abs]
    have hsm : Summable (fun y : Lat n h ↦ ‖fPhase y ξ • Φ y‖) :=
      hΦ.congr fun y ↦ by rw [norm_smul, norm_fPhase, one_mul]
    exact mul_le_mul_of_nonneg_left ((norm_tsum_le_tsum_norm hsm).trans
      (hsm.tsum_le_tsum (fun y ↦ by rw [norm_smul, norm_fPhase, one_mul]) hΦ)) (abs_nonneg _)
  exact mul_le_mul (norm_cexp_fractionalSymbol_le hα θ t ξ) hF_bd
    (norm_nonneg _) (Real.exp_nonneg _)

/-- Square-integrability of $\exp(-t e^{i\theta}(-\Delta_h)^\alpha)\Phi$ in $\ell_2(h\mathbb{Z}^n)$
for $\alpha \ge 0$, $h > 0$, $\theta, t \in \mathbb{R}$, and $\Phi \in \ell_1$. -/
theorem memLp_fractionalSemigroup {n : ℕ} {h α : ℝ} (hh : 0 < h) (hα : 0 ≤ α) (θ t : ℝ)
    {Φ : latticeSubgroup n h → ClComplex n n} (hΦ : Summable (fun x ↦ ‖Φ x‖)) :
    MemLp (fractionalSemigroup h α θ t Φ) 2 (latticeMeasure n h) := by
  let hmg := memLp_fractionalSemigroup_fourier hα θ t hΦ
  let F : L2Lattice n h := (discreteFourierL2Equiv n hh).symm (hmg.toLp _)
  have hae : fractionalSemigroup h α θ t Φ =ᵐ[latticeMeasure n h] F :=
    (ae_eq_latticeMeasure_iff hh).mpr fun x ↦ by
      rw [fractionalSemigroup_def, discreteFourierL2Equiv_symm_apply n hh]
      exact discreteFourierInv_congr_ae (MemLp.coeFn_toLp hmg).symm x
  exact (Lp.memLp F).ae_eq hae.symm

/-- Momentum-space multiplier representation of $\exp(-t e^{i\theta}(-\Delta_h)^\alpha)\Phi$ under
`discreteFourierL2Equiv` for $\alpha \ge 0$, $h > 0$, and $\Phi \in \ell_1$. -/
theorem discreteFourierL2Equiv_fractionalSemigroup {n : ℕ} {h α : ℝ} (hh : 0 < h) (hα : 0 ≤ α)
    (θ t : ℝ) {Φ : latticeSubgroup n h → ClComplex n n} (hΦ : Summable (fun x ↦ ‖Φ x‖)) :
    (discreteFourierL2Equiv n hh
      ((memLp_fractionalSemigroup hh hα θ t hΦ).toLp (fractionalSemigroup h α θ t Φ)) :
      EuclideanSpace ℝ (Fin n) → ClComplex n n) =ᵐ[volume.restrict (brillouinZone n h)]
      fun ξ ↦
        Complex.exp (-(t : ℂ) * Complex.exp (Complex.I * θ) * (laplacianSymbol h ξ ^ α : ℝ)) •
          discreteFourier h Φ ξ := by
  let hmg := memLp_fractionalSemigroup_fourier hα θ t hΦ
  have hF : (memLp_fractionalSemigroup hh hα θ t hΦ).toLp (fractionalSemigroup h α θ t Φ) =
      (discreteFourierL2Equiv n hh).symm (hmg.toLp _) := (L2Lattice.ext_iff hh).mpr fun x ↦ by
    rw [L2Lattice.coeFn_toLp_apply hh, fractionalSemigroup_def,
      discreteFourierL2Equiv_symm_apply n hh]
    exact discreteFourierInv_congr_ae (MemLp.coeFn_toLp hmg).symm x
  rw [hF, LinearIsometryEquiv.apply_symm_apply]; exact MemLp.coeFn_toLp hmg

/-- $\ell_2(h\mathbb{Z}^n)$ contraction property of $\exp(-t e^{i\theta}(-\Delta_h)^\alpha)$ for
$0 < \alpha \le 1$, $|\theta| \le \alpha\pi/2$, and $t \ge 0$. -/
theorem norm_toLp_fractionalSemigroup_le {n : ℕ} {h α : ℝ} (hh : 0 < h) (hα0 : 0 < α)
    (hα1 : α ≤ 1) {θ t : ℝ} (hθ : |θ| ≤ α * Real.pi / 2) (ht : 0 ≤ t)
    {Φ : latticeSubgroup n h → ClComplex n n} (hΦ : Summable (fun x ↦ ‖Φ x‖)) :
    ‖(memLp_fractionalSemigroup hh hα0.le θ t hΦ).toLp (fractionalSemigroup h α θ t Φ)‖ ≤
      ‖((memLp_fractionalSemigroup hh hα0.le θ 0 hΦ).ae_eq
        (Filter.Eventually.of_forall (fractionalSemigroup_zero_t hh α θ hΦ))).toLp Φ‖ := by
  have h0_eq : ((memLp_fractionalSemigroup hh hα0.le θ 0 hΦ).ae_eq
        (Filter.Eventually.of_forall (fractionalSemigroup_zero_t hh α θ hΦ))).toLp Φ =
      (memLp_fractionalSemigroup hh hα0.le θ 0 hΦ).toLp (fractionalSemigroup h α θ 0 Φ) :=
    (L2Lattice.ext_iff hh).mpr fun x ↦ by
      rw [L2Lattice.coeFn_toLp_apply hh, L2Lattice.coeFn_toLp_apply hh,
        fractionalSemigroup_zero_t hh α θ hΦ x]
  rw [h0_eq, ← (discreteFourierL2Equiv n hh).norm_map, ← (discreteFourierL2Equiv n hh).norm_map]
  simp only [Lp.norm_def]
  refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) ?_
  rw [eLpNorm_congr_ae (discreteFourierL2Equiv_fractionalSemigroup hh hα0.le θ t hΦ),
    eLpNorm_congr_ae (discreteFourierL2Equiv_fractionalSemigroup hh hα0.le θ 0 hΦ)]
  refine eLpNorm_mono_ae (memLp_fractionalSemigroup_fourier hα0.le θ t hΦ).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ξ ↦ ?_)
  simp only [Complex.ofReal_zero, neg_zero, zero_mul, Complex.exp_zero, one_smul, norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg _)
    (norm_cexp_fractionalSymbol_le_one hα1 hθ ht ξ)

/-- Commutation of `discreteDiracSpatial` with `fractionalSemigroup` for $h > 0$ and
$0 < \alpha \le 1$. -/
theorem discreteDiracSpatial_fractionalSemigroup {n : ℕ} {h α : ℝ} (hh : 0 < h) (hα0 : 0 < α)
    (hα1 : α ≤ 1) (θ t : ℝ) {Φ : latticeSubgroup n h → ClComplex n n}
    (hΦ : Summable (fun x ↦ ‖Φ x‖)) (x : latticeSubgroup n h) :
    discreteDiracSpatial h (fractionalSemigroup h α θ t Φ) x =
      fractionalSemigroup h α θ t (discreteDiracSpatial h Φ) x := by
  have hS := summable_norm_fractionalSemigroup hh hα0 hα1 θ t hΦ
  have hD := summable_discreteDiracSpatial hΦ
  rw [← discreteFourierInv_discreteFourier_l1 hh (summable_discreteDiracSpatial hS) x,
    ← discreteFourierInv_discreteFourier_l1 hh (summable_norm_fractionalSemigroup hh hα0 hα1 θ t hD)
      x]
  refine discreteFourierInv_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_) x
  rw [discreteFourier_discreteDiracSpatial h hS ξ,
    discreteFourier_fractionalSemigroup hh hα0 hα1 θ t hΦ ξ,
    discreteFourier_fractionalSemigroup hh hα0 hα1 θ t hD ξ,
    discreteFourier_discreteDiracSpatial h hΦ ξ, mul_smul_comm]

/-- Commutation of `discreteDirac` with `fractionalSemigroup` for $h > 0$ and
$0 < \alpha \le 1$. -/
theorem discreteDirac_fractionalSemigroup {n : ℕ} {h α : ℝ} (hh : 0 < h) (hα0 : 0 < α)
    (hα1 : α ≤ 1) (θ t : ℝ) {Ψ : latticeSubgroup n h → ClComplex (n + 1) (n + 1)}
    (hΨ : Summable (fun x ↦ ‖Ψ x‖)) (x : latticeSubgroup n h) :
    discreteDirac h (fractionalSemigroup h α θ t Ψ) x =
      fractionalSemigroup h α θ t (discreteDirac h Ψ) x := by
  have hS := summable_norm_fractionalSemigroup hh hα0 hα1 θ t hΨ
  have hD := summable_discreteDirac hΨ
  rw [← discreteFourierInv_discreteFourier_l1 hh (summable_discreteDirac hS) x,
    ← discreteFourierInv_discreteFourier_l1 hh (summable_norm_fractionalSemigroup hh hα0 hα1 θ t hD)
      x]
  refine discreteFourierInv_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_) x
  rw [discreteFourier_discreteDirac h hS ξ,
    discreteFourier_fractionalSemigroup hh hα0 hα1 θ t hΨ ξ,
    discreteFourier_fractionalSemigroup hh hα0 hα1 θ t hD ξ,
    discreteFourier_discreteDirac h hΨ ξ, mul_smul_comm]

/-- Commutation of `discreteLaplacian` with `fractionalSemigroup` for $h > 0$ and
$0 < \alpha \le 1$. -/
theorem discreteLaplacian_fractionalSemigroup {n : ℕ} {h α : ℝ} (hh : 0 < h) (hα0 : 0 < α)
    (hα1 : α ≤ 1) (θ t : ℝ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E] {Φ : latticeSubgroup n h → E}
    (hΦ : Summable (fun x ↦ ‖Φ x‖)) (x : latticeSubgroup n h) :
    discreteLaplacian h (fractionalSemigroup h α θ t Φ) x =
      fractionalSemigroup h α θ t (discreteLaplacian h Φ) x := by
  have hS := summable_norm_fractionalSemigroup hh hα0 hα1 θ t hΦ
  have hL := summable_discreteLaplacian hΦ
  have hneg : -discreteLaplacian h (fractionalSemigroup h α θ t Φ) x =
      -fractionalSemigroup h α θ t (discreteLaplacian h Φ) x := by
    have hL' : Summable (fun y ↦ ‖-discreteLaplacian h Φ y‖) := by
      simpa only [norm_neg] using hL
    have hSL' : Summable (fun y ↦ ‖-discreteLaplacian h (fractionalSemigroup h α θ t Φ) y‖) := by
      simpa only [norm_neg] using summable_discreteLaplacian hS
    have hneg_sg : -fractionalSemigroup h α θ t (discreteLaplacian h Φ) x =
        fractionalSemigroup h α θ t (fun y ↦ -discreteLaplacian h Φ y) x := by
      simpa only [neg_apply, ContinuousLinearMap.id_apply] using
        map_fractionalSemigroup_of_summable hα0.le θ t (-ContinuousLinearMap.id ℂ E) hL x
    rw [hneg_sg, ← discreteFourierInv_discreteFourier_l1 hh hSL' x,
      ← discreteFourierInv_discreteFourier_l1 hh
        (summable_norm_fractionalSemigroup hh hα0 hα1 θ t hL') x]
    refine discreteFourierInv_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_) x
    rw [discreteFourier_neg_discreteLaplacian h hS ξ,
      discreteFourier_fractionalSemigroup hh hα0 hα1 θ t hΦ ξ,
      discreteFourier_fractionalSemigroup hh hα0 hα1 θ t hL' ξ,
      discreteFourier_neg_discreteLaplacian h hΦ ξ, smul_comm]
  exact neg_injective hneg

/-- Commutation of Witt component projection `wittComp n m` with `fractionalSemigroup`. -/
theorem wittComp_fractionalSemigroup {n : ℕ} {h α : ℝ} (hα : 0 ≤ α) (θ t : ℝ) (m : Fin 4)
    {Ψ : latticeSubgroup n h → ClComplex (n + 1) (n + 1)} (hΨ : Summable (fun x ↦ ‖Ψ x‖))
    (x : latticeSubgroup n h) :
    wittComp n m (fractionalSemigroup h α θ t Ψ x) =
      fractionalSemigroup h α θ t (fun y ↦ wittComp n m (Ψ y)) x := by
  simpa only [wittCompCLM_apply] using
    map_fractionalSemigroup_of_summable hα θ t (wittCompCLM n m) hΨ x

/-- Commutation of Clifford left multiplication with `fractionalSemigroup`. -/
theorem clMulLeft_fractionalSemigroup {n p q : ℕ} {h α : ℝ} (hα : 0 ≤ α) (θ t : ℝ)
    (a : ClComplex p q) {Ψ : latticeSubgroup n h → ClComplex p q} (hΨ : Summable (fun x ↦ ‖Ψ x‖))
    (x : latticeSubgroup n h) :
    a * fractionalSemigroup h α θ t Ψ x =
      fractionalSemigroup h α θ t (fun y ↦ a * Ψ y) x := by
  simpa only [clMulLeftCLM_apply] using
    map_fractionalSemigroup_of_summable hα θ t (clMulLeftCLM a) hΨ x

/-- Commutation of left multiplication by $\mathfrak{f}$ with `fractionalSemigroup`. -/
theorem wittF_mul_fractionalSemigroup {n : ℕ} {h α : ℝ} (hα : 0 ≤ α) (θ t : ℝ)
    {Ψ : latticeSubgroup n h → ClComplex (n + 1) (n + 1)} (hΨ : Summable (fun x ↦ ‖Ψ x‖))
    (x : latticeSubgroup n h) :
    wittF n * fractionalSemigroup h α θ t Ψ x =
      fractionalSemigroup h α θ t (fun y ↦ wittF n * Ψ y) x :=
  clMulLeft_fractionalSemigroup hα θ t (wittF n) hΨ x

/-- Commutation of left multiplication by $\mathfrak{f}^\dagger$ with `fractionalSemigroup`. -/
theorem wittFDag_mul_fractionalSemigroup {n : ℕ} {h α : ℝ} (hα : 0 ≤ α) (θ t : ℝ)
    {Ψ : latticeSubgroup n h → ClComplex (n + 1) (n + 1)} (hΨ : Summable (fun x ↦ ‖Ψ x‖))
    (x : latticeSubgroup n h) :
    wittFDag n * fractionalSemigroup h α θ t Ψ x =
      fractionalSemigroup h α θ t (fun y ↦ wittFDag n * Ψ y) x :=
  clMulLeft_fractionalSemigroup hα θ t (wittFDag n) hΨ x

/-- Commutation of spatial subalgebra embedding `embedSpatial n` with `fractionalSemigroup`. -/
theorem embedSpatial_fractionalSemigroup {n : ℕ} {h α : ℝ} (hα : 0 ≤ α) (θ t : ℝ)
    {Φ : latticeSubgroup n h → ClComplex n n} (hΦ : Summable (fun x ↦ ‖Φ x‖))
    (x : latticeSubgroup n h) :
    embedSpatial n (fractionalSemigroup h α θ t Φ x) =
      fractionalSemigroup h α θ t (fun y ↦ embedSpatial n (Φ y)) x := by
  simpa only [embedSpatialCLM_apply] using
    map_fractionalSemigroup_of_summable hα θ t (embedSpatialCLM n) hΦ x

/-! ### 4. Lévy Stable Subordination Scaling Identity (`LevyLeblond_Preprint.tex:719-731`) -/

private lemma levy_cpow_symbol {n : ℕ} {h α θ t : ℝ} (hα0 : 0 < α)
    (hθ : |θ| ≤ α * Real.pi / 2) (ht : 0 < t) {ξ : Rn n} (hd : 0 < laplacianSymbol h ξ) :
    (((t ^ α⁻¹ * laplacianSymbol h ξ : ℝ) : ℂ) * Complex.exp (Complex.I * ((θ / α : ℝ) : ℂ))) ^
        (α : ℂ) =
      (t : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) * ((laplacianSymbol h ξ ^ α : ℝ) : ℂ) := by
  let a : ℝ := t ^ α⁻¹ * laplacianSymbol h ξ
  have ha : 0 < a := mul_pos (Real.rpow_pos_of_pos ht _) hd
  let w : ℂ := (Real.log a : ℂ) + Complex.I * ((θ / α : ℝ) : ℂ)
  have hs_eq : ((a : ℝ) : ℂ) * Complex.exp (Complex.I * ((θ / α : ℝ) : ℂ)) = Complex.exp w := by
    dsimp [w]; rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log ha]
  have hθ_div : |θ / α| ≤ Real.pi / 2 := by
    rw [abs_div, abs_of_pos hα0, div_le_iff₀ hα0]
    exact hθ.trans_eq (by ring)
  have hθ_Ioc : -Real.pi < w.im ∧ w.im ≤ Real.pi := by
    have hmem := abs_le.mp hθ_div
    have him : w.im = θ / α := by simp [w]
    rw [him]; constructor <;> linarith [Real.pi_pos]
  rw [hs_eq, Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero w),
    Complex.log_exp hθ_Ioc.1 hθ_Ioc.2]
  have hmul : w * (α : ℂ) =
      (Real.log (t * laplacianSymbol h ξ ^ α) : ℂ) + Complex.I * (θ : ℂ) := by
    dsimp [w, a]
    rw [Real.log_mul (Real.rpow_pos_of_pos ht _).ne' hd.ne', Real.log_rpow ht,
      Real.log_mul ht.ne' (Real.rpow_pos_of_pos hd α).ne', Real.log_rpow hd]
    have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα0.ne'
    push_cast; field_simp [hαc]
  rw [hmul, Complex.exp_add, ← Complex.ofReal_exp,
    Real.exp_log (mul_pos ht (Real.rpow_pos_of_pos hd α)), Complex.ofReal_mul]; ring

private lemma levy_integral_change_var {n : ℕ} {h α θ t : ℝ} (ht : 0 < t)
    (ξ : Rn n) (L : ℝ → ℝ) :
    (∫ u in Ioi (0 : ℝ),
        Complex.exp (-(u : ℂ) * (((t ^ α⁻¹ * laplacianSymbol h ξ : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((θ / α : ℝ) : ℂ)))) * (L u : ℂ)) =
      ∫ r in Ioi (0 : ℝ),
        Complex.exp (-(r : ℂ) * Complex.exp (Complex.I * ((θ / α : ℝ) : ℂ)) *
          (laplacianSymbol h ξ : ℂ)) * ((t ^ (-α⁻¹) * L (r * t ^ (-α⁻¹)) : ℝ) : ℂ) := by
  let c : ℝ := t ^ (-α⁻¹)
  have hc : 0 < c := Real.rpow_pos_of_pos ht _
  have hcc : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  let φ : ℝ → ℂ := fun u ↦
    Complex.exp (-(u : ℂ) * (((t ^ α⁻¹ * laplacianSymbol h ξ : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((θ / α : ℝ) : ℂ)))) * (L u : ℂ)
  have hchg := MeasureTheory.integral_comp_mul_right_Ioi (a := (0 : ℝ)) φ hc
  rw [zero_mul, Complex.real_smul, Complex.ofReal_inv] at hchg
  have hchg' : (∫ u in Ioi (0 : ℝ), φ u) = ∫ r in Ioi (0 : ℝ), (c : ℂ) * φ (r * c) := by
    rw [integral_const_mul, hchg, ← mul_assoc, mul_inv_cancel₀ hcc, one_mul]
  have hct : c * t ^ α⁻¹ = 1 := by
    dsimp [c]; rw [← Real.rpow_add ht, neg_add_cancel, Real.rpow_zero]
  change (∫ u in Ioi (0 : ℝ), φ u) = _
  rw [hchg']
  refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
  dsimp [φ]
  have hct' : (c : ℂ) * ((t ^ α⁻¹ : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, hct, Complex.ofReal_one]
  have hexp : -((r * c : ℝ) : ℂ) * (((t ^ α⁻¹ * laplacianSymbol h ξ : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((θ / α : ℝ) : ℂ))) =
      -(r : ℂ) * Complex.exp (Complex.I * ((θ / α : ℝ) : ℂ)) * (laplacianSymbol h ξ : ℂ) := by
    rw [Complex.ofReal_mul, Complex.ofReal_mul]
    calc -((r : ℂ) * (c : ℂ)) *
          ((((t ^ α⁻¹ : ℝ) : ℂ) * (laplacianSymbol h ξ : ℂ)) *
            Complex.exp (Complex.I * ((θ / α : ℝ) : ℂ)))
        = -((c : ℂ) * ((t ^ α⁻¹ : ℝ) : ℂ)) * (r : ℂ) *
            Complex.exp (Complex.I * ((θ / α : ℝ) : ℂ)) * (laplacianSymbol h ξ : ℂ) := by ring
      _ = -(r : ℂ) * Complex.exp (Complex.I * ((θ / α : ℝ) : ℂ)) *
            (laplacianSymbol h ξ : ℂ) := by rw [hct']; ring
  rw [hexp, Complex.ofReal_mul]; ring

private lemma re_ofReal_mul_cexp_I (a b : ℝ) :
    ((a : ℂ) * Complex.exp (Complex.I * (b : ℂ))).re = a * Real.cos b := by
  rw [mul_comm Complex.I (b : ℂ), Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]

/-- Lévy stable subordination scaling identity (`LevyLeblond_Preprint.tex:719-731`) in the strict
sector $|\theta| < \alpha\pi/2$: given any $L : \mathbb{R} \to \mathbb{R}$ with Laplace transform
$e^{-s^\alpha} = \int_0^\infty e^{-r s} L(r)\,dr$ on $\mathrm{Re}(s) > 0$, for $h > 0$,
$0 < \alpha < 1$, $t > 0$, and $\xi \in Q_h \setminus \{0\}$,
$e^{-t e^{i\theta}(d_h(\xi)^2)^\alpha} = \int_0^\infty e^{-r e^{i\theta/\alpha} d_h(\xi)^2}
t^{-1/\alpha} L(r t^{-1/\alpha})\,dr$. -/
theorem levy_subordination_symbol {n : ℕ} {h α θ t : ℝ} (hh : 0 < h) (hα0 : 0 < α)
    (hθ : |θ| < α * Real.pi / 2) (ht : 0 < t) {ξ : EuclideanSpace ℝ (Fin n)}
    (hξ : ξ ∈ brillouinZone n h) (hne : ξ ≠ 0) {L : ℝ → ℝ}
    (hL : ∀ s : ℂ, 0 < s.re → Complex.exp (-(s ^ (α : ℂ))) =
      ∫ r in Ioi (0 : ℝ), Complex.exp (-(r : ℂ) * s) * (L r : ℂ)) :
    Complex.exp (-(t : ℂ) * Complex.exp (Complex.I * θ) * (laplacianSymbol h ξ ^ α : ℝ)) =
      ∫ r in Ioi (0 : ℝ),
        Complex.exp (-(r : ℂ) * Complex.exp (Complex.I * ((θ / α : ℝ) : ℂ)) *
          (laplacianSymbol h ξ : ℂ)) * ((t ^ (-α⁻¹) * L (r * t ^ (-α⁻¹)) : ℝ) : ℂ) := by
  have hd : 0 < laplacianSymbol h ξ := laplacianSymbol_pos_of_mem_brillouinZone_ne_zero hh hξ hne
  let s : ℂ := ((t ^ α⁻¹ * laplacianSymbol h ξ : ℝ) : ℂ) *
    Complex.exp (Complex.I * ((θ / α : ℝ) : ℂ))
  have hs_re : 0 < s.re := by
    rw [show s.re = (t ^ α⁻¹ * laplacianSymbol h ξ) * Real.cos (θ / α) from
      re_ofReal_mul_cexp_I _ _]
    have hθ_div : |θ / α| < Real.pi / 2 := by
      rw [abs_div, abs_of_pos hα0, div_lt_iff₀ hα0]; exact hθ.trans_eq (by ring)
    exact mul_pos (mul_pos (Real.rpow_pos_of_pos ht _) hd)
      (Real.cos_pos_of_mem_Ioo (abs_lt.mp hθ_div))
  have h1 := hL s hs_re
  rw [levy_cpow_symbol hα0 hθ.le ht hd] at h1
  rw [show -(t : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) * ((laplacianSymbol h ξ ^ α : ℝ) : ℂ) =
      -((t : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) * ((laplacianSymbol h ξ ^ α : ℝ) : ℂ)) by ring]
  exact h1.trans (levy_integral_change_var ht ξ L)

/-- Full-sector Lévy stable subordination scaling identity (`LevyLeblond_Preprint.tex:719-731`)
including the sector boundary $|\theta| = \alpha\pi/2$ for any nonnegative measurable Lévy density
$L : \mathbb{R} \to \mathbb{R}$ satisfying $e^{-s^\alpha} = \int_0^\infty e^{-rs} L(r)\,dr$ on
$\mathrm{Re}(s) > 0$. -/
theorem levy_subordination_symbol_of_nonneg {n : ℕ} {h α θ t : ℝ} (hh : 0 < h) (hα0 : 0 < α)
    (hθ : |θ| ≤ α * Real.pi / 2) (ht : 0 < t) {ξ : EuclideanSpace ℝ (Fin n)}
    (hξ : ξ ∈ brillouinZone n h) (hne : ξ ≠ 0) {L : ℝ → ℝ} (hL_meas : Measurable L)
    (hL_nonneg : ∀ r : ℝ, 0 < r → 0 ≤ L r)
    (hL : ∀ s : ℂ, 0 < s.re → Complex.exp (-(s ^ (α : ℂ))) =
      ∫ r in Ioi (0 : ℝ), Complex.exp (-(r : ℂ) * s) * (L r : ℂ)) :
    Complex.exp (-(t : ℂ) * Complex.exp (Complex.I * θ) * (laplacianSymbol h ξ ^ α : ℝ)) =
      ∫ r in Ioi (0 : ℝ),
        Complex.exp (-(r : ℂ) * Complex.exp (Complex.I * ((θ / α : ℝ) : ℂ)) *
          (laplacianSymbol h ξ : ℂ)) * ((t ^ (-α⁻¹) * L (r * t ^ (-α⁻¹)) : ℝ) : ℂ) := by
  have hd : 0 < laplacianSymbol h ξ := laplacianSymbol_pos_of_mem_brillouinZone_ne_zero hh hξ hne
  have hL_int : IntegrableOn L (Ioi 0) := by
    let ε : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
    have hε_pos (k : ℕ) : 0 < ε k := by dsimp [ε]; positivity
    have hstep (k : ℕ) :
        (∫⁻ r in Ioi (0 : ℝ),
          if 0 < r then ENNReal.ofReal (Real.exp (-r * ε k) * L r) else 0) ≤ 1 := by
      have hc_int : IntegrableOn (fun r : ℝ ↦
          Complex.exp (-(r : ℂ) * (ε k : ℂ)) * (L r : ℂ)) (Ioi 0) := by
        by_contra hni
        have h0 := integral_undef hni
        have h1 := hL (ε k : ℂ) (by simpa using hε_pos k)
        exact Complex.exp_ne_zero _ (h1.trans h0)
      have hre_pt (r : ℝ) :
          Complex.reCLM (Complex.exp (-(r : ℂ) * (ε k : ℂ)) * (L r : ℂ)) =
            Real.exp (-r * ε k) * L r := by
        change (Complex.exp (-(r : ℂ) * (ε k : ℂ)) * (L r : ℂ)).re = _
        rw [← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_exp,
          ← Complex.ofReal_mul, Complex.ofReal_re]
      have hr_int : IntegrableOn (fun r : ℝ ↦ Real.exp (-r * ε k) * L r) (Ioi 0) :=
        (Complex.reCLM.integrable_comp hc_int).congr (Filter.Eventually.of_forall hre_pt)
      have hre_val : (∫ r in Ioi (0 : ℝ), Real.exp (-r * ε k) * L r) =
          Real.exp (-(ε k ^ α)) := by
        have h1 := congrArg Complex.re (hL (ε k : ℂ) (by simpa using hε_pos k))
        have h2 : (Complex.exp (-((ε k : ℂ) ^ (α : ℂ)))).re = Real.exp (-(ε k ^ α)) := by
          rw [← Complex.ofReal_cpow (hε_pos k).le, ← Complex.ofReal_neg, ← Complex.ofReal_exp,
            Complex.ofReal_re]
        have h3 := Complex.reCLM.integral_comp_comm hc_int
        have h4 : (∫ r in Ioi (0 : ℝ), Real.exp (-r * ε k) * L r) =
            Complex.reCLM (∫ r in Ioi (0 : ℝ), Complex.exp (-(r : ℂ) * (ε k : ℂ)) * (L r : ℂ)) :=
          (setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ (hre_pt r).symm).trans h3
        exact h4.trans (h1.symm.trans h2)
      have hcongr : (∫⁻ r in Ioi (0 : ℝ),
            if 0 < r then ENNReal.ofReal (Real.exp (-r * ε k) * L r) else 0) =
          ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-r * ε k) * L r) := by
        refine MeasureTheory.lintegral_congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
        simp [hr]
      rw [hcongr, ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hr_int
        (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
            exact mul_nonneg (Real.exp_nonneg _) (hL_nonneg r hr)), hre_val]
      exact ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr
        (neg_nonpos.mpr (Real.rpow_nonneg (hε_pos k).le α)))
    have hsup : (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (L r)) ≤ 1 := by
      let g : ℕ → ℝ → ℝ≥0∞ := fun k r ↦
        if 0 < r then ENNReal.ofReal (Real.exp (-r * ε k) * L r) else 0
      have hmono : Monotone g := by
        intro j k hjk r
        dsimp [g]
        split_ifs with hr
        · refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_)
            (hL_nonneg r hr))
          have hε_le : ε k ≤ ε j := one_div_le_one_div_of_le (by positivity) (by gcongr)
          nlinarith
        · exact le_rfl
      have hsup_eq : (fun r : ℝ ↦ ENNReal.ofReal (L r)) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
          fun r ↦ ⨆ k : ℕ, g k r := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
        symm
        refine le_antisymm (iSup_le fun k ↦ ?_) ?_
        · simp only [g, hr, ↓reduceIte]
          exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (hL_nonneg r hr)
            (Real.exp_le_one_iff.mpr (by nlinarith [hε_pos k])))
        · have htend : Tendsto (fun k : ℕ ↦ g k r) atTop (𝓝 (ENNReal.ofReal (L r))) := by
            simp only [g, hr, ↓reduceIte]
            have h0 : Tendsto (fun k : ℕ ↦ -r * ε k) atTop (𝓝 0) := by
              simpa [ε] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (-r)
            have h1 : Tendsto (fun k : ℕ ↦ Real.exp (-r * ε k) * L r) atTop (𝓝 (L r)) := by
              simpa using (Real.continuous_exp.tendsto 0 |>.comp h0).mul_const (L r)
            exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp h1
          exact le_of_tendsto htend (Filter.Eventually.of_forall fun k ↦
            le_iSup (fun m : ℕ ↦ g m r) k)
      calc (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (L r))
          = ∫⁻ r in Ioi (0 : ℝ), ⨆ k : ℕ, g k r := MeasureTheory.lintegral_congr_ae hsup_eq
        _ = ⨆ k : ℕ, ∫⁻ r in Ioi (0 : ℝ), g k r :=
            MeasureTheory.lintegral_iSup
              (fun k ↦ Measurable.ite measurableSet_Ioi
                ((Real.continuous_exp.comp (continuous_id.neg.mul continuous_const)
                  ).measurable.mul hL_meas).ennreal_ofReal measurable_const) hmono
        _ ≤ 1 := iSup_le hstep
    refine ⟨hL_meas.aestronglyMeasurable, ?_⟩
    rw [MeasureTheory.hasFiniteIntegral_iff_ofReal
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr; exact hL_nonneg r hr)]
    exact lt_of_le_of_lt hsup ENNReal.one_lt_top
  let s₀ : ℂ := ((t ^ α⁻¹ * laplacianSymbol h ξ : ℝ) : ℂ) *
    Complex.exp (Complex.I * ((θ / α : ℝ) : ℂ))
  have hs₀_re : 0 ≤ s₀.re := by
    rw [show s₀.re = (t ^ α⁻¹ * laplacianSymbol h ξ) * Real.cos (θ / α) from
      re_ofReal_mul_cexp_I _ _]
    have hθ_div : |θ / α| ≤ Real.pi / 2 := by
      rw [abs_div, abs_of_pos hα0, div_le_iff₀ hα0]; exact hθ.trans_eq (by ring)
    exact mul_nonneg (mul_pos (Real.rpow_pos_of_pos ht _) hd).le
      (Real.cos_nonneg_of_mem_Icc (abs_le.mp hθ_div))
  have hs₀_ne : s₀ ≠ 0 := mul_ne_zero
    (Complex.ofReal_ne_zero.mpr (mul_pos (Real.rpow_pos_of_pos ht _) hd).ne')
    (Complex.exp_ne_zero _)
  have hs₀_slit : s₀ ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    rcases eq_or_lt_of_le hs₀_re with h0 | hpos
    · refine Or.inr fun him ↦ hs₀_ne (Complex.ext h0.symm him)
    · exact Or.inl hpos
  let sk : ℕ → ℂ := fun k ↦ s₀ + ((1 / ((k : ℝ) + 1) : ℝ) : ℂ)
  have hsk_tendsto : Tendsto sk atTop (𝓝 s₀) := by
    have h0 : Tendsto (fun k : ℕ ↦ ((1 / ((k : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 (0 : ℂ)) := by
      have hc := Complex.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      simpa [Function.comp_def] using hc
    simpa [sk] using tendsto_const_nhds.add h0
  have hlim_lhs : Tendsto (fun k : ℕ ↦ Complex.exp (-(sk k ^ (α : ℂ)))) atTop
      (𝓝 (Complex.exp (-(s₀ ^ (α : ℂ))))) := by
    have hcp : ContinuousAt (fun z : ℂ ↦ Complex.exp (-(z ^ (α : ℂ)))) s₀ :=
      Complex.continuous_exp.continuousAt.comp
        ((((hasFDerivAt_id s₀).cpow (hasFDerivAt_const (α : ℂ) s₀) hs₀_slit).continuousAt).neg)
    exact hcp.tendsto.comp hsk_tendsto
  have hsk_re (k : ℕ) : 0 < (sk k).re := by
    change 0 < (s₀ + ((1 / ((k : ℝ) + 1) : ℝ) : ℂ)).re
    rw [Complex.add_re, Complex.ofReal_re]; positivity
  have hlim_rhs : Tendsto (fun k : ℕ ↦
      ∫ r in Ioi (0 : ℝ), Complex.exp (-(r : ℂ) * sk k) * (L r : ℂ)) atTop
      (𝓝 (∫ r in Ioi (0 : ℝ), Complex.exp (-(r : ℂ) * s₀) * (L r : ℂ))) := by
    refine tendsto_integral_of_dominated_convergence L (fun k ↦ ?_) hL_int (fun k ↦ ?_) ?_
    · exact ((Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.neg).mul continuous_const)).aestronglyMeasurable).mul
        (Complex.continuous_ofReal.comp_aestronglyMeasurable hL_meas.aestronglyMeasurable)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
      rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg (hL_nonneg r hr)]
      have hre : (-(r : ℂ) * sk k).re ≤ 0 := by
        have hre_eq : (-(r : ℂ) * sk k).re = -r * (sk k).re := by
          simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
            Complex.ofReal_im, neg_zero, zero_mul, sub_zero]
        rw [hre_eq]; nlinarith [hsk_re k]
      exact mul_le_of_le_one_left (hL_nonneg r hr) (Real.exp_le_one_iff.mpr hre)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r _
      exact ((Complex.continuous_exp.continuousAt.comp
        (continuousAt_const.mul continuousAt_id)).tendsto.comp hsk_tendsto).mul_const (L r : ℂ)
  have hval : Complex.exp (-(s₀ ^ (α : ℂ))) =
      ∫ r in Ioi (0 : ℝ), Complex.exp (-(r : ℂ) * s₀) * (L r : ℂ) :=
    tendsto_nhds_unique hlim_lhs (hlim_rhs.congr fun k ↦ (hL (sk k) (hsk_re k)).symm)
  rw [levy_cpow_symbol hα0 hθ ht hd] at hval
  rw [show -(t : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) * ((laplacianSymbol h ξ ^ α : ℝ) : ℂ) =
      -((t : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) * ((laplacianSymbol h ξ ^ α : ℝ) : ℂ)) by ring]
  exact hval.trans (levy_integral_change_var ht ξ L)

end Papers.arxiv_2105_00355
