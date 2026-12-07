module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luciano Abadias, Edgardo Alvarez, Stiven
   Díaz, "Subordination principle, Wright functions and large-time behaviour for the discrete in
   time fractional diffusion equation", arXiv:2102.10105v2, https://arxiv.org/abs/2102.10105.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2102_10105.DiscreteHeatEquation
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.PDE.HeatKernel.Bounds
import TauCeti.Analysis.PDE.HeatKernel.Derivatives

/-!
# Duoandikoetxea-Zuazua Moment Decomposition and Mass-Preserving Smooth Approximation

This module formalizes the radial first-moment distributional decomposition and mass-preserving
smooth compactly supported `L^1(E)` approximation used in the large-time asymptotic analysis of
Abadias, Alvarez, and Díaz (`arXiv:2102.10105`, `main.tex`) on a
finite-dimensional real inner product space `E`, proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2102.10105».momentFlux`: radial antiderivative vector field
  `F(x) = -∫_{t > 1} t^{N - 1} f(t x) x dt` on `E` (`N = Module.finrank ℝ E`).
* `Papers.«arxiv-2102.10105».integrable_momentFlux`,
  `Papers.«arxiv-2102.10105».integral_norm_momentFlux_le`, and
  `Papers.«arxiv-2102.10105».eLpNorm_one_momentFlux_le`: `L^1(E; E)` integrability and sharp
  unit-constant first-moment bound `∫ ‖F(x)‖ dx ≤ ∫ ‖x‖ ‖f(x)‖ dx`.
* `Papers.«arxiv-2102.10105».integral_mul_eq_integral_mul_zero_sub_fderiv_momentFlux` and
  `Papers.«arxiv-2102.10105».integral_mul_eq_integral_mul_zero_sub_inner_gradient_momentFlux`:
  distributional identity `∫ f φ = (∫ f) φ(0) - ∫ Dφ(x)(F(x)) dx` for `C^1` functions `φ` with
  bounded value and derivative.
* `Papers.«arxiv-2102.10105».duoandikoetxea_zuazua_decomposition`: existential `L^1` first-moment
  distributional decomposition `f = (∫ f) δ_0 + div F` against compactly supported `C^1` test
  functions with dimension-only constant `C_d > 0`.
* `Papers.«arxiv-2102.10105».convolution_sub_integral_mul_eq_integral_fderiv_momentFlux`,
  `Papers.«arxiv-2102.10105».heatKernel_convolution_sub_mass_eq`, and
  `Papers.«arxiv-2102.10105».heatKernel_convolution_sub_mass_eq_inner_gradient`: convolution
  difference representation `(G_t ⋆ f)(x) - (∫ f) G_t(x) = ∫ DG_t(x - y)(F(y)) dy`.
* `Papers.«arxiv-2102.10105».exists_contDiff_hasCompactSupport_integral_eq_and_l1_sub_lt`:
  mass-preserving `C_c^∞(E)` approximation in `L^1(E)`.

## Source correspondence

* Section 6.2 and Lemma 6.4 (`main.tex`, lines
  1373-1436): `momentFlux`, `integrable_momentFlux`, `integral_norm_momentFlux_le`,
  `duoandikoetxea_zuazua_decomposition`, `heatKernel_convolution_sub_mass_eq`, and
  `exists_contDiff_hasCompactSupport_integral_eq_and_l1_sub_lt`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2102_10105

open Filter InnerProductSpace MeasureTheory Real Set Topology
open scoped RealInnerProductSpace Convolution ContDiff ENNReal NNReal

/-! ### Duoandikoetxea-Zuazua Radial Flux Vector Field -/

section MomentFluxDef

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Radial antiderivative flux `F(x) = -∫_{t > 1} (t^{N - 1} f(t x)) • x dt` associated with an
integrable profile `f : E → ℝ` of finite first moment, where `N = Module.finrank ℝ E`. -/
noncomputable def momentFlux (f : E → ℝ) (x : E) : E :=
  -∫ t in Set.Ioi (1 : ℝ), (t ^ ((Module.finrank ℝ E : ℝ) - 1) * f (t • x)) • x

/-- Unapplied definitional equality for `momentFlux`. -/
theorem momentFlux_def (f : E → ℝ) :
    momentFlux f = fun x =>
      -∫ t in Set.Ioi (1 : ℝ), (t ^ ((Module.finrank ℝ E : ℝ) - 1) * f (t • x)) • x := by rfl

/-- Evaluation formula for `momentFlux`. -/
@[simp]
theorem momentFlux_apply (f : E → ℝ) (x : E) :
    momentFlux f x =
      -∫ t in Set.Ioi (1 : ℝ), (t ^ ((Module.finrank ℝ E : ℝ) - 1) * f (t • x)) • x := by rfl

end MomentFluxDef

section MomentDecomposition

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma eLpNorm_one_eq_ofReal_integral_norm {F : Type*} [NormedAddCommGroup F]
    {g : E → F} (hg : Integrable g volume) :
    eLpNorm g 1 volume = ENNReal.ofReal (∫ x : E, ‖g x‖) := by
  rw [eLpNorm_one_eq_lintegral_eNorm hg.aestronglyMeasurable,
    ofReal_integral_norm_eq_lintegral_eNorm hg]

private lemma integrable_and_integral_comp_smul_of_pos
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → F} (hg : Integrable g volume) {t : ℝ} (ht : 0 < t) :
    Integrable (fun x : E => g (t • x)) volume ∧
      (∫ x : E, g (t • x)) = (t ^ Module.finrank ℝ E)⁻¹ • ∫ y : E, g y := by
  have hmap : Measure.map (t • ·) (volume : Measure E) =
      ENNReal.ofReal ((t ^ Module.finrank ℝ E)⁻¹) • (volume : Measure E) := by
    rw [Measure.map_addHaar_smul volume ht.ne',
      abs_of_nonneg (inv_nonneg.mpr (pow_nonneg ht.le _))]
  have hg_smul : Integrable g (Measure.map (t • ·) (volume : Measure E)) :=
    hmap ▸ hg.smul_measure ENNReal.ofReal_ne_top
  have hemb : MeasurableEmbedding (fun x : E => t • x) :=
    (Homeomorph.smul (Units.mk0 t ht.ne')).isClosedEmbedding.measurableEmbedding
  refine ⟨hemb.integrable_map_iff.mp hg_smul, ?_⟩
  rw [← hemb.integral_map, hmap, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (pow_nonneg ht.le _))]

private lemma aestronglyMeasurable_comp_smul_prod
    {f : E → ℝ} (hf : AEStronglyMeasurable f volume) :
    AEStronglyMeasurable (fun p : ℝ × E => f (p.1 • p.2))
      ((volume.restrict (Set.Ioi (1 : ℝ))).prod volume) := by
  set μ₁ : Measure ℝ := volume.restrict (Set.Ioi (1 : ℝ))
  have hcomp_sm : StronglyMeasurable (fun p : ℝ × E => hf.mk f (p.1 • p.2)) :=
    hf.stronglyMeasurable_mk.comp_measurable (continuous_fst.smul continuous_snd).measurable
  obtain ⟨B, hB_sub, hB_meas, hB_zero⟩ :=
    exists_measurable_superset_of_null (ae_iff.mp hf.ae_eq_mk)
  let S : Set (ℝ × E) := (fun p : ℝ × E => p.1 • p.2) ⁻¹' B
  have hS_meas : MeasurableSet S := hB_meas.preimage (continuous_fst.smul continuous_snd).measurable
  have hS_zero : (μ₁.prod volume) S = 0 := by
    rw [Measure.prod_apply hS_meas]
    have hae : (fun t : ℝ => (volume : Measure E) (Prod.mk t ⁻¹' S)) =ᵐ[μ₁]
        fun _ : ℝ => (0 : ℝ≥0∞) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      change (volume : Measure E) ((t • ·) ⁻¹' B) = 0
      rw [Measure.addHaar_preimage_smul volume (zero_lt_one.trans ht).ne' B, hB_zero, mul_zero]
    rw [lintegral_congr_ae hae, lintegral_zero]
  refine hcomp_sm.aestronglyMeasurable.congr ?_
  rw [EventuallyEq, ae_iff]
  exact measure_mono_null (fun p hp => hB_sub fun h => hp h.symm) hS_zero

private noncomputable def momentFluxIntegrand (f : E → ℝ) (p : ℝ × E) : E :=
  (p.1 ^ ((Module.finrank ℝ E : ℝ) - 1) * f (p.1 • p.2)) • p.2

private lemma rpow_sub_two_mul_self {t : ℝ} (ht : 0 < t) (a : ℝ) :
    t ^ (a - 2) * t = t ^ (a - 1) := by
  nth_rw 2 [← Real.rpow_one t]; rw [← Real.rpow_add ht]; congr 1; ring

private lemma rpow_sub_two_mul_pow_inv {t : ℝ} (ht : 0 < t) (n : ℕ) :
    t ^ ((n : ℝ) - 2) * (t ^ n)⁻¹ = t ^ (-2 : ℝ) := by
  rw [← Real.rpow_natCast t n, ← Real.rpow_neg ht.le, ← Real.rpow_add ht]; congr 1; ring

private lemma integrable_Ioi_rpow_neg_two :
    IntegrableOn (fun t : ℝ => t ^ (-2 : ℝ)) (Set.Ioi (1 : ℝ)) volume ∧
      (∫ t in Set.Ioi (1 : ℝ), t ^ (-2 : ℝ)) = 1 := by
  refine ⟨integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one, ?_⟩
  rw [integral_Ioi_rpow_of_lt (by norm_num) zero_lt_one]; norm_num

private lemma integrable_momentFluxIntegrand_prod {f : E → ℝ} (hf : Integrable f volume)
    (hxf : Integrable (fun x : E => ‖x‖ * ‖f x‖) volume) :
    Integrable (momentFluxIntegrand f) ((volume.restrict (Set.Ioi (1 : ℝ))).prod volume) ∧
      (∫ p, ‖momentFluxIntegrand f p‖ ∂((volume.restrict (Set.Ioi (1 : ℝ))).prod volume)) =
        ∫ y : E, ‖y‖ * ‖f y‖ := by
  set μ₁ : Measure ℝ := volume.restrict (Set.Ioi (1 : ℝ))
  set N : ℕ := Module.finrank ℝ E
  have hΨ_meas : AEStronglyMeasurable (momentFluxIntegrand f) (μ₁.prod volume) :=
    (((measurable_fst.pow_const ((N : ℝ) - 1)).aestronglyMeasurable.mul
      (aestronglyMeasurable_comp_smul_prod hf.aestronglyMeasurable)).smul
      continuous_snd.aestronglyMeasurable)
  have hfy : Integrable (fun y : E => f y • y) volume :=
    hxf.mono' (hf.aestronglyMeasurable.smul continuous_id.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun y => by rw [norm_smul, mul_comm])
  have hslice_norm : ∀ {t : ℝ}, 0 < t →
      (∫ x : E, ‖momentFluxIntegrand f (t, x)‖) =
        t ^ (-2 : ℝ) * ∫ y : E, ‖y‖ * ‖f y‖ := fun {t} ht => by
    have hpt : (fun x : E => ‖momentFluxIntegrand f (t, x)‖) =
        fun x : E => t ^ ((N : ℝ) - 2) * (‖t • x‖ * ‖f (t • x)‖) := funext fun x => by
      rw [momentFluxIntegrand, norm_smul, norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg ht.le _),
        norm_smul, Real.norm_of_nonneg ht.le, ← rpow_sub_two_mul_self ht (N : ℝ)]; ring
    rw [hpt, integral_const_mul, (integrable_and_integral_comp_smul_of_pos hxf ht).2,
      smul_eq_mul, ← mul_assoc, rpow_sub_two_mul_pow_inv ht N]
  have hΨ_int : Integrable (momentFluxIntegrand f) (μ₁.prod volume) := by
    rw [integrable_prod_iff hΨ_meas]; refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := zero_lt_one.trans ht
      have heq : (fun x : E => momentFluxIntegrand f (t, x)) =
          fun x : E => t ^ ((N : ℝ) - 2) • (f (t • x) • (t • x)) := funext fun x => by
        dsimp only [momentFluxIntegrand, N]
        rw [smul_smul, smul_smul, ← rpow_sub_two_mul_self ht0 (Module.finrank ℝ E : ℝ)]
        congr 1; ring
      exact heq ▸ (integrable_and_integral_comp_smul_of_pos hfy ht0).1.smul (t ^ ((N : ℝ) - 2))
    · refine (integrable_Ioi_rpow_neg_two.1.mul_const (∫ y : E, ‖y‖ * ‖f y‖)).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact (hslice_norm (zero_lt_one.trans ht)).symm
  refine ⟨hΨ_int, ?_⟩
  rw [integral_prod _ hΨ_int.norm]
  have hae : (fun t : ℝ => ∫ x : E, ‖momentFluxIntegrand f (t, x)‖) =ᵐ[μ₁]
      fun t : ℝ => t ^ (-2 : ℝ) * ∫ y : E, ‖y‖ * ‖f y‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact hslice_norm (zero_lt_one.trans ht)
  rw [integral_congr_ae hae, integral_mul_const, integrable_Ioi_rpow_neg_two.2, one_mul]

/-- Global `L^1(E; E)` integrability of the Duoandikoetxea-Zuazua radial flux `momentFlux f`
whenever `f ∈ L^1(E)` and `x ↦ ‖x‖ ‖f x‖ ∈ L^1(E)`. -/
theorem integrable_momentFlux {f : E → ℝ} (hf : Integrable f volume)
    (hxf : Integrable (fun x : E => ‖x‖ * ‖f x‖) volume) :
    Integrable (momentFlux f) volume := by
  have hprod := (integrable_momentFluxIntegrand_prod hf hxf).1
  simpa [momentFlux_def, momentFluxIntegrand] using hprod.integral_prod_right.neg

/-- Sharp unit-constant `L^1` bound `∫ ‖momentFlux f x‖ dx ≤ ∫ ‖x‖ ‖f x‖ dx` on the radial
flux vector field. -/
theorem integral_norm_momentFlux_le {f : E → ℝ} (hf : Integrable f volume)
    (hxf : Integrable (fun x : E => ‖x‖ * ‖f x‖) volume) :
    (∫ x : E, ‖momentFlux f x‖) ≤ ∫ x : E, ‖x‖ * ‖f x‖ := by
  obtain ⟨hprod, htot⟩ := integrable_momentFluxIntegrand_prod hf hxf
  calc ∫ x : E, ‖momentFlux f x‖
      = ∫ x : E, ‖∫ t in Set.Ioi (1 : ℝ), momentFluxIntegrand f (t, x)‖ := by
          simp_rw [momentFlux_apply, momentFluxIntegrand, norm_neg]
    _ ≤ ∫ x : E, ∫ t in Set.Ioi (1 : ℝ), ‖momentFluxIntegrand f (t, x)‖ :=
          integral_mono hprod.integral_prod_right.norm hprod.norm.integral_prod_right
            fun x => norm_integral_le_integral_norm _
    _ = ∫ p, ‖momentFluxIntegrand f p‖ ∂((volume.restrict (Set.Ioi (1 : ℝ))).prod volume) := by
          rw [integral_prod_symm _ hprod.norm]
    _ = ∫ y : E, ‖y‖ * ‖f y‖ := htot

/-- Sharp unit-constant `eLpNorm` bound `‖momentFlux f‖_{L^1} ≤ ‖‖·‖ ‖f ·‖‖_{L^1}`. -/
theorem eLpNorm_one_momentFlux_le {f : E → ℝ} (hf : Integrable f volume)
    (hxf : Integrable (fun x : E => ‖x‖ * ‖f x‖) volume) :
    eLpNorm (momentFlux f) 1 volume ≤
      eLpNorm (fun x : E => ‖x‖ * ‖f x‖) 1 volume := by
  rw [eLpNorm_one_eq_ofReal_integral_norm (integrable_momentFlux hf hxf),
    eLpNorm_one_eq_ofReal_integral_norm hxf]
  refine ENNReal.ofReal_le_ofReal ((integral_norm_momentFlux_le hf hxf).trans_eq ?_)
  congr 1; ext x
  exact (Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))).symm

/-! ### Distributional First-Moment Identity and Convolution Representation -/

private lemma integral_Ioi_rpow_neg_two_mul_fderiv_inv_smul {φ : E → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hφ₁ : ∃ M₁, ∀ x : E, ‖fderiv ℝ φ x‖ ≤ M₁) (y : E) :
    (∫ t in Set.Ioi (1 : ℝ), t ^ (-2 : ℝ) * fderiv ℝ φ (t⁻¹ • y) y) = φ y - φ 0 := by
  obtain ⟨M₁, hM₁⟩ := hφ₁
  let g : ℝ → ℝ := fun t => -φ (t⁻¹ • y)
  let g' : ℝ → ℝ := fun t => t ^ (-2 : ℝ) * fderiv ℝ φ (t⁻¹ • y) y
  have hderiv : ∀ t ∈ Set.Ici (1 : ℝ), HasDerivAt g (g' t) t := fun t ht => by
    have ht0 : 0 < t := zero_lt_one.trans_le ht
    have hcomp : HasDerivAt (fun s : ℝ => φ (s⁻¹ • y))
        (fderiv ℝ φ (t⁻¹ • y) ((-(t ^ 2)⁻¹) • y)) t :=
      ((hφ.differentiable one_ne_zero) (t⁻¹ • y)).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_inv ht0.ne').smul_const y)
    refine hcomp.neg.congr_deriv ?_
    rw [map_smul, smul_eq_mul, neg_mul, neg_neg]; congr 1
    rw [← Real.rpow_natCast t 2, ← Real.rpow_neg ht0.le]; norm_num
  have hg'_meas : AEStronglyMeasurable g' (volume.restrict (Set.Ioi (1 : ℝ))) := by
    have hclm : Continuous (fun q : E × E => fderiv ℝ φ q.1 q.2) :=
      ((hφ.continuous_fderiv one_ne_zero).comp continuous_fst).clm_apply continuous_snd
    exact ((measurable_id.pow_const (-2 : ℝ)).mul
      (hclm.measurable.comp ((measurable_id.inv.smul measurable_const).prodMk
        measurable_const))).aestronglyMeasurable
  have hg'_int : IntegrableOn g' (Set.Ioi (1 : ℝ)) volume := by
    refine (integrable_Ioi_rpow_neg_two.1.const_mul (M₁ * ‖y‖)).mono' hg'_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := zero_lt_one.trans ht
    rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg ht0.le _)]
    calc t ^ (-2 : ℝ) * ‖fderiv ℝ φ (t⁻¹ • y) y‖
        ≤ t ^ (-2 : ℝ) * (‖fderiv ℝ φ (t⁻¹ • y)‖ * ‖y‖) := by
          gcongr; exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ t ^ (-2 : ℝ) * (M₁ * ‖y‖) := by
          gcongr; exact hM₁ _
      _ = M₁ * ‖y‖ * t ^ (-2 : ℝ) := by ring
  have htend : Tendsto g atTop (𝓝 (-φ 0)) := by
    have h0 : Tendsto (fun t : ℝ => t⁻¹ • y) atTop (𝓝 0) := by
      simpa using
        (tendsto_inv_atTop_zero : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 (0 : ℝ))).smul_const y
    exact (hφ.continuous.tendsto 0).comp h0 |>.neg
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hg'_int htend
  simpa [g, g', sub_eq_add_neg, add_comm] using hftc

/-- Distributional first-moment identity for `momentFlux`: for `f ∈ L^1(E)` with
`x ↦ ‖x‖ ‖f x‖ ∈ L^1(E)` and every `φ ∈ C^1(E)` with bounded `φ` and bounded `fderiv ℝ φ`,
`∫ f(y) φ(y) dy = (∫ f(y) dy) φ(0) - ∫ Dφ(x)(momentFlux f x) dx`. -/
theorem integral_mul_eq_integral_mul_zero_sub_fderiv_momentFlux {f φ : E → ℝ}
    (hf : Integrable f volume) (hxf : Integrable (fun x : E => ‖x‖ * ‖f x‖) volume)
    (hφ : ContDiff ℝ 1 φ) (hφ₀ : ∃ M₀, ∀ x : E, ‖φ x‖ ≤ M₀)
    (hφ₁ : ∃ M₁, ∀ x : E, ‖fderiv ℝ φ x‖ ≤ M₁) :
    ∫ y : E, f y * φ y =
      (∫ y : E, f y) * φ 0 - ∫ x : E, fderiv ℝ φ x (momentFlux f x) := by
  obtain ⟨M₀, hM₀⟩ := hφ₀
  obtain ⟨M₁, hM₁⟩ := hφ₁
  set μ₁ : Measure ℝ := volume.restrict (Set.Ioi (1 : ℝ))
  set N : ℕ := Module.finrank ℝ E
  have hΨ_int := (integrable_momentFluxIntegrand_prod hf hxf).1
  let Ξ : ℝ × E → ℝ := fun p => fderiv ℝ φ p.2 (momentFluxIntegrand f p)
  have hΞ_eq : ∀ p : ℝ × E,
      Ξ p = (p.1 ^ ((N : ℝ) - 1) * f (p.1 • p.2)) * fderiv ℝ φ p.2 p.2 := fun p => by
    simp [Ξ, momentFluxIntegrand, N, map_smul, smul_eq_mul]
  have hΞ_meas : AEStronglyMeasurable Ξ (μ₁.prod volume) := by
    rw [funext hΞ_eq]
    exact ((measurable_fst.pow_const ((N : ℝ) - 1)).aestronglyMeasurable.mul
      (aestronglyMeasurable_comp_smul_prod hf.aestronglyMeasurable)).mul
      (((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_id).comp
        continuous_snd).aestronglyMeasurable
  have hΞ_int : Integrable Ξ (μ₁.prod volume) := by
    refine (hΨ_int.norm.const_mul M₁).mono' hΞ_meas (Filter.Eventually.of_forall fun p => ?_)
    calc ‖fderiv ℝ φ p.2 (momentFluxIntegrand f p)‖
        ≤ ‖fderiv ℝ φ p.2‖ * ‖momentFluxIntegrand f p‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ M₁ * ‖momentFluxIntegrand f p‖ :=
          mul_le_mul_of_nonneg_right (hM₁ p.2) (norm_nonneg _)
  have hflux_term :
      (-∫ x : E, fderiv ℝ φ x (momentFlux f x)) = ∫ t, (∫ x : E, Ξ (t, x)) ∂μ₁ := by
    rw [← integral_neg]
    have hae_x : (fun x : E => -fderiv ℝ φ x (momentFlux f x)) =ᵐ[volume]
        fun x : E => ∫ t, Ξ (t, x) ∂μ₁ := by
      filter_upwards [hΨ_int.prod_left_ae] with x hx
      rw [momentFlux_apply, map_neg, neg_neg]
      dsimp only [Ξ, μ₁, momentFluxIntegrand] at hx ⊢
      exact ((fderiv ℝ φ x).integral_comp_comm hx).symm
    rw [integral_congr_ae hae_x, ← integral_integral_swap hΞ_int]
  let Φ : ℝ × E → ℝ := fun p => f p.2 * (p.1 ^ (-2 : ℝ) * fderiv ℝ φ (p.1⁻¹ • p.2) p.2)
  have hclm : Continuous (fun q : E × E => fderiv ℝ φ q.1 q.2) :=
    ((hφ.continuous_fderiv one_ne_zero).comp continuous_fst).clm_apply continuous_snd
  have hΦ_meas : AEStronglyMeasurable Φ (μ₁.prod volume) :=
    hf.aestronglyMeasurable.comp_snd.mul
      (((measurable_fst.pow_const (-2 : ℝ)).mul
        (hclm.measurable.comp ((measurable_fst.inv.smul measurable_snd).prodMk
          measurable_snd)))).aestronglyMeasurable
  have hΦ_int : Integrable Φ (μ₁.prod volume) := by
    have hdom : Integrable (fun p : ℝ × E =>
        (M₁ * p.1 ^ (-2 : ℝ)) * (‖p.2‖ * ‖f p.2‖)) (μ₁.prod volume) :=
      (integrable_Ioi_rpow_neg_two.1.const_mul M₁).mul_prod hxf
    refine hdom.mono' hΦ_meas ?_
    have hae_t : ∀ᵐ p : ℝ × E ∂(μ₁.prod volume), p.1 ∈ Set.Ioi (1 : ℝ) :=
      (Measure.quasiMeasurePreserving_fst (μ := μ₁) (ν := volume)).ae
        (ae_restrict_mem measurableSet_Ioi)
    filter_upwards [hae_t] with p hp
    have ht0 : 0 < p.1 := zero_lt_one.trans hp
    dsimp only [Φ]
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg ht0.le _)]
    calc ‖f p.2‖ * (p.1 ^ (-2 : ℝ) * ‖fderiv ℝ φ (p.1⁻¹ • p.2) p.2‖)
        ≤ ‖f p.2‖ * (p.1 ^ (-2 : ℝ) * (‖fderiv ℝ φ (p.1⁻¹ • p.2)‖ * ‖p.2‖)) := by
          gcongr; exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖f p.2‖ * (p.1 ^ (-2 : ℝ) * (M₁ * ‖p.2‖)) := by
          gcongr; exact hM₁ _
      _ = (M₁ * p.1 ^ (-2 : ℝ)) * (‖p.2‖ * ‖f p.2‖) := by ring
  have hchange : (fun t : ℝ => ∫ x : E, Ξ (t, x)) =ᵐ[μ₁]
      fun t : ℝ => ∫ y : E, Φ (t, y) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := zero_lt_one.trans ht
    let h_t : E → ℝ := fun y => f y * fderiv ℝ φ (t⁻¹ • y) y
    have hh_t_int : Integrable h_t volume := by
      refine (hxf.const_mul M₁).mono'
        (hf.aestronglyMeasurable.mul
          (hclm.comp ((continuous_const.smul continuous_id).prodMk
            continuous_id)).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun y => ?_)
      dsimp only [h_t]
      rw [norm_mul]
      calc ‖f y‖ * ‖fderiv ℝ φ (t⁻¹ • y) y‖
          ≤ ‖f y‖ * (‖fderiv ℝ φ (t⁻¹ • y)‖ * ‖y‖) := by
            gcongr; exact ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖f y‖ * (M₁ * ‖y‖) := by
            gcongr; exact hM₁ _
        _ = M₁ * (‖y‖ * ‖f y‖) := by ring
    have hpt : (fun x : E => Ξ (t, x)) = fun x : E => t ^ ((N : ℝ) - 2) * h_t (t • x) := by
      ext x
      rw [hΞ_eq]
      dsimp only [h_t]
      have hx_eq : t⁻¹ • (t • x) = x := inv_smul_smul₀ ht0.ne' x
      rw [hx_eq, map_smul, smul_eq_mul, ← rpow_sub_two_mul_self ht0 (N : ℝ)]
      ring
    rw [hpt, integral_const_mul, (integrable_and_integral_comp_smul_of_pos hh_t_int ht0).2,
      smul_eq_mul, ← mul_assoc, rpow_sub_two_mul_pow_inv ht0 N, ← integral_const_mul]
    congr 1; ext y; dsimp only [Φ, h_t]; ring
  have hfφ_int : Integrable (fun y : E => f y * φ y) volume := by
    rw [show (fun y : E => f y * φ y) = fun y : E => φ y * f y by ext y; ring]
    exact hf.bdd_mul hφ.continuous.aestronglyMeasurable (Filter.Eventually.of_forall hM₀)
  have hrhs : (-∫ x : E, fderiv ℝ φ x (momentFlux f x)) =
      (∫ y : E, f y * φ y) - (∫ y : E, f y) * φ 0 := by
    rw [hflux_term, integral_congr_ae hchange, integral_integral_swap hΦ_int]
    have hinner : ∀ y : E, (∫ t, Φ (t, y) ∂μ₁) = f y * φ y - f y * φ 0 := fun y => by
      dsimp only [Φ, μ₁]
      rw [integral_const_mul, integral_Ioi_rpow_neg_two_mul_fderiv_inv_smul hφ ⟨M₁, hM₁⟩ y,
        mul_sub]
    simp_rw [hinner]
    rw [integral_sub hfφ_int (hf.mul_const (φ 0)), integral_mul_const]
  linarith

/-- Inner-product gradient form of the distributional first-moment identity for `momentFlux`:
`∫ f(y) φ(y) dy = (∫ f(y) dy) φ(0) - ∫ ⟪gradient φ x, momentFlux f x⟫_ℝ dx`. -/
theorem integral_mul_eq_integral_mul_zero_sub_inner_gradient_momentFlux {f φ : E → ℝ}
    (hf : Integrable f volume) (hxf : Integrable (fun x : E => ‖x‖ * ‖f x‖) volume)
    (hφ : ContDiff ℝ 1 φ) (hφ₀ : ∃ M₀, ∀ x : E, ‖φ x‖ ≤ M₀)
    (hφ₁ : ∃ M₁, ∀ x : E, ‖fderiv ℝ φ x‖ ≤ M₁) :
    ∫ y : E, f y * φ y =
      (∫ y : E, f y) * φ 0 - ∫ x : E, ⟪gradient φ x, momentFlux f x⟫_ℝ := by
  rw [integral_mul_eq_integral_mul_zero_sub_fderiv_momentFlux hf hxf hφ hφ₀ hφ₁]
  congr 2; ext x
  rw [← InnerProductSpace.toDual_apply_apply, toDual_gradient]

/-- Duoandikoetxea-Zuazua `L^1` first-moment distributional decomposition: there exists a
dimension-only constant `C_d > 0` such that every `f ∈ L^1(E)` with finite first moment admits
`F ∈ L^1(E; E)` satisfying `∫ ‖F x‖ dx ≤ C_d ∫ ‖x‖ |f x| dx` and `f = (∫ f) δ_0 + div F` in the
sense of compactly supported `C^1` test functions. -/
theorem duoandikoetxea_zuazua_decomposition :
    ∃ C_d > 0, ∀ {f : E → ℝ}, Integrable f volume →
      Integrable (fun x : E => ‖x‖ * |f x|) volume →
      ∃ F : E → E, Integrable F volume ∧
        (∫ x : E, ‖F x‖) ≤ C_d * ∫ x : E, ‖x‖ * |f x| ∧
        ∀ φ : E → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
          ∫ x : E, f x * φ x =
            (∫ x : E, f x) * φ 0 - ∫ x : E, ⟪gradient φ x, F x⟫_ℝ := by
  refine ⟨1, zero_lt_one, fun {f} hf hxf => ?_⟩
  have hxf' : Integrable (fun x : E => ‖x‖ * ‖f x‖) volume := by
    simpa only [Real.norm_eq_abs] using hxf
  refine ⟨momentFlux f, integrable_momentFlux hf hxf', ?_, fun φ hφ hφc => ?_⟩
  · rw [one_mul]
    simpa only [Real.norm_eq_abs] using integral_norm_momentFlux_le hf hxf'
  · exact integral_mul_eq_integral_mul_zero_sub_inner_gradient_momentFlux hf hxf' hφ
      (hφc.exists_bound_of_continuous hφ.continuous)
      ((hφc.fderiv ℝ).exists_bound_of_continuous (hφ.continuous_fderiv one_ne_zero))

/-- Pointwise convolution-minus-mass identity for any bounded `C^1` kernel `K : E → ℝ` with
bounded Fréchet derivative: `(K ⋆ f)(x) - (∫ f) K(x) = ∫ DK(x - y)(momentFlux f y) dy`. -/
theorem convolution_sub_integral_mul_eq_integral_fderiv_momentFlux
    {f K : E → ℝ} (hf : Integrable f volume)
    (hxf : Integrable (fun x : E => ‖x‖ * ‖f x‖) volume)
    (hK : ContDiff ℝ 1 K) (hKb : ∃ M₀, ∀ z : E, ‖K z‖ ≤ M₀)
    (hK'b : ∃ M₁, ∀ z : E, ‖fderiv ℝ K z‖ ≤ M₁) (x : E) :
    (K ⋆ f) x - (∫ y : E, f y) * K x =
      ∫ y : E, fderiv ℝ K (x - y) (momentFlux f y) := by
  obtain ⟨M₀, hM₀⟩ := hKb
  obtain ⟨M₁, hM₁⟩ := hK'b
  let φ : E → ℝ := fun y => K (x - y)
  have hφ : ContDiff ℝ 1 φ := hK.comp (contDiff_const.sub contDiff_id)
  have hφ_fderiv : ∀ y : E, fderiv ℝ φ y = -fderiv ℝ K (x - y) := fun y => by
    have hsub : HasFDerivAt (fun z : E => x - z) (-ContinuousLinearMap.id ℝ E) y :=
      ((hasFDerivAt_const x y).sub (hasFDerivAt_id y)).congr_fderiv (zero_sub _)
    have hcomp : HasFDerivAt φ
        ((fderiv ℝ K (x - y)).comp (-ContinuousLinearMap.id ℝ E)) y :=
      ((hK.differentiable one_ne_zero) (x - y)).hasFDerivAt.comp y hsub
    rw [hcomp.fderiv]
    ext v; simp
  have hφ₀ : ∃ C₀, ∀ y : E, ‖φ y‖ ≤ C₀ := ⟨M₀, fun y => hM₀ (x - y)⟩
  have hφ₁ : ∃ C₁, ∀ y : E, ‖fderiv ℝ φ y‖ ≤ C₁ :=
    ⟨M₁, fun y => by rw [hφ_fderiv y, norm_neg]; exact hM₁ (x - y)⟩
  have hconv : (K ⋆ f) x = ∫ y : E, f y * φ y := by
    simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul, φ]
    rw [← integral_sub_left_eq_self (fun y => K y * f (x - y)) volume x]
    congr 1; ext y; rw [sub_sub_cancel, mul_comm]
  have hid := integral_mul_eq_integral_mul_zero_sub_fderiv_momentFlux hf hxf hφ hφ₀ hφ₁
  simp only [φ, sub_zero, hφ_fderiv, neg_apply, integral_neg, sub_neg_eq_add] at hid
  linarith

/-- Pointwise heat-kernel convolution difference representation: for `f ∈ L^1(E)` with finite
first moment and `0 < t`,
`(G_t ⋆ f)(x) - (∫ f) G_t(x) = ∫ DG_t(x - y)(momentFlux f y) dy`. -/
theorem heatKernel_convolution_sub_mass_eq {f : E → ℝ}
    (hf : Integrable f volume) (hxf : Integrable (fun x : E => ‖x‖ * ‖f x‖) volume)
    {t : ℝ} (ht : 0 < t) (x : E) :
    (TauCeti.heatKernel t ⋆ f) x - (∫ y : E, f y) * TauCeti.heatKernel t x =
      ∫ y : E, fderiv ℝ (TauCeti.heatKernel t : E → ℝ) (x - y) (momentFlux f y) := by
  obtain ⟨C₀, _, hC₀⟩ :=
    TauCeti.exists_norm_iteratedFDeriv_heatKernel_le_mul_rpow_mul_heatKernel (E := E) 1
  have h2t : 0 < 2 * t := mul_pos two_pos ht
  refine convolution_sub_integral_mul_eq_integral_fderiv_momentFlux hf hxf
    (TauCeti.contDiff_heatKernel (k := (1 : ℕ)) t)
    ⟨(4 * Real.pi * t) ^ (-(Module.finrank ℝ E : ℝ) / 2), fun z => by
      rw [Real.norm_of_nonneg (TauCeti.heatKernel_pos ht z).le]
      exact TauCeti.heatKernel_le ht z⟩
    ⟨C₀ * t ^ (-(1 : ℝ) / 2) * (4 * Real.pi * (2 * t)) ^ (-(Module.finrank ℝ E : ℝ) / 2),
      fun z => ?_⟩ x
  rw [← norm_iteratedFDeriv_one (𝕜 := ℝ)]
  have h1 : ‖iteratedFDeriv ℝ 1 (TauCeti.heatKernel t : E → ℝ) z‖ ≤
      C₀ * t ^ (-(1 : ℝ) / 2) * TauCeti.heatKernel (2 * t) z := by
    simpa using hC₀ t ht z
  exact h1.trans (mul_le_mul_of_nonneg_left (TauCeti.heatKernel_le h2t z) (by positivity))

/-- Inner-product gradient form of `heatKernel_convolution_sub_mass_eq`. -/
theorem heatKernel_convolution_sub_mass_eq_inner_gradient {f : E → ℝ}
    (hf : Integrable f volume) (hxf : Integrable (fun x : E => ‖x‖ * ‖f x‖) volume)
    {t : ℝ} (ht : 0 < t) (x : E) :
    (TauCeti.heatKernel t ⋆ f) x - (∫ y : E, f y) * TauCeti.heatKernel t x =
      ∫ y : E, ⟪gradient (TauCeti.heatKernel t : E → ℝ) (x - y), momentFlux f y⟫_ℝ := by
  rw [heatKernel_convolution_sub_mass_eq hf hxf ht x]
  congr 1; ext y
  rw [← InnerProductSpace.toDual_apply_apply, toDual_gradient]

/-! ### Mass-Preserving Smooth Compactly Supported `L^1(E)` Approximation -/

/-- Mass-preserving smooth compactly supported `L^1(E)` approximation: for every `f ∈ L^1(E)` and
`0 < ε`, there exists `η ∈ C_c^∞(E)` with `∫ η = ∫ f`, finite first moment, and
`∫ ‖f - η‖ < ε` (`‖f - η‖_{L^1} < ε`). -/
theorem exists_contDiff_hasCompactSupport_integral_eq_and_l1_sub_lt {f : E → ℝ}
    (hf : Integrable f volume) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) η ∧ HasCompactSupport η ∧
      (∫ x : E, η x = ∫ x : E, f x) ∧
      Integrable (fun x : E => ‖x‖ * ‖η x‖) volume ∧
      (∫ x : E, ‖f x - η x‖ < ε) ∧
      eLpNorm (f - η) 1 volume < ENNReal.ofReal ε := by
  have hδ : 0 < ε / 3 := by positivity
  obtain ⟨η₀, hη₀_cs, hη₀_cd, hη₀_lp⟩ :=
    (memLp_one_iff_integrable.mpr hf).exist_eLpNorm_sub_le ENNReal.one_ne_top le_rfl hδ
  have hη₀_int : Integrable η₀ volume :=
    hη₀_cd.continuous.integrable_of_hasCompactSupport hη₀_cs
  have hf_sub_η₀ : Integrable (fun x : E => f x - η₀ x) volume := hf.sub hη₀_int
  have h_l1_η₀ : (∫ x : E, ‖f x - η₀ x‖) ≤ ε / 3 := by
    rw [show f - η₀ = fun x : E => f x - η₀ x from rfl,
      eLpNorm_one_eq_ofReal_integral_norm hf_sub_η₀] at hη₀_lp
    exact (ENNReal.ofReal_le_ofReal_iff hδ.le).mp hη₀_lp
  let b : ContDiffBump (0 : E) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  set c : ℝ := (∫ x : E, f x) - ∫ x : E, η₀ x
  let η : E → ℝ := fun x => η₀ x + c * b.normed volume x
  have hη_cd : ContDiff ℝ (⊤ : ℕ∞) η :=
    hη₀_cd.add (contDiff_const.mul b.contDiff_normed)
  have hη_cs : HasCompactSupport η :=
    hη₀_cs.add (b.hasCompactSupport_normed.mul_left)
  have hη_int : Integrable η volume :=
    hη₀_int.add (b.integrable_normed.const_mul c)
  have h_mass : ∫ x : E, η x = ∫ x : E, f x := by
    change ∫ x : E, (η₀ x + c * b.normed volume x) = ∫ x : E, f x
    rw [integral_add hη₀_int (b.integrable_normed.const_mul c), integral_const_mul,
      b.integral_normed, mul_one]
    ring
  have hxη_cs : HasCompactSupport (fun x : E => ‖x‖ * ‖η x‖) :=
    hη_cs.mono fun x hx => by
      rw [Function.mem_support] at hx ⊢
      intro h0; exact hx (by simp [h0])
  have hxη_int : Integrable (fun x : E => ‖x‖ * ‖η x‖) volume :=
    (continuous_norm.mul hη_cd.continuous.norm).integrable_of_hasCompactSupport hxη_cs
  have hc_le : |c| ≤ ∫ x : E, ‖f x - η₀ x‖ := by
    calc |c|
        = ‖∫ x : E, (f x - η₀ x)‖ := by
            rw [Real.norm_eq_abs, integral_sub hf hη₀_int]
      _ ≤ ∫ x : E, ‖f x - η₀ x‖ := norm_integral_le_integral_norm _
  have h_l1_lt : ∫ x : E, ‖f x - η x‖ < ε := by
    have hpt : ∀ x : E, ‖f x - η x‖ ≤ ‖f x - η₀ x‖ + |c| * b.normed volume x := fun x => by
      rw [show f x - η x = (f x - η₀ x) - c * b.normed volume x by dsimp only [η]; ring]
      calc ‖(f x - η₀ x) - c * b.normed volume x‖
          ≤ ‖f x - η₀ x‖ + ‖c * b.normed volume x‖ := norm_sub_le _ _
        _ = ‖f x - η₀ x‖ + |c| * b.normed volume x := by
            congr 1
            rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (b.nonneg_normed x)]
    have h_le : (∫ x : E, ‖f x - η x‖) ≤
        (∫ x : E, ‖f x - η₀ x‖) + |c| * ∫ x : E, b.normed volume x := by
      rw [← integral_const_mul, ← integral_add hf_sub_η₀.norm
        (b.integrable_normed.const_mul |c|)]
      exact integral_mono ((hf.sub hη_int).norm : Integrable (fun x : E => ‖f x - η x‖) volume)
        (hf_sub_η₀.norm.add (b.integrable_normed.const_mul |c|)) hpt
    rw [b.integral_normed, mul_one] at h_le
    linarith
  have h_elp_lt : eLpNorm (f - η) 1 volume < ENNReal.ofReal ε := by
    have hf_sub_η : Integrable (fun x : E => f x - η x) volume := hf.sub hη_int
    rw [show f - η = fun x : E => f x - η x from rfl,
      eLpNorm_one_eq_ofReal_integral_norm hf_sub_η]
    exact (ENNReal.ofReal_lt_ofReal_iff hε).mpr h_l1_lt
  exact ⟨η, hη_cd, hη_cs, h_mass, hxη_int, h_l1_lt, h_elp_lt⟩

end MomentDecomposition

end Papers.arxiv_2102_10105
