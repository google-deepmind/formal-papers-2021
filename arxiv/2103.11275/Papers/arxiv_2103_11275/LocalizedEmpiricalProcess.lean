module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yao-Hung Hubert Tsai, Martin Q. Ma, Muqiao
   Yang, Han Zhao, Louis-Philippe Morency, Ruslan Salakhutdinov, "Self-supervised Representation
   Learning with Relative Predictive Coding", arXiv:2103.11275 (v3),
   https://arxiv.org/abs/2103.11275. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_11275.VarianceBounds

import PaperLib.Analysis.Approximation.SoftplusNetwork.Covering
import PaperLib.Probability.Concentration.BoundedDifferences
import PaperLib.Probability.EmpiricalProcess.Chaining
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.MeasureTheory.Constructions.Pi
import Papers.arxiv_2103_11275.VariationalOptimum

/-!
# Population Quadratic Sandwich and Localized Empirical-Process Bounds

Population quadratic sandwich and curvature bounds around a well-specified parameter `θStar`,
sub-Gaussian empirical-process increment structure, localized Dudley metric-entropy expectation
bounds, and localized McDiarmid concentration on parameter balls around `θStar`
(`arXiv:2103.11275v3`).

## Main declarations

- `Papers.arxiv_2103_11275.rpcPopulationScore_optimal_sub_bounds`:
  population quadratic sandwich around a well-specified optimum `θStar`.
- `Papers.arxiv_2103_11275.rpcPopulationScore_curv_of_ident`:
  quadratic population-score curvature implied by `L²(P_X ⊗ P_Y)` parameter identifiability.
- `Papers.arxiv_2103_11275.rpcEmpDiffSigma`,
  `Papers.arxiv_2103_11275.rpcLocalizedSupConst`,
  `Papers.arxiv_2103_11275.localized_rpcEmpiricalProcess_bounds`:
  localized empirical-process measurability, deterministic range, `O(r / √(min n m))` Dudley
  chaining expectation bound, and sub-Gaussian tail inequality on parameter balls
  `{θ ∈ Θ | dist θ θStar ≤ r}`.

## Source correspondence

- `sections/proofs/proof_prop2_asymp.tex` (``, ``) in
  `arXiv:2103.11275v3`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2103_11275

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. Population Quadratic Sandwich and Curvature Around `θStar` -/

section PopulationCurvature

/-- **Population Quadratic Sandwich (``).**
Around a well-specified parameter `θStar ∈ Θ` satisfying
`F θStar =ᵐ[marginalProd P_XY] relativeDensityRatio α β γ P_XY`, the population RPC objective
deficit of any `θ ∈ Θ` in a bounded `ρ`-smooth critic family is nonnegative and quadratically
bounded above by `((β + γ) * ρ ^ 2 / 2) * dist θ θStar ^ 2`. -/
theorem rpcPopulationScore_optimal_sub_bounds {𝒳 𝒴 Θ_type : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [PseudoMetricSpace Θ_type]
    {α β γ ρ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    {P_XY : Measure (𝒳 × 𝒴)} [IsProbabilityMeasure P_XY] (hac : P_XY ≪ marginalProd P_XY)
    {Θ : Set Θ_type} {F : Θ_type → 𝒳 × 𝒴 → ℝ}
    (hBounded : IsBoundedCriticFamily Θ F (-α / γ) (1 / β))
    (hSmooth : IsSmoothCriticFamily Θ F ρ) {θStar : Θ_type} (hθStar : θStar ∈ Θ)
    (hSpec : F θStar =ᵐ[marginalProd P_XY] relativeDensityRatio α β γ P_XY)
    {θ : Θ_type} (hθ : θ ∈ Θ) :
    0 ≤ jRPC α β γ P_XY - rpcPopulationScore α β γ P_XY (F θ) ∧
      jRPC α β γ P_XY - rpcPopulationScore α β γ P_XY (F θ) ≤
        ((β + γ) * ρ ^ 2 / 2) * dist θ θStar ^ 2 := by
  obtain ⟨hF_meas, hF_bdd⟩ := isBoundedCriticFamily_iff.mp hBounded θ hθ
  have hF_adm : F θ ∈ admissibleCritics P_XY := by
    refine mem_admissibleCritics_of_bounded hF_meas (B := max (α / γ) (1 / β)) fun z ↦ ?_
    obtain ⟨hlo, hhi⟩ := hF_bdd z
    exact abs_le.mpr ⟨((neg_le_neg (le_max_left _ _)).trans_eq (neg_div γ α).symm).trans hlo,
      hhi.trans (le_max_right _ _)⟩
  have hdiff : jRPC α β γ P_XY - rpcPopulationScore α β γ P_XY (F θ) =
      (1 / 2) * ∫ z, (F θ z - relativeDensityRatio α β γ P_XY z) ^ 2 *
        (β * densityRatio P_XY z + γ) ∂marginalProd P_XY := by
    rw [jRPC_eq_rpcPopulationScore_relativeDensityRatio hα hβ hγ hac,
      rpcPopulationScore_sub_optimal_eq hα hβ hγ hac hF_adm]
    ring
  rw [hdiff]
  refine ⟨mul_nonneg (by positivity) (integral_nonneg fun z ↦ mul_nonneg (sq_nonneg _)
    (by have := densityRatio_nonneg P_XY z; positivity)), ?_⟩
  set C := ρ ^ 2 * dist θ θStar ^ 2
  have hsq_le : ∀ᵐ z ∂marginalProd P_XY,
      (F θ z - relativeDensityRatio α β γ P_XY z) ^ 2 ≤ C := by
    filter_upwards [hSpec] with z hz
    have hlip := isSmoothCriticFamily_iff.mp hSmooth z θ hθ θStar hθStar
    rw [hz] at hlip
    have hsq := (sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans hlip)).mpr hlip
    simpa only [sq_abs, mul_pow] using hsq
  have hr_int : Integrable (densityRatio P_XY) (marginalProd P_XY) := by
    rw [densityRatio_def]; exact Measure.integrable_toReal_rnDeriv
  have hdom_int : Integrable (fun z ↦ C * (β * densityRatio P_XY z + γ)) (marginalProd P_XY) :=
    ((hr_int.const_mul β).add (integrable_const γ)).const_mul C
  have hlhs_int : Integrable (fun z ↦ (F θ z - relativeDensityRatio α β γ P_XY z) ^ 2 *
      (β * densityRatio P_XY z + γ)) (marginalProd P_XY) := by
    set B₂ : ℝ := (max (α / γ) (1 / β) + max (α / γ) (1 / β)) ^ 2
    have hbd_int : Integrable (fun z ↦ B₂ * (β * densityRatio P_XY z + γ)) (marginalProd P_XY) :=
      ((hr_int.const_mul β).add (integrable_const γ)).const_mul B₂
    refine hbd_int.mono'
      (((hF_meas.sub (measurable_relativeDensityRatio α β γ P_XY)).pow_const 2).mul
        ((measurable_const.mul (measurable_densityRatio P_XY)).add
          measurable_const)).aestronglyMeasurable
      (ae_of_all _ fun z ↦ ?_)
    have hw : 0 ≤ β * densityRatio P_XY z + γ := by
      have := densityRatio_nonneg P_XY z; positivity
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hw)]
    refine mul_le_mul_of_nonneg_right ?_ hw
    obtain ⟨hlo, hhi⟩ := hF_bdd z
    obtain ⟨rlo, rhi⟩ := relativeDensityRatio_bounds hα hβ hγ P_XY z
    have h1 : |F θ z| ≤ max (α / γ) (1 / β) := abs_le.mpr
      ⟨((neg_le_neg (le_max_left _ _)).trans_eq (neg_div γ α).symm).trans hlo,
        hhi.trans (le_max_right _ _)⟩
    have h2 : |relativeDensityRatio α β γ P_XY z| ≤ max (α / γ) (1 / β) := abs_le.mpr
      ⟨((neg_le_neg (le_max_left _ _)).trans_eq (neg_div γ α).symm).trans rlo,
        rhi.trans (le_max_right _ _)⟩
    have hdiff_abs : |F θ z - relativeDensityRatio α β γ P_XY z| ≤
        max (α / γ) (1 / β) + max (α / γ) (1 / β) := (abs_sub _ _).trans (add_le_add h1 h2)
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hdiff_abs
  have hint_le : ∫ z, (F θ z - relativeDensityRatio α β γ P_XY z) ^ 2 *
        (β * densityRatio P_XY z + γ) ∂marginalProd P_XY ≤
      ∫ z, C * (β * densityRatio P_XY z + γ) ∂marginalProd P_XY := by
    refine integral_mono_ae hlhs_int hdom_int ?_
    filter_upwards [hsq_le] with z hz
    exact mul_le_mul_of_nonneg_right hz (by have := densityRatio_nonneg P_XY z; positivity)
  have hr_eq_one : ∫ z, densityRatio P_XY z ∂marginalProd P_XY = 1 := by
    rw [densityRatio_def]; simpa using Measure.integral_toReal_rnDeriv hac
  have hrhs_eq : ∫ z, C * (β * densityRatio P_XY z + γ) ∂marginalProd P_XY = C * (β + γ) := by
    rw [integral_const_mul, integral_add (hr_int.const_mul β) (integrable_const γ),
      integral_const_mul, hr_eq_one]
    simp
  calc (1 / 2) * ∫ z, (F θ z - relativeDensityRatio α β γ P_XY z) ^ 2 *
          (β * densityRatio P_XY z + γ) ∂marginalProd P_XY
      ≤ (1 / 2) * (C * (β + γ)) :=
        mul_le_mul_of_nonneg_left (hint_le.trans_eq hrhs_eq) (by norm_num)
    _ = ((β + γ) * ρ ^ 2 / 2) * dist θ θStar ^ 2 := by dsimp only [C]; ring

/-- Quadratic population-score curvature around a well-specified parameter `θStar ∈ Θ`:
`L²(P_X ⊗ P_Y)` parameter identifiability with constant `κ` yields
`(γ * κ / 2) * dist θ θStar ^ 2 ≤ rpcPopulationScore α β γ P_XY (F θStar) -
rpcPopulationScore α β γ P_XY (F θ)` for every `θ ∈ Θ`. -/
theorem rpcPopulationScore_curv_of_ident {𝒳 𝒴 Θ_type : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [PseudoMetricSpace Θ_type]
    {P_XY : Measure (𝒳 × 𝒴)} [IsProbabilityMeasure P_XY] (hac : P_XY ≪ marginalProd P_XY)
    {α β γ κ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    {Θ : Set Θ_type} {θStar : Θ_type} (hθStar : θStar ∈ Θ)
    {F : Θ_type → 𝒳 × 𝒴 → ℝ} (hBounded : IsBoundedCriticFamily Θ F (-α / γ) (1 / β))
    (hSpec : F θStar =ᵐ[marginalProd P_XY] relativeDensityRatio α β γ P_XY)
    (hIdent : ∀ θ ∈ Θ, κ * dist θ θStar ^ 2 ≤ ∫ z, (F θ z - F θStar z) ^ 2 ∂marginalProd P_XY)
    {θ : Θ_type} (hθ : θ ∈ Θ) :
    (γ * κ / 2) * dist θ θStar ^ 2 ≤
      rpcPopulationScore α β γ P_XY (F θStar) - rpcPopulationScore α β γ P_XY (F θ) := by
  have hF_adm : ∀ u ∈ Θ, F u ∈ admissibleCritics P_XY := fun u hu ↦ by
    obtain ⟨hm, hb⟩ := isBoundedCriticFamily_iff.mp hBounded u hu
    refine mem_admissibleCritics_of_bounded hm (B := max (α / γ) (1 / β)) fun z ↦ ?_
    obtain ⟨hlo, hhi⟩ := hb z
    exact abs_le.mpr ⟨((neg_le_neg (le_max_left _ _)).trans_eq (neg_div γ α).symm).trans hlo,
      hhi.trans (le_max_right _ _)⟩
  have hopt : rpcPopulationScore α β γ P_XY (F θStar) = jRPC α β γ P_XY :=
    (rpcPopulationScore_eq_jRPC_iff hα hβ hγ hac (hF_adm θStar hθStar)).mpr hSpec
  have hopt' : rpcPopulationScore α β γ P_XY (F θStar) =
      rpcPopulationScore α β γ P_XY (relativeDensityRatio α β γ P_XY) :=
    hopt.trans (jRPC_eq_rpcPopulationScore_relativeDensityRatio hα hβ hγ hac)
  have hsub := rpcPopulationScore_sub_optimal_eq hα hβ hγ hac (hF_adm θ hθ)
  rw [← hopt'] at hsub
  have hcongr_int :
      ∫ z, (F θ z - relativeDensityRatio α β γ P_XY z) ^ 2 *
          (β * densityRatio P_XY z + γ) ∂marginalProd P_XY =
        ∫ z, (F θ z - F θStar z) ^ 2 * (β * densityRatio P_XY z + γ) ∂marginalProd P_XY := by
    refine integral_congr_ae ?_
    filter_upwards [hSpec] with z hz
    rw [hz]
  have hdiff : rpcPopulationScore α β γ P_XY (F θStar) - rpcPopulationScore α β γ P_XY (F θ) =
      (1 / 2) * ∫ z, (F θ z - F θStar z) ^ 2 *
        (β * densityRatio P_XY z + γ) ∂marginalProd P_XY := by
    rw [← hcongr_int]; linarith
  rw [hdiff]
  have hfq_lp := (mem_admissibleCritics_iff.mp (hF_adm θ hθ)).2
  have hfs_lp := (mem_admissibleCritics_iff.mp (hF_adm θStar hθStar)).2
  have hsq_int : Integrable (fun z ↦ (F θ z - F θStar z) ^ 2) (marginalProd P_XY) :=
    (hfq_lp.sub hfs_lp).integrable_sq
  have hr_int : Integrable (densityRatio P_XY) (marginalProd P_XY) := by
    rw [densityRatio_def]; exact Measure.integrable_toReal_rnDeriv
  set B₂ : ℝ := (2 * max (α / γ) (1 / β)) ^ 2
  have hF_meas : ∀ u ∈ Θ, Measurable (F u) := fun u hu ↦
    (isBoundedCriticFamily_iff.mp hBounded u hu).1
  have hF_Icc : ∀ u ∈ Θ, ∀ z, F u z ∈ Set.Icc (-α / γ) (1 / β) := fun u hu z ↦
    (isBoundedCriticFamily_iff.mp hBounded u hu).2 z
  have hprod_int : Integrable (fun z ↦ (F θ z - F θStar z) ^ 2 *
      (β * densityRatio P_XY z + γ)) (marginalProd P_XY) := by
    refine (((hr_int.const_mul β).add (integrable_const γ)).const_mul B₂).mono'
      (((hF_meas θ hθ).sub (hF_meas θStar hθStar)).pow_const 2 |>.mul
        ((measurable_const.mul (measurable_densityRatio P_XY)).add
          measurable_const)).aestronglyMeasurable
      (ae_of_all _ fun z ↦ ?_)
    have hw : 0 ≤ β * densityRatio P_XY z + γ := by
      have := densityRatio_nonneg P_XY z; positivity
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hw)]
    refine mul_le_mul_of_nonneg_right ?_ hw
    obtain ⟨ql, qu⟩ := hF_Icc θ hθ z
    obtain ⟨sl, su⟩ := hF_Icc θStar hθStar z
    have habs : |F θ z - F θStar z| ≤ 2 * max (α / γ) (1 / β) := by
      have h1 : -(max (α / γ) (1 / β)) ≤ F θ z :=
        ((neg_le_neg (le_max_left _ _)).trans_eq (neg_div γ α).symm).trans ql
      have h2 : F θ z ≤ max (α / γ) (1 / β) := qu.trans (le_max_right _ _)
      have h3 : -(max (α / γ) (1 / β)) ≤ F θStar z :=
        ((neg_le_neg (le_max_left _ _)).trans_eq (neg_div γ α).symm).trans sl
      have h4 : F θStar z ≤ max (α / γ) (1 / β) := su.trans (le_max_right _ _)
      rw [abs_sub_le_iff]; exact ⟨by linarith, by linarith⟩
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr habs
  have hmono : ∫ z, (F θ z - F θStar z) ^ 2 * γ ∂marginalProd P_XY ≤
      ∫ z, (F θ z - F θStar z) ^ 2 * (β * densityRatio P_XY z + γ) ∂marginalProd P_XY :=
    integral_mono (hsq_int.mul_const γ) hprod_int fun z ↦
      mul_le_mul_of_nonneg_left
        (by have := densityRatio_nonneg P_XY z; linarith [mul_nonneg hβ.le this]) (sq_nonneg _)
  rw [integral_mul_const] at hmono
  have hid := hIdent θ hθ
  nlinarith

end PopulationCurvature

/-! ### 2. Localized Empirical Process Sub-Gaussianity, Expectation, and Tail Bounds -/

section LocalizedConstants

/-- Parameter-Lipschitz sub-Gaussian increment constant `((1 + α * β / γ) + (α + γ / β)) * ρ`
for empirical RPC score differences over critics bounded in `[-α / γ, 1 / β]`. -/
noncomputable def rpcEmpDiffSigma (α β γ ρ : ℝ) : ℝ :=
  ((1 + α * β / γ) + (α + γ / β)) * ρ

lemma rpcEmpDiffSigma_def (α β γ ρ : ℝ) :
    rpcEmpDiffSigma α β γ ρ = ((1 + α * β / γ) + (α + γ / β)) * ρ := by rfl

theorem rpcEmpDiffSigma_pos {α β γ ρ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (hρ : 0 < ρ) : 0 < rpcEmpDiffSigma α β γ ρ := by
  rw [rpcEmpDiffSigma_def]; positivity

/-- Localized Dudley chaining expectation constant `(96 * (d + 1) + 2) * rpcEmpDiffSigma α β γ ρ`
for suprema over parameter balls of radius `r` around `θStar`. -/
noncomputable def rpcLocalizedSupConst (α β γ ρ : ℝ) (d : ℕ) : ℝ :=
  (96 * ((d : ℝ) + 1) + 2) * rpcEmpDiffSigma α β γ ρ

lemma rpcLocalizedSupConst_def (α β γ ρ : ℝ) (d : ℕ) :
    rpcLocalizedSupConst α β γ ρ d = (96 * ((d : ℝ) + 1) + 2) * rpcEmpDiffSigma α β γ ρ := by rfl

theorem rpcLocalizedSupConst_pos {α β γ ρ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (hρ : 0 < ρ) (d : ℕ) : 0 < rpcLocalizedSupConst α β γ ρ d := by
  rw [rpcLocalizedSupConst_def]
  have := rpcEmpDiffSigma_pos hα hβ hγ hρ
  positivity

end LocalizedConstants

section LocalizedHelpers

private lemma abs_posQuadTerm_sub_le {α β γ u v : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (hu : u ∈ Set.Icc (-α / γ) (1 / β)) (hv : v ∈ Set.Icc (-α / γ) (1 / β)) :
    |posQuadTerm β u - posQuadTerm β v| ≤ (1 + α * β / γ) * |u - v| := by
  have hid : posQuadTerm β u - posQuadTerm β v = (1 - (β / 2) * (u + v)) * (u - v) := by
    rw [posQuadTerm_def, posQuadTerm_def]; ring
  have h1 : 0 ≤ 1 - (β / 2) * (u + v) := by
    have hsum : u + v ≤ 2 / β := by linarith [hu.2, hv.2, show 1 / β + 1 / β = 2 / β by ring]
    have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ β / 2)
    have hsimp : (β / 2) * (2 / β) = 1 := by field_simp [hβ.ne']
    linarith
  have h2 : 1 - (β / 2) * (u + v) ≤ 1 + α * β / γ := by
    have hsum : -2 * (α / γ) ≤ u + v := by
      linarith [hu.1, hv.1, show -α / γ + (-α / γ) = -2 * (α / γ) by ring]
    have hmul := mul_le_mul_of_nonpos_left hsum (by linarith : -(β / 2) ≤ 0)
    have hsimp : -(β / 2) * (-2 * (α / γ)) = α * β / γ := by field_simp [hγ.ne']
    linarith
  rw [hid, abs_mul, abs_of_nonneg h1]
  exact mul_le_mul_of_nonneg_right h2 (abs_nonneg _)

private lemma abs_negQuadTerm_sub_le {α β γ u v : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (hu : u ∈ Set.Icc (-α / γ) (1 / β)) (hv : v ∈ Set.Icc (-α / γ) (1 / β)) :
    |negQuadTerm α γ u - negQuadTerm α γ v| ≤ (α + γ / β) * |u - v| := by
  have hid : negQuadTerm α γ u - negQuadTerm α γ v = (α + (γ / 2) * (u + v)) * (u - v) := by
    rw [negQuadTerm_def, negQuadTerm_def]; ring
  have h1 : 0 ≤ α + (γ / 2) * (u + v) := by
    have hsum : -2 * (α / γ) ≤ u + v := by
      linarith [hu.1, hv.1, show -α / γ + (-α / γ) = -2 * (α / γ) by ring]
    have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ γ / 2)
    have hsimp : (γ / 2) * (-2 * (α / γ)) = -α := by field_simp [hγ.ne']
    linarith
  have h2 : α + (γ / 2) * (u + v) ≤ α + γ / β := by
    have hsum : u + v ≤ 2 / β := by linarith [hu.2, hv.2, show 1 / β + 1 / β = 2 / β by ring]
    have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ γ / 2)
    have hsimp : (γ / 2) * (2 / β) = γ / β := by field_simp [hβ.ne']
    linarith
  rw [hid, abs_mul, abs_of_nonneg h1]
  exact mul_le_mul_of_nonneg_right h2 (abs_nonneg _)

private lemma posQuadTerm_mem_abs_Icc {α β γ u : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (hu : u ∈ Set.Icc (-α / γ) (1 / β)) :
    |posQuadTerm β u| ≤ max ((2 * α * γ + β * α ^ 2) / (2 * γ ^ 2)) (1 / (2 * β)) := by
  have hm := posQuadTerm_mem_Icc hα.le hβ hγ hu
  have hlo : -((2 * α * γ + β * α ^ 2) / (2 * γ ^ 2)) ≤ posQuadTerm β u := by
    rw [← neg_div]; exact hm.1
  rw [abs_le]
  exact ⟨(neg_le_neg (le_max_left _ _)).trans hlo, hm.2.trans (le_max_right _ _)⟩

private lemma negQuadTerm_mem_abs_Icc {α β γ u : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (hu : u ∈ Set.Icc (-α / γ) (1 / β)) :
    |negQuadTerm α γ u| ≤ max (α ^ 2 / (2 * γ)) ((2 * α * β + γ) / (2 * β ^ 2)) := by
  have hm := negQuadTerm_mem_Icc hα.le hβ hγ hu
  have hlo : -(α ^ 2 / (2 * γ)) ≤ negQuadTerm α γ u := by
    rw [← neg_div]; exact hm.1
  rw [abs_le]
  exact ⟨(neg_le_neg (le_max_left _ _)).trans hlo, hm.2.trans (le_max_right _ _)⟩

private lemma rpcPopulationScore_eq_quadTerms' {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] (α β γ : ℝ) (P_XY : Measure (𝒳 × 𝒴)) [IsFiniteMeasure P_XY]
    {f : 𝒳 × 𝒴 → ℝ} (hf : f ∈ admissibleCritics P_XY) :
    rpcPopulationScore α β γ P_XY f =
      (∫ z, posQuadTerm β (f z) ∂P_XY) - (∫ z, negQuadTerm α γ (f z) ∂marginalProd P_XY) := by
  rw [rpcPopulationScore_def]
  simp only [posQuadTerm_def, negQuadTerm_def]
  obtain ⟨hfP, hfM⟩ := mem_admissibleCritics_iff.mp hf
  rw [integral_sub (hfP.integrable one_le_two) (hfP.integrable_sq.const_mul (β / 2)),
    integral_add ((hfM.integrable one_le_two).const_mul α)
      (hfM.integrable_sq.const_mul (γ / 2)),
    integral_const_mul, integral_const_mul, integral_const_mul]
  ring

private lemma hasSubgaussianMGF_of_measurePreserving_equiv {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}
    (e : Ω₁ ≃ᵐ Ω₂) (mp : MeasurePreserving e μ₁ μ₂) {g : Ω₂ → ℝ} {c : ℝ≥0}
    (hg : HasSubgaussianMGF (fun w ↦ g (e w)) c μ₁) :
    HasSubgaussianMGF g c μ₂ := by
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · exact (mp.symm.integrable_comp_of_integrable (hg.integrable_exp_mul t)).congr
      (ae_of_all _ fun s ↦ by simp)
  · rw [mgf, ← mp.integral_comp' (fun s ↦ Real.exp (t * g s))]
    exact hg.mgf_le t

private lemma hasSubgaussianMGF_mono {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {g : Ω → ℝ} {c₁ c₂ : ℝ≥0} (hg : HasSubgaussianMGF g c₁ μ) (hc : c₁ ≤ c₂) :
    HasSubgaussianMGF g c₂ μ := by
  refine ⟨hg.integrable_exp_mul, fun t ↦ (hg.mgf_le t).trans (Real.exp_le_exp.mpr ?_)⟩
  have hle : (c₁ : ℝ) ≤ (c₂ : ℝ) := hc
  nlinarith [sq_nonneg t]

private lemma measureReal_sub_integral_ge_of_measurePreserving_equiv {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}
    (e : Ω₁ ≃ᵐ Ω₂) (mp : MeasurePreserving e μ₁ μ₂) {g : Ω₂ → ℝ} (hg : Measurable g) (ε : ℝ) :
    μ₂.real {s | ε ≤ g s - ∫ s', g s' ∂μ₂} =
      μ₁.real {w | ε ≤ g (e w) - ∫ w', g (e w') ∂μ₁} := by
  have hI : ∫ s', g s' ∂μ₂ = ∫ w', g (e w') ∂μ₁ := (mp.integral_comp' g).symm
  rw [hI]
  have hmeas : MeasurableSet {s | ε ≤ g s - ∫ w', g (e w') ∂μ₁} :=
    measurableSet_le measurable_const (hg.sub measurable_const)
  have hpre : {w | ε ≤ g (e w) - ∫ w', g (e w') ∂μ₁} =
      e ⁻¹' {s | ε ≤ g s - ∫ w', g (e w') ∂μ₁} := rfl
  rw [hpre, Measure.real, Measure.real, mp.measure_preimage hmeas.nullMeasurableSet]

private lemma abs_csSup_image_sub_le' {T : Type*} {K : Set T} {g₁ g₂ : T → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hb₁ : BddAbove (g₁ '' K)) (hb₂ : BddAbove (g₂ '' K))
    (hdiff : ∀ t ∈ K, |g₁ t - g₂ t| ≤ C) :
    |sSup (g₁ '' K) - sSup (g₂ '' K)| ≤ C := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp [hC]
  · rw [abs_sub_le_iff]
    refine ⟨?_, ?_⟩
    · have hle : sSup (g₁ '' K) ≤ sSup (g₂ '' K) + C :=
        csSup_le (hne.image g₁) (by
          rintro _ ⟨t, ht, rfl⟩
          linarith [(abs_sub_le_iff.mp (hdiff t ht)).1, le_csSup hb₂ ⟨t, ht, rfl⟩])
      linarith
    · have hle : sSup (g₂ '' K) ≤ sSup (g₁ '' K) + C :=
        csSup_le (hne.image g₂) (by
          rintro _ ⟨t, ht, rfl⟩
          linarith [(abs_sub_le_iff.mp (hdiff t ht)).2, le_csSup hb₁ ⟨t, ht, rfl⟩])
      linarith

private lemma measurable_csSup_of_compact {T Ω : Type*} [PseudoMetricSpace T] [MeasurableSpace Ω]
    {K : Set T} (hK : IsCompact K) {H : T → Ω → ℝ}
    (hMeas : ∀ t ∈ K, Measurable (H t))
    (hCont : ∀ ω : Ω, ContinuousOn (fun t ↦ H t ω) K)
    (hBdd : ∀ ω : Ω, BddAbove ((fun t ↦ H t ω) '' K)) :
    Measurable (fun ω ↦ sSup ((fun t ↦ H t ω) '' K)) := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · simp only [Set.image_empty, Real.sSup_empty]
    exact measurable_const
  · have : CompactSpace K := isCompact_iff_compactSpace.mp hK
    obtain ⟨J, hJ_count, hJ_dense⟩ := TopologicalSpace.exists_countable_dense K
    refine measurable_of_Ioi fun c ↦ ?_
    have hpre : (fun ω ↦ sSup ((fun t ↦ H t ω) '' K)) ⁻¹' Set.Ioi c =
        ⋃ j ∈ J, {ω | c < H j.1 ω} := by
      ext ω
      rw [Set.mem_preimage, Set.mem_Ioi, lt_csSup_iff (hBdd ω) (hKne.image _), Set.mem_iUnion₂]
      constructor
      · rintro ⟨_, ⟨t, ht, rfl⟩, hct⟩
        have hcont_sub : Continuous (fun q : K ↦ H q.1 ω) :=
          (hCont ω).comp_continuous continuous_subtype_val fun q ↦ q.2
        have hopen : IsOpen {q : K | c < H q.1 ω} := isOpen_lt continuous_const hcont_sub
        obtain ⟨j, hj_open, hjJ⟩ := hJ_dense.inter_open_nonempty _ hopen ⟨⟨t, ht⟩, hct⟩
        exact ⟨j, hjJ, hj_open⟩
      · rintro ⟨j, _, hj⟩
        exact ⟨_, ⟨j.1, j.2, rfl⟩, hj⟩
    rw [hpre]
    exact MeasurableSet.biUnion hJ_count fun j _ ↦
      measurableSet_lt measurable_const (hMeas j.1 j.2)

private lemma nat_add_one_le_two_mul_pow (k : ℕ) :
    ((k + 1 : ℕ) : ℝ) ≤ 2 * (3 / 2 : ℝ) ^ k := by
  induction k with
  | zero => norm_num
  | succ n ih =>
    rcases n with _ | m
    · norm_num
    · have hstep : ((m + 1 + 1 + 1 : ℕ) : ℝ) ≤ (3 / 2 : ℝ) * ((m + 1 + 1 : ℕ) : ℝ) := by
        push_cast; linarith
      calc ((m + 1 + 1 + 1 : ℕ) : ℝ)
          ≤ (3 / 2 : ℝ) * (2 * (3 / 2 : ℝ) ^ (m + 1)) :=
            hstep.trans (mul_le_mul_of_nonneg_left ih (by norm_num))
        _ = 2 * (3 / 2 : ℝ) ^ (m + 1 + 1) := by rw [pow_succ]; ring

private lemma sum_Icc_three_fourths_pow_le (K : ℕ) :
    ∑ k ∈ Finset.Icc 1 K, (3 / 4 : ℝ) ^ k ≤ 4 := by
  have hsub : Finset.Icc 1 K ⊆ Finset.range (K + 1) := fun k hk ↦ by
    simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega
  have hle : ∑ k ∈ Finset.Icc 1 K, (3 / 4 : ℝ) ^ k ≤
      ∑ k ∈ Finset.range (K + 1), (3 / 4 : ℝ) ^ k :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
  rw [geom_sum_eq (by norm_num : (3 / 4 : ℝ) ≠ 1)] at hle
  have hpow : 0 ≤ (3 / 4 : ℝ) ^ (K + 1) := by positivity
  have hrhs : ((3 / 4 : ℝ) ^ (K + 1) - 1) / (3 / 4 - 1) = 4 * (1 - (3 / 4 : ℝ) ^ (K + 1)) := by
    ring
  rw [hrhs] at hle
  linarith

private lemma dyadicTerm_ball_subset_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {Θ : Set E} {θStar : E} {r : ℝ} (hr : 0 < r)
    {S : Finset Θ} (hS_ball : ∀ u ∈ S, dist u.1 θStar ≤ r) {k : ℕ} (hk : 1 ≤ k) :
    (2 * r / 2 ^ k) *
        √(Real.log (2 *
          ((Metric.coveringNumber (Real.toNNReal (2 * r / 2 ^ k)) (S : Set Θ)).toNat : ℝ))) ≤
      4 * ((Module.finrank ℝ E : ℝ) + 1) * r * (3 / 4 : ℝ) ^ k := by
  set d := Module.finrank ℝ E
  set ε : ℝ≥0 := Real.toNNReal (2 * r / 2 ^ k)
  have hε_val : (ε : ℝ) = 2 * r / 2 ^ k := Real.coe_toNNReal _ (by positivity)
  have hε_pos : 0 < ε := NNReal.coe_pos.mp (by rw [hε_val]; positivity)
  let φ : Θ → E := fun q ↦ q.1 - θStar
  have hφ_sub : Isometry (fun x : E ↦ x - θStar) :=
    Isometry.of_dist_eq fun a b ↦ by simp [dist_eq_norm]
  have hφ : Isometry φ := hφ_sub.comp isometry_subtype_coe
  have hsub : φ '' (S : Set Θ) ⊆ Metric.closedBall (0 : E) r := by
    rintro _ ⟨u, hu, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, ← dist_eq_norm]
    exact hS_ball u (Finset.mem_coe.mp hu)
  have hcov : Metric.coveringNumber ε (S : Set Θ) ≤ (((2 ^ k + 1) ^ d : ℕ) : ℕ∞) := by
    rw [← hφ.coveringNumber_image]
    refine (SoftplusNetwork.coveringNumber_le_of_subset_closedBall hr.le hsub hε_pos).trans_eq ?_
    have hquot : 2 * r / (ε : ℝ) + 1 = ((2 ^ k + 1 : ℕ) : ℝ) := by
      rw [hε_val]; field_simp [hr.ne']; push_cast; ring
    rw [hquot, ← Nat.cast_pow, Nat.floor_natCast]
  set N := (Metric.coveringNumber ε (S : Set Θ)).toNat
  have hN_le : N ≤ (2 ^ k + 1) ^ d := ENat.toNat_le_of_le_natCast hcov
  rcases Nat.eq_zero_or_pos N with hN0 | hNpos
  · rw [hN0]; simp only [Nat.cast_zero, mul_zero, Real.log_zero, Real.sqrt_zero, mul_zero]
    positivity
  · have hbase : 2 ^ k + 1 ≤ 2 ^ (k + 1) := by
      have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      rw [pow_succ]; omega
    have h2pow : 2 ≤ 2 ^ (k + 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2N_nat : 2 * N ≤ (2 ^ (k + 1)) ^ (d + 1) := by
      calc 2 * N ≤ 2 * (2 ^ k + 1) ^ d := Nat.mul_le_mul_left 2 hN_le
        _ ≤ 2 ^ (k + 1) * (2 ^ (k + 1)) ^ d :=
            Nat.mul_le_mul h2pow (Nat.pow_le_pow_left hbase d)
        _ = (2 ^ (k + 1)) ^ (d + 1) := (pow_succ' (2 ^ (k + 1)) d).symm
    have hlog2 : Real.log 2 ≤ 1 :=
      (Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)).trans (by norm_num)
    have hlog_le : Real.log (2 * (N : ℝ)) ≤ (((d + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ)) ^ 2 := by
      have h2N_r : 2 * (N : ℝ) ≤ (((2 : ℝ) ^ (k + 1)) ^ (d + 1)) := by exact_mod_cast h2N_nat
      have h1 : Real.log (2 * (N : ℝ)) ≤ Real.log (((2 : ℝ) ^ (k + 1)) ^ (d + 1)) :=
        Real.log_le_log (by positivity) h2N_r
      rw [Real.log_pow, Real.log_pow] at h1
      have h2 : ((d + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) * Real.log 2) ≤
          ((d + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left
          ((mul_le_mul_of_nonneg_left hlog2 (by positivity)).trans_eq (mul_one _))
          (by positivity)
      have hge1 : 1 ≤ ((d + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) := by
        have hd1 : (1 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos d
        have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
        nlinarith
      nlinarith
    have hsqrt_le : √(Real.log (2 * (N : ℝ))) ≤ ((d + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) :=
      (Real.sqrt_le_sqrt hlog_le).trans_eq (Real.sqrt_sq (by positivity))
    calc (2 * r / 2 ^ k) * √(Real.log (2 * (N : ℝ)))
        ≤ (2 * r / 2 ^ k) * (((d + 1 : ℕ) : ℝ) * (2 * (3 / 2 : ℝ) ^ k)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact hsqrt_le.trans (mul_le_mul_of_nonneg_left (nat_add_one_le_two_mul_pow k)
            (by positivity))
      _ = 4 * ((d : ℝ) + 1) * r * (3 / 4 : ℝ) ^ k := by
          rw [div_eq_mul_inv, ← inv_pow]
          have hpow_eq : ((2 : ℝ)⁻¹) ^ k * ((3 / 2 : ℝ) ^ k) = (3 / 4 : ℝ) ^ k := by
            rw [← mul_pow]; norm_num
          push_cast
          linear_combination 4 * ((d : ℝ) + 1) * r * hpow_eq

private lemma empProc_sub_diff_inl {𝒳 𝒴 Θ_type : Type*} {n m : ℕ} {α β γ : ℝ}
    {F : Θ_type → 𝒳 × 𝒴 → ℝ} {scorePop : Θ_type → ℝ}
    (w w' : Fin n ⊕ Fin m → 𝒳 × 𝒴) (i₀ : Fin n) (hneg : ∀ j : Fin m, w (.inr j) = w' (.inr j))
    (hpos : ∀ i : Fin n, i ≠ i₀ → w (.inl i) = w' (.inl i)) (q qStar : Θ_type) :
    ((rpcEmpiricalScore α β γ (fun i ↦ w (.inl i)) (fun j ↦ w (.inr j)) (F q) - scorePop q) -
      (rpcEmpiricalScore α β γ (fun i ↦ w (.inl i)) (fun j ↦ w (.inr j)) (F qStar) -
        scorePop qStar)) -
    ((rpcEmpiricalScore α β γ (fun i ↦ w' (.inl i)) (fun j ↦ w' (.inr j)) (F q) - scorePop q) -
      (rpcEmpiricalScore α β γ (fun i ↦ w' (.inl i)) (fun j ↦ w' (.inr j)) (F qStar) -
        scorePop qStar)) =
    (n : ℝ)⁻¹ * ((posQuadTerm β (F q (w (.inl i₀))) - posQuadTerm β (F qStar (w (.inl i₀)))) -
      (posQuadTerm β (F q (w' (.inl i₀))) - posQuadTerm β (F qStar (w' (.inl i₀))))) := by
  simp only [rpcEmpiricalScore_eq_quadTerms]
  have hneg_sum : ∀ u : Θ_type, ∑ j : Fin m, negQuadTerm α γ (F u (w (.inr j))) =
      ∑ j : Fin m, negQuadTerm α γ (F u (w' (.inr j))) := fun u ↦
    Finset.sum_congr rfl fun j _ ↦ by rw [hneg j]
  rw [hneg_sum q, hneg_sum qStar]
  set S₁ := ∑ i : Fin n, (posQuadTerm β (F q (w (.inl i))) - posQuadTerm β (F qStar (w (.inl i))))
  set S₂ := ∑ i : Fin n,
    (posQuadTerm β (F q (w' (.inl i))) - posQuadTerm β (F qStar (w' (.inl i))))
  have hsum : (n : ℝ)⁻¹ * ∑ i : Fin n, posQuadTerm β (F q (w (.inl i))) -
      (m : ℝ)⁻¹ * ∑ j : Fin m, negQuadTerm α γ (F q (w' (.inr j))) - scorePop q -
      ((n : ℝ)⁻¹ * ∑ i : Fin n, posQuadTerm β (F qStar (w (.inl i))) -
        (m : ℝ)⁻¹ * ∑ j : Fin m, negQuadTerm α γ (F qStar (w' (.inr j))) - scorePop qStar) -
      ((n : ℝ)⁻¹ * ∑ i : Fin n, posQuadTerm β (F q (w' (.inl i))) -
        (m : ℝ)⁻¹ * ∑ j : Fin m, negQuadTerm α γ (F q (w' (.inr j))) - scorePop q -
        ((n : ℝ)⁻¹ * ∑ i : Fin n, posQuadTerm β (F qStar (w' (.inl i))) -
          (m : ℝ)⁻¹ * ∑ j : Fin m, negQuadTerm α γ (F qStar (w' (.inr j))) - scorePop qStar)) =
      (n : ℝ)⁻¹ * (S₁ - S₂) := by
    simp only [S₁, S₂, Finset.sum_sub_distrib]; ring
  rw [hsum]
  congr 1
  dsimp only [S₁, S₂]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_eq_single i₀ (fun i _ hi ↦ ?_) (by simp)
  rw [hpos i hi, sub_self]

private lemma empProc_sub_diff_inr {𝒳 𝒴 Θ_type : Type*} {n m : ℕ} {α β γ : ℝ}
    {F : Θ_type → 𝒳 × 𝒴 → ℝ} {scorePop : Θ_type → ℝ}
    (w w' : Fin n ⊕ Fin m → 𝒳 × 𝒴) (j₀ : Fin m) (hpos : ∀ i : Fin n, w (.inl i) = w' (.inl i))
    (hneg : ∀ j : Fin m, j ≠ j₀ → w (.inr j) = w' (.inr j)) (q qStar : Θ_type) :
    ((rpcEmpiricalScore α β γ (fun i ↦ w (.inl i)) (fun j ↦ w (.inr j)) (F q) - scorePop q) -
      (rpcEmpiricalScore α β γ (fun i ↦ w (.inl i)) (fun j ↦ w (.inr j)) (F qStar) -
        scorePop qStar)) -
    ((rpcEmpiricalScore α β γ (fun i ↦ w' (.inl i)) (fun j ↦ w' (.inr j)) (F q) - scorePop q) -
      (rpcEmpiricalScore α β γ (fun i ↦ w' (.inl i)) (fun j ↦ w' (.inr j)) (F qStar) -
        scorePop qStar)) =
    -((m : ℝ)⁻¹ * ((negQuadTerm α γ (F q (w (.inr j₀))) -
        negQuadTerm α γ (F qStar (w (.inr j₀)))) -
      (negQuadTerm α γ (F q (w' (.inr j₀))) -
        negQuadTerm α γ (F qStar (w' (.inr j₀)))))) := by
  simp only [rpcEmpiricalScore_eq_quadTerms]
  have hpos_sum : ∀ u : Θ_type, ∑ i : Fin n, posQuadTerm β (F u (w (.inl i))) =
      ∑ i : Fin n, posQuadTerm β (F u (w' (.inl i))) := fun u ↦
    Finset.sum_congr rfl fun i _ ↦ by rw [hpos i]
  rw [hpos_sum q, hpos_sum qStar]
  set S₁ := ∑ j : Fin m, (negQuadTerm α γ (F q (w (.inr j))) -
    negQuadTerm α γ (F qStar (w (.inr j))))
  set S₂ := ∑ j : Fin m, (negQuadTerm α γ (F q (w' (.inr j))) -
    negQuadTerm α γ (F qStar (w' (.inr j))))
  have hsum : (n : ℝ)⁻¹ * ∑ i : Fin n, posQuadTerm β (F q (w' (.inl i))) -
      (m : ℝ)⁻¹ * ∑ j : Fin m, negQuadTerm α γ (F q (w (.inr j))) - scorePop q -
      ((n : ℝ)⁻¹ * ∑ i : Fin n, posQuadTerm β (F qStar (w' (.inl i))) -
        (m : ℝ)⁻¹ * ∑ j : Fin m, negQuadTerm α γ (F qStar (w (.inr j))) - scorePop qStar) -
      ((n : ℝ)⁻¹ * ∑ i : Fin n, posQuadTerm β (F q (w' (.inl i))) -
        (m : ℝ)⁻¹ * ∑ j : Fin m, negQuadTerm α γ (F q (w' (.inr j))) - scorePop q -
        ((n : ℝ)⁻¹ * ∑ i : Fin n, posQuadTerm β (F qStar (w' (.inl i))) -
          (m : ℝ)⁻¹ * ∑ j : Fin m, negQuadTerm α γ (F qStar (w' (.inr j))) - scorePop qStar)) =
      -((m : ℝ)⁻¹ * (S₁ - S₂)) := by
    simp only [S₁, S₂, Finset.sum_sub_distrib]; ring
  rw [hsum]
  congr 2
  dsimp only [S₁, S₂]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_eq_single j₀ (fun j _ hj ↦ ?_) (by simp)
  rw [hneg j hj, sub_self]

private lemma rpcBounded_mem_admissibleCritics {𝒳 𝒴 : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    {α β γ : ℝ} (P_XY : Measure (𝒳 × 𝒴)) [IsProbabilityMeasure P_XY]
    {f : 𝒳 × 𝒴 → ℝ} (hm : Measurable f) (hb : ∀ z, f z ∈ Set.Icc (-α / γ) (1 / β)) :
    f ∈ admissibleCritics P_XY := by
  refine mem_admissibleCritics_of_bounded hm (B := max (α / γ) (1 / β)) fun z ↦ ?_
  obtain ⟨hlo, hhi⟩ := hb z
  exact abs_le.mpr ⟨((neg_le_neg (le_max_left _ _)).trans_eq (neg_div γ α).symm).trans hlo,
    hhi.trans (le_max_right _ _)⟩

private lemma rpcScore_lip {𝒳 𝒴 Θ_type : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [PseudoMetricSpace Θ_type]
    {P_XY : Measure (𝒳 × 𝒴)} [IsProbabilityMeasure P_XY]
    {α β γ ρ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    {Θ : Set Θ_type} {F : Θ_type → 𝒳 × 𝒴 → ℝ}
    (hBounded : IsBoundedCriticFamily Θ F (-α / γ) (1 / β))
    (hSmooth : IsSmoothCriticFamily Θ F ρ) {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    (∀ q₁ q₂ : Θ, ∀ s : (Fin n → 𝒳 × 𝒴) × (Fin m → 𝒳 × 𝒴),
        |rpcEmpiricalScore α β γ s.1 s.2 (F q₁.1) - rpcEmpiricalScore α β γ s.1 s.2 (F q₂.1)| ≤
          rpcEmpDiffSigma α β γ ρ * dist q₁ q₂) ∧
      (∀ q₁ q₂ : Θ,
        |rpcPopulationScore α β γ P_XY (F q₁.1) - rpcPopulationScore α β γ P_XY (F q₂.1)| ≤
          rpcEmpDiffSigma α β γ ρ * dist q₁ q₂) := by
  set L_pos : ℝ := 1 + α * β / γ
  set L_neg : ℝ := α + γ / β
  have hLp_pos : 0 < L_pos := by positivity
  have hLn_pos : 0 < L_neg := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hF_meas : ∀ q : Θ, Measurable (F q.1) := fun q ↦
    (isBoundedCriticFamily_iff.mp hBounded q.1 q.2).1
  have hF_Icc : ∀ q : Θ, ∀ z, F q.1 z ∈ Set.Icc (-α / γ) (1 / β) := fun q z ↦
    (isBoundedCriticFamily_iff.mp hBounded q.1 q.2).2 z
  have hF_adm : ∀ q : Θ, F q.1 ∈ admissibleCritics P_XY := fun q ↦
    rpcBounded_mem_admissibleCritics P_XY (hF_meas q) (hF_Icc q)
  have hEmp_lip : ∀ q₁ q₂ : Θ, ∀ s : (Fin n → 𝒳 × 𝒴) × (Fin m → 𝒳 × 𝒴),
      |rpcEmpiricalScore α β γ s.1 s.2 (F q₁.1) - rpcEmpiricalScore α β γ s.1 s.2 (F q₂.1)| ≤
        rpcEmpDiffSigma α β γ ρ * dist q₁ q₂ := by
    intro q₁ q₂ s
    rw [rpcEmpiricalScore_eq_quadTerms, rpcEmpiricalScore_eq_quadTerms]
    have hpos_diff : |(n : ℝ)⁻¹ * (∑ i : Fin n, posQuadTerm β (F q₁.1 (s.1 i))) -
        (n : ℝ)⁻¹ * (∑ i : Fin n, posQuadTerm β (F q₂.1 (s.1 i)))| ≤
        L_pos * ρ * dist q₁ q₂ := by
      rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (by positivity)]
      calc (n : ℝ)⁻¹ * |∑ i : Fin n,
              (posQuadTerm β (F q₁.1 (s.1 i)) - posQuadTerm β (F q₂.1 (s.1 i)))|
          ≤ (n : ℝ)⁻¹ * ∑ i : Fin n,
              |posQuadTerm β (F q₁.1 (s.1 i)) - posQuadTerm β (F q₂.1 (s.1 i))| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        _ ≤ (n : ℝ)⁻¹ * ∑ _ : Fin n, (L_pos * (ρ * dist q₁ q₂)) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
            exact (abs_posQuadTerm_sub_le hα hβ hγ (hF_Icc q₁ _) (hF_Icc q₂ _)).trans
              (mul_le_mul_of_nonneg_left
                (isSmoothCriticFamily_iff.mp hSmooth (s.1 i) q₁.1 q₁.2 q₂.1 q₂.2) hLp_pos.le)
        _ = L_pos * ρ * dist q₁ q₂ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hn_pos.ne']
    have hneg_diff : |(m : ℝ)⁻¹ * (∑ j : Fin m, negQuadTerm α γ (F q₁.1 (s.2 j))) -
        (m : ℝ)⁻¹ * (∑ j : Fin m, negQuadTerm α γ (F q₂.1 (s.2 j)))| ≤
        L_neg * ρ * dist q₁ q₂ := by
      rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (by positivity)]
      calc (m : ℝ)⁻¹ * |∑ j : Fin m,
              (negQuadTerm α γ (F q₁.1 (s.2 j)) - negQuadTerm α γ (F q₂.1 (s.2 j)))|
          ≤ (m : ℝ)⁻¹ * ∑ j : Fin m,
              |negQuadTerm α γ (F q₁.1 (s.2 j)) - negQuadTerm α γ (F q₂.1 (s.2 j))| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        _ ≤ (m : ℝ)⁻¹ * ∑ _ : Fin m, (L_neg * (ρ * dist q₁ q₂)) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (by positivity)
            exact (abs_negQuadTerm_sub_le hα hβ hγ (hF_Icc q₁ _) (hF_Icc q₂ _)).trans
              (mul_le_mul_of_nonneg_left
                (isSmoothCriticFamily_iff.mp hSmooth (s.2 j) q₁.1 q₁.2 q₂.1 q₂.2) hLn_pos.le)
        _ = L_neg * ρ * dist q₁ q₂ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hm_pos.ne']
    have hrew : ((n : ℝ)⁻¹ * ∑ i : Fin n, posQuadTerm β (F q₁.1 (s.1 i)) -
          (m : ℝ)⁻¹ * ∑ j : Fin m, negQuadTerm α γ (F q₁.1 (s.2 j))) -
        ((n : ℝ)⁻¹ * ∑ i : Fin n, posQuadTerm β (F q₂.1 (s.1 i)) -
          (m : ℝ)⁻¹ * ∑ j : Fin m, negQuadTerm α γ (F q₂.1 (s.2 j))) =
        ((n : ℝ)⁻¹ * ∑ i : Fin n, posQuadTerm β (F q₁.1 (s.1 i)) -
          (n : ℝ)⁻¹ * ∑ i : Fin n, posQuadTerm β (F q₂.1 (s.1 i))) -
        ((m : ℝ)⁻¹ * ∑ j : Fin m, negQuadTerm α γ (F q₁.1 (s.2 j)) -
          (m : ℝ)⁻¹ * ∑ j : Fin m, negQuadTerm α γ (F q₂.1 (s.2 j))) := by ring
    rw [hrew]
    exact (abs_sub _ _).trans ((add_le_add hpos_diff hneg_diff).trans_eq (by
      rw [rpcEmpDiffSigma_def]; dsimp only [L_pos, L_neg]; ring))
  refine ⟨hEmp_lip, fun q₁ q₂ ↦ ?_⟩
  set μ := rpcSampleMeasure n m P_XY
  set B_tot : ℝ := max ((2 * α * γ + β * α ^ 2) / (2 * γ ^ 2)) (1 / (2 * β)) +
    max (α ^ 2 / (2 * γ)) ((2 * α * β + γ) / (2 * β ^ 2))
  have hscoreEmp_int : ∀ q : Θ,
      Integrable (fun s : (Fin n → 𝒳 × 𝒴) × (Fin m → 𝒳 × 𝒴) ↦
        rpcEmpiricalScore α β γ s.1 s.2 (F q.1)) μ := fun q ↦ by
    have hm_e : Measurable (fun s : (Fin n → 𝒳 × 𝒴) × (Fin m → 𝒳 × 𝒴) ↦
        rpcEmpiricalScore α β γ s.1 s.2 (F q.1)) := by
      simp only [rpcEmpiricalScore_def]; have := hF_meas q; fun_prop
    refine (integrable_const B_tot).mono' hm_e.aestronglyMeasurable (ae_of_all _ fun s ↦ ?_)
    rw [Real.norm_eq_abs, rpcEmpiricalScore_eq_quadTerms]
    have hpb : |(n : ℝ)⁻¹ * ∑ i : Fin n, posQuadTerm β (F q.1 (s.1 i))| ≤
        max ((2 * α * γ + β * α ^ 2) / (2 * γ ^ 2)) (1 / (2 * β)) := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      calc (n : ℝ)⁻¹ * |∑ i : Fin n, posQuadTerm β (F q.1 (s.1 i))|
          ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, |posQuadTerm β (F q.1 (s.1 i))| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        _ ≤ (n : ℝ)⁻¹ * ∑ _ : Fin n,
              max ((2 * α * γ + β * α ^ 2) / (2 * γ ^ 2)) (1 / (2 * β)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
              posQuadTerm_mem_abs_Icc hα hβ hγ (hF_Icc q (s.1 i))) (by positivity)
        _ = max ((2 * α * γ + β * α ^ 2) / (2 * γ ^ 2)) (1 / (2 * β)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hn_pos.ne']
    have hnb : |(m : ℝ)⁻¹ * ∑ j : Fin m, negQuadTerm α γ (F q.1 (s.2 j))| ≤
        max (α ^ 2 / (2 * γ)) ((2 * α * β + γ) / (2 * β ^ 2)) := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      calc (m : ℝ)⁻¹ * |∑ j : Fin m, negQuadTerm α γ (F q.1 (s.2 j))|
          ≤ (m : ℝ)⁻¹ * ∑ j : Fin m, |negQuadTerm α γ (F q.1 (s.2 j))| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        _ ≤ (m : ℝ)⁻¹ * ∑ _ : Fin m,
              max (α ^ 2 / (2 * γ)) ((2 * α * β + γ) / (2 * β ^ 2)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦
              negQuadTerm_mem_abs_Icc hα hβ hγ (hF_Icc q (s.2 j))) (by positivity)
        _ = max (α ^ 2 / (2 * γ)) ((2 * α * β + γ) / (2 * β ^ 2)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hm_pos.ne']
    exact (abs_sub _ _).trans (add_le_add hpb hnb)
  have h1 := integral_rpcEmpiricalScore α β γ hn hm P_XY (hF_adm q₁)
  have h2 := integral_rpcEmpiricalScore α β γ hn hm P_XY (hF_adm q₂)
  rw [← h1, ← h2, ← integral_sub (hscoreEmp_int q₁) (hscoreEmp_int q₂)]
  calc |∫ s, (rpcEmpiricalScore α β γ s.1 s.2 (F q₁.1) -
          rpcEmpiricalScore α β γ s.1 s.2 (F q₂.1)) ∂μ|
      ≤ ∫ s, |rpcEmpiricalScore α β γ s.1 s.2 (F q₁.1) -
          rpcEmpiricalScore α β γ s.1 s.2 (F q₂.1)| ∂μ := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
          (fun (s : (Fin n → 𝒳 × 𝒴) × (Fin m → 𝒳 × 𝒴)) ↦
            rpcEmpiricalScore α β γ s.1 s.2 (F q₁.1) -
              rpcEmpiricalScore α β γ s.1 s.2 (F q₂.1))
    _ ≤ ∫ _ : (Fin n → 𝒳 × 𝒴) × (Fin m → 𝒳 × 𝒴), (rpcEmpDiffSigma α β γ ρ * dist q₁ q₂) ∂μ :=
        integral_mono ((hscoreEmp_int q₁).sub (hscoreEmp_int q₂)).abs (integrable_const _)
          fun s ↦ hEmp_lip q₁ q₂ s
    _ = rpcEmpDiffSigma α β γ ρ * dist q₁ q₂ := by simp

private lemma empProc_subgaussian {𝒳 𝒴 Θ_type : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [PseudoMetricSpace Θ_type]
    {P_XY : Measure (𝒳 × 𝒴)} [IsProbabilityMeasure P_XY]
    {α β γ ρ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hρ : 0 < ρ)
    {Θ : Set Θ_type} {F : Θ_type → 𝒳 × 𝒴 → ℝ}
    (hBounded : IsBoundedCriticFamily Θ F (-α / γ) (1 / β))
    (hSmooth : IsSmoothCriticFamily Θ F ρ) {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    IsSubgaussianIncrementProcess
      (fun (q : Θ) (s : (Fin n → 𝒳 × 𝒴) × (Fin m → 𝒳 × 𝒴)) ↦
        rpcEmpiricalScore α β γ s.1 s.2 (F q.1) - rpcPopulationScore α β γ P_XY (F q.1))
      (Real.toNNReal (rpcEmpDiffSigma α β γ ρ / √(min n m : ℝ)))
      (rpcSampleMeasure n m P_XY) := by
  set σ_base : ℝ := rpcEmpDiffSigma α β γ ρ
  set L_pos : ℝ := 1 + α * β / γ
  set L_neg : ℝ := α + γ / β
  have hLp_pos : 0 < L_pos := by positivity
  have hLn_pos : 0 < L_neg := by positivity
  have hσ_pos : 0 < σ_base := rpcEmpDiffSigma_pos hα hβ hγ hρ
  set n' : ℝ := (min n m : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hn'_pos : 0 < n' := lt_min hn_pos hm_pos
  have hn'_le_n : n' ≤ (n : ℝ) := min_le_left (n : ℝ) (m : ℝ)
  have hn'_le_m : n' ≤ (m : ℝ) := min_le_right (n : ℝ) (m : ℝ)
  have hF_meas : ∀ q : Θ, Measurable (F q.1) := fun q ↦
    (isBoundedCriticFamily_iff.mp hBounded q.1 q.2).1
  have hF_Icc : ∀ q : Θ, ∀ z, F q.1 z ∈ Set.Icc (-α / γ) (1 / β) := fun q z ↦
    (isBoundedCriticFamily_iff.mp hBounded q.1 q.2).2 z
  have hF_adm : ∀ q : Θ, F q.1 ∈ admissibleCritics P_XY := fun q ↦
    rpcBounded_mem_admissibleCritics P_XY (hF_meas q) (hF_Icc q)
  have hemp_meas : ∀ q : Θ, Measurable (fun s : (Fin n → 𝒳 × 𝒴) × (Fin m → 𝒳 × 𝒴) ↦
      rpcEmpiricalScore α β γ s.1 s.2 (F q.1) - rpcPopulationScore α β γ P_XY (F q.1)) :=
    fun q ↦ by
      have hm1 : Measurable (fun s : (Fin n → 𝒳 × 𝒴) × (Fin m → 𝒳 × 𝒴) ↦
          rpcEmpiricalScore α β γ s.1 s.2 (F q.1)) := by
        simp only [rpcEmpiricalScore_def]; have := hF_meas q; fun_prop
      exact hm1.sub measurable_const
  let αSum : Fin n ⊕ Fin m → Type _ := fun _ ↦ 𝒳 × 𝒴
  let μSum : ∀ k : Fin n ⊕ Fin m, Measure (αSum k) :=
    Sum.elim (fun _ : Fin n ↦ P_XY) (fun _ : Fin m ↦ marginalProd P_XY)
  have hprobSum : ∀ k, IsProbabilityMeasure (μSum k) := fun k ↦ by
    cases k with
    | inl _ => dsimp only [μSum, Sum.elim_inl]; infer_instance
    | inr _ => dsimp only [μSum, Sum.elim_inr]; infer_instance
  let e := MeasurableEquiv.sumPiEquivProdPi αSum
  have hmp : MeasurePreserving e (Measure.pi μSum) (rpcSampleMeasure n m P_XY) := by
    rw [rpcSampleMeasure_def]
    exact measurePreserving_sumPiEquivProdPi μSum
  rw [isSubgaussianIncrementProcess_iff]
  refine ⟨hemp_meas, fun q₁ q₂ ↦ ?_⟩
  set σ_coord : ℝ := σ_base * dist q₁ q₂ / √n'
  have hσc_nonneg : 0 ≤ σ_coord := by positivity
  let gCoord : ∀ k : Fin n ⊕ Fin m, αSum k → ℝ := fun k z ↦
    match k with
    | .inl _ => (n : ℝ)⁻¹ * (posQuadTerm β (F q₁.1 z) - posQuadTerm β (F q₂.1 z) -
        ∫ z', (posQuadTerm β (F q₁.1 z') - posQuadTerm β (F q₂.1 z')) ∂P_XY)
    | .inr _ => -((m : ℝ)⁻¹ * (negQuadTerm α γ (F q₁.1 z) - negQuadTerm α γ (F q₂.1 z) -
        ∫ z', (negQuadTerm α γ (F q₁.1 z') - negQuadTerm α γ (F q₂.1 z')) ∂marginalProd P_XY))
  have hpq_meas : ∀ q : Θ, Measurable (fun z ↦ posQuadTerm β (F q.1 z)) := fun q ↦ by
    simp only [posQuadTerm_def]; have := hF_meas q; fun_prop
  have hnq_meas : ∀ q : Θ, Measurable (fun z ↦ negQuadTerm α γ (F q.1 z)) := fun q ↦ by
    simp only [negQuadTerm_def]; have := hF_meas q; fun_prop
  have hpq_int : ∀ q : Θ, Integrable (fun z ↦ posQuadTerm β (F q.1 z)) P_XY := fun q ↦
    (integrable_const (max ((2 * α * γ + β * α ^ 2) / (2 * γ ^ 2)) (1 / (2 * β)))).mono'
      (hpq_meas q).aestronglyMeasurable
      (ae_of_all _ fun z ↦ by
        rw [Real.norm_eq_abs]; exact posQuadTerm_mem_abs_Icc hα hβ hγ (hF_Icc q z))
  have hnq_int : ∀ q : Θ, Integrable (fun z ↦ negQuadTerm α γ (F q.1 z)) (marginalProd P_XY) :=
    fun q ↦
      (integrable_const (max (α ^ 2 / (2 * γ)) ((2 * α * β + γ) / (2 * β ^ 2)))).mono'
        (hnq_meas q).aestronglyMeasurable
        (ae_of_all _ fun z ↦ by
          rw [Real.norm_eq_abs]; exact negQuadTerm_mem_abs_Icc hα hβ hγ (hF_Icc q z))
  have hindep : iIndepFun (fun k w ↦ gCoord k (w k)) (Measure.pi μSum) :=
    (iIndepFun_pi (μ := μSum) fun _ ↦ aemeasurable_id).comp gCoord fun k ↦ by
      cases k with
      | inl _ =>
        dsimp only [gCoord]; have := hF_meas q₁; have := hF_meas q₂
        simp only [posQuadTerm_def]; fun_prop
      | inr _ =>
        dsimp only [gCoord]; have := hF_meas q₁; have := hF_meas q₂
        simp only [negQuadTerm_def]; fun_prop
  let cSum : Fin n ⊕ Fin m → ℝ≥0 :=
    Sum.elim (fun _ ↦ (Real.toNNReal (L_pos * ρ * dist q₁ q₂ / (n : ℝ))) ^ 2)
      (fun _ ↦ (Real.toNNReal (L_neg * ρ * dist q₁ q₂ / (m : ℝ))) ^ 2)
  have hcoord_subg : ∀ k ∈ (Finset.univ : Finset (Fin n ⊕ Fin m)),
      HasSubgaussianMGF (fun w ↦ gCoord k (w k)) (cSum k) (Measure.pi μSum) := by
    intro k _
    have hmp_eval : (Measure.pi μSum).map (fun w : ∀ j, αSum j ↦ w k) = μSum k :=
      (measurePreserving_eval μSum k).map_eq
    refine HasSubgaussianMGF.of_map (X := gCoord k) (Y := fun w : ∀ j, αSum j ↦ w k)
      (measurable_pi_apply k).aemeasurable ?_
    rw [hmp_eval]
    cases k with
    | inl i =>
      dsimp only [gCoord, μSum, cSum, Sum.elim_inl]
      set a_pos : ℝ := -(L_pos * ρ * dist q₁ q₂)
      set b_pos : ℝ := L_pos * ρ * dist q₁ q₂
      have hmem : ∀ z, posQuadTerm β (F q₁.1 z) - posQuadTerm β (F q₂.1 z) ∈
          Set.Icc a_pos b_pos := fun z ↦ by
        rw [Set.mem_Icc, ← abs_le]
        have h1 : (1 + α * β / γ) * |F q₁.1 z - F q₂.1 z| ≤ L_pos * ρ * dist q₁ q₂ := by
          have hlip := isSmoothCriticFamily_iff.mp hSmooth z q₁.1 q₁.2 q₂.1 q₂.2
          have hmul := mul_le_mul_of_nonneg_left hlip hLp_pos.le
          simpa only [L_pos, mul_assoc, Subtype.dist_eq] using hmul
        exact (abs_posQuadTerm_sub_le hα hβ hγ (hF_Icc q₁ z) (hF_Icc q₂ z)).trans h1
      have hsub0 := hasSubgaussianMGF_of_mem_Icc (μ := P_XY)
        ((hpq_meas q₁).sub (hpq_meas q₂)).aemeasurable (ae_of_all _ hmem)
      refine hasSubgaussianMGF_mono ((hsub0.const_mul (n : ℝ)⁻¹).congr
        (ae_of_all _ fun z ↦ by simp only [Pi.sub_apply])) ?_
      change NNReal.mk ((n : ℝ)⁻¹ ^ 2) (sq_nonneg _) * (‖b_pos - a_pos‖₊ / 2) ^ 2 ≤ _
      rw [← NNReal.coe_le_coe]
      simp only [NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_pow,
        NNReal.coe_div, NNReal.coe_ofNat, coe_nnNorm, Real.norm_eq_abs]
      rw [Real.coe_toNNReal _ (by positivity)]
      have hba : b_pos - a_pos = 2 * (L_pos * ρ * dist q₁ q₂) := by
        dsimp only [a_pos, b_pos]; ring
      rw [hba, abs_of_nonneg (by positivity)]
      have hring : ((n : ℝ)⁻¹) ^ 2 * (2 * (L_pos * ρ * dist q₁ q₂) / 2) ^ 2 =
          (L_pos * ρ * dist q₁ q₂ / (n : ℝ)) ^ 2 := by ring
      exact hring.le
    | inr j =>
      dsimp only [gCoord, μSum, cSum, Sum.elim_inr]
      set a_neg : ℝ := -(L_neg * ρ * dist q₁ q₂)
      set b_neg : ℝ := L_neg * ρ * dist q₁ q₂
      have hmem : ∀ z, negQuadTerm α γ (F q₁.1 z) - negQuadTerm α γ (F q₂.1 z) ∈
          Set.Icc a_neg b_neg := fun z ↦ by
        rw [Set.mem_Icc, ← abs_le]
        have h1 : (α + γ / β) * |F q₁.1 z - F q₂.1 z| ≤ L_neg * ρ * dist q₁ q₂ := by
          have hlip := isSmoothCriticFamily_iff.mp hSmooth z q₁.1 q₁.2 q₂.1 q₂.2
          have hmul := mul_le_mul_of_nonneg_left hlip hLn_pos.le
          simpa only [L_neg, mul_assoc, Subtype.dist_eq] using hmul
        exact (abs_negQuadTerm_sub_le hα hβ hγ (hF_Icc q₁ z) (hF_Icc q₂ z)).trans h1
      have hsub0 := hasSubgaussianMGF_of_mem_Icc (μ := marginalProd P_XY)
        ((hnq_meas q₁).sub (hnq_meas q₂)).aemeasurable (ae_of_all _ hmem)
      refine hasSubgaussianMGF_mono ((hsub0.const_mul (-((m : ℝ)⁻¹))).congr
        (ae_of_all _ fun z ↦ by simp only [Pi.sub_apply]; ring)) ?_
      change NNReal.mk ((-((m : ℝ)⁻¹)) ^ 2) (sq_nonneg _) * (‖b_neg - a_neg‖₊ / 2) ^ 2 ≤ _
      rw [← NNReal.coe_le_coe]
      simp only [NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_pow,
        NNReal.coe_div, NNReal.coe_ofNat, coe_nnNorm, Real.norm_eq_abs]
      rw [Real.coe_toNNReal _ (by positivity)]
      have hba : b_neg - a_neg = 2 * (L_neg * ρ * dist q₁ q₂) := by
        dsimp only [a_neg, b_neg]; ring
      rw [hba, abs_of_nonneg (by positivity), neg_sq]
      have hring : ((m : ℝ)⁻¹) ^ 2 * (2 * (L_neg * ρ * dist q₁ q₂) / 2) ^ 2 =
          (L_neg * ρ * dist q₁ q₂ / (m : ℝ)) ^ 2 := by ring
      exact hring.le
  have hsum_subg := HasSubgaussianMGF.sum_of_iIndepFun hindep hcoord_subg
  have hparam_le : ∑ k : Fin n ⊕ Fin m, cSum k ≤ (Real.toNNReal σ_coord) ^ 2 := by
    rw [← NNReal.coe_le_coe]
    push_cast
    rw [Fintype.sum_sum_type]
    simp only [cSum, Sum.elim_inl, Sum.elim_inr, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    set d₁ : ℝ := L_pos * ρ * dist q₁ q₂
    set d₂ : ℝ := L_neg * ρ * dist q₁ q₂
    have hc1 : (Real.toNNReal (d₁ / (n : ℝ)) : ℝ) = d₁ / (n : ℝ) :=
      Real.coe_toNNReal _ (by positivity)
    have hc2 : (Real.toNNReal (d₂ / (m : ℝ)) : ℝ) = d₂ / (m : ℝ) :=
      Real.coe_toNNReal _ (by positivity)
    have hc3 : (Real.toNNReal σ_coord : ℝ) = σ_coord := Real.coe_toNNReal _ hσc_nonneg
    change (n : ℝ) * ((Real.toNNReal (d₁ / (n : ℝ)) : ℝ) ^ 2) +
        (m : ℝ) * ((Real.toNNReal (d₂ / (m : ℝ)) : ℝ) ^ 2) ≤ (Real.toNNReal σ_coord : ℝ) ^ 2
    rw [hc1, hc2, hc3]
    have hd₁ : 0 ≤ d₁ := by positivity
    have hd₂ : 0 ≤ d₂ := by positivity
    have hsum1 : (n : ℝ) * (d₁ / (n : ℝ)) ^ 2 = d₁ ^ 2 / (n : ℝ) := by
      field_simp [hn_pos.ne']
    have hsum2 : (m : ℝ) * (d₂ / (m : ℝ)) ^ 2 = d₂ ^ 2 / (m : ℝ) := by
      field_simp [hm_pos.ne']
    have hmin1 : d₁ ^ 2 / (n : ℝ) ≤ d₁ ^ 2 / n' :=
      div_le_div_of_nonneg_left (sq_nonneg _) hn'_pos hn'_le_n
    have hmin2 : d₂ ^ 2 / (m : ℝ) ≤ d₂ ^ 2 / n' :=
      div_le_div_of_nonneg_left (sq_nonneg _) hn'_pos hn'_le_m
    have hσ2 : σ_coord ^ 2 = (d₁ + d₂) ^ 2 / n' := by
      have hsig_eq : σ_base * dist q₁ q₂ = d₁ + d₂ := by
        dsimp only [σ_base, rpcEmpDiffSigma, L_pos, L_neg, d₁, d₂]; ring
      dsimp only [σ_coord]
      rw [hsig_eq, div_pow, Real.sq_sqrt hn'_pos.le]
    rw [hsum1, hsum2, hσ2]
    calc d₁ ^ 2 / (n : ℝ) + d₂ ^ 2 / (m : ℝ)
        ≤ d₁ ^ 2 / n' + d₂ ^ 2 / n' := add_le_add hmin1 hmin2
      _ = (d₁ ^ 2 + d₂ ^ 2) / n' := by ring
      _ ≤ (d₁ + d₂) ^ 2 / n' := by
          refine div_le_div_of_nonneg_right ?_ hn'_pos.le
          nlinarith
  have hpi_subg : HasSubgaussianMGF
      (fun w ↦ (rpcEmpiricalScore α β γ (e w).1 (e w).2 (F q₁.1) -
          rpcPopulationScore α β γ P_XY (F q₁.1)) -
        (rpcEmpiricalScore α β γ (e w).1 (e w).2 (F q₂.1) -
          rpcPopulationScore α β γ P_XY (F q₂.1)))
      ((Real.toNNReal σ_coord) ^ 2) (Measure.pi μSum) := by
    refine (hasSubgaussianMGF_mono hsum_subg hparam_le).congr (ae_of_all _ fun w ↦ ?_)
    change ∑ k, gCoord k (w k) = _
    rw [Fintype.sum_sum_type]
    have hp_eq : (∑ i : Fin n, gCoord (.inl i) (w (.inl i))) =
        ((n : ℝ)⁻¹ * ∑ i : Fin n, posQuadTerm β (F q₁.1 ((e w).1 i)) -
          (n : ℝ)⁻¹ * ∑ i : Fin n, posQuadTerm β (F q₂.1 ((e w).1 i))) -
        ((∫ z, posQuadTerm β (F q₁.1 z) ∂P_XY) -
          (∫ z, posQuadTerm β (F q₂.1 z) ∂P_XY)) := by
      simp only [gCoord]
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        integral_sub (hpq_int q₁) (hpq_int q₂)]
      have he_inl : ∀ i : Fin n, w (.inl i) = (e w).1 i := fun _ ↦ rfl
      simp_rw [he_inl]
      field_simp [hn_pos.ne']
    have hn_eq : (∑ j : Fin m, gCoord (.inr j) (w (.inr j))) =
        -((m : ℝ)⁻¹ * ∑ j : Fin m, negQuadTerm α γ (F q₁.1 ((e w).2 j)) -
          (m : ℝ)⁻¹ * ∑ j : Fin m, negQuadTerm α γ (F q₂.1 ((e w).2 j))) +
        ((∫ z, negQuadTerm α γ (F q₁.1 z) ∂marginalProd P_XY) -
          (∫ z, negQuadTerm α γ (F q₂.1 z) ∂marginalProd P_XY)) := by
      simp only [gCoord]
      rw [Finset.sum_neg_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
        Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, integral_sub (hnq_int q₁) (hnq_int q₂)]
      have he_inr : ∀ j : Fin m, w (.inr j) = (e w).2 j := fun _ ↦ rfl
      simp_rw [he_inr]
      field_simp [hm_pos.ne']
      ring
    have hpop1 : rpcPopulationScore α β γ P_XY (F q₁.1) =
        (∫ z, posQuadTerm β (F q₁.1 z) ∂P_XY) -
          (∫ z, negQuadTerm α γ (F q₁.1 z) ∂marginalProd P_XY) :=
      rpcPopulationScore_eq_quadTerms' α β γ P_XY (hF_adm q₁)
    have hpop2 : rpcPopulationScore α β γ P_XY (F q₂.1) =
        (∫ z, posQuadTerm β (F q₂.1 z) ∂P_XY) -
          (∫ z, negQuadTerm α γ (F q₂.1 z) ∂marginalProd P_XY) :=
      rpcPopulationScore_eq_quadTerms' α β γ P_XY (hF_adm q₂)
    dsimp only
    rw [rpcEmpiricalScore_eq_quadTerms, rpcEmpiricalScore_eq_quadTerms,
      hp_eq, hn_eq, hpop1, hpop2]
    ring
  have hsubg_eq := hasSubgaussianMGF_of_measurePreserving_equiv e hmp
    (g := fun s ↦ (rpcEmpiricalScore α β γ s.1 s.2 (F q₁.1) -
        rpcPopulationScore α β γ P_XY (F q₁.1)) -
      (rpcEmpiricalScore α β γ s.1 s.2 (F q₂.1) - rpcPopulationScore α β γ P_XY (F q₂.1))) hpi_subg
  refine hasSubgaussianMGF_mono hsubg_eq (le_of_eq ?_)
  rw [← NNReal.coe_inj]
  push_cast
  rw [Real.coe_toNNReal _ hσc_nonneg, Real.coe_toNNReal _ (by positivity)]
  dsimp only [σ_coord]; ring

end LocalizedHelpers

/-! ### 3. Localized Supremum Expectation and Tail Bounds on Parameter Balls -/

section LocalizedBounds

/-- **Localized Empirical-Process Bounds on Parameter Balls Around `θStar`.**
For any radius `r > 0`, the localized supremum process
`Sup_r s = sup_{θ ∈ Θ, dist θ θStar ≤ r} ((scoreEmp θ s - scorePop θ) -
(scoreEmp θStar s - scorePop θStar))` is measurable, takes values in
`[0, 2 * rpcEmpDiffSigma α β γ ρ * r]`, has expectation bounded by
`rpcLocalizedSupConst α β γ ρ (Module.finrank ℝ E) * r / √(min n m)`, and satisfies a
sub-Gaussian McDiarmid upper tail with variance proxy `4 * rpcEmpDiffSigma² * r² / min n m`. -/
theorem localized_rpcEmpiricalProcess_bounds {𝒳 𝒴 E : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {P_XY : Measure (𝒳 × 𝒴)} [IsProbabilityMeasure P_XY]
    {α β γ ρ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hρ : 0 < ρ)
    {Θ : Set E} (hΘ : IsCompact Θ) {θStar : E} (hθStar : θStar ∈ Θ)
    {F : E → 𝒳 × 𝒴 → ℝ} (hBounded : IsBoundedCriticFamily Θ F (-α / γ) (1 / β))
    (hSmooth : IsSmoothCriticFamily Θ F ρ)
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {r : ℝ} (hr : 0 < r) :
    let σ_base : ℝ := rpcEmpDiffSigma α β γ ρ
    let C_sup : ℝ := rpcLocalizedSupConst α β γ ρ (Module.finrank ℝ E)
    let K_r : Set Θ := {q : Θ | dist q.1 θStar ≤ r}
    let Sup_r : ((Fin n → 𝒳 × 𝒴) × (Fin m → 𝒳 × 𝒴)) → ℝ :=
      fun s ↦ sSup ((fun q : Θ ↦
        (rpcEmpiricalScore α β γ s.1 s.2 (F q.1) - rpcPopulationScore α β γ P_XY (F q.1)) -
          (rpcEmpiricalScore α β γ s.1 s.2 (F θStar) -
            rpcPopulationScore α β γ P_XY (F θStar))) '' K_r)
    Measurable Sup_r ∧
      (∀ s, 0 ≤ Sup_r s ∧ Sup_r s ≤ 2 * σ_base * r) ∧
      (∫ s, Sup_r s ∂rpcSampleMeasure n m P_XY ≤ C_sup * r / √(min n m : ℝ)) ∧
      (∀ u : ℝ, 0 ≤ u →
        (rpcSampleMeasure n m P_XY).real
            {s | u ≤ Sup_r s - ∫ s', Sup_r s' ∂rpcSampleMeasure n m P_XY} ≤
          Real.exp (-u ^ 2 * (min n m : ℝ) / (8 * σ_base ^ 2 * r ^ 2))) := by
  intro σ_base C_sup K_r Sup_r
  set μ := rpcSampleMeasure n m P_XY
  set n' : ℝ := (min n m : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hn'_pos : 0 < n' := lt_min hn_pos hm_pos
  have hn'_le_n : n' ≤ (n : ℝ) := min_le_left (n : ℝ) (m : ℝ)
  have hn'_le_m : n' ≤ (m : ℝ) := min_le_right (n : ℝ) (m : ℝ)
  have hσ_pos : 0 < σ_base := rpcEmpDiffSigma_pos hα hβ hγ hρ
  set L_pos : ℝ := 1 + α * β / γ
  set L_neg : ℝ := α + γ / β
  have hLp_pos : 0 < L_pos := by positivity
  have hLn_pos : 0 < L_neg := by positivity
  set L_emp : ℝ := 2 * σ_base
  set d := Module.finrank ℝ E
  let qStar : Θ := ⟨θStar, hθStar⟩
  let empProc : Θ → ((Fin n → 𝒳 × 𝒴) × (Fin m → 𝒳 × 𝒴)) → ℝ :=
    fun q s ↦ rpcEmpiricalScore α β γ s.1 s.2 (F q.1) - rpcPopulationScore α β γ P_XY (F q.1)
  have hF_meas : ∀ q : Θ, Measurable (F q.1) := fun q ↦
    (isBoundedCriticFamily_iff.mp hBounded q.1 q.2).1
  have hF_Icc : ∀ q : Θ, ∀ z, F q.1 z ∈ Set.Icc (-α / γ) (1 / β) := fun q z ↦
    (isBoundedCriticFamily_iff.mp hBounded q.1 q.2).2 z
  have hempProc_meas : ∀ q : Θ, Measurable (empProc q) := fun q ↦ by
    have hm1 : Measurable (fun s : (Fin n → 𝒳 × 𝒴) × (Fin m → 𝒳 × 𝒴) ↦
        rpcEmpiricalScore α β γ s.1 s.2 (F q.1)) := by
      simp only [rpcEmpiricalScore_def]; have := hF_meas q; fun_prop
    exact hm1.sub measurable_const
  obtain ⟨hEmp_lip, hPop_lip⟩ :=
    rpcScore_lip (P_XY := P_XY) hα hβ hγ hBounded hSmooth hn hm
  have hempProc_lip : ∀ q₁ q₂ : Θ, ∀ s, |empProc q₁ s - empProc q₂ s| ≤ L_emp * dist q₁ q₂ :=
    fun q₁ q₂ s ↦ by
      have hrew : empProc q₁ s - empProc q₂ s =
          (rpcEmpiricalScore α β γ s.1 s.2 (F q₁.1) -
            rpcEmpiricalScore α β γ s.1 s.2 (F q₂.1)) -
          (rpcPopulationScore α β γ P_XY (F q₁.1) -
            rpcPopulationScore α β γ P_XY (F q₂.1)) := by
        dsimp only [empProc]; ring
      rw [hrew]
      calc _ ≤ |rpcEmpiricalScore α β γ s.1 s.2 (F q₁.1) -
                rpcEmpiricalScore α β γ s.1 s.2 (F q₂.1)| +
              |rpcPopulationScore α β γ P_XY (F q₁.1) -
                rpcPopulationScore α β γ P_XY (F q₂.1)| := abs_sub _ _
        _ ≤ σ_base * dist q₁ q₂ + σ_base * dist q₁ q₂ :=
            add_le_add (hEmp_lip q₁ q₂ s) (hPop_lip q₁ q₂)
        _ = L_emp * dist q₁ q₂ := by dsimp only [L_emp]; ring
  have hK_closed : IsClosed K_r :=
    isClosed_le ((continuous_subtype_val).dist continuous_const) continuous_const
  have hK_comp : IsCompact K_r :=
    have : CompactSpace Θ := isCompact_iff_compactSpace.mp hΘ
    isCompact_univ.of_isClosed_subset hK_closed (Set.subset_univ _)
  have hqStar_mem : qStar ∈ K_r := by simp [K_r, qStar, hr.le]
  have hK_ne : K_r.Nonempty := ⟨qStar, hqStar_mem⟩
  have hK_cont : ∀ s, ContinuousOn (fun q : Θ ↦ empProc q s - empProc qStar s) K_r := fun s ↦
    (lipschitzOnWith_iff_dist_le_mul (K := Real.toNNReal L_emp)
      (f := fun q : Θ ↦ empProc q s - empProc qStar s) (s := K_r)).mpr
        (fun q₁ _ q₂ _ ↦ by
          rw [Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
          simpa only [sub_sub_sub_cancel_right] using hempProc_lip q₁ q₂ s)
      |>.continuousOn
  have hK_bdd : ∀ s, BddAbove ((fun q : Θ ↦ empProc q s - empProc qStar s) '' K_r) := fun s ↦ by
    refine ⟨L_emp * r, ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    have hqd : dist q.1 θStar ≤ r := hq
    exact (le_abs_self _).trans ((hempProc_lip q qStar s).trans
      (mul_le_mul_of_nonneg_left hqd (by positivity)))
  have hSup_meas : Measurable Sup_r :=
    measurable_csSup_of_compact hK_comp (fun q _ ↦ (hempProc_meas q).sub (hempProc_meas qStar))
      hK_cont hK_bdd
  have hSup_bds : ∀ s, 0 ≤ Sup_r s ∧ Sup_r s ≤ 2 * σ_base * r := fun s ↦ by
    refine ⟨?_, csSup_le (hK_ne.image _) ?_⟩
    · have h0 : empProc qStar s - empProc qStar s = 0 := sub_self _
      exact h0 ▸ le_csSup (hK_bdd s) ⟨qStar, hqStar_mem, rfl⟩
    · rintro _ ⟨q, hq, rfl⟩
      have hqd : dist q.1 θStar ≤ r := hq
      exact (le_abs_self _).trans ((hempProc_lip q qStar s).trans
        (mul_le_mul_of_nonneg_left hqd (by positivity)))
  have hempProc_subg :=
    empProc_subgaussian (P_XY := P_XY) hα hβ hγ hρ hBounded hSmooth hn hm
  have hExp_le : ∫ s, Sup_r s ∂μ ≤ C_sup * r / √n' := by
    have h_net : ∀ t : ℕ, ∃ S : Finset Θ, qStar ∈ S ∧ (∀ q ∈ S, q ∈ K_r) ∧
        ∀ q ∈ K_r, ∃ v ∈ S, dist q v ≤ r / ((t : ℝ) + 1) := by
      intro t
      classical
      have : CompactSpace K_r := isCompact_iff_compactSpace.mp hK_comp
      obtain ⟨C, hC⟩ := isCompact_univ.elim_finite_subcover
        (fun v : K_r ↦ Metric.ball v (r / ((t : ℝ) + 1))) (fun _ ↦ Metric.isOpen_ball)
        (fun u _ ↦ Set.mem_iUnion.mpr ⟨u, Metric.mem_ball_self (by positivity)⟩)
      refine ⟨insert qStar (C.image Subtype.val), Finset.mem_insert_self _ _, ?_, ?_⟩
      · intro q hq
        rcases Finset.mem_insert.mp hq with rfl | hqC
        · exact hqStar_mem
        · obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hqC
          exact v.2
      · intro q hq
        obtain ⟨v, hvC, huv⟩ := Set.mem_iUnion₂.mp (hC (Set.mem_univ ⟨q, hq⟩))
        exact ⟨v.1, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hvC),
          (Metric.mem_ball.mp huv).le⟩
    choose S hS_star hS_K hS_cov using h_net
    have hS_ne : ∀ t, (S t).Nonempty := fun t ↦ ⟨qStar, hS_star t⟩
    let S_sup : ℕ → ((Fin n → 𝒳 × 𝒴) × (Fin m → 𝒳 × 𝒴)) → ℝ :=
      fun t s ↦ (S t).sup' (hS_ne t) (fun q ↦ empProc q s - empProc qStar s)
    have hS_meas : ∀ t, Measurable (S_sup t) := fun t ↦ by
      have hrec : ∀ (T : Finset Θ) (hT : T.Nonempty),
          Measurable (fun s ↦ T.sup' hT (fun q ↦ empProc q s - empProc qStar s)) := by
        intro T hT
        induction hT using Finset.Nonempty.cons_induction with
        | singleton a => exact (hempProc_meas a).sub (hempProc_meas qStar)
        | cons a U _ hU ih =>
          simp_rw [Finset.sup'_cons hU]
          exact ((hempProc_meas a).sub (hempProc_meas qStar)).max ih
      exact hrec (S t) (hS_ne t)
    have hS_int_le : ∀ t, ∫ s, S_sup t s ∂μ ≤ C_sup * r / √n' := fun t ↦ by
      have hdiam : ∀ q₁ ∈ S t, ∀ q₂ ∈ S t, dist q₁ q₂ ≤ 2 * r := fun q₁ hq₁ q₂ hq₂ ↦
        (dist_triangle q₁ qStar q₂).trans (by
          rw [dist_comm qStar q₂]
          have d1 : dist q₁.1 θStar ≤ r := hS_K t q₁ hq₁
          have d2 : dist q₂.1 θStar ≤ r := hS_K t q₂ hq₂
          change dist q₁.1 qStar.1 + dist q₂.1 qStar.1 ≤ 2 * r
          dsimp only [qStar]; linarith)
      have h_one : ∀ K : ℕ, ∫ s, S_sup t s ∂μ ≤
          96 * ((d : ℝ) + 1) * σ_base * r / √n' +
            (σ_base / √n') * (2 * r / 2 ^ K) * √(2 * Real.log (S t).card) := fun K ↦ by
        have hdyd := hempProc_subg.integral_sup'_sub_le_dyadicSum (hS_ne t) (hS_star t)
          (D := 2 * r) (by positivity) hdiam K
        rw [Real.coe_toNNReal _ (by positivity)] at hdyd
        have hdy_sum : ∑ k ∈ Finset.Icc 1 K, (2 * r / 2 ^ k) *
            √(Real.log ((Metric.coveringNumber (Real.toNNReal (2 * r / 2 ^ k))
              ((S t : Set Θ))).toNat : ℝ)) ≤
            16 * ((d : ℝ) + 1) * r := by
          have hterm : ∀ k ∈ Finset.Icc 1 K,
              (2 * r / 2 ^ k) * √(Real.log ((Metric.coveringNumber
                (Real.toNNReal (2 * r / 2 ^ k)) ((S t : Set Θ))).toNat : ℝ)) ≤
              4 * ((d : ℝ) + 1) * r * (3 / 4 : ℝ) ^ k := fun k hk ↦ by
            classical
            have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
            set M := (Metric.coveringNumber (Real.toNNReal (2 * r / 2 ^ k)) (S t : Set Θ)).toNat
            have hlog_le2 : Real.log (M : ℝ) ≤ Real.log (2 * (M : ℝ)) := by
              rcases Nat.eq_zero_or_pos M with hM0 | hMpos
              · simp [hM0]
              · exact Real.log_le_log (by positivity) (by linarith)
            let S_E : Finset (Set.univ : Set E) :=
              (S t).image (fun q : Θ ↦ (⟨q.1, Set.mem_univ q.1⟩ : (Set.univ : Set E)))
            have hdyE := dyadicTerm_ball_subset_le (E := E) (Θ := Set.univ) (θStar := θStar)
              hr (S := S_E) (fun u hu ↦ by
                obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hu
                exact hS_K t q hq) hk1
            have hcov_iso :
                Metric.coveringNumber (Real.toNNReal (2 * r / 2 ^ k)) (S t : Set Θ) =
                  Metric.coveringNumber (Real.toNNReal (2 * r / 2 ^ k))
                    (S_E : Set (Set.univ : Set E)) := by
              let ψ : Θ → (Set.univ : Set E) := fun q ↦ ⟨q.1, Set.mem_univ q.1⟩
              have hψ : Isometry ψ := Isometry.of_dist_eq fun _ _ ↦ rfl
              have himg : ψ '' (S t : Set Θ) = (S_E : Set (Set.univ : Set E)) := by
                ext u; simp [S_E, ψ]
              rw [← himg, hψ.coveringNumber_image]
            calc (2 * r / 2 ^ k) * √(Real.log (M : ℝ))
                ≤ (2 * r / 2 ^ k) * √(Real.log (2 * (M : ℝ))) :=
                  mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hlog_le2) (by positivity)
              _ = (2 * r / 2 ^ k) * √(Real.log (2 *
                    ((Metric.coveringNumber (Real.toNNReal (2 * r / 2 ^ k))
                      (S_E : Set (Set.univ : Set E))).toNat : ℝ))) := by
                  simp only [M, hcov_iso]
              _ ≤ 4 * ((d : ℝ) + 1) * r * (3 / 4 : ℝ) ^ k := hdyE
          calc ∑ k ∈ Finset.Icc 1 K, (2 * r / 2 ^ k) *
                  √(Real.log ((Metric.coveringNumber (Real.toNNReal (2 * r / 2 ^ k))
                    ((S t : Set Θ))).toNat : ℝ))
              ≤ ∑ k ∈ Finset.Icc 1 K, 4 * ((d : ℝ) + 1) * r * (3 / 4 : ℝ) ^ k :=
                Finset.sum_le_sum hterm
            _ = 4 * ((d : ℝ) + 1) * r * ∑ k ∈ Finset.Icc 1 K, (3 / 4 : ℝ) ^ k := by
                rw [← Finset.mul_sum]
            _ ≤ 4 * ((d : ℝ) + 1) * r * 4 :=
                mul_le_mul_of_nonneg_left (sum_Icc_three_fourths_pow_le K) (by positivity)
            _ = 16 * ((d : ℝ) + 1) * r := by ring
        refine hdyd.trans ?_
        have hmul : 6 * (σ_base / √n') * ∑ k ∈ Finset.Icc 1 K, (2 * r / 2 ^ k) *
              √(Real.log ((Metric.coveringNumber (Real.toNNReal (2 * r / 2 ^ k))
                ((S t : Set Θ))).toNat : ℝ)) ≤
            96 * ((d : ℝ) + 1) * σ_base * r / √n' := by
          calc 6 * (σ_base / √n') * _
              ≤ 6 * (σ_base / √n') * (16 * ((d : ℝ) + 1) * r) :=
                mul_le_mul_of_nonneg_left hdy_sum (by positivity)
            _ = 96 * ((d : ℝ) + 1) * σ_base * r / √n' := by ring
        exact add_le_add_left hmul _
      have h_lim : ∫ s, S_sup t s ∂μ ≤ 96 * ((d : ℝ) + 1) * σ_base * r / √n' := by
        refine ge_of_tendsto (x := Filter.atTop)
          (f := fun K : ℕ ↦ 96 * ((d : ℝ) + 1) * σ_base * r / √n' +
            ((σ_base / √n') * (2 * r) * √(2 * Real.log (S t).card)) * (1 / 2 : ℝ) ^ K) ?_
          (Filter.Eventually.of_forall fun K ↦ ?_)
        · simpa using (tendsto_const_nhds (f := Filter.atTop)).add
            ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
              (by norm_num) (by norm_num)).const_mul _)
        · refine (h_one K).trans_eq ?_
          rw [one_div, inv_pow, div_eq_mul_inv]; ring
      refine h_lim.trans ?_
      have hC_eq : C_sup * r / √n' =
          96 * ((d : ℝ) + 1) * σ_base * r / √n' + L_emp * r / √n' := by
        dsimp only [C_sup, rpcLocalizedSupConst, L_emp, σ_base, d]; ring
      linarith [show 0 ≤ L_emp * r / √n' by positivity]
    have htend : Filter.Tendsto (fun t : ℕ ↦ ∫ s, S_sup t s ∂μ) Filter.atTop
        (nhds (∫ s, Sup_r s ∂μ)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ L_emp * r)
        (fun t ↦ (hS_meas t).aestronglyMeasurable) (integrable_const _)
        (fun t ↦ ae_of_all _ fun s ↦ ?_) (ae_of_all _ fun s ↦ ?_)
      · have hlo : 0 ≤ S_sup t s := by
          have h0 : empProc qStar s - empProc qStar s = 0 := sub_self _
          exact h0 ▸ Finset.le_sup' (fun q ↦ empProc q s - empProc qStar s) (hS_star t)
        rw [Real.norm_of_nonneg hlo]
        refine Finset.sup'_le (hS_ne t) _ fun q hq ↦ ?_
        have hqd : dist q.1 θStar ≤ r := hS_K t q hq
        exact (le_abs_self _).trans ((hempProc_lip q qStar s).trans
          (mul_le_mul_of_nonneg_left hqd (by positivity)))
      · have hlo_t : ∀ t, S_sup t s ≤ Sup_r s := fun t ↦
          Finset.sup'_le (hS_ne t) _ fun q hq ↦ le_csSup (hK_bdd s) ⟨q, hS_K t q hq, rfl⟩
        have hhi_t : ∀ t, Sup_r s ≤ S_sup t s + L_emp * (r / ((t : ℝ) + 1)) := fun t ↦ by
          refine csSup_le (hK_ne.image _) ?_
          rintro _ ⟨q, hq, rfl⟩
          obtain ⟨v, hvS, hqv⟩ := hS_cov t q hq
          have hd := (le_abs_self _).trans (hempProc_lip q v s)
          have hv := Finset.le_sup' (fun q ↦ empProc q s - empProc qStar s) hvS
          have hL0 : 0 ≤ L_emp := by positivity
          linarith [mul_le_mul_of_nonneg_left hqv hL0]
        have hzero : Filter.Tendsto (fun t : ℕ ↦ L_emp * (r / ((t : ℝ) + 1))) Filter.atTop
            (nhds 0) := by
          have h1 : Filter.Tendsto (fun t : ℕ ↦ (L_emp * r) * (1 / ((t : ℝ) + 1))) Filter.atTop
              (nhds 0) := by
            simpa only [mul_zero] using
              (tendsto_const_nhds (x := L_emp * r)).mul tendsto_one_div_add_atTop_nhds_zero_nat
          refine h1.congr fun t ↦ ?_; ring
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ?_ tendsto_const_nhds
          (Filter.Eventually.of_forall fun t ↦ sub_le_iff_le_add.mpr (hhi_t t))
          (Filter.Eventually.of_forall hlo_t)
        simpa only [sub_zero] using (tendsto_const_nhds (x := Sup_r s)).sub hzero
    exact le_of_tendsto htend (Filter.Eventually.of_forall hS_int_le)
  have hTail : ∀ u : ℝ, 0 ≤ u →
      μ.real {s | u ≤ Sup_r s - ∫ s', Sup_r s' ∂μ} ≤
        Real.exp (-u ^ 2 * n' / (8 * σ_base ^ 2 * r ^ 2)) := by
    intro u hu
    let αSum : Fin n ⊕ Fin m → Type _ := fun _ ↦ 𝒳 × 𝒴
    let μSum : ∀ k : Fin n ⊕ Fin m, Measure (αSum k) :=
      Sum.elim (fun _ : Fin n ↦ P_XY) (fun _ : Fin m ↦ marginalProd P_XY)
    have hprobSum : ∀ k, IsProbabilityMeasure (μSum k) := fun k ↦ by
      cases k with
      | inl _ => dsimp only [μSum, Sum.elim_inl]; infer_instance
      | inr _ => dsimp only [μSum, Sum.elim_inr]; infer_instance
    let e := MeasurableEquiv.sumPiEquivProdPi αSum
    have hmp : MeasurePreserving e (Measure.pi μSum) μ := by
      dsimp only [μ]
      rw [rpcSampleMeasure_def]
      exact measurePreserving_sumPiEquivProdPi μSum
    let Sup_pi : (Fin n ⊕ Fin m → 𝒳 × 𝒴) → ℝ := fun w ↦ Sup_r (e w)
    have hSup_pi_meas : Measurable Sup_pi := hSup_meas.comp e.measurable
    let c_bd : Fin n ⊕ Fin m → ℝ :=
      Sum.elim (fun _ ↦ 2 * L_pos * ρ * r / (n : ℝ)) (fun _ ↦ 2 * L_neg * ρ * r / (m : ℝ))
    have hbd : HasBoundedDifferences Sup_pi c_bd := by
      rw [hasBoundedDifferences_iff]
      intro k w w' hww'
      cases k with
      | inl i₀ =>
        dsimp only [Sup_pi, Sup_r, c_bd, Sum.elim_inl]
        refine abs_csSup_image_sub_le' (by positivity) (hK_bdd (e w)) (hK_bdd (e w'))
          fun q hq ↦ ?_
        have hneg : ∀ j : Fin m, w (.inr j) = w' (.inr j) := fun j ↦ hww' (.inr j) (by simp)
        have hpos : ∀ i : Fin n, i ≠ i₀ → w (.inl i) = w' (.inl i) :=
          fun i hi ↦ hww' (.inl i) (fun h ↦ hi (Sum.inl.inj h))
        have hdiff_eq := empProc_sub_diff_inl (α := α) (β := β) (γ := γ) (F := F)
          (scorePop := fun u ↦ rpcPopulationScore α β γ P_XY (F u)) w w' i₀ hneg hpos q qStar
        change |(empProc q (e w) - empProc qStar (e w)) -
            (empProc q (e w') - empProc qStar (e w'))| ≤ _
        have he_l : ∀ (u : (Fin n ⊕ Fin m → 𝒳 × 𝒴)), (e u).1 = fun i ↦ u (.inl i) := fun _ ↦ rfl
        have he_r : ∀ (u : (Fin n ⊕ Fin m → 𝒳 × 𝒴)), (e u).2 = fun j ↦ u (.inr j) := fun _ ↦ rfl
        dsimp only [empProc]
        rw [he_l w, he_r w, he_l w', he_r w', hdiff_eq, abs_mul, abs_of_nonneg (by positivity)]
        have hb : ∀ z : 𝒳 × 𝒴,
            |posQuadTerm β (F q.1 z) - posQuadTerm β (F qStar.1 z)| ≤ L_pos * ρ * r :=
          fun z ↦ by
            have h1 := abs_posQuadTerm_sub_le hα hβ hγ (hF_Icc q z) (hF_Icc qStar z)
            have h2 := isSmoothCriticFamily_iff.mp hSmooth z q.1 q.2 qStar.1 qStar.2
            have hdist : dist q.1 qStar.1 ≤ r := hq
            have h2' : ρ * dist q.1 qStar.1 ≤ ρ * r :=
              mul_le_mul_of_nonneg_left hdist hρ.le
            have h3 : (1 + α * β / γ) * |F q.1 z - F qStar.1 z| ≤ L_pos * (ρ * r) := by
              dsimp only [L_pos]
              exact mul_le_mul_of_nonneg_left (h2.trans h2') hLp_pos.le
            exact (h1.trans h3).trans_eq (by ring)
        calc (n : ℝ)⁻¹ * |_|
            ≤ (n : ℝ)⁻¹ * (L_pos * ρ * r + L_pos * ρ * r) :=
              mul_le_mul_of_nonneg_left
                ((abs_sub _ _).trans (add_le_add (hb _) (hb _))) (by positivity)
          _ = 2 * L_pos * ρ * r / (n : ℝ) := by ring
      | inr j₀ =>
        dsimp only [Sup_pi, Sup_r, c_bd, Sum.elim_inr]
        refine abs_csSup_image_sub_le' (by positivity) (hK_bdd (e w)) (hK_bdd (e w'))
          fun q hq ↦ ?_
        have hpos : ∀ i : Fin n, w (.inl i) = w' (.inl i) := fun i ↦ hww' (.inl i) (by simp)
        have hneg : ∀ j : Fin m, j ≠ j₀ → w (.inr j) = w' (.inr j) :=
          fun j hj ↦ hww' (.inr j) (fun h ↦ hj (Sum.inr.inj h))
        have hdiff_eq := empProc_sub_diff_inr (α := α) (β := β) (γ := γ) (F := F)
          (scorePop := fun u ↦ rpcPopulationScore α β γ P_XY (F u)) w w' j₀ hpos hneg q qStar
        change |(empProc q (e w) - empProc qStar (e w)) -
            (empProc q (e w') - empProc qStar (e w'))| ≤ _
        have he_l : ∀ (u : (Fin n ⊕ Fin m → 𝒳 × 𝒴)), (e u).1 = fun i ↦ u (.inl i) := fun _ ↦ rfl
        have he_r : ∀ (u : (Fin n ⊕ Fin m → 𝒳 × 𝒴)), (e u).2 = fun j ↦ u (.inr j) := fun _ ↦ rfl
        dsimp only [empProc]
        rw [he_l w, he_r w, he_l w', he_r w', hdiff_eq, abs_neg, abs_mul,
          abs_of_nonneg (by positivity)]
        have hb : ∀ z : 𝒳 × 𝒴,
            |negQuadTerm α γ (F q.1 z) - negQuadTerm α γ (F qStar.1 z)| ≤ L_neg * ρ * r :=
          fun z ↦ by
            have h1 := abs_negQuadTerm_sub_le hα hβ hγ (hF_Icc q z) (hF_Icc qStar z)
            have h2 := isSmoothCriticFamily_iff.mp hSmooth z q.1 q.2 qStar.1 qStar.2
            have hdist : dist q.1 qStar.1 ≤ r := hq
            have h2' : ρ * dist q.1 qStar.1 ≤ ρ * r :=
              mul_le_mul_of_nonneg_left hdist hρ.le
            have h3 : (α + γ / β) * |F q.1 z - F qStar.1 z| ≤ L_neg * (ρ * r) := by
              dsimp only [L_neg]
              exact mul_le_mul_of_nonneg_left (h2.trans h2') hLn_pos.le
            exact (h1.trans h3).trans_eq (by ring)
        calc (m : ℝ)⁻¹ * |_|
            ≤ (m : ℝ)⁻¹ * (L_neg * ρ * r + L_neg * ρ * r) :=
              mul_le_mul_of_nonneg_left
                ((abs_sub _ _).trans (add_le_add (hb _) (hb _))) (by positivity)
          _ = 2 * L_neg * ρ * r / (m : ℝ) := by ring
    have hsum_pos : 0 < ∑ k : Fin n ⊕ Fin m, c_bd k ^ 2 := by
      rw [Fintype.sum_sum_type]
      simp only [c_bd, Sum.elim_inl, Sum.elim_inr, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      positivity
    have hsum_le : ∑ k : Fin n ⊕ Fin m, c_bd k ^ 2 ≤ 4 * σ_base ^ 2 * r ^ 2 / n' := by
      rw [Fintype.sum_sum_type]
      simp only [c_bd, Sum.elim_inl, Sum.elim_inr, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      have h1 : (n : ℝ) * (2 * L_pos * ρ * r / (n : ℝ)) ^ 2 =
          4 * (L_pos * ρ * r) ^ 2 / (n : ℝ) := by
        field_simp [hn_pos.ne']; ring
      have h2 : (m : ℝ) * (2 * L_neg * ρ * r / (m : ℝ)) ^ 2 =
          4 * (L_neg * ρ * r) ^ 2 / (m : ℝ) := by
        field_simp [hm_pos.ne']; ring
      rw [h1, h2]
      have hn' : 4 * (L_pos * ρ * r) ^ 2 / (n : ℝ) ≤ 4 * (L_pos * ρ * r) ^ 2 / n' :=
        div_le_div_of_nonneg_left (by positivity) hn'_pos hn'_le_n
      have hm' : 4 * (L_neg * ρ * r) ^ 2 / (m : ℝ) ≤ 4 * (L_neg * ρ * r) ^ 2 / n' :=
        div_le_div_of_nonneg_left (by positivity) hn'_pos hn'_le_m
      have hsum_sq : (L_pos * ρ * r) ^ 2 + (L_neg * ρ * r) ^ 2 ≤
          ((L_pos + L_neg) * ρ * r) ^ 2 := by
        nlinarith [mul_nonneg hLp_pos.le hLn_pos.le, sq_nonneg (ρ * r)]
      have hsig_eq : σ_base = (L_pos + L_neg) * ρ := by
        dsimp only [σ_base, rpcEmpDiffSigma, L_pos, L_neg]
      calc 4 * (L_pos * ρ * r) ^ 2 / (n : ℝ) + 4 * (L_neg * ρ * r) ^ 2 / (m : ℝ)
          ≤ 4 * (L_pos * ρ * r) ^ 2 / n' + 4 * (L_neg * ρ * r) ^ 2 / n' := add_le_add hn' hm'
        _ = 4 * ((L_pos * ρ * r) ^ 2 + (L_neg * ρ * r) ^ 2) / n' := by ring
        _ ≤ 4 * ((L_pos + L_neg) * ρ * r) ^ 2 / n' :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_sq (by positivity))
              hn'_pos.le
        _ = 4 * σ_base ^ 2 * r ^ 2 / n' := by rw [hsig_eq]; ring
    rw [measureReal_sub_integral_ge_of_measurePreserving_equiv e hmp hSup_meas u]
    have hbd_tail := hbd.measureReal_sub_integral_ge_le μSum hSup_pi_meas hu
    refine hbd_tail.trans (Real.exp_le_exp.mpr ?_)
    have hrew_div :
        -2 * u ^ 2 / (∑ k, c_bd k ^ 2) ≤ -(2 * u ^ 2 / (4 * σ_base ^ 2 * r ^ 2 / n')) := by
      rw [show -2 * u ^ 2 / ∑ k, c_bd k ^ 2 = -(2 * u ^ 2 / ∑ k, c_bd k ^ 2) by ring,
        neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (by positivity) hsum_pos hsum_le
    have hrw : -(2 * u ^ 2 / (4 * σ_base ^ 2 * r ^ 2 / n')) =
        -u ^ 2 * n' / (2 * σ_base ^ 2 * r ^ 2) := by
      field_simp [hσ_pos.ne', hr.ne', hn'_pos.ne']; ring
    have hle_exp : -u ^ 2 * n' / (2 * σ_base ^ 2 * r ^ 2) ≤
        -u ^ 2 * n' / (8 * σ_base ^ 2 * r ^ 2) := by
      rw [show -u ^ 2 * n' / (2 * σ_base ^ 2 * r ^ 2) =
            -(u ^ 2 * n' / (2 * σ_base ^ 2 * r ^ 2)) by ring,
        show -u ^ 2 * n' / (8 * σ_base ^ 2 * r ^ 2) =
            -(u ^ 2 * n' / (8 * σ_base ^ 2 * r ^ 2)) by ring,
        neg_le_neg_iff]
      refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
      nlinarith [sq_nonneg σ_base, sq_nonneg r]
    exact hrew_div.trans (hrw.symm ▸ hle_exp)
  exact ⟨hSup_meas, hSup_bds, hExp_le, hTail⟩

end LocalizedBounds

end Papers.arxiv_2103_11275
