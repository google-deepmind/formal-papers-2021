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

public import Papers.arxiv_2103_11275.Defs

import PaperLib.InformationTheory.KullbackLeibler.ChiSqMoments
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.LogLikelihoodRatio

/-!
# Variational Optimum and Divergence Identities for Relative Predictive Coding

Variational maximization of the Relative Predictive Coding (RPC) population functional, exact
density-ratio recovery, Pearson chi-squared divergence representations, population boundedness, and
comparison identities for baseline contrastive learning objectives (`arXiv:2103.11275v3`).

## Main declarations

- `Papers.arxiv_2103_11275.relativeRatioScalar_bounds`,
  `Papers.arxiv_2103_11275.strictMonoOn_relativeRatioScalar`,
  `Papers.arxiv_2103_11275.inverseRelativeRatioScalar_relativeRatioScalar`,
  `Papers.arxiv_2103_11275.relativeDensityRatio_bounds`,
  `Papers.arxiv_2103_11275.inverseRelativeRatioScalar_relativeDensityRatio`.
- `Papers.arxiv_2103_11275.mem_admissibleCritics_of_bounded`,
  `Papers.arxiv_2103_11275.relativeDensityRatio_mem_admissibleCritics`,
  `Papers.arxiv_2103_11275.rpcPopulationScore_sub_optimal_eq`,
  `Papers.arxiv_2103_11275.isGreatest_rpcPopulationScore_relativeDensityRatio`,
  `Papers.arxiv_2103_11275.jRPC_eq_rpcPopulationScore_relativeDensityRatio`,
  `Papers.arxiv_2103_11275.rpcPopulationScore_eq_jRPC_iff`.
- `Papers.arxiv_2103_11275.chiSqDiv_eq_integral_densityRatio_sq_sub_one`,
  `Papers.arxiv_2103_11275.jRPC_eq_mixture_integral_sq`,
  `Papers.arxiv_2103_11275.jRPC_eq_half_linear_combination`,
  `Papers.arxiv_2103_11275.jRPC_zero_zero_one_eq`,
  `Papers.arxiv_2103_11275.chiSqDiv_eq_two_mul_jRPC_zero_zero_one_sub_one`.
- `Papers.arxiv_2103_11275.rpcPopulationScore_le_bound`,
  `Papers.arxiv_2103_11275.bddAbove_rpcPopulationScore_image`,
  `Papers.arxiv_2103_11275.jRPC_nonneg_and_le`.
- `Papers.arxiv_2103_11275.jWPC_le_jCPC`, `Papers.arxiv_2103_11275.jCPC_le_log`,
  `Papers.arxiv_2103_11275.dvScore_le_toReal_klDiv`,
  `Papers.arxiv_2103_11275.nwjScore_le_toReal_klDiv`,
  `Papers.arxiv_2103_11275.jDV_eq_toReal_klDiv`,
  `Papers.arxiv_2103_11275.jNWJ_eq_toReal_klDiv`,
  `Papers.arxiv_2103_11275.jJS_eq_two_mul_jensenShannonDiv_sub_log_two`.

## Source correspondence

- `sections/2_method.tex` (``, ``, ``,
  ``, ``, ``),
  `sections/3_experiments.tex` (``),
  `sections/proofs/proof_lemma1.tex` (``),
  `sections/proofs/proof_chi_RPC.tex` (``, ``), and
  `sections/proofs/proof_prop1.tex` (``) in `arXiv:2103.11275v3`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2103_11275

open Filter MeasureTheory ProbabilityTheory InformationTheory Real Set
open scoped ENNReal NNReal Topology

/-! ### Scalar Relative Density Ratio and Inverse Recovery Map -/

section RelativeRatioScalar

/-- For `α, β, γ > 0` and `r ≥ 0`, `relativeRatioScalar α β γ r < 1 / β`. -/
theorem relativeRatioScalar_lt_one_div {α β γ r : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (hr : 0 ≤ r) : relativeRatioScalar α β γ r < 1 / β := by
  rw [relativeRatioScalar_def, div_lt_div_iff₀ (by positivity) hβ]; nlinarith

/-- For `α, β, γ > 0` and `r ≥ 0`, `relativeRatioScalar α β γ r ∈ [-α / γ, 1 / β]`. -/
theorem relativeRatioScalar_bounds {α β γ r : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (hr : 0 ≤ r) : -α / γ ≤ relativeRatioScalar α β γ r ∧ relativeRatioScalar α β γ r ≤ 1 / β := by
  refine ⟨?_, (relativeRatioScalar_lt_one_div hα hβ hγ hr).le⟩
  rw [relativeRatioScalar_def, div_le_div_iff₀ hγ (by positivity)]
  nlinarith [mul_nonneg (mul_pos hα hβ).le hr]

/-- For `α, β, γ > 0`, `relativeRatioScalar α β γ` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_relativeRatioScalar {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) :
    StrictMonoOn (relativeRatioScalar α β γ) (Set.Ici 0) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  change 0 ≤ r₁ at hr₁; change 0 ≤ r₂ at hr₂
  rw [relativeRatioScalar_def, relativeRatioScalar_def,
    div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith [mul_pos (sub_pos.mpr hlt) (by positivity : 0 < γ + α * β)]

/-- For `α, β, γ > 0` and `r ≥ 0`, `1 - β * relativeRatioScalar α β γ r ≠ 0` and
`inverseRelativeRatioScalar α β γ` recovers `r` from `relativeRatioScalar α β γ r`. -/
theorem inverseRelativeRatioScalar_relativeRatioScalar {α β γ r : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hγ : 0 < γ) (hr : 0 ≤ r) :
    1 - β * relativeRatioScalar α β γ r ≠ 0 ∧
      inverseRelativeRatioScalar α β γ (relativeRatioScalar α β γ r) = r := by
  have hbu : β * relativeRatioScalar α β γ r < 1 :=
    (lt_div_iff₀' hβ).mp (relativeRatioScalar_lt_one_div hα hβ hγ hr)
  refine ⟨(sub_pos.mpr hbu).ne', ?_⟩
  have hden_ne : β * r + γ ≠ 0 := (by positivity : 0 < β * r + γ).ne'
  have hnum_ne : γ + α * β ≠ 0 := (by positivity : 0 < γ + α * β).ne'
  rw [inverseRelativeRatioScalar_def, relativeRatioScalar_def]
  have h1 : 1 - β * ((r - α) / (β * r + γ)) = (γ + α * β) / (β * r + γ) := by
    field_simp [hden_ne]; ring
  rw [h1]; field_simp [hβ.ne', hden_ne, hnum_ne]; ring

end RelativeRatioScalar

section RelativeDensityRatioPointwise

variable {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]

/-- For `α, β, γ > 0`, `relativeDensityRatio α β γ P_XY z < 1 / β` everywhere on `𝒳 × 𝒴`. -/
theorem relativeDensityRatio_lt_one_div {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (P_XY : Measure (𝒳 × 𝒴)) (z : 𝒳 × 𝒴) : relativeDensityRatio α β γ P_XY z < 1 / β := by
  rw [relativeDensityRatio_apply, ← relativeRatioScalar_def]
  exact relativeRatioScalar_lt_one_div hα hβ hγ (densityRatio_nonneg P_XY z)

/-- For `α, β, γ > 0`, `relativeDensityRatio α β γ P_XY` takes values in `[-α / γ, 1 / β]`. -/
theorem relativeDensityRatio_bounds {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (P_XY : Measure (𝒳 × 𝒴)) (z : 𝒳 × 𝒴) :
    -α / γ ≤ relativeDensityRatio α β γ P_XY z ∧ relativeDensityRatio α β γ P_XY z ≤ 1 / β := by
  rw [relativeDensityRatio_apply, ← relativeRatioScalar_def]
  exact relativeRatioScalar_bounds hα hβ hγ (densityRatio_nonneg P_XY z)

/-- `inverseRelativeRatioScalar α β γ` recovers `densityRatio P_XY` from
`relativeDensityRatio α β γ P_XY` for all `α, β, γ > 0`. -/
theorem inverseRelativeRatioScalar_relativeDensityRatio {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hγ : 0 < γ) (P_XY : Measure (𝒳 × 𝒴)) (z : 𝒳 × 𝒴) :
    inverseRelativeRatioScalar α β γ (relativeDensityRatio α β γ P_XY z) =
      densityRatio P_XY z := by
  rw [relativeDensityRatio_apply, ← relativeRatioScalar_def]
  exact (inverseRelativeRatioScalar_relativeRatioScalar hα hβ hγ (densityRatio_nonneg P_XY z)).2

end RelativeDensityRatioPointwise

/-! ### Admissibility, Quadratic Completion, and Variational Optimum -/

section VariationalOptimum

variable {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]

/-- The zero critic belongs to `admissibleCritics P_XY` for every joint measure `P_XY`. -/
theorem zero_mem_admissibleCritics (P_XY : Measure (𝒳 × 𝒴)) :
    (0 : 𝒳 × 𝒴 → ℝ) ∈ admissibleCritics P_XY := by
  rw [mem_admissibleCritics_iff]; exact ⟨MemLp.zero, MemLp.zero⟩

/-- Under a probability measure `P_XY`, every measurable uniformly bounded critic belongs to
`admissibleCritics P_XY`. -/
theorem mem_admissibleCritics_of_bounded {P_XY : Measure (𝒳 × 𝒴)} [IsProbabilityMeasure P_XY]
    {f : 𝒳 × 𝒴 → ℝ} {B : ℝ} (hf_meas : Measurable f) (hf_bdd : ∀ z, |f z| ≤ B) :
    f ∈ admissibleCritics P_XY := by
  rw [mem_admissibleCritics_iff]
  exact ⟨MemLp.of_bound hf_meas.aestronglyMeasurable B
      (ae_of_all _ fun z ↦ by simpa [Real.norm_eq_abs] using hf_bdd z),
    MemLp.of_bound hf_meas.aestronglyMeasurable B
      (ae_of_all _ fun z ↦ by simpa [Real.norm_eq_abs] using hf_bdd z)⟩

/-- For `α, β, γ > 0` and a probability measure `P_XY`, `relativeDensityRatio α β γ P_XY` belongs to
`admissibleCritics P_XY`. -/
theorem relativeDensityRatio_mem_admissibleCritics {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hγ : 0 < γ) (P_XY : Measure (𝒳 × 𝒴)) [IsProbabilityMeasure P_XY] :
    relativeDensityRatio α β γ P_XY ∈ admissibleCritics P_XY := by
  refine mem_admissibleCritics_of_bounded (measurable_relativeDensityRatio α β γ P_XY)
    (B := max (α / γ) (1 / β)) fun z ↦ ?_
  obtain ⟨hlo, hhi⟩ := relativeDensityRatio_bounds hα hβ hγ P_XY z
  exact abs_le.mpr ⟨((neg_le_neg (le_max_left _ _)).trans_eq (neg_div γ α).symm).trans hlo,
    hhi.trans (le_max_right _ _)⟩

private lemma integrable_scoreIntegrand_of_mem_admissibleCritics (α β γ : ℝ)
    {P_XY : Measure (𝒳 × 𝒴)} [IsProbabilityMeasure P_XY] (hac : P_XY ≪ marginalProd P_XY)
    {g : 𝒳 × 𝒴 → ℝ} (hg : g ∈ admissibleCritics P_XY) :
    Integrable (fun z ↦ (densityRatio P_XY z - α) * g z -
      (1 / 2) * (β * densityRatio P_XY z + γ) * g z ^ 2) (marginalProd P_XY) ∧
    rpcPopulationScore α β γ P_XY g = ∫ z, ((densityRatio P_XY z - α) * g z -
      (1 / 2) * (β * densityRatio P_XY z + γ) * g z ^ 2) ∂marginalProd P_XY := by
  obtain ⟨hg_P, hg_M⟩ := mem_admissibleCritics_iff.mp hg
  have hg_int_M : Integrable g (marginalProd P_XY) := hg_M.integrable one_le_two
  have hg2_int_M : Integrable (fun z ↦ g z ^ 2) (marginalProd P_XY) := hg_M.integrable_sq
  have hrg_int : Integrable (fun z ↦ densityRatio P_XY z * g z) (marginalProd P_XY) := by
    simpa only [densityRatio_apply] using
      (integrable_toReal_rnDeriv_mul_iff hac).mpr (hg_P.integrable one_le_two)
  have hrg2_int : Integrable (fun z ↦ densityRatio P_XY z * g z ^ 2) (marginalProd P_XY) := by
    simpa only [densityRatio_apply] using
      (integrable_toReal_rnDeriv_mul_iff hac).mpr hg_P.integrable_sq
  have h1_eq : (fun z ↦ (densityRatio P_XY z - α) * g z) =
      fun z ↦ densityRatio P_XY z * g z - α * g z := by ext z; ring
  have h2_eq : (fun z ↦ (1 / 2) * (β * densityRatio P_XY z + γ) * g z ^ 2) =
      fun z ↦ (β / 2) * (densityRatio P_XY z * g z ^ 2) + (γ / 2) * g z ^ 2 := by ext z; ring
  have h1 : Integrable (fun z ↦ (densityRatio P_XY z - α) * g z) (marginalProd P_XY) := by
    rw [h1_eq]; exact hrg_int.sub (hg_int_M.const_mul α)
  have h2 : Integrable (fun z ↦ (1 / 2) * (β * densityRatio P_XY z + γ) * g z ^ 2)
      (marginalProd P_XY) := by
    rw [h2_eq]; exact (hrg2_int.const_mul (β / 2)).add (hg2_int_M.const_mul (γ / 2))
  refine ⟨h1.sub h2, ?_⟩
  have hrg_eq : ∫ z, g z ∂P_XY = ∫ z, densityRatio P_XY z * g z ∂marginalProd P_XY := by
    simpa only [densityRatio_apply] using (integral_toReal_rnDeriv_mul hac (f := g)).symm
  have hrg2_eq : ∫ z, g z ^ 2 ∂P_XY = ∫ z, densityRatio P_XY z * g z ^ 2 ∂marginalProd P_XY := by
    simpa only [densityRatio_apply] using
      (integral_toReal_rnDeriv_mul hac (f := fun z ↦ g z ^ 2)).symm
  rw [rpcPopulationScore_def, hrg_eq, hrg2_eq, integral_sub h1 h2, h1_eq, h2_eq,
    integral_sub hrg_int (hg_int_M.const_mul α),
    integral_add (hrg2_int.const_mul (β / 2)) (hg2_int_M.const_mul (γ / 2)),
    integral_const_mul, integral_const_mul, integral_const_mul]
  ring

private lemma quadratic_deficit_pointwise {α β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    (P_XY : Measure (𝒳 × 𝒴)) (f : 𝒳 × 𝒴 → ℝ) (z : 𝒳 × 𝒴) :
    ((densityRatio P_XY z - α) * relativeDensityRatio α β γ P_XY z -
        (1 / 2) * (β * densityRatio P_XY z + γ) * relativeDensityRatio α β γ P_XY z ^ 2) -
      ((densityRatio P_XY z - α) * f z -
        (1 / 2) * (β * densityRatio P_XY z + γ) * f z ^ 2) =
      (1 / 2) * ((f z - relativeDensityRatio α β γ P_XY z) ^ 2 *
        (β * densityRatio P_XY z + γ)) := by
  have hr : 0 ≤ densityRatio P_XY z := densityRatio_nonneg P_XY z
  have hden : β * densityRatio P_XY z + γ ≠ 0 :=
    (by positivity : 0 < β * densityRatio P_XY z + γ).ne'
  have hrel : densityRatio P_XY z - α =
      (β * densityRatio P_XY z + γ) * relativeDensityRatio α β γ P_XY z := by
    rw [relativeDensityRatio_apply]; field_simp [hden]
  rw [hrel]; ring

private lemma integrable_quadratic_deficit {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    {P_XY : Measure (𝒳 × 𝒴)} [IsProbabilityMeasure P_XY] (hac : P_XY ≪ marginalProd P_XY)
    {f : 𝒳 × 𝒴 → ℝ} (hf : f ∈ admissibleCritics P_XY) :
    Integrable (fun z ↦ (f z - relativeDensityRatio α β γ P_XY z) ^ 2 *
      (β * densityRatio P_XY z + γ)) (marginalProd P_XY) := by
  have hf_opt := relativeDensityRatio_mem_admissibleCritics hα hβ hγ P_XY
  have hint_opt := (integrable_scoreIntegrand_of_mem_admissibleCritics α β γ hac hf_opt).1
  have hint_f := (integrable_scoreIntegrand_of_mem_admissibleCritics α β γ hac hf).1
  refine ((hint_opt.sub hint_f).const_mul 2).congr (ae_of_all _ fun z ↦ ?_)
  dsimp only [Pi.sub_apply]; rw [quadratic_deficit_pointwise hβ hγ P_XY f z]; ring

/-- Exact quadratic completion of `rpcPopulationScore`: for `α, β, γ > 0`, `P_XY ≪ P_X ⊗ P_Y`, and
`f ∈ admissibleCritics P_XY`, `rpcPopulationScore α β γ P_XY f` equals the score at
`relativeDensityRatio α β γ P_XY` minus a weighted squared `L²(P_X ⊗ P_Y)` error. -/
theorem rpcPopulationScore_sub_optimal_eq {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    {P_XY : Measure (𝒳 × 𝒴)} [IsProbabilityMeasure P_XY] (hac : P_XY ≪ marginalProd P_XY)
    {f : 𝒳 × 𝒴 → ℝ} (hf : f ∈ admissibleCritics P_XY) :
    rpcPopulationScore α β γ P_XY f =
      rpcPopulationScore α β γ P_XY (relativeDensityRatio α β γ P_XY) -
        (1 / 2) * ∫ z, (f z - relativeDensityRatio α β γ P_XY z) ^ 2 *
          (β * densityRatio P_XY z + γ) ∂marginalProd P_XY := by
  have hf_opt := relativeDensityRatio_mem_admissibleCritics hα hβ hγ P_XY
  obtain ⟨hint_opt, heq_opt⟩ := integrable_scoreIntegrand_of_mem_admissibleCritics α β γ hac hf_opt
  obtain ⟨hint_f, heq_f⟩ := integrable_scoreIntegrand_of_mem_admissibleCritics α β γ hac hf
  have hsub : rpcPopulationScore α β γ P_XY (relativeDensityRatio α β γ P_XY) -
      rpcPopulationScore α β γ P_XY f =
      (1 / 2) * ∫ z, (f z - relativeDensityRatio α β γ P_XY z) ^ 2 *
        (β * densityRatio P_XY z + γ) ∂marginalProd P_XY := by
    rw [heq_opt, heq_f, ← integral_sub hint_opt hint_f, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun z ↦ quadratic_deficit_pointwise hβ hγ P_XY f z)
  linarith

/-- For `α, β, γ > 0` and `P_XY ≪ P_X ⊗ P_Y`, `relativeDensityRatio α β γ P_XY` attains the global
maximum of `rpcPopulationScore α β γ P_XY` over `admissibleCritics P_XY`. -/
theorem isGreatest_rpcPopulationScore_relativeDensityRatio {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hγ : 0 < γ) {P_XY : Measure (𝒳 × 𝒴)} [IsProbabilityMeasure P_XY]
    (hac : P_XY ≪ marginalProd P_XY) :
    IsGreatest (rpcPopulationScore α β γ P_XY '' admissibleCritics P_XY)
      (rpcPopulationScore α β γ P_XY (relativeDensityRatio α β γ P_XY)) := by
  refine ⟨⟨_, relativeDensityRatio_mem_admissibleCritics hα hβ hγ P_XY, rfl⟩, ?_⟩
  rintro _ ⟨f, hf, rfl⟩
  rw [rpcPopulationScore_sub_optimal_eq hα hβ hγ hac hf]
  have hnn : 0 ≤ ∫ z, (f z - relativeDensityRatio α β γ P_XY z) ^ 2 *
      (β * densityRatio P_XY z + γ) ∂marginalProd P_XY :=
    integral_nonneg fun z ↦ mul_nonneg (sq_nonneg _)
      (by have := densityRatio_nonneg P_XY z; positivity)
  linarith

/-- For `α, β, γ > 0` and `P_XY ≪ P_X ⊗ P_Y`, `jRPC α β γ P_XY` equals `rpcPopulationScore`
evaluated at `relativeDensityRatio α β γ P_XY`. -/
theorem jRPC_eq_rpcPopulationScore_relativeDensityRatio {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hγ : 0 < γ) {P_XY : Measure (𝒳 × 𝒴)} [IsProbabilityMeasure P_XY]
    (hac : P_XY ≪ marginalProd P_XY) :
    jRPC α β γ P_XY = rpcPopulationScore α β γ P_XY (relativeDensityRatio α β γ P_XY) := by
  rw [jRPC_def]; exact (isGreatest_rpcPopulationScore_relativeDensityRatio hα hβ hγ hac).csSup_eq

/-- Almost-everywhere uniqueness of the optimal RPC critic: for `α, β, γ > 0`, `P_XY ≪ P_X ⊗ P_Y`,
and `f ∈ admissibleCritics P_XY`, `rpcPopulationScore α β γ P_XY f = jRPC α β γ P_XY` holds if and
only if `f =ᵐ[marginalProd P_XY] relativeDensityRatio α β γ P_XY`. -/
theorem rpcPopulationScore_eq_jRPC_iff {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    {P_XY : Measure (𝒳 × 𝒴)} [IsProbabilityMeasure P_XY] (hac : P_XY ≪ marginalProd P_XY)
    {f : 𝒳 × 𝒴 → ℝ} (hf : f ∈ admissibleCritics P_XY) :
    rpcPopulationScore α β γ P_XY f = jRPC α β γ P_XY ↔
      f =ᵐ[marginalProd P_XY] relativeDensityRatio α β γ P_XY := by
  rw [jRPC_eq_rpcPopulationScore_relativeDensityRatio hα hβ hγ hac]
  refine ⟨fun heq ↦ ?_, fun hae ↦ ?_⟩
  · have hquad := rpcPopulationScore_sub_optimal_eq hα hβ hγ hac hf
    have hae_zero := (integral_eq_zero_iff_of_nonneg_ae
      (ae_of_all _ fun z ↦ mul_nonneg (sq_nonneg _)
        (by have := densityRatio_nonneg P_XY z; positivity))
      (integrable_quadratic_deficit hα hβ hγ hac hf)).mp (by linarith)
    filter_upwards [hae_zero] with z hz
    have hden_ne : β * densityRatio P_XY z + γ ≠ 0 := by
      have := densityRatio_nonneg P_XY z; positivity
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hz).resolve_right hden_ne))
  · have hae_P : f =ᵐ[P_XY] relativeDensityRatio α β γ P_XY := hac.ae_eq hae
    have hae_sq_M : (fun z ↦ f z ^ 2) =ᵐ[marginalProd P_XY]
        fun z ↦ relativeDensityRatio α β γ P_XY z ^ 2 := hae.mono fun _ hz ↦ by dsimp only; rw [hz]
    have hae_sq_P : (fun z ↦ f z ^ 2) =ᵐ[P_XY]
        fun z ↦ relativeDensityRatio α β γ P_XY z ^ 2 :=
      hae_P.mono fun _ hz ↦ by dsimp only; rw [hz]
    rw [rpcPopulationScore_def, rpcPopulationScore_def, integral_congr_ae hae_P,
      integral_congr_ae hae, integral_congr_ae hae_sq_P, integral_congr_ae hae_sq_M]

end VariationalOptimum

/-! ### Chi-Square Divergence and Mixture-Measure Representations -/

section ChiSquareAndMixture

variable {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]

/-- When `chiSqDiv P_XY (marginalProd P_XY)` is finite under a probability measure `P_XY`, its real
value equals `𝔼_{P_X ⊗ P_Y}[r(x, y)²] - 1`. -/
theorem chiSqDiv_eq_integral_densityRatio_sq_sub_one {P_XY : Measure (𝒳 × 𝒴)}
    [IsProbabilityMeasure P_XY] (hχ : chiSqDiv P_XY (marginalProd P_XY) ≠ ∞) :
    (chiSqDiv P_XY (marginalProd P_XY)).toReal =
      (∫ z, densityRatio P_XY z ^ 2 ∂marginalProd P_XY) - 1 := by
  have h := InformationTheory.integral_sq_rnDeriv_eq_toReal_chiSqDiv_add_one hχ
  simp only [← densityRatio_apply] at h; linarith

private lemma linear_optimal_eq_two_mul_quadratic {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hγ : 0 < γ) {P_XY : Measure (𝒳 × 𝒴)} [IsProbabilityMeasure P_XY]
    (hac : P_XY ≪ marginalProd P_XY) :
    (∫ z, relativeDensityRatio α β γ P_XY z ∂P_XY) -
        α * (∫ z, relativeDensityRatio α β γ P_XY z ∂marginalProd P_XY) =
      β * (∫ z, relativeDensityRatio α β γ P_XY z ^ 2 ∂P_XY) +
        γ * (∫ z, relativeDensityRatio α β γ P_XY z ^ 2 ∂marginalProd P_XY) := by
  set f_opt := relativeDensityRatio α β γ P_XY
  have hf_mem := relativeDensityRatio_mem_admissibleCritics hα hβ hγ P_XY
  obtain ⟨hfP, hfM⟩ := mem_admissibleCritics_iff.mp hf_mem
  obtain ⟨_, hscore⟩ := integrable_scoreIntegrand_of_mem_admissibleCritics α β γ hac hf_mem
  have hrf2_int : Integrable (fun z ↦ densityRatio P_XY z * f_opt z ^ 2) (marginalProd P_XY) := by
    simpa only [densityRatio_apply] using
      (integrable_toReal_rnDeriv_mul_iff hac).mpr hfP.integrable_sq
  have hquad_eq : ∫ z, ((densityRatio P_XY z - α) * f_opt z -
        (1 / 2) * (β * densityRatio P_XY z + γ) * f_opt z ^ 2) ∂marginalProd P_XY =
      (β / 2) * (∫ z, f_opt z ^ 2 ∂P_XY) +
        (γ / 2) * (∫ z, f_opt z ^ 2 ∂marginalProd P_XY) := by
    have hpt : (fun z ↦ (densityRatio P_XY z - α) * f_opt z -
          (1 / 2) * (β * densityRatio P_XY z + γ) * f_opt z ^ 2) =
        fun z ↦ (β / 2) * (densityRatio P_XY z * f_opt z ^ 2) + (γ / 2) * f_opt z ^ 2 := by
      ext z
      have hr : 0 ≤ densityRatio P_XY z := densityRatio_nonneg P_XY z
      have hden : β * densityRatio P_XY z + γ ≠ 0 :=
        (by positivity : 0 < β * densityRatio P_XY z + γ).ne'
      have hrel : densityRatio P_XY z - α = (β * densityRatio P_XY z + γ) * f_opt z := by
        dsimp only [f_opt]; rw [relativeDensityRatio_apply]; field_simp [hden]
      rw [hrel]; ring
    have hrf2_eq : ∫ z, densityRatio P_XY z * f_opt z ^ 2 ∂marginalProd P_XY =
        ∫ z, f_opt z ^ 2 ∂P_XY := by
      simpa only [densityRatio_apply] using
        integral_toReal_rnDeriv_mul hac (f := fun z ↦ f_opt z ^ 2)
    rw [hpt, integral_add (hrf2_int.const_mul (β / 2)) (hfM.integrable_sq.const_mul (γ / 2)),
      integral_const_mul, integral_const_mul, hrf2_eq]
  rw [rpcPopulationScore_def, hquad_eq] at hscore; linarith

/-- Mixture-measure representation of `jRPC`: for `α, β, γ > 0` and `P_XY ≪ P_X ⊗ P_Y`,
`jRPC α β γ P_XY` equals `((β + γ) / 2) * ∫ z, relativeDensityRatio α β γ P_XY z ^ 2 ∂P'` where
`P' = rpcMixture β γ P_XY`. -/
theorem jRPC_eq_mixture_integral_sq {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    {P_XY : Measure (𝒳 × 𝒴)} [IsProbabilityMeasure P_XY] (hac : P_XY ≪ marginalProd P_XY) :
    jRPC α β γ P_XY =
      ((β + γ) / 2) * ∫ z, relativeDensityRatio α β γ P_XY z ^ 2 ∂rpcMixture β γ P_XY := by
  obtain ⟨hfP, hfM⟩ := mem_admissibleCritics_iff.mp
    (relativeDensityRatio_mem_admissibleCritics hα hβ hγ P_XY)
  have hlin := linear_optimal_eq_two_mul_quadratic hα hβ hγ hac
  rw [jRPC_eq_rpcPopulationScore_relativeDensityRatio hα hβ hγ hac, rpcPopulationScore_def,
    rpcMixture_def,
    integral_add_measure (hfP.integrable_sq.smul_measure ENNReal.ofReal_ne_top)
      (hfM.integrable_sq.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ β / (β + γ)),
    ENNReal.toReal_ofReal (by positivity : 0 ≤ γ / (β + γ))]
  have hbg_ne : β + γ ≠ 0 := (by positivity : 0 < β + γ).ne'
  have hrhs : ((β + γ) / 2) *
      (β / (β + γ) * (∫ z, relativeDensityRatio α β γ P_XY z ^ 2 ∂P_XY) +
        γ / (β + γ) * ∫ z, relativeDensityRatio α β γ P_XY z ^ 2 ∂marginalProd P_XY) =
      (β / 2) * (∫ z, relativeDensityRatio α β γ P_XY z ^ 2 ∂P_XY) +
        (γ / 2) * ∫ z, relativeDensityRatio α β γ P_XY z ^ 2 ∂marginalProd P_XY := by
    field_simp [hbg_ne]
  rw [hrhs]; linarith

/-- Linear-expectation representation of `jRPC`: for `α, β, γ > 0` and `P_XY ≪ P_X ⊗ P_Y`,
`jRPC α β γ P_XY = (1 / 2) 𝔼_{P_XY}[r_{α,β,γ}] - (α / 2) 𝔼_{P_X ⊗ P_Y}[r_{α,β,γ}]`. -/
theorem jRPC_eq_half_linear_combination {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    {P_XY : Measure (𝒳 × 𝒴)} [IsProbabilityMeasure P_XY] (hac : P_XY ≪ marginalProd P_XY) :
    jRPC α β γ P_XY =
      (1 / 2) * (∫ z, relativeDensityRatio α β γ P_XY z ∂P_XY) -
        (α / 2) * (∫ z, relativeDensityRatio α β γ P_XY z ∂marginalProd P_XY) := by
  have hlin := linear_optimal_eq_two_mul_quadratic hα hβ hγ hac
  rw [jRPC_eq_rpcPopulationScore_relativeDensityRatio hα hβ hγ hac, rpcPopulationScore_def]
  linarith

private lemma rpcPopulationScore_zero_zero_one_eq {P_XY : Measure (𝒳 × 𝒴)}
    [IsProbabilityMeasure P_XY] (hχ : chiSqDiv P_XY (marginalProd P_XY) ≠ ∞)
    {f : 𝒳 × 𝒴 → ℝ} (hf : f ∈ admissibleCritics P_XY) :
    rpcPopulationScore 0 0 1 P_XY f =
      (1 / 2) * (∫ z, densityRatio P_XY z ^ 2 ∂marginalProd P_XY) -
        (1 / 2) * ∫ z, (f z - densityRatio P_XY z) ^ 2 ∂marginalProd P_XY := by
  obtain ⟨_, hfM⟩ := mem_admissibleCritics_iff.mp hf
  have hrM : MemLp (densityRatio P_XY) 2 (marginalProd P_XY) := by
    rw [densityRatio_def]; exact InformationTheory.memLp_two_rnDeriv_of_chiSqDiv_ne_top hχ
  have hrf_int : Integrable (fun z ↦ densityRatio P_XY z * f z) (marginalProd P_XY) :=
    hrM.integrable_mul hfM
  have hP_eq : ∫ z, f z ∂P_XY = ∫ z, densityRatio P_XY z * f z ∂marginalProd P_XY := by
    simpa only [densityRatio_apply] using
      InformationTheory.integral_eq_integral_toReal_rnDeriv_mul_of_chiSqDiv_ne_top (f := f) hχ
  rw [rpcPopulationScore_def, hP_eq]
  simp only [zero_mul, zero_div, sub_zero]
  have hdiff_int : Integrable (fun z ↦ (1 / 2) * (f z - densityRatio P_XY z) ^ 2)
      (marginalProd P_XY) := (hfM.sub hrM).integrable_sq.const_mul (1 / 2)
  rw [← integral_const_mul, ← integral_sub hrf_int (hfM.integrable_sq.const_mul (1 / 2)),
    ← integral_const_mul, ← integral_const_mul,
    ← integral_sub (hrM.integrable_sq.const_mul (1 / 2)) hdiff_int]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)

/-- Specialization of `jRPC` at `(α, β, γ) = (0, 0, 1)` under finite Pearson chi-squared
divergence: `jRPC 0 0 1 P_XY = (1 / 2) * ∫ z, densityRatio P_XY z ^ 2 ∂marginalProd P_XY`. -/
theorem jRPC_zero_zero_one_eq {P_XY : Measure (𝒳 × 𝒴)} [IsProbabilityMeasure P_XY]
    (hχ : chiSqDiv P_XY (marginalProd P_XY) ≠ ∞) :
    jRPC 0 0 1 P_XY = (1 / 2) * ∫ z, densityRatio P_XY z ^ 2 ∂marginalProd P_XY := by
  set S := rpcPopulationScore 0 0 1 P_XY '' admissibleCritics P_XY
  set V := (1 / 2) * ∫ z, densityRatio P_XY z ^ 2 ∂marginalProd P_XY
  have h_ub : ∀ y ∈ S, y ≤ V := by
    rintro _ ⟨f, hf, rfl⟩
    rw [rpcPopulationScore_zero_zero_one_eq hχ hf]
    have hnn : 0 ≤ ∫ z, (f z - densityRatio P_XY z) ^ 2 ∂marginalProd P_XY :=
      integral_nonneg fun _ ↦ sq_nonneg _
    dsimp only [V]; linarith
  have hbdd : BddAbove S := ⟨V, h_ub⟩
  rw [jRPC_def]
  refine le_antisymm (csSup_le ⟨_, 0, zero_mem_admissibleCritics P_XY, rfl⟩ h_ub) ?_
  let f_trunc : ℕ → 𝒳 × 𝒴 → ℝ := fun n z ↦ min (n : ℝ) (densityRatio P_XY z)
  have hf_mem (n : ℕ) : f_trunc n ∈ admissibleCritics P_XY := by
    refine mem_admissibleCritics_of_bounded (B := (n : ℝ))
      (measurable_const.min (measurable_densityRatio P_XY)) fun z ↦ ?_
    rw [abs_of_nonneg (le_min (Nat.cast_nonneg n) (densityRatio_nonneg P_XY z))]
    exact min_le_left _ _
  have hr2_int : Integrable (fun z ↦ densityRatio P_XY z ^ 2) (marginalProd P_XY) := by
    have hrM : MemLp (densityRatio P_XY) 2 (marginalProd P_XY) := by
      rw [densityRatio_def]; exact InformationTheory.memLp_two_rnDeriv_of_chiSqDiv_ne_top hχ
    exact hrM.integrable_sq
  have h_err : Tendsto
      (fun n : ℕ ↦ ∫ z, (f_trunc n z - densityRatio P_XY z) ^ 2 ∂marginalProd P_XY)
      atTop (nhds 0) := by
    simpa only [integral_zero] using
      tendsto_integral_of_dominated_convergence
        (F := fun n z ↦ (f_trunc n z - densityRatio P_XY z) ^ 2) (f := fun _ ↦ (0 : ℝ))
        (fun z ↦ densityRatio P_XY z ^ 2)
        (fun n ↦ (((measurable_const.min (measurable_densityRatio P_XY)).sub
          (measurable_densityRatio P_XY)).pow_const 2).aestronglyMeasurable)
        hr2_int
        (fun n ↦ ae_of_all _ fun z ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          have h0 : 0 ≤ f_trunc n z := le_min (Nat.cast_nonneg n) (densityRatio_nonneg P_XY z)
          have hle : f_trunc n z ≤ densityRatio P_XY z := min_le_right _ _
          nlinarith)
        (ae_of_all _ fun z ↦ tendsto_atTop_of_eventually_const (i₀ := ⌈densityRatio P_XY z⌉₊)
          fun n hn ↦ by
            have hle : densityRatio P_XY z ≤ (n : ℝ) :=
              (Nat.le_ceil _).trans (by exact_mod_cast hn)
            dsimp only [f_trunc]; rw [min_eq_right hle, sub_self, zero_pow two_ne_zero])
  have h_score : Tendsto (fun n : ℕ ↦ rpcPopulationScore 0 0 1 P_XY (f_trunc n))
      atTop (nhds V) := by
    have hcongr : (fun n : ℕ ↦ rpcPopulationScore 0 0 1 P_XY (f_trunc n)) =
        fun n ↦ V - (1 / 2) * ∫ z, (f_trunc n z - densityRatio P_XY z) ^ 2 ∂marginalProd P_XY :=
      funext fun n ↦ rpcPopulationScore_zero_zero_one_eq hχ (hf_mem n)
    rw [hcongr]
    simpa only [mul_zero, sub_zero] using
      (tendsto_const_nhds (x := V)).sub (h_err.const_mul (1 / 2))
  exact le_of_tendsto' h_score fun n ↦ le_csSup hbdd ⟨f_trunc n, hf_mem n, rfl⟩

/-- Exact recovery of Pearson chi-squared divergence from `jRPC` at `(α, β, γ) = (0, 0, 1)`: under
a probability measure `P_XY` with `chiSqDiv P_XY (marginalProd P_XY) ≠ ∞`,
`(chiSqDiv P_XY (marginalProd P_XY)).toReal = 2 * jRPC 0 0 1 P_XY - 1`. -/
theorem chiSqDiv_eq_two_mul_jRPC_zero_zero_one_sub_one {P_XY : Measure (𝒳 × 𝒴)}
    [IsProbabilityMeasure P_XY] (hχ : chiSqDiv P_XY (marginalProd P_XY) ≠ ∞) :
    (chiSqDiv P_XY (marginalProd P_XY)).toReal = 2 * jRPC 0 0 1 P_XY - 1 := by
  rw [chiSqDiv_eq_integral_densityRatio_sq_sub_one hχ, jRPC_zero_zero_one_eq hχ]; ring

end ChiSquareAndMixture

/-! ### Boundedness of the Population RPC Objective -/

section Boundedness

variable {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]

/-- Pointwise quadratic upper bound on `rpcPopulationScore`: for `β > 0`, `γ > 0`, any `α : ℝ`,
and any `f ∈ admissibleCritics P_XY` under a probability measure `P_XY`,
`rpcPopulationScore α β γ P_XY f ≤ 1 / (2 * β) + α ^ 2 / (2 * γ)`. -/
theorem rpcPopulationScore_le_bound {α β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    {P_XY : Measure (𝒳 × 𝒴)} [IsProbabilityMeasure P_XY] {f : 𝒳 × 𝒴 → ℝ}
    (hf : f ∈ admissibleCritics P_XY) :
    rpcPopulationScore α β γ P_XY f ≤ 1 / (2 * β) + α ^ 2 / (2 * γ) := by
  obtain ⟨hfP, hfM⟩ := mem_admissibleCritics_iff.mp hf
  have hint_P : Integrable f P_XY := hfP.integrable one_le_two
  have hint_M : Integrable f (marginalProd P_XY) := hfM.integrable one_le_two
  have hbound_P : (∫ z, f z ∂P_XY) - (β / 2) * (∫ z, f z ^ 2 ∂P_XY) ≤ 1 / (2 * β) := by
    rw [← integral_const_mul, ← integral_sub hint_P (hfP.integrable_sq.const_mul (β / 2))]
    refine (integral_mono (hint_P.sub (hfP.integrable_sq.const_mul (β / 2)))
      (integrable_const (1 / (2 * β))) fun z ↦ ?_).trans_eq (by simp)
    dsimp only [Pi.sub_apply]
    have hsq : 0 ≤ (β * f z - 1) ^ 2 / (2 * β) := div_nonneg (sq_nonneg _) (by positivity)
    have hid : 1 / (2 * β) - (f z - (β / 2) * f z ^ 2) = (β * f z - 1) ^ 2 / (2 * β) := by
      field_simp [hβ.ne']; ring
    linarith
  have hbound_M : -α * (∫ z, f z ∂marginalProd P_XY) -
      (γ / 2) * (∫ z, f z ^ 2 ∂marginalProd P_XY) ≤ α ^ 2 / (2 * γ) := by
    rw [show -α * (∫ z, f z ∂marginalProd P_XY) = ∫ z, (-α) * f z ∂marginalProd P_XY from
        (integral_const_mul (-α) f).symm,
      ← integral_const_mul (γ / 2),
      ← integral_sub (hint_M.const_mul (-α)) (hfM.integrable_sq.const_mul (γ / 2))]
    refine (integral_mono ((hint_M.const_mul (-α)).sub (hfM.integrable_sq.const_mul (γ / 2)))
      (integrable_const (α ^ 2 / (2 * γ))) fun z ↦ ?_).trans_eq (by simp)
    dsimp only [Pi.sub_apply]
    have hsq : 0 ≤ (γ * f z + α) ^ 2 / (2 * γ) := div_nonneg (sq_nonneg _) (by positivity)
    have hid : α ^ 2 / (2 * γ) - (-α * f z - (γ / 2) * f z ^ 2) =
        (γ * f z + α) ^ 2 / (2 * γ) := by field_simp [hγ.ne']; ring
    linarith
  rw [rpcPopulationScore_def]; linarith

/-- For `β > 0`, `γ > 0`, and any `α : ℝ`, the image of `admissibleCritics P_XY` under
`rpcPopulationScore α β γ P_XY` is bounded above. -/
theorem bddAbove_rpcPopulationScore_image (α : ℝ) {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    (P_XY : Measure (𝒳 × 𝒴)) [IsProbabilityMeasure P_XY] :
    BddAbove (rpcPopulationScore α β γ P_XY '' admissibleCritics P_XY) :=
  ⟨1 / (2 * β) + α ^ 2 / (2 * γ),
    by rintro _ ⟨f, hf, rfl⟩; exact rpcPopulationScore_le_bound hβ hγ hf⟩

/-- For `β > 0`, `γ > 0`, and any `α : ℝ`, the population RPC objective satisfies
`0 ≤ jRPC α β γ P_XY ≤ 1 / (2 * β) + α ^ 2 / (2 * γ)` under any probability measure `P_XY`. -/
theorem jRPC_nonneg_and_le (α : ℝ) {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    (P_XY : Measure (𝒳 × 𝒴)) [IsProbabilityMeasure P_XY] :
    0 ≤ jRPC α β γ P_XY ∧ jRPC α β γ P_XY ≤ 1 / (2 * β) + α ^ 2 / (2 * γ) := by
  rw [jRPC_def]
  have h0_mem : (0 : ℝ) ∈ rpcPopulationScore α β γ P_XY '' admissibleCritics P_XY :=
    ⟨0, zero_mem_admissibleCritics P_XY, rpcPopulationScore_zero α β γ P_XY⟩
  refine ⟨le_csSup (bddAbove_rpcPopulationScore_image α hβ hγ P_XY) h0_mem,
    csSup_le ⟨0, h0_mem⟩ ?_⟩
  rintro _ ⟨f, hf, rfl⟩; exact rpcPopulationScore_le_bound hβ hγ hf

/-- Positive-pair expectation bound on `relativeDensityRatio`: for `α, β, γ > 0` and a probability
measure `P_XY`, `(1 / 2) * ∫ z, relativeDensityRatio α β γ P_XY z ∂P_XY ≤ 1 / (2 * β)`. -/
theorem half_integral_relativeDensityRatio_le {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (P_XY : Measure (𝒳 × 𝒴)) [IsProbabilityMeasure P_XY] :
    (1 / 2) * (∫ z, relativeDensityRatio α β γ P_XY z ∂P_XY) ≤ 1 / (2 * β) := by
  have hint := ((mem_admissibleCritics_iff.mp
    (relativeDensityRatio_mem_admissibleCritics hα hβ hγ P_XY)).1).integrable one_le_two
  have hle : ∫ z, relativeDensityRatio α β γ P_XY z ∂P_XY ≤ 1 / β :=
    (integral_mono hint (integrable_const (1 / β)) fun z ↦
      (relativeDensityRatio_bounds hα hβ hγ P_XY z).2).trans_eq (by simp)
  exact (mul_le_mul_of_nonneg_left hle (by norm_num)).trans_eq (by ring)

/-- Negative-pair expectation bound on `relativeDensityRatio`: for `α, β, γ > 0` and a probability
measure `P_XY`, `-(α / 2) * ∫ z, relativeDensityRatio α β γ P_XY z ∂marginalProd P_XY ≤
α ^ 2 / (2 * γ)`. -/
theorem neg_half_alpha_integral_relativeDensityRatio_le {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hγ : 0 < γ) (P_XY : Measure (𝒳 × 𝒴)) [IsProbabilityMeasure P_XY] :
    -(α / 2) * (∫ z, relativeDensityRatio α β γ P_XY z ∂marginalProd P_XY) ≤
      α ^ 2 / (2 * γ) := by
  have hint := ((mem_admissibleCritics_iff.mp
    (relativeDensityRatio_mem_admissibleCritics hα hβ hγ P_XY)).2).integrable one_le_two
  have hge : -α / γ ≤ ∫ z, relativeDensityRatio α β γ P_XY z ∂marginalProd P_XY :=
    (by simp : -α / γ = ∫ _ : 𝒳 × 𝒴, (-α / γ) ∂marginalProd P_XY).trans_le
      (integral_mono (integrable_const (-α / γ)) hint fun z ↦
        (relativeDensityRatio_bounds hα hβ hγ P_XY z).1)
  exact (mul_le_mul_of_nonpos_left hge (by linarith)).trans_eq (by ring)

end Boundedness

/-! ### Baseline Contrastive Objectives and Variational Divergence Identities -/

section BaselineObjectives

/-- Pointwise InfoNCE upper bound: `cpcIntegrand f b ≤ Real.log (k + 1)`. -/
theorem cpcIntegrand_le_log {𝒳 𝒴 : Type*} {k : ℕ} (f : 𝒳 × 𝒴 → ℝ)
    (b : (𝒳 × 𝒴) × (Fin k → 𝒴)) : cpcIntegrand f b ≤ Real.log (k + 1) := by
  rw [cpcIntegrand_def]
  set e₁ := Real.exp (f b.1)
  set S := e₁ + ∑ j : Fin k, Real.exp (f (b.1.1, b.2 j))
  have he₁ : 0 < e₁ := Real.exp_pos _
  have hsum : 0 ≤ ∑ j : Fin k, Real.exp (f (b.1.1, b.2 j)) :=
    Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le
  have hS : 0 < S := add_pos_of_pos_of_nonneg he₁ hsum
  have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
  have hden : 0 < ((k + 1 : ℕ) : ℝ)⁻¹ * S := mul_pos (inv_pos.mpr hk_pos) hS
  calc Real.log (e₁ / (((k + 1 : ℕ) : ℝ)⁻¹ * S))
      ≤ Real.log ((k + 1 : ℕ) : ℝ) := by
        refine Real.log_le_log (div_pos he₁ hden) ?_
        rw [div_le_iff₀ hden, ← mul_assoc, mul_inv_cancel₀ hk_pos.ne', one_mul]
        linarith
    _ = Real.log (k + 1) := by rw [Nat.cast_add, Nat.cast_one]

private lemma cpcIntegrand_zero {𝒳 𝒴 : Type*} {k : ℕ} (b : (𝒳 × 𝒴) × (Fin k → 𝒴)) :
    cpcIntegrand (0 : 𝒳 × 𝒴 → ℝ) b = 0 := by
  rw [cpcIntegrand_def]
  simp only [Pi.zero_apply, Real.exp_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one]
  rw [add_comm (1 : ℝ) (k : ℝ), inv_mul_cancel₀ (by positivity), div_one, Real.log_one]

variable {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]

/-- When `P_XY` is a probability measure, `cpcBatchMeasure P_XY k` is a probability measure. -/
instance instIsProbabilityMeasureCpcBatchMeasure (P_XY : Measure (𝒳 × 𝒴))
    [IsProbabilityMeasure P_XY] (k : ℕ) : IsProbabilityMeasure (cpcBatchMeasure P_XY k) := by
  rw [cpcBatchMeasure_def]; infer_instance

private lemma cpcScore_zero (P_XY : Measure (𝒳 × 𝒴)) (k : ℕ) : cpcScore P_XY k 0 = 0 := by
  rw [cpcScore_def]; simp [cpcIntegrand_zero]

private lemma bddAbove_cpcScore_image (P_XY : Measure (𝒳 × 𝒴)) [IsProbabilityMeasure P_XY]
    (k : ℕ) : BddAbove (cpcScore P_XY k ''
      {f | Integrable (cpcIntegrand (k := k) f) (cpcBatchMeasure P_XY k)}) := by
  refine ⟨Real.log (k + 1), ?_⟩
  rintro _ ⟨f, hf, rfl⟩; rw [cpcScore_def]
  exact (integral_mono hf (integrable_const _) (cpcIntegrand_le_log f)).trans_eq (by simp)

/-- Under a probability measure `P_XY`, `0 ≤ jCPC P_XY k ≤ Real.log (k + 1)`. -/
theorem jCPC_le_log (P_XY : Measure (𝒳 × 𝒴)) [IsProbabilityMeasure P_XY] (k : ℕ) :
    0 ≤ jCPC P_XY k ∧ jCPC P_XY k ≤ Real.log (k + 1) := by
  rw [jCPC_def]
  have h0_int : Integrable (cpcIntegrand (k := k) (0 : 𝒳 × 𝒴 → ℝ)) (cpcBatchMeasure P_XY k) :=
    (integrable_zero _ _ (cpcBatchMeasure P_XY k)).congr
      (ae_of_all _ fun b ↦ (cpcIntegrand_zero b).symm)
  have h0_mem : (0 : ℝ) ∈ cpcScore P_XY k ''
      {f | Integrable (cpcIntegrand (k := k) f) (cpcBatchMeasure P_XY k)} :=
    ⟨0, h0_int, cpcScore_zero P_XY k⟩
  refine ⟨le_csSup (bddAbove_cpcScore_image P_XY k) h0_mem, csSup_le ⟨0, h0_mem⟩ ?_⟩
  rintro _ ⟨f, hf, rfl⟩; rw [cpcScore_def]
  exact (integral_mono hf (integrable_const _) (cpcIntegrand_le_log f)).trans_eq (by simp)

/-- Restricting critics to `1`-Lipschitz functions yields `jWPC P_XY k ≤ jCPC P_XY k`. -/
theorem jWPC_le_jCPC {𝒳' 𝒴' : Type*} [PseudoMetricSpace 𝒳'] [PseudoMetricSpace 𝒴']
    [MeasurableSpace 𝒳'] [MeasurableSpace 𝒴'] (P_XY : Measure (𝒳' × 𝒴'))
    [IsProbabilityMeasure P_XY] (k : ℕ) : jWPC P_XY k ≤ jCPC P_XY k := by
  rw [jWPC_def, jCPC_def]
  have h0_int : Integrable (cpcIntegrand (k := k) (0 : 𝒳' × 𝒴' → ℝ)) (cpcBatchMeasure P_XY k) :=
    (integrable_zero _ _ (cpcBatchMeasure P_XY k)).congr
      (ae_of_all _ fun b ↦ (cpcIntegrand_zero b).symm)
  have h0_lip : LipschitzWith 1 (0 : 𝒳' × 𝒴' → ℝ) :=
    (LipschitzWith.const (0 : ℝ)).weaken zero_le_one
  exact csSup_le_csSup (bddAbove_cpcScore_image P_XY k)
    ⟨0, 0, ⟨h0_lip, h0_int⟩, cpcScore_zero P_XY k⟩ (Set.image_mono fun _ hf ↦ hf.2)

private lemma integrable_exp_of_sub_one {μ : Measure (𝒳 × 𝒴)} {f : 𝒳 × 𝒴 → ℝ}
    (hf : Integrable (fun z ↦ Real.exp (f z - 1)) μ) : Integrable (fun z ↦ Real.exp (f z)) μ := by
  have heq : (fun z ↦ Real.exp (f z)) = fun z ↦ Real.exp 1 * Real.exp (f z - 1) := by
    ext z; rw [← Real.exp_add]; ring_nf
  rw [heq]; exact hf.const_mul (Real.exp 1)

/-- Donsker-Varadhan variational lower bound: when `klDiv P_XY (marginalProd P_XY) ≠ ∞`, every
critic `f` integrable under `P_XY` with `exp ∘ f` integrable under `marginalProd P_XY` satisfies
`dvScore P_XY f ≤ (klDiv P_XY (marginalProd P_XY)).toReal`. -/
theorem dvScore_le_toReal_klDiv {P_XY : Measure (𝒳 × 𝒴)} [IsProbabilityMeasure P_XY]
    (hkl : klDiv P_XY (marginalProd P_XY) ≠ ∞) {f : 𝒳 × 𝒴 → ℝ} (hf_P : Integrable f P_XY)
    (hf_exp : Integrable (fun z ↦ Real.exp (f z)) (marginalProd P_XY)) :
    dvScore P_XY f ≤ (klDiv P_XY (marginalProd P_XY)).toReal := by
  obtain ⟨hac, hllr⟩ := klDiv_ne_top_iff.mp hkl
  set ν := marginalProd P_XY
  have hprob_tilt : IsProbabilityMeasure (ν.tilted f) := isProbabilityMeasure_tilted hf_exp
  have hac_tilt : P_XY ≪ ν.tilted f := hac.trans (absolutelyContinuous_tilted hf_exp)
  have hnonneg := integral_llr_add_sub_measure_univ_nonneg hac_tilt
    (integrable_llr_tilted_right hac hf_P hllr hf_exp)
  simp only [probReal_univ, add_sub_cancel_right] at hnonneg
  rw [integral_llr_tilted_right hac hf_P hf_exp hllr] at hnonneg
  rw [dvScore_def, toReal_klDiv_of_measure_eq hac (by simp)]; linarith

/-- Critic comparison `nwjScore P_XY f ≤ dvScore P_XY f` whenever `z ↦ exp (f z - 1)` is integrable
under `marginalProd P_XY`. -/
theorem nwjScore_le_dvScore {P_XY : Measure (𝒳 × 𝒴)} [IsProbabilityMeasure P_XY]
    {f : 𝒳 × 𝒴 → ℝ} (hf_exp : Integrable (fun z ↦ Real.exp (f z - 1)) (marginalProd P_XY)) :
    nwjScore P_XY f ≤ dvScore P_XY f := by
  have hf_exp' := integrable_exp_of_sub_one hf_exp
  set Z := ∫ z, Real.exp (f z) ∂marginalProd P_XY
  have hZ_pos : 0 < Z := integral_exp_pos hf_exp'
  have hsub_eq : ∫ z, Real.exp (f z - 1) ∂marginalProd P_XY = Real.exp (-1) * Z := by
    have hcongr : (fun z ↦ Real.exp (f z - 1)) = fun z ↦ Real.exp (-1) * Real.exp (f z) := by
      ext z; rw [← Real.exp_add]; ring_nf
    rw [hcongr, integral_const_mul]
  have hlog_le : Real.log Z ≤ Real.exp (-1) * Z := by
    calc Real.log Z = (Real.log Z - 1) + 1 := by ring
      _ ≤ Real.exp (Real.log Z - 1) := Real.add_one_le_exp (Real.log Z - 1)
      _ = Real.exp (-1) * Z := by rw [sub_eq_add_neg, Real.exp_add, Real.exp_log hZ_pos, mul_comm]
  rw [nwjScore_def, dvScore_def, hsub_eq]; linarith

/-- Nguyen-Wainwright-Jordan variational lower bound: when `klDiv P_XY (marginalProd P_XY) ≠ ∞`,
every critic `f` integrable under `P_XY` with `exp(f - 1)` integrable under `marginalProd P_XY`
satisfies `nwjScore P_XY f ≤ (klDiv P_XY (marginalProd P_XY)).toReal`. -/
theorem nwjScore_le_toReal_klDiv {P_XY : Measure (𝒳 × 𝒴)} [IsProbabilityMeasure P_XY]
    (hkl : klDiv P_XY (marginalProd P_XY) ≠ ∞) {f : 𝒳 × 𝒴 → ℝ} (hf_P : Integrable f P_XY)
    (hf_exp : Integrable (fun z ↦ Real.exp (f z - 1)) (marginalProd P_XY)) :
    nwjScore P_XY f ≤ (klDiv P_XY (marginalProd P_XY)).toReal :=
  (nwjScore_le_dvScore hf_exp).trans
    (dvScore_le_toReal_klDiv hkl hf_P (integrable_exp_of_sub_one hf_exp))

private lemma bddAbove_dvScore_image {P_XY : Measure (𝒳 × 𝒴)} [IsProbabilityMeasure P_XY]
    (hkl : klDiv P_XY (marginalProd P_XY) ≠ ∞) :
    BddAbove (dvScore P_XY ''
      {f | Integrable f P_XY ∧ Integrable (fun z ↦ Real.exp (f z)) (marginalProd P_XY)}) :=
  ⟨(klDiv P_XY (marginalProd P_XY)).toReal, by
    rintro _ ⟨f, ⟨hf_P, hf_exp⟩, rfl⟩; exact dvScore_le_toReal_klDiv hkl hf_P hf_exp⟩

/-- When `klDiv P_XY (marginalProd P_XY) ≠ ∞`,
`0 ≤ jDV P_XY ≤ (klDiv P_XY (marginalProd P_XY)).toReal`. -/
theorem jDV_le_toReal_klDiv {P_XY : Measure (𝒳 × 𝒴)} [IsProbabilityMeasure P_XY]
    (hkl : klDiv P_XY (marginalProd P_XY) ≠ ∞) :
    0 ≤ jDV P_XY ∧ jDV P_XY ≤ (klDiv P_XY (marginalProd P_XY)).toReal := by
  rw [jDV_def]
  have h0_mem : (0 : ℝ) ∈ dvScore P_XY ''
      {f | Integrable f P_XY ∧ Integrable (fun z ↦ Real.exp (f z)) (marginalProd P_XY)} :=
    ⟨0, ⟨integrable_zero _ _ P_XY, by simp⟩, by simp [dvScore_def]⟩
  refine ⟨le_csSup (bddAbove_dvScore_image hkl) h0_mem, csSup_le ⟨0, h0_mem⟩ ?_⟩
  rintro _ ⟨f, ⟨hf_P, hf_exp⟩, rfl⟩; exact dvScore_le_toReal_klDiv hkl hf_P hf_exp

/-- When `klDiv P_XY (marginalProd P_XY) ≠ ∞`, `0 ≤ jNWJ P_XY ≤ jDV P_XY`. -/
theorem jNWJ_le_jDV {P_XY : Measure (𝒳 × 𝒴)} [IsProbabilityMeasure P_XY]
    (hkl : klDiv P_XY (marginalProd P_XY) ≠ ∞) : 0 ≤ jNWJ P_XY ∧ jNWJ P_XY ≤ jDV P_XY := by
  rw [jNWJ_def, jDV_def]
  have h0_mem : (0 : ℝ) ∈ nwjScore P_XY ''
      {f | Integrable f P_XY ∧ Integrable (fun z ↦ Real.exp (f z - 1)) (marginalProd P_XY)} :=
    ⟨fun _ ↦ 1, ⟨integrable_const 1, by simp⟩, by simp [nwjScore_def]⟩
  have hle_DV : ∀ y ∈ nwjScore P_XY ''
      {f | Integrable f P_XY ∧ Integrable (fun z ↦ Real.exp (f z - 1)) (marginalProd P_XY)},
      y ≤ sSup (dvScore P_XY ''
        {f | Integrable f P_XY ∧ Integrable (fun z ↦ Real.exp (f z)) (marginalProd P_XY)}) := by
    rintro _ ⟨f, ⟨hf_P, hf_exp⟩, rfl⟩
    exact (nwjScore_le_dvScore hf_exp).trans
      (le_csSup (bddAbove_dvScore_image hkl) ⟨f, ⟨hf_P, integrable_exp_of_sub_one hf_exp⟩, rfl⟩)
  exact ⟨le_csSup ⟨_, hle_DV⟩ h0_mem, csSup_le ⟨0, h0_mem⟩ hle_DV⟩

private lemma exists_truncated_kl_critic {P_XY : Measure (𝒳 × 𝒴)} [IsProbabilityMeasure P_XY]
    (hkl : klDiv P_XY (marginalProd P_XY) ≠ ∞) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : 𝒳 × 𝒴 → ℝ,
      Integrable f P_XY ∧
      Integrable (fun z ↦ Real.exp (f z)) (marginalProd P_XY) ∧
      (klDiv P_XY (marginalProd P_XY)).toReal - ε < dvScore P_XY f ∧
      (klDiv P_XY (marginalProd P_XY)).toReal - ε < nwjScore P_XY (fun z ↦ 1 + f z) := by
  obtain ⟨hac, hllr⟩ := klDiv_ne_top_iff.mp hkl
  have hkl_eq : ∫ z, llr P_XY (marginalProd P_XY) z ∂P_XY =
      (klDiv P_XY (marginalProd P_XY)).toReal :=
    (toReal_klDiv_of_measure_eq hac (by simp)).symm
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  set c : ℝ := ((n : ℝ) + 1)⁻¹
  have hc_pos : 0 < c := inv_pos.mpr hn_pos
  have hc_le : c ≤ 1 :=
    inv_le_one_of_one_le₀ (by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n])
  have hc_lt : c < ε := by simpa [c, one_div] using hn
  let f_n : 𝒳 × 𝒴 → ℝ := fun z ↦ Real.log (max (densityRatio P_XY z) c)
  have hf_meas : Measurable f_n := ((measurable_densityRatio P_XY).max measurable_const).log
  have hexp_eq : (fun z ↦ Real.exp (f_n z)) = fun z ↦ max (densityRatio P_XY z) c := by
    ext z; dsimp only [f_n]; exact Real.exp_log (lt_of_lt_of_le hc_pos (le_max_right _ _))
  have hr_int : Integrable (densityRatio P_XY) (marginalProd P_XY) := by
    rw [densityRatio_def]; exact Measure.integrable_toReal_rnDeriv
  have hexp_int : Integrable (fun z ↦ Real.exp (f_n z)) (marginalProd P_XY) := by
    rw [hexp_eq]
    refine (hr_int.add (integrable_const c)).mono'
      ((measurable_densityRatio P_XY).max measurable_const).aestronglyMeasurable
      (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_of_nonneg (le_trans hc_pos.le (le_max_right _ _))]
    exact max_le (le_add_of_nonneg_right hc_pos.le)
      (le_add_of_nonneg_left (densityRatio_nonneg P_XY z))
  have hr_pos_P : ∀ᵐ z ∂P_XY, 0 < densityRatio P_XY z := by
    filter_upwards [Measure.rnDeriv_pos hac,
      hac.ae_le (Measure.rnDeriv_lt_top P_XY (marginalProd P_XY))] with z hpos hlt
    rw [densityRatio_apply]; exact ENNReal.toReal_pos hpos.ne' hlt.ne
  have hf_ae_bounds : ∀ᵐ z ∂P_XY,
      llr P_XY (marginalProd P_XY) z ≤ f_n z ∧
        f_n z ≤ max (llr P_XY (marginalProd P_XY) z) 0 := by
    filter_upwards [hr_pos_P] with z hz
    have hlog_le : llr P_XY (marginalProd P_XY) z ≤ f_n z := by
      rw [llr_def]; dsimp only; rw [← densityRatio_apply]
      exact Real.log_le_log hz (le_max_left _ _)
    refine ⟨hlog_le, ?_⟩
    rcases le_total c (densityRatio P_XY z) with hle | hlt
    · simp only [f_n, max_eq_left hle, llr_def, ← densityRatio_apply]; exact le_max_left _ _
    · have hlog_c : Real.log c ≤ 0 := Real.log_nonpos hc_pos.le hc_le
      simp only [f_n, max_eq_right hlt]; exact hlog_c.trans (le_max_right _ _)
  have hf_int : Integrable f_n P_XY := by
    refine hllr.mono hf_meas.aestronglyMeasurable ?_
    filter_upwards [hf_ae_bounds] with z ⟨h1, h2⟩
    simp only [Real.norm_eq_abs, abs_le]
    rcases le_total (llr P_XY (marginalProd P_XY) z) 0 with hneg | hpos
    · rw [max_eq_right hneg] at h2
      refine ⟨?_, h2.trans (abs_nonneg _)⟩
      linarith [neg_abs_le (llr P_XY (marginalProd P_XY) z)]
    · rw [max_eq_left hpos] at h2
      rw [le_antisymm h2 h1]
      exact ⟨neg_abs_le _, le_abs_self _⟩
  have hint_P_ge : (klDiv P_XY (marginalProd P_XY)).toReal ≤ ∫ z, f_n z ∂P_XY := by
    rw [← hkl_eq]
    exact integral_mono_ae hllr hf_int (hf_ae_bounds.mono fun _ h ↦ h.1)
  have hexp_integral_le : ∫ z, Real.exp (f_n z) ∂marginalProd P_XY ≤ 1 + c := by
    rw [hexp_eq]
    have hle : ∫ z, max (densityRatio P_XY z) c ∂marginalProd P_XY ≤
        ∫ z, (densityRatio P_XY z + c) ∂marginalProd P_XY := by
      refine integral_mono (hexp_eq ▸ hexp_int) (hr_int.add (integrable_const c)) fun z ↦ ?_
      exact max_le (le_add_of_nonneg_right hc_pos.le)
        (le_add_of_nonneg_left (densityRatio_nonneg P_XY z))
    have hr_sum : ∫ z, (densityRatio P_XY z + c) ∂marginalProd P_XY = 1 + c := by
      rw [integral_add hr_int (integrable_const c), densityRatio_def,
        Measure.integral_toReal_rnDeriv hac, probReal_univ, integral_const, probReal_univ,
        smul_eq_mul, one_mul]
    exact hle.trans_eq hr_sum
  have hlog_le : Real.log (∫ z, Real.exp (f_n z) ∂marginalProd P_XY) ≤ c := by
    have hpos : 0 < ∫ z, Real.exp (f_n z) ∂marginalProd P_XY := integral_exp_pos hexp_int
    calc Real.log (∫ z, Real.exp (f_n z) ∂marginalProd P_XY)
        ≤ Real.log (1 + c) := Real.log_le_log hpos hexp_integral_le
      _ ≤ (1 + c) - 1 := Real.log_le_sub_one_of_pos (by linarith)
      _ = c := by ring
  refine ⟨f_n, hf_int, hexp_int, ?_, ?_⟩
  · rw [dvScore_def]; linarith
  · rw [nwjScore_def]
    have hsub : (fun z ↦ Real.exp ((1 + f_n z) - 1)) = fun z ↦ Real.exp (f_n z) := by
      ext z; ring_nf
    rw [hsub, integral_add (integrable_const 1) hf_int, integral_const, probReal_univ, smul_eq_mul,
      one_mul]
    linarith

/-- Donsker-Varadhan variational identity: whenever `klDiv P_XY (marginalProd P_XY) ≠ ∞`,
`jDV P_XY = (klDiv P_XY (marginalProd P_XY)).toReal`. -/
theorem jDV_eq_toReal_klDiv {P_XY : Measure (𝒳 × 𝒴)} [IsProbabilityMeasure P_XY]
    (hkl : klDiv P_XY (marginalProd P_XY) ≠ ∞) :
    jDV P_XY = (klDiv P_XY (marginalProd P_XY)).toReal := by
  refine le_antisymm (jDV_le_toReal_klDiv hkl).2 (le_of_forall_pos_lt_add fun ε hε ↦ ?_)
  obtain ⟨f, hf_int, hexp_int, hdv, _⟩ := exists_truncated_kl_critic hkl hε
  have hmem : dvScore P_XY f ≤ jDV P_XY := by
    rw [jDV_def]
    exact le_csSup (bddAbove_dvScore_image hkl) ⟨f, ⟨hf_int, hexp_int⟩, rfl⟩
  linarith

/-- Nguyen-Wainwright-Jordan variational identity: whenever
`klDiv P_XY (marginalProd P_XY) ≠ ∞`, `jNWJ P_XY = (klDiv P_XY (marginalProd P_XY)).toReal`. -/
theorem jNWJ_eq_toReal_klDiv {P_XY : Measure (𝒳 × 𝒴)} [IsProbabilityMeasure P_XY]
    (hkl : klDiv P_XY (marginalProd P_XY) ≠ ∞) :
    jNWJ P_XY = (klDiv P_XY (marginalProd P_XY)).toReal := by
  refine le_antisymm ((jNWJ_le_jDV hkl).2.trans (jDV_le_toReal_klDiv hkl).2)
    (le_of_forall_pos_lt_add fun ε hε ↦ ?_)
  obtain ⟨f, hf_int, hexp_int, _, hnwj⟩ := exists_truncated_kl_critic hkl hε
  have hexp_sub : Integrable (fun z ↦ Real.exp ((1 + f z) - 1)) (marginalProd P_XY) := by
    simpa [add_sub_cancel_left] using hexp_int
  have hbdd : BddAbove (nwjScore P_XY ''
      {g | Integrable g P_XY ∧ Integrable (fun z ↦ Real.exp (g z - 1)) (marginalProd P_XY)}) :=
    ⟨(klDiv P_XY (marginalProd P_XY)).toReal, by
      rintro _ ⟨g, ⟨hg1, hg2⟩, rfl⟩; exact nwjScore_le_toReal_klDiv hkl hg1 hg2⟩
  have hmem : nwjScore P_XY (fun z ↦ 1 + f z) ≤ jNWJ P_XY := by
    rw [jNWJ_def]
    exact le_csSup hbdd ⟨fun z ↦ 1 + f z, ⟨(integrable_const 1).add hf_int, hexp_sub⟩, rfl⟩
  linarith

/-! ### Jensen-Shannon Variational Identity -/

private lemma js_pointwise_le {u v t : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v = 2) :
    u * (-Real.log (1 + Real.exp (-t))) - v * Real.log (1 + Real.exp t) ≤
      u * (Real.log u - Real.log 2) + v * (Real.log v - Real.log 2) := by
  rcases hu.eq_or_lt with rfl | hu_pos
  · have hv2 : v = 2 := by linarith
    subst hv2; simp only [zero_mul, zero_sub, zero_add, sub_self, mul_zero]
    linarith [Real.log_nonneg (by linarith [Real.exp_pos t] : (1 : ℝ) ≤ 1 + Real.exp t)]
  rcases hv.eq_or_lt with rfl | hv_pos
  · have hu2 : u = 2 := by linarith
    subst hu2; simp only [zero_mul, sub_zero, add_zero, sub_self, mul_zero]
    linarith [Real.log_nonneg (by linarith [Real.exp_pos (-t)] : (1 : ℝ) ≤ 1 + Real.exp (-t))]
  set p := (1 + Real.exp (-t))⁻¹
  set q := (1 + Real.exp t)⁻¹
  have hp_pos : 0 < p := inv_pos.mpr (by linarith [Real.exp_pos (-t)])
  have hq_pos : 0 < q := inv_pos.mpr (by linarith [Real.exp_pos t])
  have hpq : p + q = 1 := by
    dsimp only [p, q]; rw [Real.exp_neg]
    have hexp_ne : Real.exp t ≠ 0 := (Real.exp_pos t).ne'
    have h1 : (1 : ℝ) + Real.exp t ≠ 0 := (by linarith [Real.exp_pos t] : 0 < 1 + Real.exp t).ne'
    have h2 : (1 : ℝ) + (Real.exp t)⁻¹ ≠ 0 := (by positivity : 0 < 1 + (Real.exp t)⁻¹).ne'
    field_simp [hexp_ne, h1, h2]; ring
  have step (w s : ℝ) (hw : 0 < w) (hs : 0 < s) :
      w * Real.log s - w * (Real.log w - Real.log 2) ≤ 2 * s - w := by
    have hdiv : Real.log s - (Real.log w - Real.log 2) = Real.log (2 * s / w) := by
      rw [Real.log_div (by positivity) hw.ne', Real.log_mul two_ne_zero hs.ne']; ring
    calc w * Real.log s - w * (Real.log w - Real.log 2)
        = w * Real.log (2 * s / w) := by rw [← mul_sub, hdiv]
      _ ≤ w * (2 * s / w - 1) :=
          mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by positivity)) hw.le
      _ = 2 * s - w := by field_simp [hw.ne']
  have h1 := step u p hu_pos hp_pos
  have h2 := step v q hv_pos hq_pos
  have hlog_p : -Real.log (1 + Real.exp (-t)) = Real.log p := (Real.log_inv _).symm
  have hlog_q : -Real.log (1 + Real.exp t) = Real.log q := (Real.log_inv _).symm
  have hrew : u * (-Real.log (1 + Real.exp (-t))) - v * Real.log (1 + Real.exp t) =
      u * Real.log p + v * Real.log q := by rw [hlog_p, ← hlog_q]; ring
  linarith

private lemma midpoint_ac_and_sum (μ ν : Measure (𝒳 × 𝒴)) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] :
    let m : Measure (𝒳 × 𝒴) := (2⁻¹ : ℝ≥0) • μ + (2⁻¹ : ℝ≥0) • ν
    IsProbabilityMeasure m ∧ μ ≪ m ∧ ν ≪ m ∧
      (∀ᵐ z ∂m, (μ.rnDeriv m z).toReal + (ν.rnDeriv m z).toReal = 2) := by
  intro m
  have hprob : IsProbabilityMeasure m := ⟨by
    simp only [m, add_apply, smul_apply, measure_univ, ENNReal.smul_def, smul_eq_mul, mul_one,
      ENNReal.coe_inv two_ne_zero, ENNReal.coe_ofNat, ENNReal.inv_two_add_inv_two]⟩
  have hμm : μ ≪ m :=
    (Measure.absolutelyContinuous_smul (c := ((2⁻¹ : ℝ≥0) : ℝ≥0∞)) (by norm_num)).trans
      (Measure.absolutelyContinuous_of_le fun s ↦ by
        rw [add_apply, Measure.coe_nnreal_smul]; exact le_self_add)
  have hνm : ν ≪ m :=
    (Measure.absolutelyContinuous_smul (c := ((2⁻¹ : ℝ≥0) : ℝ≥0∞)) (by norm_num)).trans
      (Measure.absolutelyContinuous_of_le fun s ↦ by
        rw [add_apply, Measure.coe_nnreal_smul]; exact le_add_self)
  refine ⟨hprob, hμm, hνm, ?_⟩
  filter_upwards [Measure.rnDeriv_add' ((2⁻¹ : ℝ≥0) • μ) ((2⁻¹ : ℝ≥0) • ν) m,
    Measure.rnDeriv_smul_left' μ m (2⁻¹ : ℝ≥0), Measure.rnDeriv_smul_left' ν m (2⁻¹ : ℝ≥0),
    m.rnDeriv_self, Measure.rnDeriv_lt_top μ m, Measure.rnDeriv_lt_top ν m] with
    z hadd hμ hν hself hμlt hνlt
  simp only [Pi.add_apply, Pi.smul_apply, ENNReal.smul_def, smul_eq_mul] at hadd hμ hν
  simp only [Measure.coe_nnreal_smul] at hadd hμ hν
  have h1 : ((2⁻¹ : ℝ≥0) : ℝ≥0∞) * μ.rnDeriv m z + ((2⁻¹ : ℝ≥0) : ℝ≥0∞) * ν.rnDeriv m z = 1 := by
    rw [← hμ, ← hν, ← hadd]; simpa [m, Measure.coe_nnreal_smul] using hself
  have hreal := congrArg ENNReal.toReal h1
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top hμlt.ne)
      (ENNReal.mul_ne_top ENNReal.coe_ne_top hνlt.ne),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_one] at hreal
  change (2⁻¹ : ℝ) * (μ.rnDeriv m z).toReal + (2⁻¹ : ℝ) * (ν.rnDeriv m z).toReal = 1 at hreal
  linarith

private lemma two_mul_jensenShannonDiv_sub_log_two_eq_midpoint_integral
    (μ ν : Measure (𝒳 × 𝒴)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    let m : Measure (𝒳 × 𝒴) := (2⁻¹ : ℝ≥0) • μ + (2⁻¹ : ℝ≥0) • ν
    Integrable (fun z ↦ (μ.rnDeriv m z).toReal * (Real.log (μ.rnDeriv m z).toReal - Real.log 2))
      m ∧
    Integrable (fun z ↦ (ν.rnDeriv m z).toReal * (Real.log (ν.rnDeriv m z).toReal - Real.log 2))
      m ∧
    2 * ((jensenShannonDiv μ ν).toReal - Real.log 2) =
      ∫ z, ((μ.rnDeriv m z).toReal * (Real.log (μ.rnDeriv m z).toReal - Real.log 2) +
        (ν.rnDeriv m z).toReal * (Real.log (ν.rnDeriv m z).toReal - Real.log 2)) ∂m := by
  intro m
  obtain ⟨hprob_m, hμm, hνm, _⟩ := midpoint_ac_and_sum μ ν
  have hm_univ : m Set.univ = 1 := @measure_univ _ _ m hprob_m
  have hjs_fin : jensenShannonDiv μ ν ≠ ∞ := jensenShannonDiv_ne_top
  rw [jensenShannonDiv_def] at hjs_fin
  obtain ⟨h1_fin, h2_fin⟩ := ENNReal.add_ne_top.mp hjs_fin
  have hhalf_ne : ((2⁻¹ : ℝ≥0) : ℝ≥0∞) ≠ 0 := by norm_num
  have hllr_μ : Integrable (llr μ m) μ :=
    (klDiv_ne_top_iff.mp fun htop ↦ h1_fin (by rw [htop, ENNReal.mul_top hhalf_ne])).2
  have hllr_ν : Integrable (llr ν m) ν :=
    (klDiv_ne_top_iff.mp fun htop ↦ h2_fin (by rw [htop, ENNReal.mul_top hhalf_ne])).2
  have hint_μ : Integrable
      (fun z ↦ (μ.rnDeriv m z).toReal * (Real.log (μ.rnDeriv m z).toReal - Real.log 2)) m :=
    (integrable_toReal_rnDeriv_mul_iff hμm).mpr
      ((hllr_μ.sub (integrable_const (Real.log 2))).congr
        (ae_of_all _ fun z ↦ by simp only [Pi.sub_apply, llr_def]))
  have hint_ν : Integrable
      (fun z ↦ (ν.rnDeriv m z).toReal * (Real.log (ν.rnDeriv m z).toReal - Real.log 2)) m :=
    (integrable_toReal_rnDeriv_mul_iff hνm).mpr
      ((hllr_ν.sub (integrable_const (Real.log 2))).congr
        (ae_of_all _ fun z ↦ by simp only [Pi.sub_apply, llr_def]))
  refine ⟨hint_μ, hint_ν, ?_⟩
  rw [integral_add hint_μ hint_ν]
  have h_eq1 : ∫ z, (μ.rnDeriv m z).toReal * (Real.log (μ.rnDeriv m z).toReal - Real.log 2) ∂m =
      (klDiv μ m).toReal - Real.log 2 := by
    rw [integral_toReal_rnDeriv_mul hμm]
    change ∫ z, (llr μ m z - Real.log 2) ∂μ = (klDiv μ m).toReal - Real.log 2
    rw [integral_sub hllr_μ (integrable_const (Real.log 2)), integral_const, probReal_univ,
      smul_eq_mul, one_mul,
      toReal_klDiv_of_measure_eq hμm ((measure_univ (μ := μ)).trans hm_univ.symm)]
  have h_eq2 : ∫ z, (ν.rnDeriv m z).toReal * (Real.log (ν.rnDeriv m z).toReal - Real.log 2) ∂m =
      (klDiv ν m).toReal - Real.log 2 := by
    rw [integral_toReal_rnDeriv_mul hνm]
    change ∫ z, (llr ν m z - Real.log 2) ∂ν = (klDiv ν m).toReal - Real.log 2
    rw [integral_sub hllr_ν (integrable_const (Real.log 2)), integral_const, probReal_univ,
      smul_eq_mul, one_mul,
      toReal_klDiv_of_measure_eq hνm ((measure_univ (μ := ν)).trans hm_univ.symm)]
  rw [h_eq1, h_eq2, jensenShannonDiv_def, ENNReal.toReal_add h1_fin h2_fin,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal]
  change 2 * ((2⁻¹ : ℝ) * (klDiv μ m).toReal + (2⁻¹ : ℝ) * (klDiv ν m).toReal - Real.log 2) =
    (klDiv μ m).toReal - Real.log 2 + ((klDiv ν m).toReal - Real.log 2)
  ring

/-- Variational upper bound on the Jensen-Shannon f-GAN critic score: for any probability measure
`P_XY` and critic `f` with integrable logistic-loss terms,
`jsScore P_XY f ≤ 2 * ((jensenShannonDiv P_XY (marginalProd P_XY)).toReal - Real.log 2)`. -/
theorem jsScore_le_two_mul_jensenShannonDiv_sub_log_two {P_XY : Measure (𝒳 × 𝒴)}
    [IsProbabilityMeasure P_XY] {f : 𝒳 × 𝒴 → ℝ}
    (hf₁ : Integrable (fun z ↦ Real.log (1 + Real.exp (-f z))) P_XY)
    (hf₂ : Integrable (fun z ↦ Real.log (1 + Real.exp (f z))) (marginalProd P_XY)) :
    jsScore P_XY f ≤ 2 * ((jensenShannonDiv P_XY (marginalProd P_XY)).toReal - Real.log 2) := by
  set ν := marginalProd P_XY
  set m : Measure (𝒳 × 𝒴) := (2⁻¹ : ℝ≥0) • P_XY + (2⁻¹ : ℝ≥0) • ν
  obtain ⟨_, hμm, hνm, hsum⟩ := midpoint_ac_and_sum P_XY ν
  obtain ⟨hint_μ, hint_ν, hjs_eq⟩ :=
    two_mul_jensenShannonDiv_sub_log_two_eq_midpoint_integral P_XY ν
  have hlhs1_int : Integrable
      (fun z ↦ (P_XY.rnDeriv m z).toReal * (-Real.log (1 + Real.exp (-f z)))) m :=
    (integrable_toReal_rnDeriv_mul_iff hμm).mpr hf₁.neg
  have hlhs2_int : Integrable
      (fun z ↦ (ν.rnDeriv m z).toReal * Real.log (1 + Real.exp (f z))) m :=
    (integrable_toReal_rnDeriv_mul_iff hνm).mpr hf₂
  rw [jsScore_def, ← integral_toReal_rnDeriv_mul hμm, ← integral_toReal_rnDeriv_mul hνm,
    ← integral_sub hlhs1_int hlhs2_int, hjs_eq]
  refine integral_mono_ae (hlhs1_int.sub hlhs2_int) (hint_μ.add hint_ν) ?_
  filter_upwards [hsum] with z hz
  exact js_pointwise_le ENNReal.toReal_nonneg ENNReal.toReal_nonneg hz

private lemma integrable_logistic_log_densityRatio {P_XY : Measure (𝒳 × 𝒴)}
    [IsProbabilityMeasure P_XY] (hac : P_XY ≪ marginalProd P_XY)
    (hrev : marginalProd P_XY ≪ P_XY) :
    let f_opt : 𝒳 × 𝒴 → ℝ := fun z ↦ Real.log (densityRatio P_XY z)
    (∀ᵐ z ∂marginalProd P_XY, 0 < densityRatio P_XY z) ∧
    Integrable (fun z ↦ Real.log (1 + Real.exp (-f_opt z))) P_XY ∧
    Integrable (fun z ↦ Real.log (1 + Real.exp (f_opt z))) (marginalProd P_XY) := by
  intro f_opt
  have hr_pos_P : ∀ᵐ z ∂P_XY, 0 < densityRatio P_XY z := by
    filter_upwards [Measure.rnDeriv_pos hac,
      hac.ae_le (Measure.rnDeriv_lt_top P_XY (marginalProd P_XY))] with z hpos hlt
    rw [densityRatio_apply]; exact ENNReal.toReal_pos hpos.ne' hlt.ne
  have hr_pos_ν : ∀ᵐ z ∂marginalProd P_XY, 0 < densityRatio P_XY z := hrev.ae_le hr_pos_P
  have hf₂_ae : (fun z ↦ Real.log (1 + Real.exp (f_opt z))) =ᵐ[marginalProd P_XY]
      fun z ↦ Real.log (1 + densityRatio P_XY z) := by
    filter_upwards [hr_pos_ν] with z hz; dsimp only [f_opt]; rw [Real.exp_log hz]
  have hf₂_int : Integrable (fun z ↦ Real.log (1 + Real.exp (f_opt z))) (marginalProd P_XY) := by
    rw [integrable_congr hf₂_ae]
    have hr_int : Integrable (densityRatio P_XY) (marginalProd P_XY) := by
      rw [densityRatio_def]; exact Measure.integrable_toReal_rnDeriv
    refine hr_int.mono'
      (((measurable_const.add (measurable_densityRatio P_XY)).log).aestronglyMeasurable) ?_
    filter_upwards with z
    have hr0 := densityRatio_nonneg P_XY z
    rw [Real.norm_of_nonneg (Real.log_nonneg (by linarith))]
    linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + densityRatio P_XY z)]
  have hf₁_int : Integrable (fun z ↦ Real.log (1 + Real.exp (-f_opt z))) P_XY := by
    refine (integrable_toReal_rnDeriv_mul_iff hac).mp ?_
    have hprod_ae :
        (fun z ↦ (P_XY.rnDeriv (marginalProd P_XY) z).toReal *
            Real.log (1 + Real.exp (-f_opt z))) =ᵐ[marginalProd P_XY]
          fun z ↦ densityRatio P_XY z * Real.log (1 + (densityRatio P_XY z)⁻¹) := by
      filter_upwards [hr_pos_ν] with z hz
      have hexp : Real.exp (-f_opt z) = (densityRatio P_XY z)⁻¹ := by
        dsimp only [f_opt]; rw [Real.exp_neg, Real.exp_log hz]
      rw [hexp, densityRatio_apply]
    rw [integrable_congr hprod_ae]
    refine (integrable_const (1 : ℝ)).mono'
      ((measurable_densityRatio P_XY).mul
        ((measurable_const.add (measurable_densityRatio P_XY).inv).log)).aestronglyMeasurable ?_
    filter_upwards [hr_pos_ν] with z hz
    rw [Real.norm_of_nonneg
      (mul_nonneg hz.le (Real.log_nonneg (by linarith [inv_pos.mpr hz])))]
    calc densityRatio P_XY z * Real.log (1 + (densityRatio P_XY z)⁻¹)
        ≤ densityRatio P_XY z * ((1 + (densityRatio P_XY z)⁻¹) - 1) :=
          mul_le_mul_of_nonneg_left
            (Real.log_le_sub_one_of_pos (by linarith [inv_pos.mpr hz])) hz.le
      _ = 1 := by field_simp [hz.ne']; ring
  exact ⟨hr_pos_ν, hf₁_int, hf₂_int⟩

/-- Plug-in identity for the log-density-ratio critic in `jsScore` under mutual absolute continuity
between `P_XY` and `marginalProd P_XY`. -/
theorem jsScore_log_densityRatio_eq {P_XY : Measure (𝒳 × 𝒴)} [IsProbabilityMeasure P_XY]
    (hac : P_XY ≪ marginalProd P_XY) (hrev : marginalProd P_XY ≪ P_XY) :
    jsScore P_XY (fun z ↦ Real.log (densityRatio P_XY z)) =
      2 * ((jensenShannonDiv P_XY (marginalProd P_XY)).toReal - Real.log 2) := by
  set ν := marginalProd P_XY
  set m : Measure (𝒳 × 𝒴) := (2⁻¹ : ℝ≥0) • P_XY + (2⁻¹ : ℝ≥0) • ν
  set f_opt : 𝒳 × 𝒴 → ℝ := fun z ↦ Real.log (densityRatio P_XY z)
  obtain ⟨_, hμm, hνm, hsum⟩ := midpoint_ac_and_sum P_XY ν
  obtain ⟨_, _, hjs_eq⟩ := two_mul_jensenShannonDiv_sub_log_two_eq_midpoint_integral P_XY ν
  obtain ⟨hr_pos_ν, hf₁_int, hf₂_int⟩ := integrable_logistic_log_densityRatio hac hrev
  have hm_ac_ν : m ≪ ν :=
    (hac.smul_left (2⁻¹ : ℝ≥0)).add_left (Measure.AbsolutelyContinuous.rfl.smul_left (2⁻¹ : ℝ≥0))
  have hr_pos_m : ∀ᵐ z ∂m, 0 < densityRatio P_XY z := hm_ac_ν.ae_le hr_pos_ν
  have hchain : ∀ᵐ z ∂m,
      (P_XY.rnDeriv m z).toReal = densityRatio P_XY z * (ν.rnDeriv m z).toReal := by
    filter_upwards [Measure.rnDeriv_mul_rnDeriv (κ := m) hac] with z hz
    rw [← hz, Pi.mul_apply, ENNReal.toReal_mul, densityRatio_apply]
  have hlhs1_int : Integrable
      (fun z ↦ (P_XY.rnDeriv m z).toReal * (-Real.log (1 + Real.exp (-f_opt z)))) m :=
    (integrable_toReal_rnDeriv_mul_iff hμm).mpr hf₁_int.neg
  have hlhs2_int : Integrable
      (fun z ↦ (ν.rnDeriv m z).toReal * Real.log (1 + Real.exp (f_opt z))) m :=
    (integrable_toReal_rnDeriv_mul_iff hνm).mpr hf₂_int
  rw [jsScore_def, ← integral_toReal_rnDeriv_mul hμm, ← integral_toReal_rnDeriv_mul hνm,
    ← integral_sub hlhs1_int hlhs2_int, hjs_eq]
  refine integral_congr_ae ?_
  filter_upwards [hsum, hchain, hr_pos_m] with z hz_sum hz_chain hz_pos
  set r := densityRatio P_XY z
  set u := (P_XY.rnDeriv m z).toReal
  set v := (ν.rnDeriv m z).toReal
  have hr1_pos : 0 < 1 + r := by linarith
  have hv_eq : v = 2 / (1 + r) := by
    have hmul : (1 + r) * v = 2 := by linear_combination hz_sum - hz_chain
    exact eq_div_of_mul_eq hr1_pos.ne' (by linarith)
  have hu_eq : u = 2 * r / (1 + r) := by rw [hz_chain, hv_eq]; ring
  have hexp_pos : Real.exp (f_opt z) = r := Real.exp_log hz_pos
  have hexp_neg : Real.exp (-f_opt z) = r⁻¹ := by rw [Real.exp_neg, hexp_pos]
  have hlog_v : Real.log v - Real.log 2 = -Real.log (1 + r) := by
    rw [hv_eq, Real.log_div two_ne_zero hr1_pos.ne']; ring
  have hlog_u : Real.log u - Real.log 2 = -Real.log (1 + r⁻¹) := by
    have h1_inv : 1 + r⁻¹ = (1 + r) / r := by field_simp [hz_pos.ne']; ring
    rw [hu_eq, h1_inv, Real.log_div (mul_pos two_pos hz_pos).ne' hr1_pos.ne',
      Real.log_mul two_ne_zero hz_pos.ne', Real.log_div hr1_pos.ne' hz_pos.ne']; ring
  rw [hexp_pos, hexp_neg, hlog_u, hlog_v]; ring

/-- Under mutual absolute continuity between `P_XY` and `marginalProd P_XY`, the log-density-ratio
critic `z ↦ Real.log (densityRatio P_XY z)` attains the global maximum of `jsScore P_XY`. -/
theorem isGreatest_jsScore_log_densityRatio {P_XY : Measure (𝒳 × 𝒴)} [IsProbabilityMeasure P_XY]
    (hac : P_XY ≪ marginalProd P_XY) (hrev : marginalProd P_XY ≪ P_XY) :
    IsGreatest
      (jsScore P_XY ''
        {f | Integrable (fun z ↦ Real.log (1 + Real.exp (-f z))) P_XY ∧
          Integrable (fun z ↦ Real.log (1 + Real.exp (f z))) (marginalProd P_XY)})
      (jsScore P_XY (fun z ↦ Real.log (densityRatio P_XY z))) := by
  obtain ⟨_, hf₁_int, hf₂_int⟩ := integrable_logistic_log_densityRatio hac hrev
  refine ⟨⟨fun z ↦ Real.log (densityRatio P_XY z), ⟨hf₁_int, hf₂_int⟩, rfl⟩, ?_⟩
  rintro _ ⟨f, ⟨hg₁, hg₂⟩, rfl⟩
  rw [jsScore_log_densityRatio_eq hac hrev]
  exact jsScore_le_two_mul_jensenShannonDiv_sub_log_two hg₁ hg₂

/-- Jensen-Shannon contrastive objective identity for any probability measure `P_XY`:
`jJS P_XY = 2 * ((jensenShannonDiv P_XY (marginalProd P_XY)).toReal - Real.log 2)`. -/
theorem jJS_eq_two_mul_jensenShannonDiv_sub_log_two {P_XY : Measure (𝒳 × 𝒴)}
    [IsProbabilityMeasure P_XY] :
    jJS P_XY = 2 * ((jensenShannonDiv P_XY (marginalProd P_XY)).toReal - Real.log 2) := by
  set ν := marginalProd P_XY
  set m : Measure (𝒳 × 𝒴) := (2⁻¹ : ℝ≥0) • P_XY + (2⁻¹ : ℝ≥0) • ν
  have h0_mem : jsScore P_XY 0 ∈ jsScore P_XY ''
      {f | Integrable (fun z ↦ Real.log (1 + Real.exp (-f z))) P_XY ∧
        Integrable (fun z ↦ Real.log (1 + Real.exp (f z))) ν} :=
    ⟨0, ⟨by simp, by simp⟩, rfl⟩
  rw [jJS_def]
  refine le_antisymm (csSup_le ⟨jsScore P_XY 0, h0_mem⟩ ?_) ?_
  · rintro _ ⟨f, ⟨hf1, hf2⟩, rfl⟩
    exact jsScore_le_two_mul_jensenShannonDiv_sub_log_two hf1 hf2
  · obtain ⟨hprob_m, hμm, hνm, hsum⟩ := midpoint_ac_and_sum P_XY ν
    obtain ⟨hint_μ, hint_ν, hjs_eq⟩ :=
      two_mul_jensenShannonDiv_sub_log_two_eq_midpoint_integral P_XY ν
    have hbdd : BddAbove (jsScore P_XY ''
        {f | Integrable (fun z ↦ Real.log (1 + Real.exp (-f z))) P_XY ∧
          Integrable (fun z ↦ Real.log (1 + Real.exp (f z))) ν}) :=
      ⟨2 * ((jensenShannonDiv P_XY ν).toReal - Real.log 2), by
        rintro _ ⟨f, ⟨hf1, hf2⟩, rfl⟩
        exact jsScore_le_two_mul_jensenShannonDiv_sub_log_two hf1 hf2⟩
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hε)
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    set c : ℝ := ((n : ℝ) + 1)⁻¹
    have hc_pos : 0 < c := inv_pos.mpr hn_pos
    have hc_lt : c < ε / 2 := by simpa [c, one_div] using hn
    let u₀ : 𝒳 × 𝒴 → ℝ := fun z ↦ min 2 (P_XY.rnDeriv m z).toReal
    let v₀ : 𝒳 × 𝒴 → ℝ := fun z ↦ min 2 (ν.rnDeriv m z).toReal
    let f_n : 𝒳 × 𝒴 → ℝ := fun z ↦ Real.log ((u₀ z + c) / (v₀ z + c))
    have hu₀_meas : Measurable u₀ :=
      measurable_const.min (P_XY.measurable_rnDeriv m).ennreal_toReal
    have hv₀_meas : Measurable v₀ :=
      measurable_const.min (ν.measurable_rnDeriv m).ennreal_toReal
    have hf_meas : Measurable f_n :=
      ((hu₀_meas.add measurable_const).div (hv₀_meas.add measurable_const)).log
    have hu₀_bounds : ∀ z, 0 ≤ u₀ z ∧ u₀ z ≤ 2 := fun z ↦
      ⟨le_min zero_le_two ENNReal.toReal_nonneg, min_le_left _ _⟩
    have hv₀_bounds : ∀ z, 0 ≤ v₀ z ∧ v₀ z ≤ 2 := fun z ↦
      ⟨le_min zero_le_two ENNReal.toReal_nonneg, min_le_left _ _⟩
    have hlog_pos_int : Integrable (fun z ↦ Real.log (1 + Real.exp (f_n z))) ν := by
      refine (integrable_const (Real.log (1 + (2 + c) / c))).mono'
        ((measurable_const.add hf_meas.exp).log).aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
      have hratio_pos : 0 < (u₀ z + c) / (v₀ z + c) :=
        div_pos (by linarith [(hu₀_bounds z).1]) (by linarith [(hv₀_bounds z).1])
      have hexp_eq : Real.exp (f_n z) = (u₀ z + c) / (v₀ z + c) := Real.exp_log hratio_pos
      rw [Real.norm_of_nonneg (Real.log_nonneg (by linarith [Real.exp_pos (f_n z)])), hexp_eq]
      have hdiv : (u₀ z + c) / (v₀ z + c) ≤ (2 + c) / c :=
        (div_le_div_iff₀ (by linarith [(hv₀_bounds z).1]) hc_pos).mpr
          (by nlinarith [(hu₀_bounds z).1, (hu₀_bounds z).2, (hv₀_bounds z).1])
      exact Real.log_le_log (by linarith [hratio_pos]) (by linarith)
    have hlog_neg_int : Integrable (fun z ↦ Real.log (1 + Real.exp (-f_n z))) P_XY := by
      refine (integrable_const (Real.log (1 + (2 + c) / c))).mono'
        ((measurable_const.add hf_meas.neg.exp).log).aestronglyMeasurable
        (ae_of_all _ fun z ↦ ?_)
      have hratio_pos : 0 < (v₀ z + c) / (u₀ z + c) :=
        div_pos (by linarith [(hv₀_bounds z).1]) (by linarith [(hu₀_bounds z).1])
      have hexp_eq : Real.exp (-f_n z) = (v₀ z + c) / (u₀ z + c) := by
        dsimp only [f_n]; rw [Real.exp_neg, Real.exp_log (div_pos (by linarith [(hu₀_bounds z).1])
          (by linarith [(hv₀_bounds z).1])), inv_div]
      rw [Real.norm_of_nonneg (Real.log_nonneg (by linarith [Real.exp_pos (-f_n z)])), hexp_eq]
      have hdiv : (v₀ z + c) / (u₀ z + c) ≤ (2 + c) / c :=
        (div_le_div_iff₀ (by linarith [(hu₀_bounds z).1]) hc_pos).mpr
          (by nlinarith [(hv₀_bounds z).1, (hv₀_bounds z).2, (hu₀_bounds z).1])
      exact Real.log_le_log (by linarith [hratio_pos]) (by linarith)
    have hlhs1_int : Integrable
        (fun z ↦ (P_XY.rnDeriv m z).toReal * (-Real.log (1 + Real.exp (-f_n z)))) m :=
      (integrable_toReal_rnDeriv_mul_iff hμm).mpr hlog_neg_int.neg
    have hlhs2_int : Integrable
        (fun z ↦ (ν.rnDeriv m z).toReal * Real.log (1 + Real.exp (f_n z))) m :=
      (integrable_toReal_rnDeriv_mul_iff hνm).mpr hlog_pos_int
    have hjs_fn : jsScore P_XY f_n =
        ∫ z, ((P_XY.rnDeriv m z).toReal * (-Real.log (1 + Real.exp (-f_n z))) -
          (ν.rnDeriv m z).toReal * Real.log (1 + Real.exp (f_n z))) ∂m := by
      rw [jsScore_def, ← integral_toReal_rnDeriv_mul hμm, ← integral_toReal_rnDeriv_mul hνm,
        ← integral_sub hlhs1_int hlhs2_int]
    have hmono_term (w : ℝ) (hw : 0 ≤ w) :
        w * (Real.log w - Real.log 2) ≤ w * (Real.log (w + c) - Real.log 2) := by
      rcases hw.eq_or_lt with rfl | hw_pos
      · simp
      · exact mul_le_mul_of_nonneg_left
          (sub_le_sub_right (Real.log_le_log hw_pos (by linarith)) _) hw
    have hae_le : ∀ᵐ z ∂m,
        ((P_XY.rnDeriv m z).toReal * (Real.log (P_XY.rnDeriv m z).toReal - Real.log 2) +
          (ν.rnDeriv m z).toReal * (Real.log (ν.rnDeriv m z).toReal - Real.log 2)) -
            2 * Real.log (1 + c) ≤
          (P_XY.rnDeriv m z).toReal * (-Real.log (1 + Real.exp (-f_n z))) -
            (ν.rnDeriv m z).toReal * Real.log (1 + Real.exp (f_n z)) := by
      filter_upwards [hsum] with z hz
      set u := (P_XY.rnDeriv m z).toReal
      set v := (ν.rnDeriv m z).toReal
      have hu_nn : 0 ≤ u := ENNReal.toReal_nonneg
      have hv_nn : 0 ≤ v := ENNReal.toReal_nonneg
      have hu₀_eq : u₀ z = u := min_eq_right (by linarith)
      have hv₀_eq : v₀ z = v := min_eq_right (by linarith)
      have huc_pos : 0 < u + c := by linarith
      have hvc_pos : 0 < v + c := by linarith
      have hc1_pos : 0 < 1 + c := by linarith
      have hexp_pos : Real.exp (f_n z) = (u + c) / (v + c) := by
        dsimp only [f_n]; rw [hu₀_eq, hv₀_eq, Real.exp_log (div_pos huc_pos hvc_pos)]
      have hexp_neg : Real.exp (-f_n z) = (v + c) / (u + c) := by
        rw [Real.exp_neg, hexp_pos, inv_div]
      have h1_pos : 1 + Real.exp (f_n z) = 2 * (1 + c) / (v + c) := by
        rw [hexp_pos]; field_simp [hvc_pos.ne']; linarith
      have h1_neg : 1 + Real.exp (-f_n z) = 2 * (1 + c) / (u + c) := by
        rw [hexp_neg]; field_simp [huc_pos.ne']; linarith
      have hlog1 : -Real.log (1 + Real.exp (-f_n z)) =
          Real.log (u + c) - Real.log 2 - Real.log (1 + c) := by
        rw [h1_neg, Real.log_div (mul_pos two_pos hc1_pos).ne' huc_pos.ne',
          Real.log_mul two_ne_zero hc1_pos.ne']; ring
      have hlog2 : Real.log (1 + Real.exp (f_n z)) =
          Real.log 2 + Real.log (1 + c) - Real.log (v + c) := by
        rw [h1_pos, Real.log_div (mul_pos two_pos hc1_pos).ne' hvc_pos.ne',
          Real.log_mul two_ne_zero hc1_pos.ne']
      have hid : u * (-Real.log (1 + Real.exp (-f_n z))) - v * Real.log (1 + Real.exp (f_n z)) =
          u * (Real.log (u + c) - Real.log 2) + v * (Real.log (v + c) - Real.log 2) -
            2 * Real.log (1 + c) := by
        rw [hlog1, hlog2]
        linear_combination -(Real.log (1 + c)) * hz
      rw [hid]
      linarith [hmono_term u hu_nn, hmono_term v hv_nn]
    have hint_lower :
        2 * ((jensenShannonDiv P_XY ν).toReal - Real.log 2) - 2 * Real.log (1 + c) ≤
          jsScore P_XY f_n := by
      have hm_univ : m Set.univ = 1 := @measure_univ _ _ m hprob_m
      have hconst_int : Integrable (fun _ : 𝒳 × 𝒴 ↦ 2 * Real.log (1 + c)) m := by
        have := hprob_m; exact integrable_const (2 * Real.log (1 + c))
      have hint_lhs :
          ∫ z, (((P_XY.rnDeriv m z).toReal * (Real.log (P_XY.rnDeriv m z).toReal - Real.log 2) +
            (ν.rnDeriv m z).toReal * (Real.log (ν.rnDeriv m z).toReal - Real.log 2)) -
              2 * Real.log (1 + c)) ∂m =
          2 * ((jensenShannonDiv P_XY ν).toReal - Real.log 2) - 2 * Real.log (1 + c) := by
        have hint_add : Integrable
            (fun z ↦ (P_XY.rnDeriv m z).toReal * (Real.log (P_XY.rnDeriv m z).toReal - Real.log 2) +
              (ν.rnDeriv m z).toReal * (Real.log (ν.rnDeriv m z).toReal - Real.log 2)) m :=
          hint_μ.add hint_ν
        rw [integral_sub hint_add hconst_int, ← hjs_eq, integral_const, Measure.real_def, hm_univ,
          ENNReal.toReal_one, smul_eq_mul, one_mul]
      rw [hjs_fn, ← hint_lhs]
      exact integral_mono_ae ((hint_μ.add hint_ν).sub hconst_int) (hlhs1_int.sub hlhs2_int) hae_le
    have hlog_c : 2 * Real.log (1 + c) < ε := by
      have h1 : Real.log (1 + c) ≤ (1 + c) - 1 := Real.log_le_sub_one_of_pos (by linarith)
      linarith
    have hmem : jsScore P_XY f_n ≤ sSup (jsScore P_XY ''
        {f | Integrable (fun z ↦ Real.log (1 + Real.exp (-f z))) P_XY ∧
          Integrable (fun z ↦ Real.log (1 + Real.exp (f z))) ν}) :=
      le_csSup hbdd ⟨f_n, ⟨hlog_neg_int, hlog_pos_int⟩, rfl⟩
    linarith

end BaselineObjectives

end Papers.arxiv_2103_11275
