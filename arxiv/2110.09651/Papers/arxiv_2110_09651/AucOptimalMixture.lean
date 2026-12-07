module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Song Liu, "Estimating the Arc Length of the
   Optimal ROC Curve and Lower Bounding the Maximal AUC", arXiv:2110.09651v3,
   https://arxiv.org/abs/2110.09651. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_09651.OptimalRocExtremality

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Cdf.Density
import TauCeti.Probability.Density

/-!
# Optimal AUC Variational Principle, Surrogate Bounds, and Mixture Parameterization

Formalization of Sections 5.1–5.2 (`\label{eq.auc.lowerbound}`, `\label{eq.auc.max.empirical}`,
`\label{eq.auc}`, lines 747–840 and 892–894) of Song Liu, *Estimating the Arc Length of the Optimal
ROC Curve and Lower Bounding the Maximal AUC* (`arXiv:2110.09651v3`,
`neurips_2022.tex`):

* **Section 5.1 (`Eq. (10)` and empirical AUC maximization)**:
  - Product-integral representation of `distributionalAuc (PPos.map t) (PNeg.map t)`.
  - Unconditional Neyman–Pearson optimality (`distributionalAuc_le_optimal`,
    `distributionalAuc_optimal_eq`, `distributionalAuc_optimal_eq_sSup`) showing that
    `tStar =ᵐ[PNeg] γ ∘ (PPos.rnDeriv PNeg).toReal` maximizes `distributionalAuc` among all
    measurable scores without requiring atomlessness, together with the `ν`-density variant.
  - Continuous/concave surrogate lower bounds `distributionalAuc_lowerbound_of_le_rocIndicator`,
    `sSup_surrogate_le_distributionalAuc_optimal` (Eq. (10)), empirical Mann–Whitney bound
    `empiricalAuc_lowerbound_of_le_rocIndicator` (Eq. (10b)), and concavity/validity of the squared
    AUC surrogate `sqRocSurrogate` (`1 - (1 - (a - b)) ^ 2`).
* **Section 5.2 (Mixture score parameterization and Eq. (11))**:
  - `mixtureCdfNeg`, `mixtureCdfPos`, `mixtureSurvivalNeg`, `mixtureSurvivalPos`,
    `mixtureRocPoint`: endpoints `α = 0` (`rocCurve`) and `α = 1 / 2` (diagonal), fixed-`τ` segment
    property, and unconditional stochastic dominance `cdf_map_optimal_le`.
  - Measure-theoretic CDF-Fubini identities (`integral_cdf_self_eq_half`,
    `integral_cdf_mul_eq_one_sub_distributionalAuc`, `integral_cdf_mul_eq_distributionalAuc`) and
    exact surface-area theorem `integral_mixture_crossProduct_eq_distributionalAuc_sub_half`
    (Eq. (11)) equating the cross-product surface integral over `τ ∈ ℝ, α ∈ [0, 1 / 2]` to
    `distributionalAuc μPos μNeg - 1 / 2` for continuous score densities with `cdf μPos ≤ cdf μNeg`.
  - Discrete breakdown witness `discrete_mixture_crossProduct_gap_witness` on `ℝ` formalizing the
    Section 5.2 line 892 remark on why discrete score distributions exhibit a tie gap.

## Main declarations

* `distributionalAuc_map_eq_double_integral`, `distributionalAuc_le_optimal`,
  `distributionalAuc_optimal_eq`, `distributionalAuc_optimal_eq_sSup`,
  `distributionalAuc_optimal_eq_sSup_withDensity`,
  `sSup_surrogate_le_distributionalAuc_optimal`, `empiricalAuc_lowerbound_of_le_rocIndicator`,
  `sqRocSurrogate`, `concaveOn_sqRocSurrogate`: Section 5.1 Eq. (10) & surrogate bounds.
* `mixtureCdfNeg`, `mixtureCdfPos`, `mixtureSurvivalNeg`, `mixtureSurvivalPos`, `mixtureRocPoint`,
  `cdf_map_optimal_le`, `planarCrossNorm`, `mixtureDt`, `mixtureDalpha`,
  `integral_cdf_self_eq_half`, `integral_cdf_mul_eq_one_sub_distributionalAuc`,
  `integral_cdf_mul_eq_distributionalAuc`,
  `integral_mixture_crossProduct_eq_distributionalAuc_sub_half`,
  `discrete_mixture_crossProduct_gap_witness`: Section 5.2 mixture parameterization and Eq. (11).

## Source correspondence

Anchored to `neurips_2022.tex` (`arXiv:2110.09651v3`):
* Section 5.1 (`\label{eq.auc.lowerbound}`, `\label{eq.auc.max.empirical}`): lines 747–772.
* Section 5.2 (`\label{eq.auc}`): lines 780–840, 892–894.
-/

@[expose] public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2110_09651

/-! ### Section 5.1: Optimal AUC, Neyman–Pearson optimality, and surrogate lower bounds -/

section OptimalAuc

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- Distributional AUC of mapped scores `PPos.map t` and `PNeg.map t` expressed directly as an
iterated expectation over `PPos` and `PNeg`. -/
theorem distributionalAuc_map_eq_double_integral (PPos PNeg : Measure 𝒳)
    [IsProbabilityMeasure PPos] [IsProbabilityMeasure PNeg] {t : 𝒳 → ℝ} (ht : Measurable t) :
    distributionalAuc (PPos.map t) (PNeg.map t) =
      ∫ x, (∫ y, rocIndicator (t x) (t y) ∂PNeg) ∂PPos := by
  have hint : Integrable (fun p : 𝒳 × 𝒳 ↦ rocIndicator (t p.1) (t p.2)) (PPos.prod PNeg) := by
    refine Integrable.of_bound
      ((measurable_rocIndicator.comp (ht.prodMap ht)).aestronglyMeasurable) 1 ?_
    filter_upwards with p
    rw [Real.norm_of_nonneg (rocIndicator_nonneg _ _)]
    exact rocIndicator_le_one _ _
  rw [distributionalAuc_def, Measure.map_prod_map PPos PNeg ht ht,
    integral_map (ht.prodMap ht).aemeasurable measurable_rocIndicator.aestronglyMeasurable]
  simp only [Prod.map_fst, Prod.map_snd]
  exact integral_prod _ hint

private lemma integrable_rocIndicator_comp_mul_rnDeriv {PPos PNeg : Measure 𝒳}
    [IsProbabilityMeasure PPos] [IsProbabilityMeasure PNeg] {t : 𝒳 → ℝ} (ht : Measurable t) :
    Integrable (fun p : 𝒳 × 𝒳 ↦
      rocIndicator (t p.1) (t p.2) * (PPos.rnDeriv PNeg p.1).toReal) (PNeg.prod PNeg) := by
  have hrn : Integrable (fun x ↦ (PPos.rnDeriv PNeg x).toReal) PNeg :=
    Measure.integrable_toReal_rnDeriv
  have hcomp : Integrable (fun p : 𝒳 × 𝒳 ↦ (PPos.rnDeriv PNeg p.1).toReal) (PNeg.prod PNeg) :=
    hrn.comp_fst (ν := PNeg)
  have hm : AEMeasurable (fun p : 𝒳 × 𝒳 ↦
      rocIndicator (t p.1) (t p.2) * (PPos.rnDeriv PNeg p.1).toReal) (PNeg.prod PNeg) :=
    ((measurable_rocIndicator.comp (ht.prodMap ht)).mul
      ((PPos.measurable_rnDeriv PNeg).ennreal_toReal.comp measurable_fst)).aemeasurable
  refine hcomp.mono' hm.aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
  rw [norm_mul, Real.norm_of_nonneg (rocIndicator_nonneg _ _),
    Real.norm_of_nonneg ENNReal.toReal_nonneg]
  exact mul_le_of_le_one_left ENNReal.toReal_nonneg (rocIndicator_le_one _ _)

private lemma integrable_rocIndicator_comp_swap_mul_rnDeriv {PPos PNeg : Measure 𝒳}
    [IsProbabilityMeasure PPos] [IsProbabilityMeasure PNeg] {t : 𝒳 → ℝ} (ht : Measurable t) :
    Integrable (fun p : 𝒳 × 𝒳 ↦
      rocIndicator (t p.2) (t p.1) * (PPos.rnDeriv PNeg p.2).toReal) (PNeg.prod PNeg) := by
  have hrn : Integrable (fun x ↦ (PPos.rnDeriv PNeg x).toReal) PNeg :=
    Measure.integrable_toReal_rnDeriv
  have hcomp : Integrable (fun p : 𝒳 × 𝒳 ↦ (PPos.rnDeriv PNeg p.2).toReal) (PNeg.prod PNeg) :=
    hrn.comp_snd (μ := PNeg)
  have hm : AEMeasurable (fun p : 𝒳 × 𝒳 ↦
      rocIndicator (t p.2) (t p.1) * (PPos.rnDeriv PNeg p.2).toReal) (PNeg.prod PNeg) :=
    ((measurable_rocIndicator.comp ((ht.comp measurable_snd).prodMk (ht.comp measurable_fst))).mul
      ((PPos.measurable_rnDeriv PNeg).ennreal_toReal.comp measurable_snd)).aemeasurable
  refine hcomp.mono' hm.aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
  rw [norm_mul, Real.norm_of_nonneg (rocIndicator_nonneg _ _),
    Real.norm_of_nonneg ENNReal.toReal_nonneg]
  exact mul_le_of_le_one_left ENNReal.toReal_nonneg (rocIndicator_le_one _ _)

private lemma rocIndicator_convex_comb_le_max {a b r₁ r₂ : ℝ} (_hr₁ : 0 ≤ r₁) (_hr₂ : 0 ≤ r₂) :
    rocIndicator a b * r₁ + rocIndicator b a * r₂ ≤ max r₁ r₂ := by
  have h1 := mul_le_mul_of_nonneg_left (le_max_left r₁ r₂) (rocIndicator_nonneg a b)
  have h2 := mul_le_mul_of_nonneg_left (le_max_right r₁ r₂) (rocIndicator_nonneg b a)
  calc rocIndicator a b * r₁ + rocIndicator b a * r₂
      ≤ rocIndicator a b * max r₁ r₂ + rocIndicator b a * max r₁ r₂ := add_le_add h1 h2
    _ = (rocIndicator a b + rocIndicator b a) * max r₁ r₂ := by ring
    _ = max r₁ r₂ := by rw [rocIndicator_add_swap, one_mul]

private lemma rocIndicator_convex_comb_eq_max {γ : ℝ → ℝ}
    (hγ_mono : StrictMonoOn γ (Set.Ici 0)) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) :
    rocIndicator (γ r₁) (γ r₂) * r₁ + rocIndicator (γ r₂) (γ r₁) * r₂ = max r₁ r₂ := by
  rcases lt_trichotomy r₂ r₁ with hlt | rfl | hgt
  · have hg : γ r₂ < γ r₁ := hγ_mono hr₂ hr₁ hlt
    rw [rocIndicator_of_lt hg, rocIndicator_of_gt hg, one_mul, zero_mul, add_zero,
      max_eq_left hlt.le]
  · rw [rocIndicator_self, max_self]; ring
  · have hg : γ r₁ < γ r₂ := hγ_mono hr₁ hr₂ hgt
    rw [rocIndicator_of_gt hg, rocIndicator_of_lt hg, zero_mul, one_mul, zero_add,
      max_eq_right hgt.le]

private lemma distributionalAuc_map_eq_half_symm {PPos PNeg : Measure 𝒳}
    [IsProbabilityMeasure PPos] [IsProbabilityMeasure PNeg] (hPQ : PPos ≪ PNeg)
    {t : 𝒳 → ℝ} (ht : Measurable t) :
    distributionalAuc (PPos.map t) (PNeg.map t) = (1 / 2 : ℝ) *
      ∫ p : 𝒳 × 𝒳, (rocIndicator (t p.1) (t p.2) * (PPos.rnDeriv PNeg p.1).toReal +
        rocIndicator (t p.2) (t p.1) * (PPos.rnDeriv PNeg p.2).toReal) ∂(PNeg.prod PNeg) := by
  have hint₁ := integrable_rocIndicator_comp_mul_rnDeriv (PPos := PPos) (PNeg := PNeg) ht
  have hint₂ := integrable_rocIndicator_comp_swap_mul_rnDeriv (PPos := PPos) (PNeg := PNeg) ht
  have hprod : distributionalAuc (PPos.map t) (PNeg.map t) =
      ∫ p : 𝒳 × 𝒳, rocIndicator (t p.1) (t p.2) *
        (PPos.rnDeriv PNeg p.1).toReal ∂(PNeg.prod PNeg) := by
    rw [distributionalAuc_map_eq_double_integral PPos PNeg ht]
    have hwd : (PNeg.withDensity (PPos.rnDeriv PNeg)) = PPos :=
      Measure.withDensity_rnDeriv_eq PPos PNeg hPQ
    calc ∫ x, (∫ y, rocIndicator (t x) (t y) ∂PNeg) ∂PPos
        = ∫ x, (∫ y, rocIndicator (t x) (t y) ∂PNeg) ∂(PNeg.withDensity (PPos.rnDeriv PNeg)) := by
          rw [hwd]
      _ = ∫ x, (PPos.rnDeriv PNeg x).toReal • (∫ y, rocIndicator (t x) (t y) ∂PNeg) ∂PNeg :=
          integral_withDensity_eq_integral_toReal_smul (PPos.measurable_rnDeriv PNeg)
            (PPos.rnDeriv_lt_top PNeg) _
      _ = ∫ x, (∫ y, rocIndicator (t x) (t y) * (PPos.rnDeriv PNeg x).toReal ∂PNeg) ∂PNeg := by
          refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
          dsimp only; rw [smul_eq_mul, mul_comm, ← integral_mul_const]
      _ = ∫ p : 𝒳 × 𝒳, rocIndicator (t p.1) (t p.2) *
            (PPos.rnDeriv PNeg p.1).toReal ∂(PNeg.prod PNeg) :=
          (integral_prod _ hint₁).symm
  have hswap : ∫ p : 𝒳 × 𝒳, rocIndicator (t p.1) (t p.2) *
        (PPos.rnDeriv PNeg p.1).toReal ∂(PNeg.prod PNeg) =
      ∫ p : 𝒳 × 𝒳, rocIndicator (t p.2) (t p.1) *
        (PPos.rnDeriv PNeg p.2).toReal ∂(PNeg.prod PNeg) := by
    simpa only [Prod.fst_swap, Prod.snd_swap] using
      (integral_prod_swap (μ := PNeg) (ν := PNeg) (fun p : 𝒳 × 𝒳 ↦
        rocIndicator (t p.1) (t p.2) * (PPos.rnDeriv PNeg p.1).toReal)).symm
  have hsum := integral_add hint₁ hint₂
  rw [← hswap] at hsum
  rw [hprod]
  linarith [hsum]

/-- **Neyman–Pearson AUC upper bound (Eq. (10))**: for `PPos ≪ PNeg`, any measurable score
`t : 𝒳 → ℝ` has `distributionalAuc (PPos.map t) (PNeg.map t)` bounded by
`(1 / 2) * ∫ p, max (r p.1) (r p.2) ∂(PNeg.prod PNeg)` with
`r x = (PPos.rnDeriv PNeg x).toReal`. -/
theorem distributionalAuc_le_optimal {PPos PNeg : Measure 𝒳} [IsProbabilityMeasure PPos]
    [IsProbabilityMeasure PNeg] (hPQ : PPos ≪ PNeg) {t : 𝒳 → ℝ} (ht : Measurable t) :
    distributionalAuc (PPos.map t) (PNeg.map t) ≤
      (1 / 2 : ℝ) * ∫ p : 𝒳 × 𝒳,
        max (PPos.rnDeriv PNeg p.1).toReal (PPos.rnDeriv PNeg p.2).toReal ∂(PNeg.prod PNeg) := by
  have hint₁ := integrable_rocIndicator_comp_mul_rnDeriv (PPos := PPos) (PNeg := PNeg) ht
  have hint₂ := integrable_rocIndicator_comp_swap_mul_rnDeriv (PPos := PPos) (PNeg := PNeg) ht
  have hrn : Integrable (fun x ↦ (PPos.rnDeriv PNeg x).toReal) PNeg :=
    Measure.integrable_toReal_rnDeriv
  have hmax_int : Integrable (fun p : 𝒳 × 𝒳 ↦
      max (PPos.rnDeriv PNeg p.1).toReal (PPos.rnDeriv PNeg p.2).toReal) (PNeg.prod PNeg) :=
    ((hrn.comp_fst (ν := PNeg)).add (hrn.comp_snd (μ := PNeg))).mono'
      (((PPos.measurable_rnDeriv PNeg).ennreal_toReal.comp measurable_fst).max
        ((PPos.measurable_rnDeriv PNeg).ennreal_toReal.comp measurable_snd)).aestronglyMeasurable
      (ae_of_all _ fun p ↦ by
        have h1 := ENNReal.toReal_nonneg (a := PPos.rnDeriv PNeg p.1)
        have h2 := ENNReal.toReal_nonneg (a := PPos.rnDeriv PNeg p.2)
        simp only [Pi.add_apply]
        rw [Real.norm_of_nonneg (le_max_of_le_left h1)]
        exact max_le (le_add_of_nonneg_right h2) (le_add_of_nonneg_left h1))
  rw [distributionalAuc_map_eq_half_symm hPQ ht]
  refine mul_le_mul_of_nonneg_left (integral_mono (hint₁.add hint₂) hmax_int fun p ↦ ?_)
    (by norm_num)
  exact rocIndicator_convex_comb_le_max ENNReal.toReal_nonneg ENNReal.toReal_nonneg

/-- **Neyman–Pearson AUC attainment (Eq. (10))**: any score `tStar =ᵐ[PNeg] γ ∘ r` with
`StrictMonoOn γ (Set.Ici 0)` attains the optimal AUC `(1 / 2) * ∫ max (r p.1) (r p.2) ∂(PNeg²)`. -/
theorem distributionalAuc_optimal_eq {PPos PNeg : Measure 𝒳} [IsProbabilityMeasure PPos]
    [IsProbabilityMeasure PNeg] (hPQ : PPos ≪ PNeg) {γ : ℝ → ℝ}
    (hγ_mono : StrictMonoOn γ (Set.Ici 0)) {tStar : 𝒳 → ℝ} (htStar_m : Measurable tStar)
    (htStar_ae : tStar =ᵐ[PNeg] fun x ↦ γ (PPos.rnDeriv PNeg x).toReal) :
    distributionalAuc (PPos.map tStar) (PNeg.map tStar) =
      (1 / 2 : ℝ) * ∫ p : 𝒳 × 𝒳,
        max (PPos.rnDeriv PNeg p.1).toReal (PPos.rnDeriv PNeg p.2).toReal ∂(PNeg.prod PNeg) := by
  rw [distributionalAuc_map_eq_half_symm hPQ htStar_m]
  congr 1
  refine integral_congr_ae ?_
  have h1 : (fun p : 𝒳 × 𝒳 ↦ tStar p.1) =ᵐ[PNeg.prod PNeg]
      fun p ↦ γ (PPos.rnDeriv PNeg p.1).toReal :=
    (Measure.quasiMeasurePreserving_fst (μ := PNeg) (ν := PNeg)).ae htStar_ae
  have h2 : (fun p : 𝒳 × 𝒳 ↦ tStar p.2) =ᵐ[PNeg.prod PNeg]
      fun p ↦ γ (PPos.rnDeriv PNeg p.2).toReal :=
    (Measure.quasiMeasurePreserving_snd (μ := PNeg) (ν := PNeg)).ae htStar_ae
  filter_upwards [h1, h2] with p hp1 hp2
  rw [hp1, hp2]
  exact rocIndicator_convex_comb_eq_max hγ_mono ENNReal.toReal_nonneg ENNReal.toReal_nonneg

/-- **Neyman–Pearson AUC comparison**: for `PPos ≪ PNeg` and `tStar =ᵐ[PNeg] γ ∘ rnDeriv`
(`StrictMonoOn γ (Set.Ici 0)`), `distributionalAuc (PPos.map t) (PNeg.map t) ≤
distributionalAuc (PPos.map tStar) (PNeg.map tStar)` for every measurable `t`. -/
theorem distributionalAuc_map_le_optimal {PPos PNeg : Measure 𝒳} [IsProbabilityMeasure PPos]
    [IsProbabilityMeasure PNeg] (hPQ : PPos ≪ PNeg) {γ : ℝ → ℝ}
    (hγ_mono : StrictMonoOn γ (Set.Ici 0)) {tStar : 𝒳 → ℝ} (htStar_m : Measurable tStar)
    (htStar_ae : tStar =ᵐ[PNeg] fun x ↦ γ (PPos.rnDeriv PNeg x).toReal)
    {t : 𝒳 → ℝ} (ht_m : Measurable t) :
    distributionalAuc (PPos.map t) (PNeg.map t) ≤
      distributionalAuc (PPos.map tStar) (PNeg.map tStar) :=
  (distributionalAuc_le_optimal hPQ ht_m).trans_eq
    (distributionalAuc_optimal_eq hPQ hγ_mono htStar_m htStar_ae).symm

/-- **Eq. (10), part (i)**: `AUC* = sup_{t measurable} distributionalAuc (PPos.map t) (PNeg.map t)`,
attained by `tStar =ᵐ[PNeg] γ ∘ (PPos.rnDeriv PNeg).toReal`. -/
theorem distributionalAuc_optimal_eq_sSup {PPos PNeg : Measure 𝒳} [IsProbabilityMeasure PPos]
    [IsProbabilityMeasure PNeg] (hPQ : PPos ≪ PNeg) {γ : ℝ → ℝ}
    (hγ_mono : StrictMonoOn γ (Set.Ici 0)) {tStar : 𝒳 → ℝ} (htStar_m : Measurable tStar)
    (htStar_ae : tStar =ᵐ[PNeg] fun x ↦ γ (PPos.rnDeriv PNeg x).toReal) :
    distributionalAuc (PPos.map tStar) (PNeg.map tStar) =
      sSup ((fun t : 𝒳 → ℝ ↦ distributionalAuc (PPos.map t) (PNeg.map t)) ''
        {t : 𝒳 → ℝ | Measurable t}) := by
  have hmem : distributionalAuc (PPos.map tStar) (PNeg.map tStar) ∈
      (fun t : 𝒳 → ℝ ↦ distributionalAuc (PPos.map t) (PNeg.map t)) ''
        {t : 𝒳 → ℝ | Measurable t} := ⟨tStar, htStar_m, rfl⟩
  have hbdd : BddAbove ((fun t : 𝒳 → ℝ ↦ distributionalAuc (PPos.map t) (PNeg.map t)) ''
      {t : 𝒳 → ℝ | Measurable t}) :=
    ⟨distributionalAuc (PPos.map tStar) (PNeg.map tStar), by
      rintro _ ⟨t, ht, rfl⟩
      exact distributionalAuc_map_le_optimal hPQ hγ_mono htStar_m htStar_ae ht⟩
  exact le_antisymm (le_csSup hbdd hmem)
    (csSup_le ⟨_, hmem⟩ fun _ ⟨t, ht, hy⟩ ↦
      hy ▸ distributionalAuc_map_le_optimal hPQ hγ_mono htStar_m htStar_ae ht)

/-- **Eq. (10), part (i) for `ν`-densities**: specialization of `distributionalAuc_optimal_eq_sSup`
to `ν`-probability densities `pPos, pNeg` (`PPos ≪ PNeg`) and `tStar =ᵐ[PNeg] γ ∘ (pPos / pNeg)`. -/
theorem distributionalAuc_optimal_eq_sSup_withDensity {ν : Measure 𝒳} [SigmaFinite ν]
    {PPos PNeg : Measure 𝒳} [IsProbabilityMeasure PPos] [IsProbabilityMeasure PNeg]
    {pPos pNeg : 𝒳 → ℝ}
    (hPPos : PPos = ν.withDensity fun x ↦ ENNReal.ofReal (pPos x))
    (hPNeg : PNeg = ν.withDensity fun x ↦ ENNReal.ofReal (pNeg x))
    (hpPos_m : AEMeasurable pPos ν) (hpNeg_m : AEMeasurable pNeg ν)
    (hpPos_nn : 0 ≤ᵐ[ν] pPos) (hpNeg_nn : 0 ≤ᵐ[ν] pNeg) (hPQ : PPos ≪ PNeg)
    {γ : ℝ → ℝ} (hγ_mono : StrictMonoOn γ (Set.Ici 0)) {tStar : 𝒳 → ℝ}
    (htStar_m : Measurable tStar) (htStar_ae : tStar =ᵐ[PNeg] fun x ↦ γ (pPos x / pNeg x)) :
    distributionalAuc (PPos.map tStar) (PNeg.map tStar) =
      sSup ((fun t : 𝒳 → ℝ ↦ distributionalAuc (PPos.map t) (PNeg.map t)) ''
        {t : 𝒳 → ℝ | Measurable t}) := by
  have hdata := toReal_rnDeriv_eq_div_withDensity hPPos hPNeg hpPos_m hpNeg_m hpPos_nn hpNeg_nn
  have htStar_rn : tStar =ᵐ[PNeg] fun x ↦ γ (PPos.rnDeriv PNeg x).toReal := by
    filter_upwards [htStar_ae, hdata] with x h1 h2; rw [h1, h2]
  exact distributionalAuc_optimal_eq_sSup hPQ hγ_mono htStar_m htStar_rn

/-- Surrogate lower bound for distributional AUC (**Eq. (10)**, inner inequality `(ii)`): whenever
`L a b ≤ rocIndicator a b` (in particular whenever `L a b ≤ 1(a > b)`),
`∫ p, L (t p.1) (t p.2) ∂(PPos.prod PNeg) ≤ distributionalAuc (PPos.map t) (PNeg.map t)`. -/
theorem distributionalAuc_lowerbound_of_le_rocIndicator (PPos PNeg : Measure 𝒳)
    [IsProbabilityMeasure PPos] [IsProbabilityMeasure PNeg] (L : ℝ → ℝ → ℝ)
    (hL_le : ∀ a b : ℝ, L a b ≤ rocIndicator a b) {t : 𝒳 → ℝ} (ht : Measurable t)
    (hL_int : Integrable (fun p : 𝒳 × 𝒳 ↦ L (t p.1) (t p.2)) (PPos.prod PNeg)) :
    ∫ p : 𝒳 × 𝒳, L (t p.1) (t p.2) ∂(PPos.prod PNeg) ≤
      distributionalAuc (PPos.map t) (PNeg.map t) := by
  rw [distributionalAuc_def, Measure.map_prod_map PPos PNeg ht ht,
    integral_map (ht.prodMap ht).aemeasurable measurable_rocIndicator.aestronglyMeasurable]
  have hint_roc : Integrable (fun p : 𝒳 × 𝒳 ↦ rocIndicator (t p.1) (t p.2)) (PPos.prod PNeg) := by
    refine Integrable.of_bound
      ((measurable_rocIndicator.comp (ht.prodMap ht)).aestronglyMeasurable) 1 ?_
    filter_upwards with p
    rw [Real.norm_of_nonneg (rocIndicator_nonneg _ _)]
    exact rocIndicator_le_one _ _
  exact integral_mono hL_int hint_roc fun p ↦ hL_le (t p.1) (t p.2)

/-- **Eq. (10) (`\label{eq.auc.lowerbound}`)**: supremum over a hypothesis class `ℱ'` of a
surrogate lower bound `L ≤ rocIndicator` is bounded above by the optimal AUC `AUC*`. -/
theorem sSup_surrogate_le_distributionalAuc_optimal {PPos PNeg : Measure 𝒳}
    [IsProbabilityMeasure PPos] [IsProbabilityMeasure PNeg] (hPQ : PPos ≪ PNeg)
    {γ : ℝ → ℝ} (hγ_mono : StrictMonoOn γ (Set.Ici 0)) {tStar : 𝒳 → ℝ}
    (htStar_m : Measurable tStar)
    (htStar_ae : tStar =ᵐ[PNeg] fun x ↦ γ (PPos.rnDeriv PNeg x).toReal)
    (L : ℝ → ℝ → ℝ) (hL_le : ∀ a b : ℝ, L a b ≤ rocIndicator a b)
    (ℱ' : Set (𝒳 → ℝ)) (hne : ℱ'.Nonempty) (hℱ'_m : ∀ t ∈ ℱ', Measurable t)
    (hℱ'_int : ∀ t ∈ ℱ', Integrable (fun p : 𝒳 × 𝒳 ↦ L (t p.1) (t p.2)) (PPos.prod PNeg)) :
    sSup ((fun t : 𝒳 → ℝ ↦ ∫ p : 𝒳 × 𝒳, L (t p.1) (t p.2) ∂(PPos.prod PNeg)) '' ℱ') ≤
      distributionalAuc (PPos.map tStar) (PNeg.map tStar) := by
  obtain ⟨t₀, ht₀⟩ := hne
  refine csSup_le ⟨_, t₀, ht₀, rfl⟩ ?_
  rintro _ ⟨t, ht, rfl⟩
  exact (distributionalAuc_lowerbound_of_le_rocIndicator PPos PNeg L hL_le (hℱ'_m t ht)
    (hℱ'_int t ht)).trans (distributionalAuc_map_le_optimal hPQ hγ_mono htStar_m htStar_ae
    (hℱ'_m t ht))

omit [MeasurableSpace 𝒳] in
/-- **Eq. (10b) (`\label{eq.auc.max.empirical}`)**: the empirical surrogate objective over samples
`(xPos, xNeg)` lower bounds the Wilcoxon–Mann–Whitney empirical AUC `empiricalAuc`. -/
theorem empiricalAuc_lowerbound_of_le_rocIndicator {nPos nNeg : ℕ}
    (xPos : Fin nPos → 𝒳) (xNeg : Fin nNeg → 𝒳) (L : ℝ → ℝ → ℝ)
    (hL_le : ∀ a b : ℝ, L a b ≤ rocIndicator a b) (t : 𝒳 → ℝ) :
    (∑ i : Fin nPos, ∑ j : Fin nNeg, L (t (xPos i)) (t (xNeg j))) /
        ((nPos : ℝ) * (nNeg : ℝ)) ≤
      empiricalAuc (t ∘ xPos) (t ∘ xNeg) := by
  rw [empiricalAuc_def, Fintype.card_fin, Fintype.card_fin]
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hL_le _ _) (by positivity)

/-- Concrete Section 5.1 / 6.2 squared AUC surrogate `L(a, b) = 1 - (1 - (a - b)) ^ 2`. -/
def sqRocSurrogate (a b : ℝ) : ℝ := 1 - (1 - (a - b)) ^ 2

/-- Function-level unfolding of `sqRocSurrogate`. -/
theorem sqRocSurrogate_def : sqRocSurrogate = fun a b ↦ 1 - (1 - (a - b)) ^ 2 := rfl

/-- Pointwise evaluation of `sqRocSurrogate`. -/
@[simp, grind =]
theorem sqRocSurrogate_apply (a b : ℝ) : sqRocSurrogate a b = 1 - (1 - (a - b)) ^ 2 := rfl

/-- `sqRocSurrogate a b` is a continuous lower bound of `1(a > b)` and hence of
`rocIndicator a b`. -/
theorem sqRocSurrogate_le_ite_gt (a b : ℝ) :
    sqRocSurrogate a b ≤ if b < a then (1 : ℝ) else 0 := by
  rw [sqRocSurrogate_apply]
  split_ifs with h
  · linarith [sq_nonneg (1 - (a - b))]
  · have hge : 1 ≤ 1 - (a - b) := by linarith
    have hsq : 1 ≤ (1 - (a - b)) ^ 2 := by nlinarith
    linarith

/-- `sqRocSurrogate a b ≤ rocIndicator a b` for all real scores `a, b`. -/
theorem sqRocSurrogate_le_rocIndicator (a b : ℝ) : sqRocSurrogate a b ≤ rocIndicator a b := by
  refine (sqRocSurrogate_le_ite_gt a b).trans ?_
  rcases lt_trichotomy b a with h | rfl | h
  · simp [h]
  · simp [rocIndicator_self]
  · simp [rocIndicator_of_gt h, not_lt.mpr h.le]

/-- Joint continuity and concavity of `sqRocSurrogate` on `ℝ × ℝ`. -/
theorem concaveOn_sqRocSurrogate :
    Continuous (fun p : ℝ × ℝ ↦ sqRocSurrogate p.1 p.2) ∧
      ConcaveOn ℝ Set.univ (fun p : ℝ × ℝ ↦ sqRocSurrogate p.1 p.2) := by
  refine ⟨by simp only [sqRocSurrogate_apply]; fun_prop,
    ⟨convex_univ, fun p _ q _ a b ha hb hab ↦ ?_⟩⟩
  simp only [sqRocSurrogate_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul]
  have hb_eq : b = 1 - a := by linarith
  subst hb_eq
  have hid : (1 - (1 - ((a * p.1 + (1 - a) * q.1) - (a * p.2 + (1 - a) * q.2))) ^ 2) -
      (a * (1 - (1 - (p.1 - p.2)) ^ 2) + (1 - a) * (1 - (1 - (q.1 - q.2)) ^ 2)) =
      a * (1 - a) * ((p.1 - p.2) - (q.1 - q.2)) ^ 2 := by ring
  linarith [hid, mul_nonneg (mul_nonneg ha hb) (sq_nonneg ((p.1 - p.2) - (q.1 - q.2)))]

end OptimalAuc

/-! ### Section 5.2: Mixture score parameterization and Eq. (11) surface integral -/

section MixtureParameterization

/-- Negative-class `α`-mixture CDF: `(1 - α) * cdf μNeg τ + α * cdf μPos τ`. -/
noncomputable def mixtureCdfNeg (μPos μNeg : Measure ℝ) (τ α : ℝ) : ℝ :=
  (1 - α) * cdf μNeg τ + α * cdf μPos τ

/-- Positive-class `α`-mixture CDF: `α * cdf μNeg τ + (1 - α) * cdf μPos τ`. -/
noncomputable def mixtureCdfPos (μPos μNeg : Measure ℝ) (τ α : ℝ) : ℝ :=
  α * cdf μNeg τ + (1 - α) * cdf μPos τ

/-- Negative-class `α`-mixture survival (`FPR`): `1 - mixtureCdfNeg μPos μNeg τ α`. -/
noncomputable def mixtureSurvivalNeg (μPos μNeg : Measure ℝ) (τ α : ℝ) : ℝ :=
  1 - mixtureCdfNeg μPos μNeg τ α

/-- Positive-class `α`-mixture survival (`TPR`): `1 - mixtureCdfPos μPos μNeg τ α`. -/
noncomputable def mixtureSurvivalPos (μPos μNeg : Measure ℝ) (τ α : ℝ) : ℝ :=
  1 - mixtureCdfPos μPos μNeg τ α

/-- Parameterized ROC coordinate `r(τ, α) = (tildeF_-*(τ, α), tildeF_+*(τ, α))` of Section 5.2. -/
noncomputable def mixtureRocPoint (μPos μNeg : Measure ℝ) (τ α : ℝ) : ℝ × ℝ :=
  (mixtureSurvivalNeg μPos μNeg τ α, mixtureSurvivalPos μPos μNeg τ α)

@[simp, grind =] theorem mixtureCdfNeg_apply (μPos μNeg : Measure ℝ) (τ α : ℝ) :
    mixtureCdfNeg μPos μNeg τ α = (1 - α) * cdf μNeg τ + α * cdf μPos τ := rfl

@[simp, grind =] theorem mixtureCdfPos_apply (μPos μNeg : Measure ℝ) (τ α : ℝ) :
    mixtureCdfPos μPos μNeg τ α = α * cdf μNeg τ + (1 - α) * cdf μPos τ := rfl

@[simp, grind =] theorem mixtureSurvivalNeg_apply (μPos μNeg : Measure ℝ) (τ α : ℝ) :
    mixtureSurvivalNeg μPos μNeg τ α = 1 - mixtureCdfNeg μPos μNeg τ α := rfl

@[simp, grind =] theorem mixtureSurvivalPos_apply (μPos μNeg : Measure ℝ) (τ α : ℝ) :
    mixtureSurvivalPos μPos μNeg τ α = 1 - mixtureCdfPos μPos μNeg τ α := rfl

@[simp, grind =] theorem mixtureRocPoint_apply (μPos μNeg : Measure ℝ) (τ α : ℝ) :
    mixtureRocPoint μPos μNeg τ α =
      (mixtureSurvivalNeg μPos μNeg τ α, mixtureSurvivalPos μPos μNeg τ α) := rfl

/-- At `α = 0`, `mixtureRocPoint` traces `(survivalFun μNeg τ, survivalFun μPos τ)`. -/
theorem mixtureRocPoint_zero (μPos μNeg : Measure ℝ) (τ : ℝ) :
    mixtureRocPoint μPos μNeg τ 0 = (survivalFun μNeg τ, survivalFun μPos τ) := by
  simp [mixtureRocPoint_apply, mixtureSurvivalNeg_apply, mixtureSurvivalPos_apply,
    mixtureCdfNeg_apply, mixtureCdfPos_apply, survivalFun_def]

/-- At `α = 1 / 2`, `mixtureRocPoint` lies on the ROC diagonal `((s₁ + s₂)/2, (s₁ + s₂)/2)`. -/
theorem mixtureRocPoint_half (μPos μNeg : Measure ℝ) (τ : ℝ) :
    mixtureRocPoint μPos μNeg τ (1 / 2) =
      (1 - (cdf μNeg τ + cdf μPos τ) / 2, 1 - (cdf μNeg τ + cdf μPos τ) / 2) := by
  simp only [mixtureRocPoint_apply, mixtureSurvivalNeg_apply, mixtureSurvivalPos_apply,
    mixtureCdfNeg_apply, mixtureCdfPos_apply]
  ext <;> ring

/-- At fixed `τ₀` and varying `α ∈ [0, 1 / 2]`, `mixtureRocPoint μPos μNeg τ₀ α` is the affine
convex-combination segment connecting `r(τ₀, 0)` and `r(τ₀, 1 / 2)`. -/
theorem mixtureRocPoint_eq_affine_segment (μPos μNeg : Measure ℝ) (τ₀ α : ℝ) :
    mixtureRocPoint μPos μNeg τ₀ α =
      (1 - 2 * α) • mixtureRocPoint μPos μNeg τ₀ 0 +
        (2 * α) • mixtureRocPoint μPos μNeg τ₀ (1 / 2) := by
  ext <;> simp only [mixtureRocPoint_apply, mixtureSurvivalNeg_apply, mixtureSurvivalPos_apply,
    mixtureCdfNeg_apply, mixtureCdfPos_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul] <;> ring

/-- **Stochastic dominance of optimal scores**: whenever `PPos ≪ PNeg` and
`tStar =ᵐ[PNeg] γ ∘ (PPos.rnDeriv PNeg).toReal` (`StrictMonoOn γ (Set.Ici 0)`),
`cdf (PPos.map tStar) τ ≤ cdf (PNeg.map tStar) τ` for every threshold `τ : ℝ`. -/
theorem cdf_map_optimal_le {𝒳 : Type*} [MeasurableSpace 𝒳] {PPos PNeg : Measure 𝒳}
    [IsProbabilityMeasure PPos] [IsProbabilityMeasure PNeg] (hPQ : PPos ≪ PNeg)
    {γ : ℝ → ℝ} (hγ_mono : StrictMonoOn γ (Set.Ici 0)) {tStar : 𝒳 → ℝ} (htStar_m : Measurable tStar)
    (htStar_ae : tStar =ᵐ[PNeg] fun x ↦ γ (PPos.rnDeriv PNeg x).toReal) (τ : ℝ) :
    cdf (PPos.map tStar) τ ≤ cdf (PNeg.map tStar) τ := by
  classical
  have _ : IsProbabilityMeasure (PPos.map tStar) :=
    (Measure.isProbabilityMeasure_map_iff htStar_m.aemeasurable).mpr inferInstance
  have _ : IsProbabilityMeasure (PNeg.map tStar) :=
    (Measure.isProbabilityMeasure_map_iff htStar_m.aemeasurable).mpr inferInstance
  let E : Set 𝒳 := tStar ⁻¹' Set.Ioi τ
  have hE_m : MeasurableSet E := measurableSet_Ioi.preimage htStar_m
  have hcompl_eq : Eᶜ = tStar ⁻¹' Set.Iic τ := by ext x; simp [E]
  have hcdf_eq (P : Measure 𝒳) [IsProbabilityMeasure P] :
      cdf (P.map tStar) τ = P.real Eᶜ := by
    rw [cdf_eq_real, map_measureReal_apply htStar_m measurableSet_Iic, hcompl_eq]
  have hreal_compl (P : Measure 𝒳) [IsProbabilityMeasure P] : P.real Eᶜ = 1 - P.real E := by
    rw [measureReal_compl hE_m, probReal_univ]
  have hrn_int : Integrable (fun x ↦ (PPos.rnDeriv PNeg x).toReal) PNeg :=
    Measure.integrable_toReal_rnDeriv
  have hwd : PNeg.withDensity (PPos.rnDeriv PNeg) = PPos :=
    Measure.withDensity_rnDeriv_eq PPos PNeg hPQ
  have hreal_PPos (A : Set 𝒳) (hA : MeasurableSet A) :
      PPos.real A = ∫ x, A.indicator (fun _ ↦ (1 : ℝ)) x * (PPos.rnDeriv PNeg x).toReal ∂PNeg := by
    calc PPos.real A
        = ∫ x, A.indicator (fun _ ↦ (1 : ℝ)) x ∂PPos := by
          rw [integral_indicator hA, setIntegral_const, smul_eq_mul, mul_one]
      _ = ∫ x, A.indicator (fun _ ↦ (1 : ℝ)) x ∂(PNeg.withDensity (PPos.rnDeriv PNeg)) := by
          rw [hwd]
      _ = ∫ x, (PPos.rnDeriv PNeg x).toReal • A.indicator (fun _ ↦ (1 : ℝ)) x ∂PNeg :=
          integral_withDensity_eq_integral_toReal_smul (PPos.measurable_rnDeriv PNeg)
            (PPos.rnDeriv_lt_top PNeg) _
      _ = ∫ x, A.indicator (fun _ ↦ (1 : ℝ)) x * (PPos.rnDeriv PNeg x).toReal ∂PNeg := by
          refine integral_congr_ae (ae_of_all _ fun x ↦ ?_); simp [mul_comm]
  have hreal_PNeg (A : Set 𝒳) (hA : MeasurableSet A) :
      PNeg.real A = ∫ x, A.indicator (fun _ ↦ (1 : ℝ)) x ∂PNeg := by
    rw [integral_indicator hA, setIntegral_const, smul_eq_mul, mul_one]
  have hA_int (A : Set 𝒳) (hA : MeasurableSet A) :
      Integrable (fun x ↦ A.indicator (fun _ ↦ (1 : ℝ)) x *
        (PPos.rnDeriv PNeg x).toReal) PNeg := by
    refine hrn_int.mono' ((measurable_const.indicator hA).mul
      (PPos.measurable_rnDeriv PNeg).ennreal_toReal).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [norm_mul, Set.indicator_apply]
    split_ifs <;> simp [abs_of_nonneg ENNReal.toReal_nonneg]
  have hB_int (A : Set 𝒳) (hA : MeasurableSet A) :
      Integrable (fun x ↦ A.indicator (fun _ ↦ (1 : ℝ)) x) PNeg :=
    (integrable_const (1 : ℝ)).indicator hA
  let S_set : Set ℝ := {u : ℝ | 0 ≤ u ∧ τ < γ u}
  by_cases hS_ne : S_set.Nonempty
  · let k := sInf S_set
    have hS_bdd : BddBelow S_set := ⟨0, fun _ hu ↦ hu.1⟩
    rcases le_or_gt 1 k with hk_ge | hk_lt
    · have hE_le : PNeg.real E ≤ PPos.real E := by
        rw [hreal_PNeg E hE_m, hreal_PPos E hE_m]
        refine integral_mono_ae (hB_int E hE_m) (hA_int E hE_m) ?_
        filter_upwards [htStar_ae] with x hx
        by_cases hxE : x ∈ E
        · have hτ : τ < γ (PPos.rnDeriv PNeg x).toReal := by
            simpa [E, hx] using hxE
          have hk_le : k ≤ (PPos.rnDeriv PNeg x).toReal :=
            csInf_le hS_bdd ⟨ENNReal.toReal_nonneg, hτ⟩
          simp only [Set.indicator_of_mem hxE]
          linarith
        · simp [Set.indicator_of_notMem hxE]
      rw [hcdf_eq PPos, hcdf_eq PNeg, hreal_compl PPos, hreal_compl PNeg]
      linarith
    · rw [hcdf_eq PPos, hcdf_eq PNeg, hreal_PPos Eᶜ hE_m.compl, hreal_PNeg Eᶜ hE_m.compl]
      refine integral_mono_ae (hA_int Eᶜ hE_m.compl) (hB_int Eᶜ hE_m.compl) ?_
      filter_upwards [htStar_ae] with x hx
      by_cases hxEc : x ∈ Eᶜ
      · have hτ : γ (PPos.rnDeriv PNeg x).toReal ≤ τ := by
          have hn : ¬ (τ < tStar x) := hxEc
          rwa [hx, not_lt] at hn
        have hr_le_k : (PPos.rnDeriv PNeg x).toReal ≤ k := by
          by_contra! hgt
          obtain ⟨u, hu_mem, hu_lt⟩ := (csInf_lt_iff hS_bdd hS_ne).mp hgt
          exact (hu_mem.2.trans (hγ_mono hu_mem.1 ENNReal.toReal_nonneg hu_lt)).not_ge hτ
        simp only [Set.indicator_of_mem hxEc]
        linarith
      · simp [Set.indicator_of_notMem hxEc]
  · have hE_null_neg : PNeg E = 0 := by
      refine measure_mono_null (fun (x : 𝒳) (hxE : x ∈ E) ↦ ?_) (ae_iff.mp htStar_ae)
      intro heq
      apply hS_ne
      refine ⟨(PPos.rnDeriv PNeg x).toReal, ENNReal.toReal_nonneg, ?_⟩
      simpa [E, heq] using hxE
    have hE_null_pos : PPos E = 0 := hPQ hE_null_neg
    have hE_r_pos : PPos.real E = 0 := by simp [measureReal_def, hE_null_pos]
    have hE_r_neg : PNeg.real E = 0 := by simp [measureReal_def, hE_null_neg]
    rw [hcdf_eq PPos, hcdf_eq PNeg, hreal_compl PPos, hreal_compl PNeg, hE_r_pos, hE_r_neg]

/-- Norm of the planar cross product `|(a₁, a₂, 0) × (b₁, b₂, 0)| = |a₁ b₂ - a₂ b₁|`. -/
def planarCrossNorm (a b : ℝ × ℝ) : ℝ := |a.1 * b.2 - a.2 * b.1|

/-- `τ`-partial derivative vector `∂_τ r(τ, α)` of `mixtureRocPoint` under densities
`fPos, fNeg`. -/
def mixtureDt (fPos fNeg : ℝ → ℝ) (τ α : ℝ) : ℝ × ℝ :=
  (-((1 - α) * fNeg τ + α * fPos τ), -(α * fNeg τ + (1 - α) * fPos τ))

/-- `α`-partial derivative vector `∂_α r(τ, α)` of `mixtureRocPoint`. -/
def mixtureDalpha (FPos FNeg : ℝ → ℝ) (τ : ℝ) : ℝ × ℝ :=
  (FNeg τ - FPos τ, FPos τ - FNeg τ)

/-- Derivative wrt `τ` of `mixtureSurvivalNeg` under densities `fPos, fNeg` continuous at `τ`. -/
theorem hasDerivAt_mixtureSurvivalNeg_tau {μPos μNeg : Measure ℝ} [IsProbabilityMeasure μPos]
    [IsProbabilityMeasure μNeg] {fPos fNeg : ℝ → ℝ}
    (hμPos : μPos = volume.withDensity fun t ↦ ENNReal.ofReal (fPos t))
    (hμNeg : μNeg = volume.withDensity fun t ↦ ENNReal.ofReal (fNeg t))
    (hfPos_m : AEMeasurable fPos) (hfNeg_m : AEMeasurable fNeg)
    (hfPos_nn : 0 ≤ᵐ[volume] fPos) (hfNeg_nn : 0 ≤ᵐ[volume] fNeg) {τ α : ℝ}
    (hfPos_c : ContinuousAt fPos τ) (hfNeg_c : ContinuousAt fNeg τ) :
    HasDerivAt (fun t ↦ mixtureSurvivalNeg μPos μNeg t α) (mixtureDt fPos fNeg τ α).1 τ := by
  have hdNeg := TauCeti.Probability.hasDerivAt_cdf_of_eq_withDensity hμNeg hfNeg_m hfNeg_nn hfNeg_c
  have hdPos := TauCeti.Probability.hasDerivAt_cdf_of_eq_withDensity hμPos hfPos_m hfPos_nn hfPos_c
  have h1 := ((hdNeg.const_mul (1 - α)).fun_add (hdPos.const_mul α)).const_sub 1
  simpa only [mixtureSurvivalNeg_apply, mixtureCdfNeg_apply] using
    h1.congr_deriv (by simp [mixtureDt])

/-- Derivative wrt `τ` of `mixtureSurvivalPos` under densities `fPos, fNeg` continuous at `τ`. -/
theorem hasDerivAt_mixtureSurvivalPos_tau {μPos μNeg : Measure ℝ} [IsProbabilityMeasure μPos]
    [IsProbabilityMeasure μNeg] {fPos fNeg : ℝ → ℝ}
    (hμPos : μPos = volume.withDensity fun t ↦ ENNReal.ofReal (fPos t))
    (hμNeg : μNeg = volume.withDensity fun t ↦ ENNReal.ofReal (fNeg t))
    (hfPos_m : AEMeasurable fPos) (hfNeg_m : AEMeasurable fNeg)
    (hfPos_nn : 0 ≤ᵐ[volume] fPos) (hfNeg_nn : 0 ≤ᵐ[volume] fNeg) {τ α : ℝ}
    (hfPos_c : ContinuousAt fPos τ) (hfNeg_c : ContinuousAt fNeg τ) :
    HasDerivAt (fun t ↦ mixtureSurvivalPos μPos μNeg t α) (mixtureDt fPos fNeg τ α).2 τ := by
  have hdNeg := TauCeti.Probability.hasDerivAt_cdf_of_eq_withDensity hμNeg hfNeg_m hfNeg_nn hfNeg_c
  have hdPos := TauCeti.Probability.hasDerivAt_cdf_of_eq_withDensity hμPos hfPos_m hfPos_nn hfPos_c
  have h1 := ((hdNeg.const_mul α).fun_add (hdPos.const_mul (1 - α))).const_sub 1
  simpa only [mixtureSurvivalPos_apply, mixtureCdfPos_apply] using
    h1.congr_deriv (by simp [mixtureDt])

/-- Derivative wrt `α` of `mixtureSurvivalNeg` equals
`(mixtureDalpha (cdf μPos) (cdf μNeg) τ).1`. -/
theorem hasDerivAt_mixtureSurvivalNeg_alpha (μPos μNeg : Measure ℝ) (τ α : ℝ) :
    HasDerivAt (fun a ↦ mixtureSurvivalNeg μPos μNeg τ a)
      (mixtureDalpha (cdf μPos) (cdf μNeg) τ).1 α := by
  have hd : HasDerivAt (fun a : ℝ ↦ (1 - a) * cdf μNeg τ + a * cdf μPos τ)
      (cdf μPos τ - cdf μNeg τ) α := by
    have h1 := ((hasDerivAt_id α).const_sub 1).mul_const (cdf μNeg τ)
    have h2 := (hasDerivAt_id α).mul_const (cdf μPos τ)
    exact (h1.add h2).congr_deriv (by ring)
  exact (hd.const_sub 1).congr_deriv (by simp [mixtureDalpha])

/-- Derivative wrt `α` of `mixtureSurvivalPos` equals
`(mixtureDalpha (cdf μPos) (cdf μNeg) τ).2`. -/
theorem hasDerivAt_mixtureSurvivalPos_alpha (μPos μNeg : Measure ℝ) (τ α : ℝ) :
    HasDerivAt (fun a ↦ mixtureSurvivalPos μPos μNeg τ a)
      (mixtureDalpha (cdf μPos) (cdf μNeg) τ).2 α := by
  have hd : HasDerivAt (fun a : ℝ ↦ a * cdf μNeg τ + (1 - a) * cdf μPos τ)
      (cdf μNeg τ - cdf μPos τ) α := by
    have h1 := (hasDerivAt_id α).mul_const (cdf μNeg τ)
    have h2 := ((hasDerivAt_id α).const_sub 1).mul_const (cdf μPos τ)
    exact (h1.add h2).congr_deriv (by ring)
  exact (hd.const_sub 1).congr_deriv (by simp [mixtureDalpha])

/-- Exact determinant cancellation (Appendix H / Eq. (11)): `planarCrossNorm (mixtureDt ...)
(mixtureDalpha ...) = |(fNeg τ + fPos τ) * (FNeg τ - FPos τ)|`, independent of `α`. -/
theorem planarCrossNorm_mixture (fPos fNeg FPos FNeg : ℝ → ℝ) (τ α : ℝ) :
    planarCrossNorm (mixtureDt fPos fNeg τ α) (mixtureDalpha FPos FNeg τ) =
      |(fNeg τ + fPos τ) * (FNeg τ - FPos τ)| := by
  rw [planarCrossNorm, mixtureDt, mixtureDalpha]
  have hid : (-((1 - α) * fNeg τ + α * fPos τ)) * (FPos τ - FNeg τ) -
      (-(α * fNeg τ + (1 - α) * fPos τ)) * (FNeg τ - FPos τ) =
      (fNeg τ + fPos τ) * (FNeg τ - FPos τ) := by ring
  rw [hid]

private lemma prod_diag_null_of_left (μ₁ μ₂ : Measure ℝ) [IsFiniteMeasure μ₁]
    [IsFiniteMeasure μ₂] [NullSingletonClass μ₁] :
    (μ₁.prod μ₂) {p : ℝ × ℝ | p.2 = p.1} = 0 := by
  have heq : MeasurableSet {p : ℝ × ℝ | p.2 = p.1} :=
    (isClosed_eq continuous_snd continuous_fst).measurableSet
  rw [← Measure.prod_swap, Measure.map_apply measurable_swap heq]
  refine (Measure.measure_prod_null (measurable_swap heq)).mpr (ae_of_all _ fun y ↦ ?_)
  have hsec : Prod.mk y ⁻¹' (Prod.swap ⁻¹' {p : ℝ × ℝ | p.2 = p.1}) = {y} := by
    ext x; simp
  change μ₁ (Prod.mk y ⁻¹' (Prod.swap ⁻¹' {p : ℝ × ℝ | p.2 = p.1})) = 0
  rw [hsec, measure_singleton]

private lemma prod_diag_null_of_right (μ₁ μ₂ : Measure ℝ)
    [IsFiniteMeasure μ₂] [NullSingletonClass μ₂] :
    (μ₁.prod μ₂) {p : ℝ × ℝ | p.2 = p.1} = 0 := by
  have heq : MeasurableSet {p : ℝ × ℝ | p.2 = p.1} :=
    (isClosed_eq continuous_snd continuous_fst).measurableSet
  refine (Measure.measure_prod_null heq).mpr (ae_of_all _ fun x ↦ ?_)
  have hsec : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.2 = p.1} = {x} := by ext y; simp [eq_comm]
  change μ₂ (Prod.mk x ⁻¹' {p : ℝ × ℝ | p.2 = p.1}) = 0
  rw [hsec, measure_singleton]

/-- For an atomless probability measure `μ` on `ℝ`, `∫ τ, cdf μ τ ∂μ = 1 / 2`. -/
theorem integral_cdf_self_eq_half (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] : ∫ τ : ℝ, cdf μ τ ∂μ = 1 / 2 := by
  have hS_m : MeasurableSet {p : ℝ × ℝ | p.1 ≤ p.2} :=
    (isClosed_le continuous_fst continuous_snd).measurableSet
  have hS'_m : MeasurableSet {p : ℝ × ℝ | p.2 ≤ p.1} :=
    (isClosed_le continuous_snd continuous_fst).measurableSet
  have hint : Integrable (fun p : ℝ × ℝ ↦
      {q : ℝ × ℝ | q.1 ≤ q.2}.indicator (fun _ ↦ (1 : ℝ)) p) (μ.prod μ) :=
    (integrable_const (1 : ℝ)).indicator hS_m
  have hcdf_eq : ∫ τ : ℝ, cdf μ τ ∂μ = (μ.prod μ).real {p : ℝ × ℝ | p.1 ≤ p.2} := by
    calc ∫ τ : ℝ, cdf μ τ ∂μ
        = ∫ τ : ℝ, (∫ x : ℝ, {q : ℝ × ℝ | q.1 ≤ q.2}.indicator (fun _ ↦ (1 : ℝ)) (x, τ) ∂μ)
            ∂μ := by
          refine integral_congr_ae (ae_of_all _ fun τ ↦ ?_)
          dsimp only; rw [cdf_eq_real]
          have hset : (fun x ↦ {q : ℝ × ℝ | q.1 ≤ q.2}.indicator (fun _ ↦ (1 : ℝ)) (x, τ)) =
              (Set.Iic τ).indicator (fun _ ↦ (1 : ℝ)) := by
            ext x; simp [Set.indicator_apply]
          rw [hset, integral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul, mul_one]
      _ = ∫ p : ℝ × ℝ, {q : ℝ × ℝ | q.1 ≤ q.2}.indicator (fun _ ↦ (1 : ℝ)) p ∂(μ.prod μ) :=
          (integral_prod_symm _ hint).symm
      _ = (μ.prod μ).real {p : ℝ × ℝ | p.1 ≤ p.2} := by
          rw [integral_indicator hS_m, setIntegral_const, smul_eq_mul, mul_one]
  have hswap : (μ.prod μ).real {p : ℝ × ℝ | p.2 ≤ p.1} =
      (μ.prod μ).real {p : ℝ × ℝ | p.1 ≤ p.2} := by
    rw [← integral_indicator_one hS'_m, ← integral_indicator_one hS_m]
    calc ∫ p : ℝ × ℝ, {q : ℝ × ℝ | q.2 ≤ q.1}.indicator (fun _ ↦ (1 : ℝ)) p ∂(μ.prod μ)
        = ∫ p : ℝ × ℝ, {q : ℝ × ℝ | q.1 ≤ q.2}.indicator (fun _ ↦ (1 : ℝ)) p.swap ∂(μ.prod μ) :=
          rfl
      _ = ∫ p : ℝ × ℝ, {q : ℝ × ℝ | q.1 ≤ q.2}.indicator (fun _ ↦ (1 : ℝ)) p ∂(μ.prod μ) :=
          integral_prod_swap _
  have hunion : {p : ℝ × ℝ | p.1 ≤ p.2} ∪ {p : ℝ × ℝ | p.2 ≤ p.1} = Set.univ := by
    ext p; simpa using le_total p.1 p.2
  have hinter : {p : ℝ × ℝ | p.1 ≤ p.2} ∩ {p : ℝ × ℝ | p.2 ≤ p.1} =
      {p : ℝ × ℝ | p.2 = p.1} := by
    ext p; exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h2 h1, fun h ↦ ⟨h.ge, h.le⟩⟩
  have hadd := congrArg ENNReal.toReal
    (measure_union_add_inter (μ := μ.prod μ) {p : ℝ × ℝ | p.1 ≤ p.2} hS'_m)
  simp_rw [hunion, hinter, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at hadd
  have huniv_r : ((μ.prod μ) Set.univ).toReal = 1 := by simp
  have hdiag : ((μ.prod μ) {p : ℝ × ℝ | p.2 = p.1}).toReal = 0 := by
    rw [prod_diag_null_of_right μ μ, ENNReal.toReal_zero]
  rw [huniv_r, hdiag, add_zero] at hadd
  simp only [measureReal_def] at hcdf_eq hswap
  rw [hswap] at hadd
  linarith [hcdf_eq, hadd]

/-- For an atomless positive law `μPos` and probability law `μNeg`,
`∫ τ, cdf μPos τ ∂μNeg = 1 - distributionalAuc μPos μNeg`. -/
theorem integral_cdf_mul_eq_one_sub_distributionalAuc (μPos μNeg : Measure ℝ)
    [IsProbabilityMeasure μPos] [IsProbabilityMeasure μNeg] [NullSingletonClass μPos] :
    ∫ τ : ℝ, cdf μPos τ ∂μNeg = 1 - distributionalAuc μPos μNeg := by
  have hlt_m : MeasurableSet {p : ℝ × ℝ | p.2 < p.1} :=
    (isOpen_lt continuous_snd continuous_fst).measurableSet
  have hint : Integrable (fun p : ℝ × ℝ ↦
      {q : ℝ × ℝ | q.2 < q.1}.indicator (fun _ ↦ (1 : ℝ)) p) (μPos.prod μNeg) :=
    (integrable_const (1 : ℝ)).indicator hlt_m
  have hsurv : ∫ τ : ℝ, survivalFun μPos τ ∂μNeg =
      (μPos.prod μNeg).real {p : ℝ × ℝ | p.2 < p.1} := by
    calc ∫ τ : ℝ, survivalFun μPos τ ∂μNeg
        = ∫ τ : ℝ, (∫ x : ℝ, {q : ℝ × ℝ | q.2 < q.1}.indicator (fun _ ↦ (1 : ℝ)) (x, τ) ∂μPos)
            ∂μNeg := by
          refine integral_congr_ae (ae_of_all _ fun τ ↦ ?_)
          dsimp only; rw [survivalFun_eq_measureReal_Ioi]
          have hset : (fun x ↦ {q : ℝ × ℝ | q.2 < q.1}.indicator (fun _ ↦ (1 : ℝ)) (x, τ)) =
              (Set.Ioi τ).indicator (fun _ ↦ (1 : ℝ)) := by
            ext x; simp [Set.indicator_apply]
          rw [hset, integral_indicator measurableSet_Ioi, setIntegral_const, smul_eq_mul, mul_one]
      _ = ∫ p : ℝ × ℝ, {q : ℝ × ℝ | q.2 < q.1}.indicator (fun _ ↦ (1 : ℝ)) p ∂(μPos.prod μNeg) :=
          (integral_prod_symm _ hint).symm
      _ = (μPos.prod μNeg).real {p : ℝ × ℝ | p.2 < p.1} := by
          rw [integral_indicator hlt_m, setIntegral_const, smul_eq_mul, mul_one]
  have hdiag_real : (μPos.prod μNeg).real {p : ℝ × ℝ | p.2 = p.1} = 0 := by
    simp [measureReal_def, prod_diag_null_of_left μPos μNeg]
  have hauc : distributionalAuc μPos μNeg = (μPos.prod μNeg).real {p : ℝ × ℝ | p.2 < p.1} := by
    rw [distributionalAuc_eq_measureReal_lt_add_half_eq, hdiag_real, mul_zero, add_zero]
  have hsub : ∫ τ : ℝ, cdf μPos τ ∂μNeg =
      ∫ τ : ℝ, (1 - survivalFun μPos τ) ∂μNeg := by
    refine integral_congr_ae (ae_of_all _ fun τ ↦ ?_)
    change cdf μPos τ = 1 - survivalFun μPos τ
    rw [survivalFun_def]; ring
  have hint_surv : Integrable (survivalFun μPos) μNeg := by
    refine Integrable.of_bound (measurable_survivalFun μPos).aestronglyMeasurable 1 ?_
    filter_upwards with τ
    rw [Real.norm_of_nonneg (survivalFun_nonneg μPos τ)]
    exact survivalFun_le_one μPos τ
  rw [hsub, integral_sub (integrable_const 1) hint_surv, integral_const, probReal_univ,
    smul_eq_mul, mul_one, hsurv, hauc]

/-- For an atomless negative law `μNeg` and probability law `μPos`,
`∫ τ, cdf μNeg τ ∂μPos = distributionalAuc μPos μNeg`. -/
theorem integral_cdf_mul_eq_distributionalAuc (μPos μNeg : Measure ℝ)
    [IsProbabilityMeasure μPos] [IsProbabilityMeasure μNeg] [NullSingletonClass μNeg] :
    ∫ τ : ℝ, cdf μNeg τ ∂μPos = distributionalAuc μPos μNeg := by
  have hle_m : MeasurableSet {p : ℝ × ℝ | p.2 ≤ p.1} :=
    (isClosed_le continuous_snd continuous_fst).measurableSet
  have hdiag_m : MeasurableSet {p : ℝ × ℝ | p.2 = p.1} :=
    (isClosed_eq continuous_snd continuous_fst).measurableSet
  have hint : Integrable (fun p : ℝ × ℝ ↦
      {q : ℝ × ℝ | q.2 ≤ q.1}.indicator (fun _ ↦ (1 : ℝ)) p) (μPos.prod μNeg) :=
    (integrable_const (1 : ℝ)).indicator hle_m
  have hprod : ∫ τ : ℝ, cdf μNeg τ ∂μPos = (μPos.prod μNeg).real {p : ℝ × ℝ | p.2 ≤ p.1} := by
    calc ∫ τ : ℝ, cdf μNeg τ ∂μPos
        = ∫ τ : ℝ, (∫ y : ℝ, {q : ℝ × ℝ | q.2 ≤ q.1}.indicator (fun _ ↦ (1 : ℝ)) (τ, y) ∂μNeg)
            ∂μPos := by
          refine integral_congr_ae (ae_of_all _ fun τ ↦ ?_)
          dsimp only; rw [cdf_eq_real]
          have hset : (fun y ↦ {q : ℝ × ℝ | q.2 ≤ q.1}.indicator (fun _ ↦ (1 : ℝ)) (τ, y)) =
              (Set.Iic τ).indicator (fun _ ↦ (1 : ℝ)) := by
            ext y; simp [Set.indicator_apply]
          rw [hset, integral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul, mul_one]
      _ = ∫ p : ℝ × ℝ, {q : ℝ × ℝ | q.2 ≤ q.1}.indicator (fun _ ↦ (1 : ℝ)) p ∂(μPos.prod μNeg) :=
          (integral_prod _ hint).symm
      _ = (μPos.prod μNeg).real {p : ℝ × ℝ | p.2 ≤ p.1} := by
          rw [integral_indicator hle_m, setIntegral_const, smul_eq_mul, mul_one]
  have hunion : {p : ℝ × ℝ | p.2 ≤ p.1} =
      {p : ℝ × ℝ | p.2 < p.1} ∪ {p : ℝ × ℝ | p.2 = p.1} := by
    ext p; simpa only [Set.mem_union, Set.mem_ofPred_eq] using le_iff_lt_or_eq
  have hdisj : Disjoint {p : ℝ × ℝ | p.2 < p.1} {p : ℝ × ℝ | p.2 = p.1} :=
    Set.disjoint_left.mpr fun p (hlt : p.2 < p.1) (heq : p.2 = p.1) ↦ hlt.ne heq
  have hdiag_real : (μPos.prod μNeg).real {p : ℝ × ℝ | p.2 = p.1} = 0 := by
    simp [measureReal_def, prod_diag_null_of_right μPos μNeg]
  rw [hprod, hunion, measureReal_union hdisj hdiag_m, hdiag_real, add_zero,
    distributionalAuc_eq_measureReal_lt_add_half_eq, hdiag_real, mul_zero, add_zero]

/-- **Eq. (11) (`\label{eq.auc}`, Appendix H Eq. (`auc.cross.product`))**: for continuous real
probability densities `fPos, fNeg ≥ 0` satisfying `cdf μPos ≤ cdf μNeg` (as holds for any optimal
score by `cdf_map_optimal_le`), the mixture surface integral over `τ ∈ ℝ` and `α ∈ [0, 1 / 2]`
equals `distributionalAuc μPos μNeg - 1 / 2`. -/
theorem integral_mixture_crossProduct_eq_distributionalAuc_sub_half
    {μPos μNeg : Measure ℝ} [IsProbabilityMeasure μPos] [IsProbabilityMeasure μNeg]
    {fPos fNeg : ℝ → ℝ}
    (hμPos : μPos = volume.withDensity fun τ ↦ ENNReal.ofReal (fPos τ))
    (hμNeg : μNeg = volume.withDensity fun τ ↦ ENNReal.ofReal (fNeg τ))
    (hfPos_m : AEMeasurable fPos) (hfNeg_m : AEMeasurable fNeg)
    (hfPos_nn : ∀ τ, 0 ≤ fPos τ) (hfNeg_nn : ∀ τ, 0 ≤ fNeg τ)
    (hdom : ∀ τ, cdf μPos τ ≤ cdf μNeg τ) :
    ∫ τ : ℝ, ∫ α in (0 : ℝ)..(1 / 2 : ℝ),
        planarCrossNorm (mixtureDt fPos fNeg τ α) (mixtureDalpha (cdf μPos) (cdf μNeg) τ) =
      distributionalAuc μPos μNeg - 1 / 2 := by
  have hnsPos : NullSingletonClass μPos := by rw [hμPos]; infer_instance
  have hnsNeg : NullSingletonClass μNeg := by rw [hμNeg]; infer_instance
  have hfPos_int := TauCeti.Probability.integrable_of_eq_withDensity hμPos hfPos_m
    (ae_of_all _ hfPos_nn)
  have hfNeg_int := TauCeti.Probability.integrable_of_eq_withDensity hμNeg hfNeg_m
    (ae_of_all _ hfNeg_nn)
  have hinter (τ : ℝ) :
      ∫ α in (0 : ℝ)..(1 / 2 : ℝ),
          planarCrossNorm (mixtureDt fPos fNeg τ α) (mixtureDalpha (cdf μPos) (cdf μNeg) τ) =
        (1 / 2 : ℝ) * ((fNeg τ + fPos τ) * (cdf μNeg τ - cdf μPos τ)) := by
    have hpt : ∀ α : ℝ,
        planarCrossNorm (mixtureDt fPos fNeg τ α) (mixtureDalpha (cdf μPos) (cdf μNeg) τ) =
          (fNeg τ + fPos τ) * (cdf μNeg τ - cdf μPos τ) := fun α ↦ by
      rw [planarCrossNorm_mixture, abs_of_nonneg
        (mul_nonneg (add_nonneg (hfNeg_nn τ) (hfPos_nn τ)) (sub_nonneg.mpr (hdom τ)))]
    simp_rw [hpt, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  simp_rw [hinter, integral_const_mul]
  have hmul_int {P : Measure ℝ} [IsProbabilityMeasure P] {g f : ℝ → ℝ}
      (hP : P = volume.withDensity fun τ ↦ ENNReal.ofReal (f τ))
      (hfm : AEMeasurable f) (hf_nn : ∀ τ, 0 ≤ f τ) (hf_int : Integrable f)
      (hg_m : Measurable g) (hg_bd : ∀ τ, g τ ∈ Set.Icc (0 : ℝ) 1) :
      Integrable (fun τ ↦ f τ * g τ) ∧ ∫ τ, f τ * g τ = ∫ τ, g τ ∂P := by
    have hint : Integrable (fun τ ↦ f τ * g τ) := by
      refine hf_int.norm.mono' (hfm.aestronglyMeasurable.mul hg_m.aestronglyMeasurable)
        (ae_of_all _ fun τ ↦ ?_)
      rw [norm_mul, Real.norm_of_nonneg (hf_nn τ), Real.norm_of_nonneg (hg_bd τ).1]
      exact mul_le_of_le_one_right (hf_nn τ) (hg_bd τ).2
    have heq : ∫ τ, f τ * g τ = ∫ τ, g τ ∂P := by
      rw [hP, TauCeti.Probability.integral_withDensity_ofReal hfm (ae_of_all _ hf_nn)]
      simp_rw [smul_eq_mul]
    exact ⟨hint, heq⟩
  have hNegNeg := hmul_int hμNeg hfNeg_m hfNeg_nn hfNeg_int (monotone_cdf μNeg).measurable
    fun τ ↦ ⟨cdf_nonneg _ _, cdf_le_one _ _⟩
  have hNegPos := hmul_int hμNeg hfNeg_m hfNeg_nn hfNeg_int (monotone_cdf μPos).measurable
    fun τ ↦ ⟨cdf_nonneg _ _, cdf_le_one _ _⟩
  have hPosNeg := hmul_int hμPos hfPos_m hfPos_nn hfPos_int (monotone_cdf μNeg).measurable
    fun τ ↦ ⟨cdf_nonneg _ _, cdf_le_one _ _⟩
  have hPosPos := hmul_int hμPos hfPos_m hfPos_nn hfPos_int (monotone_cdf μPos).measurable
    fun τ ↦ ⟨cdf_nonneg _ _, cdf_le_one _ _⟩
  have heq_f : ∀ τ : ℝ, (fNeg τ + fPos τ) * (cdf μNeg τ - cdf μPos τ) =
      (fNeg τ * cdf μNeg τ - fNeg τ * cdf μPos τ) +
        (fPos τ * cdf μNeg τ - fPos τ * cdf μPos τ) := fun τ ↦ by ring
  simp_rw [heq_f]
  have hNegSub : Integrable (fun τ ↦ fNeg τ * cdf μNeg τ - fNeg τ * cdf μPos τ) :=
    hNegNeg.1.sub hNegPos.1
  have hPosSub : Integrable (fun τ ↦ fPos τ * cdf μNeg τ - fPos τ * cdf μPos τ) :=
    hPosNeg.1.sub hPosPos.1
  rw [integral_add hNegSub hPosSub,
    integral_sub hNegNeg.1 hNegPos.1, integral_sub hPosNeg.1 hPosPos.1,
    hNegNeg.2, hNegPos.2, hPosNeg.2, hPosPos.2,
    integral_cdf_self_eq_half μNeg, integral_cdf_self_eq_half μPos,
    integral_cdf_mul_eq_one_sub_distributionalAuc μPos μNeg,
    integral_cdf_mul_eq_distributionalAuc μPos μNeg]
  ring

private noncomputable def discreteThreeMeasure (a₀ a₁ a₂ : ℝ) : Measure ℝ :=
  ENNReal.ofReal a₀ • Measure.dirac 0 +
    (ENNReal.ofReal a₁ • Measure.dirac 1 + ENNReal.ofReal a₂ • Measure.dirac 2)

private lemma isProbabilityMeasure_discreteThreeMeasure {a₀ a₁ a₂ : ℝ} (ha₀ : 0 ≤ a₀)
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (hsum : a₀ + a₁ + a₂ = 1) :
    IsProbabilityMeasure (discreteThreeMeasure a₀ a₁ a₂) := by
  refine ⟨?_⟩
  simp only [discreteThreeMeasure, add_apply, smul_apply, measure_univ, smul_eq_mul,
    mul_one]
  rw [← ENNReal.ofReal_add ha₁ ha₂, ← ENNReal.ofReal_add ha₀ (add_nonneg ha₁ ha₂),
    show a₀ + (a₁ + a₂) = a₀ + a₁ + a₂ by ring, hsum, ENNReal.ofReal_one]

private lemma cdf_discreteThreeMeasure {a₀ a₁ a₂ : ℝ} (ha₀ : 0 ≤ a₀) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂)
    (hsum : a₀ + a₁ + a₂ = 1) (τ : ℝ) :
    cdf (discreteThreeMeasure a₀ a₁ a₂) τ =
      (if (0 : ℝ) ≤ τ then a₀ else 0) + (if (1 : ℝ) ≤ τ then a₁ else 0) +
        (if (2 : ℝ) ≤ τ then a₂ else 0) := by
  have _ := isProbabilityMeasure_discreteThreeMeasure ha₀ ha₁ ha₂ hsum
  rw [cdf_eq_real, measureReal_def]
  simp only [discreteThreeMeasure, add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ measurableSet_Iic, Set.indicator_apply, Set.mem_Iic, Pi.one_apply,
    mul_ite, mul_one, mul_zero]
  have h01 : (if (0 : ℝ) ≤ τ then ENNReal.ofReal a₀ else 0) ≠ ⊤ := by
    split_ifs <;> simp [ENNReal.ofReal_ne_top]
  have h1 : (if (1 : ℝ) ≤ τ then ENNReal.ofReal a₁ else 0) ≠ ⊤ := by
    split_ifs <;> simp [ENNReal.ofReal_ne_top]
  have h2 : (if (2 : ℝ) ≤ τ then ENNReal.ofReal a₂ else 0) ≠ ⊤ := by
    split_ifs <;> simp [ENNReal.ofReal_ne_top]
  rw [ENNReal.toReal_add h01 (ENNReal.add_ne_top.mpr ⟨h1, h2⟩), ENNReal.toReal_add h1 h2]
  have hterm (x a : ℝ) (ha : 0 ≤ a) :
      (if x ≤ τ then ENNReal.ofReal a else 0).toReal = if x ≤ τ then a else 0 := by
    split_ifs <;> simp [ENNReal.toReal_ofReal ha]
  rw [hterm 0 a₀ ha₀, hterm 1 a₁ ha₁, hterm 2 a₂ ha₂]
  ring

private lemma integral_discreteThreeMeasure {a₀ a₁ a₂ : ℝ} (ha₀ : 0 ≤ a₀) (ha₁ : 0 ≤ a₁)
    (ha₂ : 0 ≤ a₂) {g : ℝ → ℝ} (hg_m : Measurable g) (hg_bd : ∀ x, |g x| ≤ 1) :
    ∫ x, g x ∂(discreteThreeMeasure a₀ a₁ a₂) = a₀ * g 0 + a₁ * g 1 + a₂ * g 2 := by
  have hdirac_int (c : ℝ) (w : ℝ) : Integrable g (ENNReal.ofReal w • Measure.dirac c) := by
    have : IsFiniteMeasure (ENNReal.ofReal w • Measure.dirac c) := ⟨by simp [ENNReal.ofReal_lt_top]⟩
    refine Integrable.of_bound hg_m.aestronglyMeasurable 1 (ae_of_all _ fun x ↦ ?_)
    simpa [Real.norm_eq_abs] using hg_bd x
  rw [discreteThreeMeasure,
    integral_add_measure (hdirac_int 0 a₀) ((hdirac_int 1 a₁).add_measure (hdirac_int 2 a₂)),
    integral_add_measure (hdirac_int 1 a₁) (hdirac_int 2 a₂)]
  simp only [integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal ha₀,
    ENNReal.toReal_ofReal ha₁, ENNReal.toReal_ofReal ha₂, integral_dirac]
  ring

/-- **Section 5.2 discrete breakdown witness (`neurips_2022.tex` line 892)**: for discrete score
distributions on `{0, 1, 2} ⊂ ℝ` (`p₊ = (1/6, 1/3, 1/2)`, `p₋ = (1/2, 1/4, 1/4)`),
`cdf μPos τ ≤ cdf μNeg τ` holds everywhere, `distributionalAuc μPos μNeg - 1 / 2 = 54 / 288`,
while the naive jump-surface sum `(1 / 2) ∑ k ∈ {0, 1, 2}, (p₋ k + p₊ k) (F₋ k - F₊ k)` evaluates
to `53 / 288 ≠ distributionalAuc μPos μNeg - 1 / 2` because discrete distributions have ties. -/
theorem discrete_mixture_crossProduct_gap_witness :
    let pPos : Fin 3 → ℝ := ![1 / 6, 1 / 3, 1 / 2]
    let pNeg : Fin 3 → ℝ := ![1 / 2, 1 / 4, 1 / 4]
    let μPos : Measure ℝ := ENNReal.ofReal (pPos 0) • Measure.dirac 0 +
      (ENNReal.ofReal (pPos 1) • Measure.dirac 1 + ENNReal.ofReal (pPos 2) • Measure.dirac 2)
    let μNeg : Measure ℝ := ENNReal.ofReal (pNeg 0) • Measure.dirac 0 +
      (ENNReal.ofReal (pNeg 1) • Measure.dirac 1 + ENNReal.ofReal (pNeg 2) • Measure.dirac 2)
    IsProbabilityMeasure μPos ∧ IsProbabilityMeasure μNeg ∧
      (∀ τ : ℝ, cdf μPos τ ≤ cdf μNeg τ) ∧
      distributionalAuc μPos μNeg = 11 / 16 ∧
      (1 / 2 : ℝ) * ∑ k : Fin 3,
          (pNeg k + pPos k) * (cdf μNeg (k : ℝ) - cdf μPos (k : ℝ)) = 53 / 288 ∧
      (1 / 2 : ℝ) * ∑ k : Fin 3,
          (pNeg k + pPos k) * (cdf μNeg (k : ℝ) - cdf μPos (k : ℝ)) ≠
        distributionalAuc μPos μNeg - 1 / 2 := by
  let pPos : Fin 3 → ℝ := ![1 / 6, 1 / 3, 1 / 2]
  let pNeg : Fin 3 → ℝ := ![1 / 2, 1 / 4, 1 / 4]
  let μPos : Measure ℝ := discreteThreeMeasure (pPos 0) (pPos 1) (pPos 2)
  let μNeg : Measure ℝ := discreteThreeMeasure (pNeg 0) (pNeg 1) (pNeg 2)
  have hpos_prob : IsProbabilityMeasure μPos :=
    isProbabilityMeasure_discreteThreeMeasure (by norm_num [pPos]) (by norm_num [pPos])
      (by norm_num [pPos]) (by norm_num [pPos])
  have hneg_prob : IsProbabilityMeasure μNeg :=
    isProbabilityMeasure_discreteThreeMeasure (by norm_num [pNeg]) (by norm_num [pNeg])
      (by norm_num [pNeg]) (by norm_num [pNeg])
  have hcdf_pos (τ : ℝ) : cdf μPos τ =
      (if (0 : ℝ) ≤ τ then 1 / 6 else 0) + (if (1 : ℝ) ≤ τ then 1 / 3 else 0) +
        (if (2 : ℝ) ≤ τ then 1 / 2 else 0) :=
    cdf_discreteThreeMeasure (by norm_num [pPos]) (by norm_num [pPos])
      (by norm_num [pPos]) (by norm_num [pPos]) τ
  have hcdf_neg (τ : ℝ) : cdf μNeg τ =
      (if (0 : ℝ) ≤ τ then 1 / 2 else 0) + (if (1 : ℝ) ≤ τ then 1 / 4 else 0) +
        (if (2 : ℝ) ≤ τ then 1 / 4 else 0) :=
    cdf_discreteThreeMeasure (by norm_num [pNeg]) (by norm_num [pNeg])
      (by norm_num [pNeg]) (by norm_num [pNeg]) τ
  have hdom : ∀ τ : ℝ, cdf μPos τ ≤ cdf μNeg τ := fun τ ↦ by
    rw [hcdf_pos τ, hcdf_neg τ]; split_ifs <;> linarith
  have hsum_val : (1 / 2 : ℝ) * ∑ k : Fin 3,
      (pNeg k + pPos k) * (cdf μNeg (k : ℝ) - cdf μPos (k : ℝ)) = 53 / 288 := by
    rw [Fin.sum_univ_three]
    have hp0 := hcdf_pos 0; have hn0 := hcdf_neg 0
    have hp1 := hcdf_pos 1; have hn1 := hcdf_neg 1
    have hp2 := hcdf_pos 2; have hn2 := hcdf_neg 2
    norm_num [pPos, pNeg] at hp0 hn0 hp1 hn1 hp2 hn2 ⊢
    linarith [hp0, hn0, hp1, hn1, hp2, hn2]
  have hauc : distributionalAuc μPos μNeg = 11 / 16 := by
    have hinner (x : ℝ) : ∫ y : ℝ, rocIndicator x y ∂μNeg =
        (1 / 2 : ℝ) * rocIndicator x 0 + (1 / 4 : ℝ) * rocIndicator x 1 +
          (1 / 4 : ℝ) * rocIndicator x 2 := by
      refine integral_discreteThreeMeasure (by norm_num [pNeg]) (by norm_num [pNeg])
        (by norm_num [pNeg])
        (measurable_rocIndicator.comp (measurable_const.prodMk measurable_id)) fun y ↦ ?_
      rw [abs_of_nonneg (rocIndicator_nonneg _ _)]; exact rocIndicator_le_one _ _
    have houter : ∫ x : ℝ, (∫ y : ℝ, rocIndicator x y ∂μNeg) ∂μPos =
        (1 / 6 : ℝ) * ((1 / 2 : ℝ) * rocIndicator 0 0 + (1 / 4) * rocIndicator 0 1 +
            (1 / 4) * rocIndicator 0 2) +
          (1 / 3 : ℝ) * ((1 / 2 : ℝ) * rocIndicator 1 0 + (1 / 4) * rocIndicator 1 1 +
            (1 / 4) * rocIndicator 1 2) +
          (1 / 2 : ℝ) * ((1 / 2 : ℝ) * rocIndicator 2 0 + (1 / 4) * rocIndicator 2 1 +
            (1 / 4) * rocIndicator 2 2) := by
      simp_rw [hinner]
      refine integral_discreteThreeMeasure (by norm_num [pPos]) (by norm_num [pPos])
        (by norm_num [pPos]) ?_ fun x ↦ ?_
      · exact (((measurable_rocIndicator.comp (measurable_id.prodMk measurable_const)).const_mul
          (1 / 2 : ℝ)).add ((measurable_rocIndicator.comp
            (measurable_id.prodMk measurable_const)).const_mul (1 / 4 : ℝ))).add
          ((measurable_rocIndicator.comp (measurable_id.prodMk measurable_const)).const_mul
            (1 / 4 : ℝ))
      · have hb : ∀ y : ℝ, rocIndicator x y ∈ Set.Icc (0 : ℝ) 1 := fun y ↦
          rocIndicator_mem_Icc x y
        rw [abs_le]; constructor <;>
          linarith [(hb 0).1, (hb 0).2, (hb 1).1, (hb 1).2, (hb 2).1, (hb 2).2]
    rw [distributionalAuc_def, integral_prod _ (integrable_rocIndicator μPos μNeg), houter,
      rocIndicator_self 0, rocIndicator_of_gt (by norm_num : (0 : ℝ) < 1),
      rocIndicator_of_gt (by norm_num : (0 : ℝ) < 2),
      rocIndicator_of_lt (by norm_num : (0 : ℝ) < 1), rocIndicator_self 1,
      rocIndicator_of_gt (by norm_num : (1 : ℝ) < 2),
      rocIndicator_of_lt (by norm_num : (0 : ℝ) < 2),
      rocIndicator_of_lt (by norm_num : (1 : ℝ) < 2), rocIndicator_self 2]
    norm_num
  refine ⟨hpos_prob, hneg_prob, hdom, hauc, hsum_val, ?_⟩
  change (1 / 2 : ℝ) * ∑ k : Fin 3,
      (pNeg k + pPos k) * (cdf μNeg (k : ℝ) - cdf μPos (k : ℝ)) ≠
    distributionalAuc μPos μNeg - 1 / 2
  rw [hsum_val, hauc]
  norm_num

end MixtureParameterization

end Papers.arxiv_2110_09651
