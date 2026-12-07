module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonardo Cella, Ryan Martin, "Direct and
   approximately valid probabilistic inference on a class of statistical functionals",
   arXiv:2112.10232 (v2), https://arxiv.org/abs/2112.10232, DOI:
   https://doi.org/10.1016/j.ijar.2022.09.011. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Quantile
public import Papers.arxiv_2112_10232.Defs

/-!
# Oracle Generalized Inferential Model: Exact Validity, Credal Envelope, and Uniform Coverage

This module formalizes Section 3.2 (`Revision1.tex` L268–353) of `arXiv:2112.10232v2` under
standard Lean axioms: quantile association and probability integral transform for `oracleContour`
(`\label{eq:assoc}`), Lemma 1 (`\label{lem:gim.valid.naive}`) pointwise and supremum upper/lower
validity and their equivalence, two-point Dirac-mixture credal validity (`L323`), Corollary 1
(`\label{eq:gim.conf.naive}`) plausibility-region coverage and `IsConfidenceRegion`, strong uniform
validity and Footnote 3 measurability (`\label{eq:valid.uniform}`), extension-principle marginal
validity (`L301–305`), and a non-degenerate Gaussian squared-error M-estimation witness ($n \ge 1$).

## Main declarations

- `Papers.arxiv_2112_10232.map_oracleContour_eq_volume_restrict`,
  `Papers.arxiv_2112_10232.isPossibilityContour_oracleContour`,
  `Papers.arxiv_2112_10232.oracleUpperProb_measureReal_le`,
  `Papers.arxiv_2112_10232.sSup_oracleUpperProb_measureReal_le`,
  `Papers.arxiv_2112_10232.forall_credal_measureReal_le_iff_oracleUpperProb_le`,
  `Papers.arxiv_2112_10232.oraclePlausibilityRegion_mem_measureReal_eq`,
  `Papers.arxiv_2112_10232.exists_oracleUpperProb_measureReal_eq`,
  `Papers.arxiv_2112_10232.marginalOracleUpperProb_eq_preimage`,
  `Papers.arxiv_2112_10232.gaussianSqErrorOracleValid_of_pos`

## Source correspondence

- `Revision1.tex` `\label{eq:assoc}` (L268–299), `\label{lem:gim.valid.naive}` (L308–323),
  `\label{eq:gim.conf.naive}` (L325–339), `\label{eq:valid.uniform}` (L341–348), and L301–305.
-/

public section

namespace Papers.arxiv_2112_10232

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

section OracleValidity

variable {Z Θ Φ : Type*} [MeasurableSpace Z] {n : ℕ}

/-! ### 1. Quantile association, probability integral transform, and contour normality -/

/-- Reflection $u \mapsto 1 - u$ preserves uniform Lebesgue measure restricted to $[0, 1]$. -/
theorem map_one_sub_volume_restrict_Icc :
    (volume.restrict (Set.Icc (0 : ℝ) 1)).map (fun u : ℝ ↦ 1 - u) =
      volume.restrict (Set.Icc (0 : ℝ) 1) := by
  have hprob : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    ⟨by simp [Real.volume_Icc]⟩
  have hmeas : Measurable (fun u : ℝ ↦ 1 - u) := measurable_const.sub measurable_id
  have : IsProbabilityMeasure ((volume.restrict (Set.Icc (0 : ℝ) 1)).map (fun u : ℝ ↦ 1 - u)) :=
    (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr hprob
  refine Measure.ext_of_Iic _ _ fun y ↦ ?_
  rw [Measure.map_apply hmeas measurableSet_Iic, Measure.restrict_apply measurableSet_Iic,
    Measure.restrict_apply (hmeas measurableSet_Iic)]
  have hleft : ((fun u : ℝ ↦ 1 - u) ⁻¹' Set.Iic y) ∩ Set.Icc (0 : ℝ) 1 =
      Set.Icc (max (1 - y) 0) 1 := by
    ext u; simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Icc, max_le_iff]
    exact ⟨fun ⟨h1, h0, hu1⟩ ↦ ⟨⟨by linarith, h0⟩, hu1⟩,
      fun ⟨⟨h1, h0⟩, hu1⟩ ↦ ⟨by linarith, h0, hu1⟩⟩
  have hright : Set.Iic y ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 (min y 1) := by
    ext u; simp only [mem_inter_iff, mem_Iic, mem_Icc, le_min_iff]
    exact ⟨fun ⟨hy, h0, hu1⟩ ↦ ⟨h0, hy, hu1⟩, fun ⟨h0, hy, hu1⟩ ↦ ⟨hy, h0, hu1⟩⟩
  rw [hleft, hright, Real.volume_Icc, Real.volume_Icc, sub_zero]; congr 1
  rcases le_total (1 - y) 0 with h | h
  · rw [max_eq_right h, sub_zero, min_eq_right (by linarith)]
  · rw [max_eq_left h, min_eq_left (by linarith)]; ring

/-- Quantile association `\eqref{eq:assoc}`: pushing uniform $[0, 1]$ measure through
`(pivotLaw P T θ).quantile` recovers `pivotLaw P T θ`. -/
theorem map_quantile_pivotLaw {P : Measure Z} [IsProbabilityMeasure P]
    {T : (Fin n → Z) → Θ → ℝ} {θ : Θ} (hT : AEMeasurable (fun z ↦ T z θ) (sampleLaw P n)) :
    (volume.restrict (Set.Icc (0 : ℝ) 1)).map (pivotLaw P T θ).quantile = pivotLaw P T θ := by
  have : IsProbabilityMeasure (pivotLaw P T θ) := isProbabilityMeasure_pivotLaw P hT
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]; exact Measure.map_quantile_volume_Ioo _

/-- Fixed-sample quantile inversion `\eqref{eq:assoc.fixed}` $P^n$-almost surely. -/
theorem quantile_pivotCdf_ae_eq {P : Measure Z} [IsProbabilityMeasure P]
    {T : (Fin n → Z) → Θ → ℝ} {θ : Θ} (hT : AEMeasurable (fun z ↦ T z θ) (sampleLaw P n)) :
    ∀ᵐ z ∂sampleLaw P n, (pivotLaw P T θ).quantile (pivotCdf P T θ (T z θ)) = T z θ := by
  have : IsProbabilityMeasure (pivotLaw P T θ) := isProbabilityMeasure_pivotLaw P hT
  have hm : MeasurableSet {x : ℝ | (pivotLaw P T θ).quantile (pivotCdf P T θ x) = x} := by
    simp_rw [pivotCdf_def]
    exact measurableSet_eq_fun
      ((Measure.measurable_quantile _).comp (monotone_cdf _).measurable) measurable_id
  have hae : ∀ᵐ x ∂pivotLaw P T θ, (pivotLaw P T θ).quantile (pivotCdf P T θ x) = x := by
    simp_rw [pivotCdf_def]; exact Measure.quantile_cdf_ae (pivotLaw P T θ)
  exact (ae_map_iff hT hm).mp (by rwa [← pivotLaw_def])

private lemma aemeasurable_oracleContour_self {P : Measure Z} {T : (Fin n → Z) → Θ → ℝ} {θ : Θ}
    (hT : AEMeasurable (fun z ↦ T z θ) (sampleLaw P n)) :
    AEMeasurable (fun z ↦ oracleContour P T θ z θ) (sampleLaw P n) := by
  have hfun : (fun z ↦ oracleContour P T θ z θ) =
      (fun t : ℝ ↦ 1 - cdf (pivotLaw P T θ) t) ∘ fun z ↦ T z θ := by
    ext z; rw [Function.comp_apply, oracleContour_apply, pivotCdf_def]
  rw [hfun]; exact (measurable_const.sub (monotone_cdf _).measurable).comp_aemeasurable hT

/-- Probability integral transform (`\label{lem:gim.valid.naive}`): under an atomless pivot law,
`oracleContour P T θ z θ` follows the exact uniform distribution on $[0, 1]$. -/
theorem map_oracleContour_eq_volume_restrict {P : Measure Z} [IsProbabilityMeasure P]
    {T : (Fin n → Z) → Θ → ℝ} {θ : Θ} (hT : AEMeasurable (fun z ↦ T z θ) (sampleLaw P n))
    [NullSingletonClass (pivotLaw P T θ)] :
    (sampleLaw P n).map (fun z ↦ oracleContour P T θ z θ) =
      volume.restrict (Set.Icc (0 : ℝ) 1) := by
  have : IsProbabilityMeasure (pivotLaw P T θ) := isProbabilityMeasure_pivotLaw P hT
  have h1 : Measurable (fun u : ℝ ↦ 1 - u) := measurable_const.sub measurable_id
  have h2 : Measurable (cdf (pivotLaw P T θ)) := (monotone_cdf _).measurable
  have hmap : (sampleLaw P n).map (fun z ↦ oracleContour P T θ z θ) =
      ((sampleLaw P n).map (fun z ↦ T z θ)).map ((fun u : ℝ ↦ 1 - u) ∘ cdf (pivotLaw P T θ)) := by
    refine Measure.ext fun s hs ↦ ?_
    have hcomp : (fun z ↦ oracleContour P T θ z θ) =
        ((fun u : ℝ ↦ 1 - u) ∘ cdf (pivotLaw P T θ)) ∘ fun z ↦ T z θ := by
      ext z; simp [oracleContour_apply, pivotCdf_def]
    rw [hcomp, Measure.map_apply (h1.comp h2) hs,
      Measure.map_apply_of_aemeasurable hT ((h1.comp h2) hs),
      Measure.map_apply_of_aemeasurable ((h1.comp h2).comp_aemeasurable hT) hs, preimage_comp]
  rw [hmap, ← pivotLaw_def, ← Measure.map_map h1 h2,
    Measure.cdf_map_eq_volume_restrict (pivotLaw P T θ), map_one_sub_volume_restrict_Icc]

/-- Absolute-continuity specialization (`Revision1.tex` L272) of
`map_oracleContour_eq_volume_restrict`. -/
theorem map_oracleContour_eq_volume_restrict_of_absolutelyContinuous {P : Measure Z}
    [IsProbabilityMeasure P] {T : (Fin n → Z) → Θ → ℝ} {θ : Θ}
    (hT : AEMeasurable (fun z ↦ T z θ) (sampleLaw P n))
    (hac : pivotLaw P T θ ≪ (volume : Measure ℝ)) :
    (sampleLaw P n).map (fun z ↦ oracleContour P T θ z θ) =
      volume.restrict (Set.Icc (0 : ℝ) 1) := by
  have : NullSingletonClass (pivotLaw P T θ) := ⟨fun x ↦ hac (measure_singleton x)⟩
  exact map_oracleContour_eq_volume_restrict hT

/-- Exact sublevel tail identity $(P^n)^{\mathrm{r}}\{\pi_{Z^n}(\theta) \le \alpha\} = \alpha$ on
$[0, 1]$. -/
theorem oracleContour_measureReal_le_eq {P : Measure Z} [IsProbabilityMeasure P]
    {T : (Fin n → Z) → Θ → ℝ} {θ : Θ} (hT : AEMeasurable (fun z ↦ T z θ) (sampleLaw P n))
    [NullSingletonClass (pivotLaw P T θ)] {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (sampleLaw P n).real {z | oracleContour P T θ z θ ≤ α} = α := by
  change (sampleLaw P n).real ((fun z ↦ oracleContour P T θ z θ) ⁻¹' Set.Iic α) = α
  rw [← map_measureReal_apply_of_aemeasurable (aemeasurable_oracleContour_self hT)
      measurableSet_Iic, map_oracleContour_eq_volume_restrict hT,
    measureReal_restrict_apply measurableSet_Iic]
  have hinter : Set.Iic α ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 α := by
    ext u; simp only [mem_inter_iff, mem_Iic, mem_Icc]
    exact ⟨fun ⟨huα, h0, _⟩ ↦ ⟨h0, huα⟩, fun ⟨h0, huα⟩ ↦ ⟨huα, h0, huα.trans hα.2⟩⟩
  rw [hinter, Measure.real, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal hα.1]

/-- Contour normality whenever `pivotCdf P T θ` vanishes at some attained discrepancy value. -/
theorem isPossibilityContour_oracleContour_of_pivotCdf_eq_zero (P : Measure Z)
    (T : (Fin n → Z) → Θ → ℝ) (θ : Θ) (z : Fin n → Z)
    (hzero : ∃ ϑ₀ : Θ, pivotCdf P T θ (T z ϑ₀) = 0) :
    IsPossibilityContour (oracleContour P T θ z) := by
  obtain ⟨ϑ₀, hϑ₀⟩ := hzero
  exact isPossibilityContour_of_exists_eq_one
    (fun ϑ ↦ ⟨oracleContour_nonneg P T θ z ϑ, oracleContour_le_one P T θ z ϑ⟩)
    ⟨ϑ₀, by rw [oracleContour_apply, hϑ₀, sub_zero]⟩

/-- Contour normality when `pivotLaw P T θ (Iio 0) = 0` and some $\hat\theta$ has
$T_z(\hat\theta) \le 0$. -/
theorem isPossibilityContour_oracleContour {P : Measure Z} [IsProbabilityMeasure P]
    {T : (Fin n → Z) → Θ → ℝ} {θ : Θ} (hT : AEMeasurable (fun z ↦ T z θ) (sampleLaw P n))
    [NullSingletonClass (pivotLaw P T θ)] (hsupp : pivotLaw P T θ (Set.Iio 0) = 0)
    {z : Fin n → Z} (hatt : ∃ ϑ₀ : Θ, T z ϑ₀ ≤ 0) :
    IsPossibilityContour (oracleContour P T θ z) := by
  have : IsProbabilityMeasure (pivotLaw P T θ) := isProbabilityMeasure_pivotLaw P hT
  obtain ⟨ϑ₀, hϑ₀⟩ := hatt
  refine isPossibilityContour_oracleContour_of_pivotCdf_eq_zero P T θ z ⟨ϑ₀, ?_⟩
  rw [pivotCdf_def]
  have h0 : cdf (pivotLaw P T θ) 0 = 0 := by
    linarith [TauCeti.Probability.one_sub_cdf_zero_eq_one (μ := pivotLaw P T θ) hsupp]
  exact le_antisymm ((monotone_cdf _ hϑ₀).trans_eq h0) (cdf_nonneg _ _)

/-- For `mDiscrepancy`, `oracleContour` is a possibility contour whenever $\hat\theta$ minimizes
empirical risk $P^n$-almost surely. -/
theorem isPossibilityContour_oracleContour_mDiscrepancy {P : Measure Z} [IsProbabilityMeasure P]
    {ℓ : Θ → Z → ℝ} {θ_hat : (Fin n → Z) → Θ} {θ : Θ}
    (hT : AEMeasurable (fun z ↦ mDiscrepancy ℓ θ_hat z θ) (sampleLaw P n))
    [NullSingletonClass (pivotLaw P (mDiscrepancy ℓ θ_hat) θ)]
    (hmin : ∀ᵐ z' ∂sampleLaw P n, IsEmpiricalRiskMinimizer ℓ z' (θ_hat z')) (z : Fin n → Z) :
    IsPossibilityContour (oracleContour P (mDiscrepancy ℓ θ_hat) θ z) := by
  have hsupp : pivotLaw P (mDiscrepancy ℓ θ_hat) θ (Set.Iio 0) = 0 := by
    rw [pivotLaw_def, Measure.map_apply_of_aemeasurable hT measurableSet_Iio]
    refine measure_mono_null (t := {z' | ¬ IsEmpiricalRiskMinimizer ℓ z' (θ_hat z')})
      (fun z' hz' hmin' ↦ ?_) (ae_iff.mp hmin)
    exact not_lt_of_ge (mDiscrepancy_nonneg_of_isEmpiricalRiskMinimizer hmin' θ) hz'
  exact isPossibilityContour_oracleContour hT hsupp ⟨θ_hat z, (mDiscrepancy_self ℓ θ_hat z).le⟩

/-! ### 2. Lemma 1: Exact upper and conjugate lower validity -/

/-- **Lemma 1 (Pointwise Upper Validity, `\label{lem:gim.valid.naive}`)**:
$(P^n)^{\mathrm{r}}\{\overline{\Pi}_{Z^n}(A) \le \alpha\} \le \alpha$ for $A \ni \theta$. -/
theorem oracleUpperProb_measureReal_le {P : Measure Z} [IsProbabilityMeasure P]
    {T : (Fin n → Z) → Θ → ℝ} {θ : Θ} (hT : AEMeasurable (fun z ↦ T z θ) (sampleLaw P n))
    [NullSingletonClass (pivotLaw P T θ)] {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    {A : Set Θ} (hθ : θ ∈ A) :
    (sampleLaw P n).real {z | oracleUpperProb P T θ z A ≤ α} ≤ α := by
  have hsub : {z | oracleUpperProb P T θ z A ≤ α} ⊆ {z | oracleContour P T θ z θ ≤ α} := fun z hz ↦
    (apply_le_possibilityMeasure
      (bddAbove_image_of_bddAbove_range (bddAbove_range_oracleContour P T θ z) A) hθ).trans
      (by rwa [← oracleUpperProb_apply])
  exact (measureReal_mono hsub).trans_eq (oracleContour_measureReal_le_eq hT hα)

/-- **Lemma 1 (Supremum Upper Validity, `\label{lem:gim.valid.naive}`)**:
$\sup_{P \in \mathcal{M} : \theta(P) \in A} (P^n)^{\mathrm{r}}\{\overline{\Pi}_{Z^n}(A) \le \alpha\}
\le \alpha$. -/
theorem sSup_oracleUpperProb_measureReal_le (ℳ : Set (Measure Z)) (T : (Fin n → Z) → Θ → ℝ)
    (θ : Measure Z → Θ) (hprob : ∀ P ∈ ℳ, IsProbabilityMeasure P)
    (hT : ∀ P ∈ ℳ, AEMeasurable (fun z ↦ T z (θ P)) (sampleLaw P n))
    (hatom : ∀ P ∈ ℳ, NullSingletonClass (pivotLaw P T (θ P)))
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (A : Set Θ) :
    sSup ((fun P : Measure Z ↦ (sampleLaw P n).real {z | oracleUpperProb P T (θ P) z A ≤ α}) ''
      {P ∈ ℳ | θ P ∈ A}) ≤ α := by
  refine Real.sSup_le ?_ hα.1
  rintro _ ⟨P, ⟨hP, hθP⟩, rfl⟩
  have := hprob P hP; have := hatom P hP; exact oracleUpperProb_measureReal_le (hT P hP) hα hθP

/-- **Lemma 1 (Pointwise Lower Validity, `\label{lem:gim.valid.naive}`)**:
$(P^n)^{\mathrm{r}}\{\underline{\Pi}_{Z^n}(A) > 1 - \alpha\} \le \alpha$ for $A \not\ni \theta$. -/
theorem oracleLowerProb_measureReal_gt_le {P : Measure Z} [IsProbabilityMeasure P]
    {T : (Fin n → Z) → Θ → ℝ} {θ : Θ} (hT : AEMeasurable (fun z ↦ T z θ) (sampleLaw P n))
    [NullSingletonClass (pivotLaw P T θ)] {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    {A : Set Θ} (hθ : θ ∉ A) :
    (sampleLaw P n).real {z | 1 - α < oracleLowerProb P T θ z A} ≤ α := by
  have hsub : {z | 1 - α < oracleLowerProb P T θ z A} ⊆ {z | oracleUpperProb P T θ z Aᶜ ≤ α} :=
    fun z hz ↦ by
      simp only [mem_ofPred_eq, oracleLowerProb_apply, oracleUpperProb_apply,
        conjugateCapacity_apply] at hz ⊢; linarith
  exact (measureReal_mono hsub).trans (oracleUpperProb_measureReal_le hT hα hθ)

/-- **Lemma 1 (Supremum Lower Validity, `\label{lem:gim.valid.naive}`)**:
$\sup_{P \in \mathcal{M} : \theta(P) \notin A} (P^n)^{\mathrm{r}}\{\underline{\Pi}_{Z^n}(A) >
1 - \alpha\} \le \alpha$. -/
theorem sSup_oracleLowerProb_measureReal_gt_le (ℳ : Set (Measure Z)) (T : (Fin n → Z) → Θ → ℝ)
    (θ : Measure Z → Θ) (hprob : ∀ P ∈ ℳ, IsProbabilityMeasure P)
    (hT : ∀ P ∈ ℳ, AEMeasurable (fun z ↦ T z (θ P)) (sampleLaw P n))
    (hatom : ∀ P ∈ ℳ, NullSingletonClass (pivotLaw P T (θ P)))
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (A : Set Θ) :
    sSup ((fun P : Measure Z ↦ (sampleLaw P n).real {z | 1 - α < oracleLowerProb P T (θ P) z A}) ''
      {P ∈ ℳ | θ P ∉ A}) ≤ α := by
  refine Real.sSup_le ?_ hα.1
  rintro _ ⟨P, ⟨hP, hθP⟩, rfl⟩
  have := hprob P hP; have := hatom P hP; exact oracleLowerProb_measureReal_gt_le (hT P hP) hα hθP

/-- Equivalence between upper validity on true assertions and conjugate lower validity on false
assertions (`Revision1.tex` L310). -/
theorem oracleUpperProb_valid_iff_oracleLowerProb (P : Measure Z) [IsProbabilityMeasure P]
    (T : (Fin n → Z) → Θ → ℝ) (θ : Θ) :
    (∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ A : Set Θ, θ ∈ A →
      (sampleLaw P n).real {z | oracleUpperProb P T θ z A ≤ α} ≤ α) ↔
    (∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ A : Set Θ, θ ∉ A →
      (sampleLaw P n).real {z | 1 - α < oracleLowerProb P T θ z A} ≤ α) := by
  refine ⟨fun hup α hα A hθ ↦ ?_, fun hlow α hα A hθ ↦ ?_⟩
  · refine (measureReal_mono fun z hz ↦ ?_).trans (hup α hα Aᶜ hθ)
    simp only [mem_ofPred_eq, oracleLowerProb_apply, oracleUpperProb_apply,
      conjugateCapacity_apply] at hz ⊢; linarith
  · rcases eq_or_lt_of_le hα.2 with rfl | hα_lt
    · exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      set β : ℝ := min 1 (α + ε)
      have hβ : β ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨le_min zero_le_one (by linarith [hα.1]), min_le_left 1 (α + ε)⟩
      have hlt : α < β := lt_min hα_lt (lt_add_of_pos_right α hε)
      have hsub : {z | oracleUpperProb P T θ z A ≤ α} ⊆
          {z | 1 - β < oracleLowerProb P T θ z Aᶜ} := fun z hz ↦ by
        simp only [mem_ofPred_eq, oracleLowerProb_apply, oracleUpperProb_apply,
          conjugateCapacity_apply, compl_compl] at hz ⊢; linarith
      exact ((measureReal_mono hsub).trans (hlow β hβ Aᶜ (not_notMem.mpr hθ))).trans
        (min_le_right 1 (α + ε))

private lemma sSup_image_le_iff_forall {ℳ : Set (Measure Z)} {p : Measure Z → Prop}
    {f : Measure Z → ℝ} {α : ℝ} (h0 : 0 ≤ α) (hle1 : ∀ P ∈ ℳ, f P ≤ 1) :
    sSup (f '' {P ∈ ℳ | p P}) ≤ α ↔ ∀ P ∈ ℳ, p P → f P ≤ α := by
  refine ⟨fun h P hP hp ↦ ?_, fun h ↦ Real.sSup_le ?_ h0⟩
  · have hbdd : BddAbove (f '' {Q ∈ ℳ | p Q}) :=
      ⟨1, by rintro _ ⟨Q, ⟨hQ, _⟩, rfl⟩; exact hle1 Q hQ⟩
    exact (le_csSup hbdd ⟨P, ⟨hP, hp⟩, rfl⟩).trans h
  · rintro _ ⟨P, ⟨hP, hp⟩, rfl⟩; exact h P hP hp

/-- Model-free supremum form of the equivalence between the two validity conditions in Lemma 1. -/
theorem sSup_oracleUpperProb_valid_iff_oracleLowerProb (ℳ : Set (Measure Z))
    (T : (Fin n → Z) → Θ → ℝ) (θ : Measure Z → Θ) (hprob : ∀ P ∈ ℳ, IsProbabilityMeasure P) :
    (∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ A : Set Θ, sSup ((fun P : Measure Z ↦ (sampleLaw P n).real
        {z | oracleUpperProb P T (θ P) z A ≤ α}) '' {P ∈ ℳ | θ P ∈ A}) ≤ α) ↔
    (∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ A : Set Θ, sSup ((fun P : Measure Z ↦ (sampleLaw P n).real
        {z | 1 - α < oracleLowerProb P T (θ P) z A}) '' {P ∈ ℳ | θ P ∉ A}) ≤ α) := by
  have h1 (E : Measure Z → Set (Fin n → Z)) (P : Measure Z) (hP : P ∈ ℳ) :
      (sampleLaw P n).real (E P) ≤ 1 := by have := hprob P hP; exact measureReal_le_one
  simp_rw [forall_congr' fun α ↦ imp_congr_right fun hα : α ∈ Set.Icc (0 : ℝ) 1 ↦
    forall_congr' fun A ↦ sSup_image_le_iff_forall hα.1 (h1 _)]
  refine ⟨fun h α hα A P hP hθP ↦ ?_, fun h α hα A P hP hθP ↦ ?_⟩
  · have := hprob P hP
    exact (oracleUpperProb_valid_iff_oracleLowerProb P T (θ P)).mp
      (fun β hβ B hB ↦ h β hβ B P hP hB) α hα A hθP
  · have := hprob P hP
    exact (oracleUpperProb_valid_iff_oracleLowerProb P T (θ P)).mpr
      (fun β hβ B hB ↦ h β hβ B P hP hB) α hα A hθP

/-! ### 3. Credal-set validity interpretation (`Revision1.tex` L323) -/

private noncomputable def twoPointCredalMixture [MeasurableSpace Θ]
    (p : ℝ) (ϑ ϑ₀ : Θ) : Measure Θ :=
  ENNReal.ofReal p • Measure.dirac ϑ + ENNReal.ofReal (1 - p) • Measure.dirac ϑ₀

private lemma isProbabilityMeasure_twoPointCredalMixture [MeasurableSpace Θ]
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (ϑ ϑ₀ : Θ) :
    IsProbabilityMeasure (twoPointCredalMixture p ϑ ϑ₀) := ⟨by
  simp only [twoPointCredalMixture, add_apply, smul_apply, Measure.dirac_apply' _ .univ,
    indicator_of_mem (mem_univ _), Pi.one_apply, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add hp.1 (sub_nonneg.mpr hp.2), add_sub_cancel, ENNReal.ofReal_one]⟩

private lemma twoPointCredalMixture_real_apply [MeasurableSpace Θ]
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (ϑ ϑ₀ : Θ) {K : Set Θ} (hK : MeasurableSet K) :
    (twoPointCredalMixture p ϑ ϑ₀).real K =
      p * K.indicator (1 : Θ → ℝ) ϑ + (1 - p) * K.indicator (1 : Θ → ℝ) ϑ₀ := by
  have h1 := ENNReal.mul_ne_top (a := ENNReal.ofReal p)
    ENNReal.ofReal_ne_top (measure_ne_top (Measure.dirac ϑ) K)
  have h2 := ENNReal.mul_ne_top (a := ENNReal.ofReal (1 - p))
    ENNReal.ofReal_ne_top (measure_ne_top (Measure.dirac ϑ₀) K)
  have hind (x : Θ) : (K.indicator (1 : Θ → ℝ≥0∞) x).toReal = K.indicator (1 : Θ → ℝ) x := by
    by_cases hx : x ∈ K <;> simp [hx]
  rw [Measure.real, twoPointCredalMixture, add_apply, smul_apply, smul_apply, smul_eq_mul,
    smul_eq_mul, ENNReal.toReal_add h1 h2, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hp.1, ENNReal.toReal_ofReal (sub_nonneg.mpr hp.2),
    Measure.dirac_apply' ϑ hK, Measure.dirac_apply' ϑ₀ hK, hind ϑ, hind ϑ₀]

private lemma isCompatibleContour_twoPointCredalMixture [MeasurableSpace Θ]
    {π : Θ → ℝ} (h01 : ∀ ϑ, π ϑ ∈ Set.Icc (0 : ℝ) 1) {ϑ₀ : Θ} (hϑ₀ : π ϑ₀ = 1) (ϑ : Θ) :
    IsCompatibleContour (twoPointCredalMixture (π ϑ) ϑ ϑ₀) π := by
  have hbdd : BddAbove (Set.range π) := ⟨1, by rintro _ ⟨θ', rfl⟩; exact (h01 θ').2⟩
  rw [isCompatibleContour_iff]; intro K hK; rw [twoPointCredalMixture_real_apply (h01 ϑ) ϑ ϑ₀ hK]
  by_cases h0K : ϑ₀ ∈ K
  · have hle1 : π ϑ * K.indicator 1 ϑ + (1 - π ϑ) * K.indicator 1 ϑ₀ ≤ 1 := by
      by_cases hϑK : ϑ ∈ K
      · simp [h0K, hϑK]
      · simp [h0K, hϑK]; linarith [(h01 ϑ).1]
    exact hle1.trans (hϑ₀ ▸ apply_le_possibilityMeasure
      (bddAbove_image_of_bddAbove_range hbdd K) h0K)
  · by_cases hϑK : ϑ ∈ K
    · simp only [indicator_of_mem hϑK, indicator_of_notMem h0K, Pi.one_apply, mul_one, mul_zero,
        add_zero]
      exact apply_le_possibilityMeasure (bddAbove_image_of_bddAbove_range hbdd K) hϑK
    · simp [hϑK, h0K, possibilityMeasure_nonneg (fun θ' ↦ (h01 θ').1) K]

/-- Every measure $Q$ credally compatible with `oracleContour` assigns probability $\le \alpha$ to
measurable $A$ whenever $\overline{\Pi}_z(A) \le \alpha$. -/
theorem credal_measureReal_le_of_oracleUpperProb_le [MeasurableSpace Θ]
    {P : Measure Z} {T : (Fin n → Z) → Θ → ℝ} {θ : Θ} {z : Fin n → Z} {A : Set Θ} {α : ℝ}
    (hA : MeasurableSet A) (hle : oracleUpperProb P T θ z A ≤ α) {Q : Measure Θ}
    (hcomp : IsCompatibleContour Q (oracleContour P T θ z)) : Q.real A ≤ α :=
  (isCompatibleContour_iff.mp hcomp hA).trans (oracleUpperProb_apply P T θ z A ▸ hle)

/-- Exact credal-envelope characterization when `oracleContour P T θ z` attains $1$. -/
theorem forall_credal_measureReal_le_iff_oracleUpperProb_le [MeasurableSpace Θ]
    {P : Measure Z} {T : (Fin n → Z) → Θ → ℝ} {θ : Θ} {z : Fin n → Z} {A : Set Θ}
    (hA : MeasurableSet A) (hatt : ∃ ϑ₀ : Θ, oracleContour P T θ z ϑ₀ = 1) (α : ℝ) :
    (∀ Q : Measure Θ, IsProbabilityMeasure Q →
      IsCompatibleContour Q (oracleContour P T θ z) → Q.real A ≤ α) ↔
    oracleUpperProb P T θ z A ≤ α := by
  refine ⟨fun hcred ↦ ?_,
    fun hle _ _ hcomp ↦ credal_measureReal_le_of_oracleUpperProb_le hA hle hcomp⟩
  obtain ⟨ϑ₀, hϑ₀⟩ := hatt
  have h01 := oracleContour_mem_Icc P T θ z
  have hα0 : 0 ≤ α := measureReal_nonneg.trans
    (hcred _ (isProbabilityMeasure_twoPointCredalMixture (h01 ϑ₀) ϑ₀ ϑ₀)
      (isCompatibleContour_twoPointCredalMixture h01 hϑ₀ ϑ₀))
  rw [oracleUpperProb_apply]
  refine (possibilityMeasure_le_iff (bddAbove_range_oracleContour P T θ z) hα0).mpr fun ϑ hϑA ↦ ?_
  have hQ := hcred _ (isProbabilityMeasure_twoPointCredalMixture (h01 ϑ) ϑ ϑ₀)
    (isCompatibleContour_twoPointCredalMixture h01 hϑ₀ ϑ)
  rw [twoPointCredalMixture_real_apply (h01 ϑ) ϑ ϑ₀ hA, indicator_of_mem hϑA, Pi.one_apply,
    mul_one] at hQ
  linarith [mul_nonneg (sub_nonneg.mpr (h01 ϑ).2) (indicator_nonneg (fun _ _ ↦ zero_le_one) ϑ₀
    (s := A) (f := 1))]

/-- **Credal-Set Validity (`Revision1.tex` L323)**: when `oracleContour` attains $1$ $P^n$-a.e., the
credal non-coverage event on measurable $A \ni \theta$ has probability $\le \alpha$. -/
theorem credal_oracleUpperProb_measureReal_le [MeasurableSpace Θ] {P : Measure Z}
    [IsProbabilityMeasure P] {T : (Fin n → Z) → Θ → ℝ} {θ : Θ}
    (hT : AEMeasurable (fun z ↦ T z θ) (sampleLaw P n)) [NullSingletonClass (pivotLaw P T θ)]
    (hatt : ∀ᵐ z ∂sampleLaw P n, ∃ ϑ₀ : Θ, oracleContour P T θ z ϑ₀ = 1)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) {A : Set Θ} (hA : MeasurableSet A) (hθ : θ ∈ A) :
    (sampleLaw P n).real {z | ∀ Q : Measure Θ, IsProbabilityMeasure Q →
      IsCompatibleContour Q (oracleContour P T θ z) → Q.real A ≤ α} ≤ α := by
  have hae : ({z | ∀ Q : Measure Θ, IsProbabilityMeasure Q →
      IsCompatibleContour Q (oracleContour P T θ z) → Q.real A ≤ α} : Set (Fin n → Z)) =ᵐ[
        sampleLaw P n] {z | oracleUpperProb P T θ z A ≤ α} := by
    filter_upwards [hatt] with z hz
    exact forall_credal_measureReal_le_iff_oracleUpperProb_le hA hz α
  rw [measureReal_congr hae]; exact oracleUpperProb_measureReal_le hT hα hθ

/-! ### 4. Corollary 1: Nominal confidence coverage of plausibility regions -/

/-- **Corollary 1 (Exact Non-Coverage, `Revision1.tex` L332–339)**. -/
theorem oraclePlausibilityRegion_notMem_measureReal_eq {P : Measure Z} [IsProbabilityMeasure P]
    {T : (Fin n → Z) → Θ → ℝ} {θ : Θ} (hT : AEMeasurable (fun z ↦ T z θ) (sampleLaw P n))
    [NullSingletonClass (pivotLaw P T θ)] {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (sampleLaw P n).real {z | θ ∉ contourPlausibilityRegion (oracleContour P T θ) α z} = α := by
  simp_rw [notMem_contourPlausibilityRegion_iff]; exact oracleContour_measureReal_le_eq hT hα

/-- **Corollary 1 (Supremum Non-Coverage, `Revision1.tex` L334)**. -/
theorem sSup_oraclePlausibilityRegion_notMem_measureReal_le (ℳ : Set (Measure Z))
    (T : (Fin n → Z) → Θ → ℝ) (θ : Measure Z → Θ) (hprob : ∀ P ∈ ℳ, IsProbabilityMeasure P)
    (hT : ∀ P ∈ ℳ, AEMeasurable (fun z ↦ T z (θ P)) (sampleLaw P n))
    (hatom : ∀ P ∈ ℳ, NullSingletonClass (pivotLaw P T (θ P)))
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    sSup ((fun P : Measure Z ↦ (sampleLaw P n).real
      {z | θ P ∉ contourPlausibilityRegion (oracleContour P T (θ P)) α z}) '' ℳ) ≤ α := by
  refine Real.sSup_le ?_ hα.1; rintro _ ⟨P, hP, rfl⟩
  have := hprob P hP; have := hatom P hP
  exact (oraclePlausibilityRegion_notMem_measureReal_eq (hT P hP) hα).le

/-- **Corollary 1 (Exact Coverage)**: $(P^n)^{\mathrm{r}}\{\theta \in \mathcal{P}_\alpha(Z^n)\} =
1 - \alpha$ for all $\alpha \in [0, 1]$. -/
theorem oraclePlausibilityRegion_mem_measureReal_eq {P : Measure Z} [IsProbabilityMeasure P]
    {T : (Fin n → Z) → Θ → ℝ} {θ : Θ} (hT : AEMeasurable (fun z ↦ T z θ) (sampleLaw P n))
    [NullSingletonClass (pivotLaw P T θ)] {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (sampleLaw P n).real {z | θ ∈ contourPlausibilityRegion (oracleContour P T θ) α z} =
      1 - α := by
  set E : Set (Fin n → Z) := {z | oracleContour P T θ z θ ≤ α}
  have hE_null : NullMeasurableSet E (sampleLaw P n) :=
    (aemeasurable_oracleContour_self hT).nullMeasurable measurableSet_Iic
  have hcompl : {z | θ ∈ contourPlausibilityRegion (oracleContour P T θ) α z} = Eᶜ := by
    ext z
    change θ ∈ contourPlausibilityRegion (oracleContour P T θ) α z ↔ ¬ oracleContour P T θ z θ ≤ α
    rw [← notMem_contourPlausibilityRegion_iff, not_not]
  rw [hcompl, Measure.real, measure_compl₀ hE_null (measure_ne_top _ _), measure_univ,
    ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one, ← Measure.real,
    oracleContour_measureReal_le_eq hT hα]

/-- When `pivotLaw (P_Θ ϑ) T ϑ` is invariant across `(P_Θ ϑ)_{ϑ ∈ Θ₀}`, the oracle plausibility
region restricted to $\Theta_0$ forms a $(1 - \alpha)$-confidence region. -/
theorem isConfidenceRegion_oraclePlausibilityRegion (P_Θ : Θ → Measure Z)
    (T : (Fin n → Z) → Θ → ℝ) (Θ₀ : Set Θ) (ϑ₀ : Θ)
    (hprob : ∀ ϑ ∈ Θ₀, IsProbabilityMeasure (P_Θ ϑ))
    (hT : ∀ ϑ ∈ Θ₀, AEMeasurable (fun z ↦ T z ϑ) (sampleLaw (P_Θ ϑ) n))
    (hpivot : ∀ ϑ ∈ Θ₀, pivotLaw (P_Θ ϑ) T ϑ = pivotLaw (P_Θ ϑ₀) T ϑ₀)
    [NullSingletonClass (pivotLaw (P_Θ ϑ₀) T ϑ₀)] {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    IsConfidenceRegion (fun ϑ ↦ sampleLaw (P_Θ ϑ) n) Θ₀
      (fun z ↦ Θ₀ ∩ contourPlausibilityRegion (oracleContour (P_Θ ϑ₀) T ϑ₀) α z) α := by
  rw [isConfidenceRegion_iff]; refine ⟨fun _ ↦ inter_subset_left, fun ϑ hϑ ↦ ?_⟩
  have := hprob ϑ hϑ
  have : NullSingletonClass (pivotLaw (P_Θ ϑ) T ϑ) := by rw [hpivot ϑ hϑ]; infer_instance
  have heq : {z | ϑ ∈ Θ₀ ∩ contourPlausibilityRegion (oracleContour (P_Θ ϑ₀) T ϑ₀) α z} =
      {z | ϑ ∈ contourPlausibilityRegion (oracleContour (P_Θ ϑ) T ϑ) α z} := by
    ext z; simp [hϑ, mem_contourPlausibilityRegion_iff, oracleContour_apply, pivotCdf_def,
      hpivot ϑ hϑ]
  rw [heq, oraclePlausibilityRegion_mem_measureReal_eq (hT ϑ hϑ) hα]

/-! ### 5. Remark on strong uniform validity and Footnote 3 measurability -/

/-- Collapse of the uncountable union over $A \ni \theta$ to the singleton contour event. -/
theorem setOf_exists_mem_and_oracleUpperProb_le (P : Measure Z) (T : (Fin n → Z) → Θ → ℝ)
    (θ : Θ) (α : ℝ) : {z : Fin n → Z | ∃ A : Set Θ, θ ∈ A ∧ oracleUpperProb P T θ z A ≤ α} =
      {z : Fin n → Z | oracleContour P T θ z θ ≤ α} := by
  simp_rw [oracleUpperProb_apply]
  exact setOf_exists_mem_and_possibilityMeasure_le (bddAbove_range_oracleContour P T θ) θ α

/-- Footnote 3 measurability (`Revision1.tex` L347) of the uncountable post-data union. -/
theorem measurableSet_exists_mem_and_oracleUpperProb_le (P : Measure Z)
    {T : (Fin n → Z) → Θ → ℝ} {θ : Θ} (hT : Measurable (fun z ↦ T z θ)) (α : ℝ) :
    MeasurableSet {z : Fin n → Z | ∃ A : Set Θ, θ ∈ A ∧ oracleUpperProb P T θ z A ≤ α} := by
  rw [setOf_exists_mem_and_oracleUpperProb_le]
  have hfun : (fun z ↦ oracleContour P T θ z θ) =
      (fun t : ℝ ↦ 1 - cdf (pivotLaw P T θ) t) ∘ fun z ↦ T z θ := by
    ext z; rw [Function.comp_apply, oracleContour_apply, pivotCdf_def]
  change MeasurableSet ((fun z ↦ oracleContour P T θ z θ) ⁻¹' Set.Iic α); rw [hfun]
  exact ((measurable_const.sub (monotone_cdf _).measurable).comp hT) measurableSet_Iic

/-- **Strong Uniform Validity (`\label{eq:valid.uniform}`, `Revision1.tex` L345)**. -/
theorem exists_oracleUpperProb_measureReal_eq {P : Measure Z} [IsProbabilityMeasure P]
    {T : (Fin n → Z) → Θ → ℝ} {θ : Θ} (hT : AEMeasurable (fun z ↦ T z θ) (sampleLaw P n))
    [NullSingletonClass (pivotLaw P T θ)] {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (sampleLaw P n).real {z | ∃ A : Set Θ, θ ∈ A ∧ oracleUpperProb P T θ z A ≤ α} = α := by
  rw [setOf_exists_mem_and_oracleUpperProb_le]; exact oracleContour_measureReal_le_eq hT hα

/-- Model-free supremum form of strong uniform validity (`\label{eq:valid.uniform}`). -/
theorem sSup_exists_oracleUpperProb_measureReal_le (ℳ : Set (Measure Z))
    (T : (Fin n → Z) → Θ → ℝ) (θ : Measure Z → Θ) (hprob : ∀ P ∈ ℳ, IsProbabilityMeasure P)
    (hT : ∀ P ∈ ℳ, AEMeasurable (fun z ↦ T z (θ P)) (sampleLaw P n))
    (hatom : ∀ P ∈ ℳ, NullSingletonClass (pivotLaw P T (θ P)))
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) : sSup ((fun P : Measure Z ↦ (sampleLaw P n).real
      {z | ∃ A : Set Θ, θ P ∈ A ∧ oracleUpperProb P T (θ P) z A ≤ α}) '' ℳ) ≤ α := by
  refine Real.sSup_le ?_ hα.1; rintro _ ⟨P, hP, rfl⟩
  have := hprob P hP; have := hatom P hP
  exact (exists_oracleUpperProb_measureReal_eq (hT P hP) hα).le

/-! ### 6. Extension-principle marginal exact validity (`Revision1.tex` L301–305) -/

/-- Extension-principle preimage identity for `marginalOracleUpperProb`. -/
theorem marginalOracleUpperProb_eq_preimage (P : Measure Z)
    (T : (Fin n → Z) → Θ → ℝ) (θ : Θ) (φ : Θ → Φ) (z : Fin n → Z) (C : Set Φ) :
    marginalOracleUpperProb P T θ φ z C = oracleUpperProb P T θ z (φ ⁻¹' C) := by
  rw [marginalOracleUpperProb_apply, marginalOracleContour_def,
    possibilityMeasure_marginalContour (oracleContour_nonneg P T θ z)
      (bddAbove_range_oracleContour P T θ z), ← oracleUpperProb_apply]

/-- Extension-principle preimage identity for `marginalOracleLowerProb`. -/
theorem marginalOracleLowerProb_eq_preimage (P : Measure Z)
    (T : (Fin n → Z) → Θ → ℝ) (θ : Θ) (φ : Θ → Φ) (z : Fin n → Z) (C : Set Φ) :
    marginalOracleLowerProb P T θ φ z C = oracleLowerProb P T θ z (φ ⁻¹' C) := by
  rw [marginalOracleLowerProb_apply, marginalOracleContour_def,
    conjugateCapacity_possibilityMeasure_marginalContour (oracleContour_nonneg P T θ z)
      (bddAbove_range_oracleContour P T θ z), ← oracleLowerProb_apply]

/-- Exact marginal upper-probability validity for any $\varphi(\theta) \in C$. -/
theorem marginalOracleUpperProb_measureReal_le {P : Measure Z} [IsProbabilityMeasure P]
    {T : (Fin n → Z) → Θ → ℝ} {θ : Θ} (φ : Θ → Φ)
    (hT : AEMeasurable (fun z ↦ T z θ) (sampleLaw P n)) [NullSingletonClass (pivotLaw P T θ)]
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) {C : Set Φ} (hφ : φ θ ∈ C) :
    (sampleLaw P n).real {z | marginalOracleUpperProb P T θ φ z C ≤ α} ≤ α := by
  simp_rw [marginalOracleUpperProb_eq_preimage]; exact oracleUpperProb_measureReal_le hT hα hφ

/-- Exact marginal lower-probability validity for any $\varphi(\theta) \notin C$. -/
theorem marginalOracleLowerProb_measureReal_gt_le {P : Measure Z} [IsProbabilityMeasure P]
    {T : (Fin n → Z) → Θ → ℝ} {θ : Θ} (φ : Θ → Φ)
    (hT : AEMeasurable (fun z ↦ T z θ) (sampleLaw P n)) [NullSingletonClass (pivotLaw P T θ)]
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) {C : Set Φ} (hφ : φ θ ∉ C) :
    (sampleLaw P n).real {z | 1 - α < marginalOracleLowerProb P T θ φ z C} ≤ α := by
  simp_rw [marginalOracleLowerProb_eq_preimage]; exact oracleLowerProb_measureReal_gt_le hT hα hφ

/-- Strong uniform marginal validity across all true feature assertions $C \ni \varphi(\theta)$. -/
theorem exists_marginalOracleUpperProb_measureReal_le {P : Measure Z} [IsProbabilityMeasure P]
    {T : (Fin n → Z) → Θ → ℝ} {θ : Θ} (φ : Θ → Φ)
    (hT : AEMeasurable (fun z ↦ T z θ) (sampleLaw P n)) [NullSingletonClass (pivotLaw P T θ)]
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) : (sampleLaw P n).real
      {z | ∃ C : Set Φ, φ θ ∈ C ∧ marginalOracleUpperProb P T θ φ z C ≤ α} ≤ α := by
  refine (measureReal_mono ?_).trans_eq (exists_oracleUpperProb_measureReal_eq hT hα)
  rintro z ⟨C, hC, hz⟩; exact ⟨φ ⁻¹' C, hC, by rwa [← marginalOracleUpperProb_eq_preimage]⟩

/-- Nominal $(1 - \alpha)$ coverage of the marginal plausibility region along $\varphi$. -/
theorem marginalOraclePlausibilityRegion_mem_measureReal_ge {P : Measure Z}
    [IsProbabilityMeasure P] {T : (Fin n → Z) → Θ → ℝ} {θ : Θ} (φ : Θ → Φ)
    (hT : AEMeasurable (fun z ↦ T z θ) (sampleLaw P n)) [NullSingletonClass (pivotLaw P T θ)]
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) : 1 - α ≤ (sampleLaw P n).real
      {z | φ θ ∈ contourPlausibilityRegion (marginalOracleContour P T θ φ) α z} := by
  set E := {z | φ θ ∈ contourPlausibilityRegion (marginalOracleContour P T θ φ) α z}
  have hcompl : (sampleLaw P n).real Eᶜ ≤ α := by
    refine (measureReal_mono fun z hz ↦ ?_).trans_eq (oracleContour_measureReal_le_eq hT hα)
    simp only [E, mem_compl_iff, mem_ofPred_eq, notMem_contourPlausibilityRegion_iff,
      marginalOracleContour_apply] at hz
    exact (le_marginalContour_apply (bddAbove_range_oracleContour P T θ z) φ θ).trans hz
  have h1 : (1 : ℝ) ≤ (sampleLaw P n).real E + (sampleLaw P n).real Eᶜ :=
    (probReal_univ (μ := sampleLaw P n) ▸ union_compl_self E ▸ rfl :
      (1 : ℝ) = (sampleLaw P n).real (E ∪ Eᶜ)).trans_le (measureReal_union_le E Eᶜ)
  linarith

end OracleValidity

/-! ### 7. Non-degenerate intended-domain witness: Gaussian squared-error M-estimation -/

/-- Squared-error loss $\ell_\vartheta(x) = (x - \vartheta)^2$ on $\mathbb{R}$. -/
def sqErrorLoss (ϑ x : ℝ) : ℝ := (x - ϑ) ^ 2
lemma sqErrorLoss_def : sqErrorLoss = fun ϑ x : ℝ ↦ (x - ϑ) ^ 2 := by rfl
@[simp, grind =] lemma sqErrorLoss_apply (ϑ x : ℝ) : sqErrorLoss ϑ x = (x - ϑ) ^ 2 := by rfl

/-- Sample mean $\hat\theta(z) = \frac{1}{n} \sum_{i=1}^n z_i$ on `Fin n → ℝ`. -/
noncomputable def sampleMean {n : ℕ} (z : Fin n → ℝ) : ℝ := (n : ℝ)⁻¹ * ∑ i : Fin n, z i
lemma sampleMean_def {n : ℕ} :
    sampleMean (n := n) = fun z : Fin n → ℝ ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, z i := by rfl
@[simp, grind =] lemma sampleMean_apply {n : ℕ} (z : Fin n → ℝ) :
    sampleMean z = (n : ℝ)⁻¹ * ∑ i : Fin n, z i := by rfl

/-- Under `gaussianReal μ v`, $\mu$ minimizes population squared-error risk. -/
theorem isPopulationRiskMinimizer_gaussianReal_sqErrorLoss (μ : ℝ) (v : ℝ≥0) :
    IsPopulationRiskMinimizer (gaussianReal μ v) sqErrorLoss μ := by
  have hint_id : Integrable (fun x : ℝ ↦ x) (gaussianReal μ v) :=
    memLp_one_iff_integrable.mp (memLp_id_gaussianReal 1)
  have hint_sq : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal μ v) :=
    (memLp_id_gaussianReal 2).integrable_sq
  have hint (ϑ : ℝ) : Integrable (sqErrorLoss ϑ) (gaussianReal μ v) := by
    have heq : sqErrorLoss ϑ = fun x : ℝ ↦ x ^ 2 - 2 * ϑ * x + ϑ ^ 2 := by
      ext x; rw [sqErrorLoss_apply]; ring
    rw [heq]; exact (hint_sq.sub (hint_id.const_mul (2 * ϑ))).add (integrable_const (ϑ ^ 2))
  rw [isPopulationRiskMinimizer_iff]; refine ⟨hint, fun ϑ ↦ sub_nonneg.mp ?_⟩
  rw [populationRisk_apply, populationRisk_apply, ← integral_sub (hint ϑ) (hint μ)]
  have hlin : (fun x : ℝ ↦ sqErrorLoss ϑ x - sqErrorLoss μ x) =
      fun x : ℝ ↦ (-2 * (ϑ - μ)) * x + (ϑ ^ 2 - μ ^ 2) := by ext x; simp [sqErrorLoss_apply]; ring
  rw [hlin, integral_add (hint_id.const_mul _) (integrable_const _), integral_const_mul,
    integral_id_gaussianReal, integral_const, probReal_univ, smul_eq_mul, one_mul]
  nlinarith [sq_nonneg (ϑ - μ)]

/-- On any nonempty sample ($n \ge 1$), excess squared-error risk is $(\bar z_n - \vartheta)^2$. -/
theorem mDiscrepancy_sqErrorLoss_eq_sq {n : ℕ} (hn : 0 < n) (z : Fin n → ℝ) (ϑ : ℝ) :
    mDiscrepancy sqErrorLoss (sampleMean (n := n)) z ϑ = (sampleMean z - ϑ) ^ 2 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [mDiscrepancy_apply, empiricalRisk_apply, empiricalRisk_apply, ← mul_sub,
    ← Finset.sum_sub_distrib]
  have hsum : ∑ i : Fin n, (sqErrorLoss ϑ (z i) - sqErrorLoss (sampleMean z) (z i)) =
      2 * (sampleMean z - ϑ) * (∑ i : Fin n, z i) + (n : ℝ) * (ϑ ^ 2 - sampleMean z ^ 2) := by
    have hterm (i : Fin n) : sqErrorLoss ϑ (z i) - sqErrorLoss (sampleMean z) (z i) =
        2 * (sampleMean z - ϑ) * z i + (ϑ ^ 2 - sampleMean z ^ 2) := by
      simp only [sqErrorLoss_apply]; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul]
  rw [hsum, mul_add, ← mul_assoc, mul_comm (n : ℝ)⁻¹, mul_assoc, ← sampleMean_apply,
    inv_mul_cancel_left₀ hn0]; ring

/-- On any nonempty sample ($n \ge 1$), `sampleMean z` minimizes empirical squared-error risk. -/
theorem isEmpiricalRiskMinimizer_sampleMean {n : ℕ} (hn : 0 < n) (z : Fin n → ℝ) :
    IsEmpiricalRiskMinimizer sqErrorLoss z (sampleMean z) := by
  rw [isEmpiricalRiskMinimizer_iff]; intro ϑ
  have h := mDiscrepancy_sqErrorLoss_eq_sq hn z ϑ
  rw [mDiscrepancy_apply] at h; linarith [sq_nonneg (sampleMean z - ϑ)]

private lemma nullSingletonClass_map_sq {ν : Measure ℝ} [NullSingletonClass ν] :
    NullSingletonClass (ν.map (fun x : ℝ ↦ x ^ 2)) := ⟨fun t ↦ by
  rw [Measure.map_apply (continuous_pow 2).measurable (measurableSet_singleton t)]
  refine measure_mono_null (t := {Real.sqrt t} ∪ {-Real.sqrt t}) (fun x hx ↦ ?_)
    (measure_union_null (measure_singleton _) (measure_singleton _))
  simp only [mem_preimage, mem_singleton_iff, mem_union] at hx ⊢
  exact sq_eq_sq_iff_eq_or_eq_neg.mp (hx.trans (Real.sq_sqrt (hx ▸ sq_nonneg x)).symm)⟩

private lemma nullSingletonClass_pivotLaw_sqErrorLoss {P : Measure ℝ} [IsProbabilityMeasure P]
    [NullSingletonClass P] {n : ℕ} (hn : 0 < n) (μ : ℝ) :
    NullSingletonClass (pivotLaw P (mDiscrepancy sqErrorLoss (sampleMean (n := n))) μ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hmeas_sub : Measurable (fun z : Fin (m + 1) → ℝ ↦ sampleMean z - μ) := by
    have hm_mean : Measurable (sampleMean (n := m + 1)) := by
      rw [sampleMean_def]
      exact measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i)
    exact hm_mean.sub_const μ
  have hmap : pivotLaw P (mDiscrepancy sqErrorLoss (sampleMean (n := m + 1))) μ =
      ((sampleLaw P (m + 1)).map (fun z ↦ sampleMean z - μ)).map (fun x : ℝ ↦ x ^ 2) := by
    rw [pivotLaw_def, Measure.map_map (continuous_pow 2).measurable hmeas_sub]
    congr 1; ext z; exact mDiscrepancy_sqErrorLoss_eq_sq (Nat.succ_pos m) z μ
  rw [hmap]
  have : NullSingletonClass ((sampleLaw P (m + 1)).map (fun z ↦ sampleMean z - μ)) := ⟨fun t ↦ by
    rw [Measure.map_apply hmeas_sub (measurableSet_singleton t)]
    set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0
    have hmp : MeasurePreserving e.symm (P.prod (sampleLaw P m)) (sampleLaw P (m + 1)) := by
      rw [sampleLaw_def, sampleLaw_def]
      exact (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ P) 0).symm
    have hS := hmeas_sub (measurableSet_singleton t)
    rw [← hmp.map_eq, Measure.map_apply e.symm.measurable hS,
      Measure.prod_apply_symm (e.symm.measurable hS)]
    have hslice (y : Fin m → ℝ) :
        P ((fun x ↦ (x, y)) ⁻¹' (e.symm ⁻¹' ((fun z ↦ sampleMean z - μ) ⁻¹' {t}))) = 0 := by
      refine measure_mono_null (t := {((m + 1 : ℕ) : ℝ) * (t + μ) - ∑ j : Fin m, y j})
        (fun x hx ↦ ?_) (measure_singleton _)
      simp only [mem_preimage, mem_singleton_iff, sampleMean_apply, Fin.sum_univ_succ] at hx ⊢
      have hm0 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have he0 : e.symm (x, y) 0 = x := by simp [e]
      have hes (j : Fin m) : e.symm (x, y) j.succ = y j := by simp [e]
      simp_rw [he0, hes] at hx
      have hmul := congrArg (((m + 1 : ℕ) : ℝ) * ·) (eq_add_of_sub_eq hx)
      rw [← mul_assoc, mul_inv_cancel₀ hm0, one_mul] at hmul; linarith
    simp_rw [hslice, lintegral_zero]⟩
  exact nullSingletonClass_map_sq

private lemma measurable_mDiscrepancy_sqErrorLoss {n : ℕ} (hn : 0 < n) (μ : ℝ) :
    Measurable (fun z : Fin n → ℝ ↦ mDiscrepancy sqErrorLoss (sampleMean (n := n)) z μ) := by
  have hm_mean : Measurable (sampleMean (n := n)) := by
    rw [sampleMean_def]
    exact measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i)
  have heq : (fun z : Fin n → ℝ ↦ mDiscrepancy sqErrorLoss (sampleMean (n := n)) z μ) =
      fun z ↦ (sampleMean z - μ) ^ 2 := funext fun z ↦ mDiscrepancy_sqErrorLoss_eq_sq hn z μ
  rw [heq]; exact (hm_mean.sub_const μ).pow_const 2

/-- Non-degenerate Gaussian squared-error M-estimation witness under standard Lean axioms: for all
$n \ge 1$, `gaussianReal 0 1`, `sqErrorLoss`, `θ = 0`, and `sampleMean` jointly satisfy risk
minimization, atomless `pivotLaw`, contour normality, uniform $[0, 1]$ contour law, Lemma 1, and
Corollary 1. -/
theorem gaussianSqErrorOracleValid_of_pos {n : ℕ} (hn : 0 < n) :
    IsPopulationRiskMinimizer (gaussianReal 0 1) sqErrorLoss 0 ∧
    (∀ z : Fin n → ℝ, IsEmpiricalRiskMinimizer sqErrorLoss z (sampleMean z)) ∧
    NullSingletonClass
      (pivotLaw (gaussianReal 0 1) (mDiscrepancy sqErrorLoss (sampleMean (n := n))) 0) ∧
    (∀ z : Fin n → ℝ, IsPossibilityContour
      (oracleContour (gaussianReal 0 1) (mDiscrepancy sqErrorLoss (sampleMean (n := n))) 0 z)) ∧
    ((sampleLaw (gaussianReal 0 1) n).map (fun z ↦ oracleContour (gaussianReal 0 1)
      (mDiscrepancy sqErrorLoss (sampleMean (n := n))) 0 z 0) =
      volume.restrict (Set.Icc (0 : ℝ) 1)) ∧
    (∀ α ∈ Set.Icc (0 : ℝ) 1,
      (∀ A : Set ℝ, (0 : ℝ) ∈ A → (sampleLaw (gaussianReal 0 1) n).real {z | oracleUpperProb
        (gaussianReal 0 1) (mDiscrepancy sqErrorLoss (sampleMean (n := n))) 0 z A ≤ α} ≤ α) ∧
      (∀ A : Set ℝ, (0 : ℝ) ∉ A → (sampleLaw (gaussianReal 0 1) n).real {z | 1 - α < oracleLowerProb
        (gaussianReal 0 1) (mDiscrepancy sqErrorLoss (sampleMean (n := n))) 0 z A} ≤ α) ∧
      (sampleLaw (gaussianReal 0 1) n).real {z | (0 : ℝ) ∈ contourPlausibilityRegion (oracleContour
        (gaussianReal 0 1) (mDiscrepancy sqErrorLoss (sampleMean (n := n))) 0) α z} = 1 - α) := by
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have := nullSingletonClass_pivotLaw_sqErrorLoss (P := gaussianReal 0 1) hn 0
  have hT : AEMeasurable _ (sampleLaw (gaussianReal 0 1) n) :=
    (measurable_mDiscrepancy_sqErrorLoss hn 0).aemeasurable
  refine ⟨isPopulationRiskMinimizer_gaussianReal_sqErrorLoss 0 1,
    isEmpiricalRiskMinimizer_sampleMean hn, inferInstance,
    isPossibilityContour_oracleContour_mDiscrepancy hT
      (Eventually.of_forall (isEmpiricalRiskMinimizer_sampleMean hn)),
    map_oracleContour_eq_volume_restrict hT, fun α hα ↦
      ⟨fun A h0 ↦ oracleUpperProb_measureReal_le hT hα h0,
       fun A h0 ↦ oracleLowerProb_measureReal_gt_le hT hα h0,
       oraclePlausibilityRegion_mem_measureReal_eq hT hα⟩⟩

/-- Across the Gaussian location family $(\mathcal{N}(\mu, 1))_{\mu \in \mathbb{R}}$, the
plausibility region of `oracleContour` is a $(1 - \alpha)$-confidence region on `Set.univ`. -/
theorem isConfidenceRegion_gaussianSqError {n : ℕ} (hn : 0 < n) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    IsConfidenceRegion (fun μ : ℝ ↦ sampleLaw (gaussianReal μ 1) n) Set.univ
      (contourPlausibilityRegion (oracleContour (gaussianReal 0 1)
        (mDiscrepancy sqErrorLoss (sampleMean (n := n))) 0) α) α := by
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have := nullSingletonClass_pivotLaw_sqErrorLoss (P := gaussianReal 0 1) hn 0
  have hpivot (μ : ℝ) (_ : μ ∈ (Set.univ : Set ℝ)) :
      pivotLaw (gaussianReal μ 1) (mDiscrepancy sqErrorLoss (sampleMean (n := n))) μ =
        pivotLaw (gaussianReal 0 1) (mDiscrepancy sqErrorLoss (sampleMean (n := n))) 0 := by
    have h1 : MeasurePreserving (· + μ) (gaussianReal 0 1) (gaussianReal μ 1) :=
      ⟨measurable_id.add_const μ, by simpa using gaussianReal_map_add_const (μ := 0) (v := 1) μ⟩
    have hmp : MeasurePreserving (fun z (i : Fin n) ↦ z i + μ)
        (sampleLaw (gaussianReal 0 1) n) (sampleLaw (gaussianReal μ 1) n) := by
      rw [sampleLaw_def, sampleLaw_def]; exact measurePreserving_pi _ _ fun _ ↦ h1
    rw [pivotLaw_def, pivotLaw_def, ← hmp.map_eq,
      Measure.map_map (measurable_mDiscrepancy_sqErrorLoss hn μ) hmp.measurable]
    congr 1; ext z
    rw [Function.comp_apply, mDiscrepancy_sqErrorLoss_eq_sq hn _ μ,
      mDiscrepancy_sqErrorLoss_eq_sq hn z 0, sub_zero]; congr 1
    rw [sampleMean_apply, sampleMean_apply, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_fin, nsmul_eq_mul, mul_add, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hn.ne'),
      add_sub_cancel_right]
  simpa only [univ_inter] using isConfidenceRegion_oraclePlausibilityRegion
    (fun μ ↦ gaussianReal μ 1) (mDiscrepancy sqErrorLoss (sampleMean (n := n))) Set.univ 0
    (fun _ _ ↦ inferInstance)
    (fun μ _ ↦ (measurable_mDiscrepancy_sqErrorLoss hn μ).aemeasurable) hpivot hα

end Papers.arxiv_2112_10232
