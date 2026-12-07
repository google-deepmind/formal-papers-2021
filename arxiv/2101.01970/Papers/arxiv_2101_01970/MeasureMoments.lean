module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giacomo Albi, Michael Herty, Dante Kalise,
   Chiara Segala, "Moment-Driven Predictive Control of Mean-Field Collective Dynamics",
   arXiv:2101.01970, https://arxiv.org/abs/2101.01970, DOI: https://doi.org/10.1137/21m1391559.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Probability.Kernel.Disintegration.Integral
public import Mathlib.Probability.Moments.Variance

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Measure Moments, Disintegration, and Nonlocal Interaction Operators

This module develops compact-support measure properties, moment and covariance identities,
conditional-kernel disintegration relations, and first- and second-order nonlocal interaction
drift symmetry and bilateral variance bounds on `EuclideanSpace ℝ (Fin d)` under standard Lean
axioms:

1. **Compact ball support (`IsSupportedInBall`)**: measures carried by `Metric.closedBall 0 R`,
   integrability of continuous observables, `MemLp` bounds, and marginal/product/diagonal closure.
2. **Moments, variance, joint covariance, correlation, and conditional first moments**:
   `firstMoment`, `secondMoment`, `measureVariance`, `jointCovariance`, `jointCorrelation`,
   Cauchy–Schwarz bound `|jointCorrelation lam| ≤ 1`, diagonal couplings, and `condFirstMoment`.
3. **First-order and kinetic nonlocal interaction operators (`nonlocalDrift`,
   `kineticNonlocalDrift`)**: anti-symmetry of mean interaction fluxes and quadratic dissipation
   symmetrization identities with bilateral variance bounds in `Set.Icc`.

## Main declarations
* `Papers.«arxiv-2101.01970».IsSupportedInBall`, `firstMoment`, `secondMoment`,
  `measureVariance`, `jointCovariance`, `jointCorrelation`, `condFirstMoment`.
* `Papers.«arxiv-2101.01970».nonlocalDrift`, `two_mul_integral_inner_nonlocalDrift_mem_Icc`,
  `kineticNonlocalDrift`, `two_mul_integral_inner_kineticNonlocalDrift_mem_Icc`.

## Source correspondence
* `arXiv:2101.01970v2` (`AHKS21.tex`):
  * Section 3 (`\label{sec:mean-field}`, lines 263–575): `firstMoment`, `secondMoment`,
    `measureVariance`, `jointCovariance`, `jointCorrelation`, `condFirstMoment`, `nonlocalDrift`.
  * Section 5.2 (`\eqref{eq:MF_CS}`, lines 808–815): `kineticNonlocalDrift`,
    `integral_kineticNonlocalDrift_eq_zero`, `two_mul_integral_inner_kineticNonlocalDrift`,
    `two_mul_integral_inner_kineticNonlocalDrift_mem_Icc`.

## Formalization notes
None.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2101_01970

section BallSupport

/-- A measure `μ` is supported in `Metric.closedBall 0 R` if its complement is `μ`-null. -/
def IsSupportedInBall {E : Type*} [SeminormedAddCommGroup E] [MeasurableSpace E]
    (μ : Measure E) (R : ℝ) : Prop := μ (Metric.closedBall 0 R)ᶜ = 0
theorem isSupportedInBall_def {E : Type*} [SeminormedAddCommGroup E] [MeasurableSpace E]
    (μ : Measure E) (R : ℝ) : IsSupportedInBall μ R = (μ (Metric.closedBall 0 R)ᶜ = 0) := by rfl
@[simp, grind =]
theorem isSupportedInBall_iff {E : Type*} [SeminormedAddCommGroup E] [MeasurableSpace E]
    (μ : Measure E) (R : ℝ) : IsSupportedInBall μ R ↔ μ (Metric.closedBall 0 R)ᶜ = 0 := by rfl

/-- Almost every point under a measure supported in `Metric.closedBall 0 R` lies in that ball. -/
theorem IsSupportedInBall.ae_mem_closedBall {E : Type*} [SeminormedAddCommGroup E]
    [MeasurableSpace E] {μ : Measure E} {R : ℝ} (hμ : IsSupportedInBall μ R) :
    ∀ᵐ x ∂μ, x ∈ Metric.closedBall (0 : E) R := by exact mem_ae_iff.mpr hμ

/-- Almost every point under a measure supported in `Metric.closedBall 0 R` has norm at most `R`. -/
theorem IsSupportedInBall.ae_norm_le {E : Type*} [SeminormedAddCommGroup E] [MeasurableSpace E]
    {μ : Measure E} {R : ℝ} (hμ : IsSupportedInBall μ R) : ∀ᵐ x ∂μ, ‖x‖ ≤ R :=
  hμ.ae_mem_closedBall.mono fun _ hx ↦ mem_closedBall_zero_iff.mp hx

/-- Monotonicity of `IsSupportedInBall` in the radius. -/
theorem IsSupportedInBall.mono {E : Type*} [SeminormedAddCommGroup E] [MeasurableSpace E]
    {μ : Measure E} {R R' : ℝ} (hμ : IsSupportedInBall μ R) (hR : R ≤ R') :
    IsSupportedInBall μ R' := by
  exact measure_mono_null (compl_subset_compl.mpr (Metric.closedBall_subset_closedBall hR)) hμ

/-- Continuous maps on proper Borel spaces are integrable under ball-supported finite measures. -/
theorem IsSupportedInBall.integrable_of_continuous {E F : Type*} [NormedAddCommGroup E]
    [ProperSpace E] [MeasurableSpace E] [OpensMeasurableSpace E] [NormedAddCommGroup F]
    {μ : Measure E} [IsFiniteMeasure μ] {R : ℝ} (hμ : IsSupportedInBall μ R)
    {f : E → F} (hf : Continuous f) : Integrable f μ := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E) R).exists_bound_of_continuousOn hf.continuousOn
  exact Integrable.of_bound hf.aestronglyMeasurable C
    (hμ.ae_mem_closedBall.mono fun x hx ↦ hC x hx)

private lemma IsSupportedInBall.integrable_smul_of_continuous {E F : Type*}
    [NormedAddCommGroup E] [ProperSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure E} [IsFiniteMeasure μ] {R M : ℝ}
    (hμ : IsSupportedInBall μ R) {q : E → ℝ} (hqm : Measurable q) (hqb : ∀ x, |q x| ≤ M)
    {f : E → F} (hf : Continuous f) : Integrable (fun x ↦ q x • f x) μ := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E) R).exists_bound_of_continuousOn hf.continuousOn
  refine Integrable.of_bound (hqm.aestronglyMeasurable.smul hf.aestronglyMeasurable)
    (max M 0 * max C 0) (hμ.ae_mem_closedBall.mono fun x hx ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul ((hqb x).trans (le_max_left M 0)) ((hC x hx).trans (le_max_left C 0))
    (norm_nonneg _) (le_max_right M 0)

/-- Identity integrability for finite measures supported in a closed ball. -/
theorem IsSupportedInBall.integrable_id {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure E} [IsFiniteMeasure μ] {R : ℝ}
    (hμ : IsSupportedInBall μ R) : Integrable (id : E → E) μ :=
  hμ.integrable_of_continuous continuous_id

/-- Squared-norm integrability for finite measures supported in a closed ball. -/
theorem IsSupportedInBall.integrable_norm_sq {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure E} [IsFiniteMeasure μ] {R : ℝ}
    (hμ : IsSupportedInBall μ R) : Integrable (fun x : E ↦ ‖x‖ ^ 2) μ :=
  hμ.integrable_of_continuous (continuous_norm.pow 2)

/-- Every finite measure supported in a closed ball has `MemLp id p` for all exponents `p`. -/
theorem IsSupportedInBall.memLp_id {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure E} [IsFiniteMeasure μ] {R : ℝ}
    (hμ : IsSupportedInBall μ R) (p : ℝ≥0∞) : MemLp (id : E → E) p μ :=
  MemLp.of_bound aestronglyMeasurable_id R hμ.ae_norm_le

/-- First marginal preservation of `IsSupportedInBall`. -/
theorem IsSupportedInBall.fst {E₁ E₂ : Type*} [SeminormedAddCommGroup E₁]
    [SeminormedAddCommGroup E₂] [MeasurableSpace E₁] [OpensMeasurableSpace E₁]
    [MeasurableSpace E₂] {lam : Measure (E₁ × E₂)} {R : ℝ} (hlam : IsSupportedInBall lam R) :
    IsSupportedInBall lam.fst R := by
  rw [isSupportedInBall_iff, Measure.fst_apply Metric.isClosed_closedBall.measurableSet.compl]
  refine measure_mono_null (fun p hp ↦ ?_) hlam
  simp only [mem_preimage, mem_compl_iff, mem_closedBall_zero_iff, Prod.norm_def,
    sup_le_iff] at hp ⊢; exact fun h ↦ hp h.1

/-- Second marginal preservation of `IsSupportedInBall`. -/
theorem IsSupportedInBall.snd {E₁ E₂ : Type*} [SeminormedAddCommGroup E₁]
    [SeminormedAddCommGroup E₂] [MeasurableSpace E₁] [MeasurableSpace E₂]
    [OpensMeasurableSpace E₂] {lam : Measure (E₁ × E₂)} {R : ℝ}
    (hlam : IsSupportedInBall lam R) : IsSupportedInBall lam.snd R := by
  rw [isSupportedInBall_iff, Measure.snd_apply Metric.isClosed_closedBall.measurableSet.compl]
  refine measure_mono_null (fun p hp ↦ ?_) hlam
  simp only [mem_preimage, mem_compl_iff, mem_closedBall_zero_iff, Prod.norm_def,
    sup_le_iff] at hp ⊢; exact fun h ↦ hp h.2

/-- Product preservation of `IsSupportedInBall` for s-finite second factor. -/
theorem IsSupportedInBall.prod {E₁ E₂ : Type*} [SeminormedAddCommGroup E₁]
    [SeminormedAddCommGroup E₂] [MeasurableSpace E₁] [MeasurableSpace E₂]
    {μ₁ : Measure E₁} {μ₂ : Measure E₂} [SFinite μ₂] {R : ℝ}
    (h₁ : IsSupportedInBall μ₁ R) (h₂ : IsSupportedInBall μ₂ R) :
    IsSupportedInBall (μ₁.prod μ₂) R := by
  refine measure_mono_null (t := ((Metric.closedBall (0 : E₁) R)ᶜ ×ˢ univ) ∪
      (univ ×ˢ (Metric.closedBall (0 : E₂) R)ᶜ)) (fun p hp ↦ ?_) (measure_union_null ?_ ?_)
  · simp only [mem_compl_iff, mem_closedBall_zero_iff, Prod.norm_def, sup_le_iff, not_and_or] at hp
    exact hp.imp (fun h ↦ ⟨by simpa [mem_closedBall_zero_iff] using h, trivial⟩)
      (fun h ↦ ⟨trivial, by simpa [mem_closedBall_zero_iff] using h⟩)
  · rw [Measure.prod_prod, h₁, zero_mul]
  · rw [Measure.prod_prod, h₂, mul_zero]

/-- Diagonal pushforward preservation of `IsSupportedInBall`. -/
theorem IsSupportedInBall.map_diag {E : Type*} [SeminormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] {g : Measure E} {R : ℝ}
    (hg : IsSupportedInBall g R) : IsSupportedInBall (g.map fun v ↦ (v, v)) R := by
  rw [isSupportedInBall_iff, Measure.map_apply (f := fun v ↦ (v, v))
    (measurable_id.prodMk measurable_id) Metric.isClosed_closedBall.measurableSet.compl]
  exact measure_mono_null (fun v hv ↦ by simpa [Prod.norm_def] using hv) hg

end BallSupport

section MomentsAndDisintegration

variable {d : ℕ}

/-- First moment (mean vector) `∫ v, v ∂μ` of a measure on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def firstMoment (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    EuclideanSpace ℝ (Fin d) := ∫ v, v ∂μ
theorem firstMoment_def (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    firstMoment μ = ∫ v, v ∂μ := by rfl
@[simp, grind =] theorem firstMoment_zero :
    firstMoment (0 : Measure (EuclideanSpace ℝ (Fin d))) = 0 := by exact integral_zero_measure _

/-- Coordinate evaluation of `firstMoment` for an integrable measure. -/
theorem firstMoment_eval {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hμ : Integrable (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) μ) (j : Fin d) :
    firstMoment μ j = ∫ v, v j ∂μ := by exact ((EuclideanSpace.proj j).integral_comp_comm hμ).symm

/-- Raw scalar second moment `∫ v, ‖v‖ ^ 2 ∂μ` of a measure on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def secondMoment (μ : Measure (EuclideanSpace ℝ (Fin d))) : ℝ := ∫ v, ‖v‖ ^ 2 ∂μ
theorem secondMoment_def (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    secondMoment μ = ∫ v, ‖v‖ ^ 2 ∂μ := by rfl
@[simp, grind =] theorem secondMoment_zero :
    secondMoment (0 : Measure (EuclideanSpace ℝ (Fin d))) = 0 := by exact integral_zero_measure _

/-- The raw second moment of any measure is nonnegative. -/
theorem secondMoment_nonneg (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    0 ≤ secondMoment μ := by exact integral_nonneg fun _ ↦ sq_nonneg _

/-- Scalar trace variance `secondMoment μ - ‖firstMoment μ‖ ^ 2` on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def measureVariance (μ : Measure (EuclideanSpace ℝ (Fin d))) : ℝ :=
  secondMoment μ - ‖firstMoment μ‖ ^ 2
theorem measureVariance_def (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    measureVariance μ = secondMoment μ - ‖firstMoment μ‖ ^ 2 := by rfl
@[simp, grind =] theorem measureVariance_zero :
    measureVariance (0 : Measure (EuclideanSpace ℝ (Fin d))) = 0 := by simp [measureVariance_def]

/-- Centered second-moment representation `measureVariance μ = ∫ v, ‖v - firstMoment μ‖ ^ 2 ∂μ`. -/
theorem measureVariance_eq_integral_norm_sub_sq {μ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure μ] {R : ℝ} (hμ : IsSupportedInBall μ R) :
    measureVariance μ = ∫ v, ‖v - firstMoment μ‖ ^ 2 ∂μ := by
  set m := firstMoment μ
  have hint_id := hμ.integrable_id; have hint_sq := hμ.integrable_norm_sq
  have hint_in : Integrable (fun v ↦ 2 * inner ℝ v m) μ :=
    hμ.integrable_of_continuous (continuous_const.mul (continuous_id.inner continuous_const))
  have h12 : Integrable (fun v ↦ ‖v‖ ^ 2 - 2 * inner ℝ v m) μ := hint_sq.sub hint_in
  have hin_eq : ∫ v, 2 * inner ℝ v m ∂μ = 2 * ‖m‖ ^ 2 := by
    rw [integral_const_mul,
      integral_congr_ae (Filter.Eventually.of_forall fun v ↦ real_inner_comm m v),
      show (∫ v, inner ℝ m v ∂μ) = inner ℝ m m from (innerSL ℝ m).integral_comp_comm hint_id,
      real_inner_self_eq_norm_sq]
  simp_rw [fun v ↦ norm_sub_sq_real v m]
  rw [integral_add h12 (integrable_const (‖m‖ ^ 2)), integral_sub hint_sq hint_in, hin_eq,
    integral_const, probReal_univ, smul_eq_mul, one_mul, measureVariance_def, secondMoment_def]
  ring

/-- Coordinate decomposition of `measureVariance` into the sum of componentwise variances. -/
theorem measureVariance_eq_sum_variance {μ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure μ] {R : ℝ} (hμ : IsSupportedInBall μ R) :
    measureVariance μ =
      ∑ j : Fin d, ProbabilityTheory.variance (fun v : EuclideanSpace ℝ (Fin d) ↦ v j) μ := by
  rw [measureVariance_eq_integral_norm_sub_sq hμ]
  have hnorm : ∀ v : EuclideanSpace ℝ (Fin d),
      ‖v - firstMoment μ‖ ^ 2 = ∑ j : Fin d, (v j - firstMoment μ j) ^ 2 := fun v ↦ by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [Real.norm_eq_abs, sq_abs]
  simp_rw [hnorm]
  rw [integral_finsetSum Finset.univ
    (f := fun (j : Fin d) (v : EuclideanSpace ℝ (Fin d)) ↦ (v j - firstMoment μ j) ^ 2)
    fun j _ ↦ hμ.integrable_of_continuous
      (((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).continuous.sub
        continuous_const).pow 2)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hmeas : AEMeasurable (fun v : EuclideanSpace ℝ (Fin d) ↦ v j) μ :=
    (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).continuous.measurable.aemeasurable
  rw [ProbabilityTheory.variance_eq_integral hmeas, firstMoment_eval hμ.integrable_id j]

/-- Nonnegativity of `measureVariance` for probability measures supported in a ball. -/
theorem measureVariance_nonneg {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    {R : ℝ} (hμ : IsSupportedInBall μ R) : 0 ≤ measureVariance μ := by
  rw [measureVariance_eq_sum_variance hμ]
  exact Finset.sum_nonneg fun j _ ↦ ProbabilityTheory.variance_nonneg _ _

/-- Double-integral identity `∫ v, (∫ w, ‖v - w‖ ^ 2 ∂μ) ∂μ = 2 * measureVariance μ`. -/
theorem integral_integral_norm_sub_sq_eq_two_mul_measureVariance
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ] {R : ℝ}
    (hμ : IsSupportedInBall μ R) :
    ∫ v, (∫ w, ‖v - w‖ ^ 2 ∂μ) ∂μ = 2 * measureVariance μ := by
  have hint_id := hμ.integrable_id; have hint_sq := hμ.integrable_norm_sq
  have hinner_w : ∀ v : EuclideanSpace ℝ (Fin d),
      ∫ w, ‖v - w‖ ^ 2 ∂μ = (‖v‖ ^ 2 - 2 * inner ℝ v (firstMoment μ)) + secondMoment μ := fun v ↦ by
    have hi2 : Integrable (fun w ↦ 2 * inner ℝ v w) μ :=
      hμ.integrable_of_continuous (continuous_const.mul (continuous_const.inner continuous_id))
    have h12 : Integrable (fun w ↦ ‖v‖ ^ 2 - 2 * inner ℝ v w) μ :=
      (integrable_const (‖v‖ ^ 2)).sub hi2
    simp_rw [fun w ↦ norm_sub_sq_real v w]
    rw [integral_add h12 hint_sq, integral_sub (integrable_const _) hi2, integral_const,
      probReal_univ, smul_eq_mul, one_mul, integral_const_mul,
      show (∫ w, inner ℝ v w ∂μ) = inner ℝ v (firstMoment μ) from
        (innerSL ℝ v).integral_comp_comm hint_id, secondMoment_def]
  simp_rw [hinner_w]
  have hi_in : Integrable (fun v ↦ 2 * inner ℝ v (firstMoment μ)) μ :=
    hμ.integrable_of_continuous (continuous_const.mul (continuous_id.inner continuous_const))
  have h12 : Integrable (fun v ↦ ‖v‖ ^ 2 - 2 * inner ℝ v (firstMoment μ)) μ := hint_sq.sub hi_in
  rw [integral_add h12 (integrable_const (secondMoment μ)), integral_sub hint_sq hi_in,
    integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul,
    integral_congr_ae (Filter.Eventually.of_forall fun v ↦ real_inner_comm (firstMoment μ) v),
    show (∫ v, inner ℝ (firstMoment μ) v ∂μ) = inner ℝ (firstMoment μ) (firstMoment μ) from
      (innerSL ℝ (firstMoment μ)).integral_comp_comm hint_id,
    real_inner_self_eq_norm_sq, measureVariance_def, secondMoment_def]; ring

/-- Joint scalar inner-product covariance on `EuclideanSpace ℝ (Fin d)` pairs. -/
noncomputable def jointCovariance
    (lam : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) : ℝ :=
  (∫ p, inner ℝ p.1 p.2 ∂lam) - inner ℝ (firstMoment lam.fst) (firstMoment lam.snd)
theorem jointCovariance_def (lam : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    jointCovariance lam =
      (∫ p, inner ℝ p.1 p.2 ∂lam) - inner ℝ (firstMoment lam.fst) (firstMoment lam.snd) := by rfl

/-- Joint Pearson correlation coefficient associated with `jointCovariance`. -/
noncomputable def jointCorrelation
    (lam : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) : ℝ :=
  jointCovariance lam / Real.sqrt (measureVariance lam.snd * measureVariance lam.fst)
theorem jointCorrelation_def (lam : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    jointCorrelation lam =
      jointCovariance lam / Real.sqrt (measureVariance lam.snd * measureVariance lam.fst) := by rfl

/-- Integrating the first coordinate against a joint measure gives `firstMoment lam.fst`. -/
theorem integral_fst_eq_firstMoment_fst
    (lam : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    (∫ p, p.1 ∂lam) = firstMoment lam.fst := by
  exact (integral_map measurable_fst.aemeasurable aestronglyMeasurable_id).symm

/-- Integrating the second coordinate against a joint measure gives `firstMoment lam.snd`. -/
theorem integral_snd_eq_firstMoment_snd
    (lam : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    (∫ p, p.2 ∂lam) = firstMoment lam.snd := by
  exact (integral_map measurable_snd.aemeasurable aestronglyMeasurable_id).symm

/-- Centered inner-product representation of `jointCovariance`. -/
theorem jointCovariance_eq_integral_centered
    {lam : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure lam] {R : ℝ} (hlam : IsSupportedInBall lam R) :
    jointCovariance lam =
      ∫ p, inner ℝ (p.1 - firstMoment lam.fst) (p.2 - firstMoment lam.snd) ∂lam := by
  set m₁ := firstMoment lam.fst; set m₂ := firstMoment lam.snd
  have hexp : ∀ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      inner ℝ (p.1 - m₁) (p.2 - m₂) =
        ((inner ℝ p.1 p.2 - inner ℝ p.1 m₂) - inner ℝ m₁ p.2) + inner ℝ m₁ m₂ := fun p ↦ by
    rw [inner_sub_left, inner_sub_right, inner_sub_right]; ring
  have hi_12 := hlam.integrable_of_continuous (continuous_fst.inner (𝕜 := ℝ) continuous_snd)
  have hi_1m := hlam.integrable_of_continuous
    (continuous_fst.inner (𝕜 := ℝ) (continuous_const (y := m₂)))
  have hi_m2 := hlam.integrable_of_continuous
    ((continuous_const (y := m₁)).inner (𝕜 := ℝ) continuous_snd)
  have h_a : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      inner ℝ p.1 p.2 - inner ℝ p.1 m₂) lam := hi_12.sub hi_1m
  have h_b : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (inner ℝ p.1 p.2 - inner ℝ p.1 m₂) - inner ℝ m₁ p.2) lam := h_a.sub hi_m2
  have hcomm : (∫ p, inner ℝ p.1 m₂ ∂lam) = ∫ p, inner ℝ m₂ p.1 ∂lam :=
    integral_congr_ae (Filter.Eventually.of_forall fun p ↦ real_inner_comm m₂ p.1)
  have h1m : ∫ p, inner ℝ p.1 m₂ ∂lam = inner ℝ m₁ m₂ := by
    rw [hcomm, show (∫ p, inner ℝ m₂ p.1 ∂lam) = inner ℝ m₂ (∫ p, p.1 ∂lam) from
        (innerSL ℝ m₂).integral_comp_comm (hlam.integrable_of_continuous continuous_fst),
      integral_fst_eq_firstMoment_fst, real_inner_comm]
  have hm2 : ∫ p, inner ℝ m₁ p.2 ∂lam = inner ℝ m₁ m₂ := by
    rw [show (∫ p, inner ℝ m₁ p.2 ∂lam) = inner ℝ m₁ (∫ p, p.2 ∂lam) from
        (innerSL ℝ m₁).integral_comp_comm (hlam.integrable_of_continuous continuous_snd),
      integral_snd_eq_firstMoment_snd]
  simp_rw [hexp]
  rw [integral_add h_b (integrable_const _), integral_sub h_a hi_m2, integral_sub hi_12 hi_1m,
    h1m, hm2, integral_const, probReal_univ, smul_eq_mul, one_mul, jointCovariance_def]; ring

/-- Cauchy–Schwarz inequality for `jointCovariance`. -/
theorem abs_jointCovariance_le_sqrt_mul
    {lam : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure lam] {R : ℝ} (hlam : IsSupportedInBall lam R) :
    |jointCovariance lam| ≤ Real.sqrt (measureVariance lam.snd * measureVariance lam.fst) := by
  set m₁ := firstMoment lam.fst; set m₂ := firstMoment lam.snd
  set V₁ := measureVariance lam.fst; set V₂ := measureVariance lam.snd
  set C := jointCovariance lam; have hV₁_nn : 0 ≤ V₁ := measureVariance_nonneg hlam.fst
  have hV₁_eq : ∫ p, ‖p.1 - m₁‖ ^ 2 ∂lam = V₁ := by
    dsimp only [V₁]; rw [measureVariance_eq_integral_norm_sub_sq hlam.fst]
    exact (integral_map measurable_fst.aemeasurable
      ((continuous_id.sub continuous_const).norm.pow 2).aestronglyMeasurable).symm
  have hV₂_eq : ∫ p, ‖p.2 - m₂‖ ^ 2 ∂lam = V₂ := by
    dsimp only [V₂]; rw [measureVariance_eq_integral_norm_sub_sq hlam.snd]
    exact (integral_map measurable_snd.aemeasurable
      ((continuous_id.sub continuous_const).norm.pow 2).aestronglyMeasurable).symm
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * V₁ - 2 * t * C + V₂ := fun t ↦ by
    have hnn : 0 ≤ ∫ p, ‖t • (p.1 - m₁) - (p.2 - m₂)‖ ^ 2 ∂lam :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hexp : ∀ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        ‖t • (p.1 - m₁) - (p.2 - m₂)‖ ^ 2 =
          (t ^ 2 * ‖p.1 - m₁‖ ^ 2 -
            (2 * t) * inner ℝ (p.1 - m₁) (p.2 - m₂)) + ‖p.2 - m₂‖ ^ 2 := fun p ↦ by
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_smul_left,
        RCLike.conj_to_real]; ring
    have hi1 := hlam.integrable_of_continuous (f := fun p ↦ t ^ 2 * ‖p.1 - m₁‖ ^ 2)
      (continuous_const.mul (((continuous_fst.sub continuous_const).norm).pow 2))
    have hi2 := hlam.integrable_of_continuous
      (f := fun p ↦ (2 * t) * inner ℝ (p.1 - m₁) (p.2 - m₂))
      (continuous_const.mul
        ((continuous_fst.sub continuous_const).inner (continuous_snd.sub continuous_const)))
    have hi3 := hlam.integrable_of_continuous (f := fun p ↦ ‖p.2 - m₂‖ ^ 2)
      (((continuous_snd.sub continuous_const).norm).pow 2)
    have h12 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        t ^ 2 * ‖p.1 - m₁‖ ^ 2 - (2 * t) * inner ℝ (p.1 - m₁) (p.2 - m₂)) lam := hi1.sub hi2
    simp_rw [hexp] at hnn
    rw [integral_add h12 hi3, integral_sub hi1 hi2, integral_const_mul, integral_const_mul,
      hV₁_eq, hV₂_eq, ← jointCovariance_eq_integral_centered hlam] at hnn
    linarith
  have hsq : C ^ 2 ≤ V₂ * V₁ := by
    rcases eq_or_lt_of_le hV₁_nn with hV₁0 | hV₁_pos
    · by_contra hC
      have hC_ne : C ≠ 0 := fun h0 ↦ hC (by rw [h0, ← hV₁0]; norm_num)
      have hq := hquad ((V₂ + 1) / (2 * C)); rw [← hV₁0] at hq
      have : 2 * ((V₂ + 1) / (2 * C)) * C = V₂ + 1 := by field_simp
      linarith
    · have hq := hquad (C / V₁)
      have h1 : (C / V₁) ^ 2 * V₁ - 2 * (C / V₁) * C + V₂ = V₂ - C ^ 2 / V₁ := by field_simp; ring
      rwa [h1, sub_nonneg, div_le_iff₀ hV₁_pos] at hq
  rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq

/-- Unconditional factorization of `jointCovariance` in terms of `jointCorrelation`. -/
theorem jointCovariance_eq_jointCorrelation_mul_sqrt
    {lam : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure lam] {R : ℝ} (hlam : IsSupportedInBall lam R) :
    jointCovariance lam =
      jointCorrelation lam * Real.sqrt (measureVariance lam.snd * measureVariance lam.fst) := by
  rcases eq_or_ne (Real.sqrt (measureVariance lam.snd * measureVariance lam.fst)) 0 with hS | hS
  · have habs := abs_jointCovariance_le_sqrt_mul hlam
    rw [hS] at habs; rw [abs_nonpos_iff.mp habs, hS, mul_zero]
  · rw [jointCorrelation_def, div_mul_cancel₀ _ hS]

/-- Pearson correlation bound `|jointCorrelation lam| ≤ 1`. -/
theorem abs_jointCorrelation_le_one
    {lam : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure lam] {R : ℝ} (hlam : IsSupportedInBall lam R) :
    |jointCorrelation lam| ≤ 1 := by
  rw [jointCorrelation_def, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
  rcases eq_or_lt_of_le (Real.sqrt_nonneg (measureVariance lam.snd * measureVariance lam.fst))
    with hS | hS
  · rw [← hS, div_zero]; norm_num
  · exact (div_le_one hS).mpr (abs_jointCovariance_le_sqrt_mul hlam)

/-- First marginal of the diagonal coupling `g.map (fun v ↦ (v, v))` equals `g`. -/
@[simp]
theorem fst_map_diag {E : Type*} [MeasurableSpace E] (g : Measure E) :
    (g.map fun v ↦ (v, v)).fst = g := by
  rw [Measure.fst_map_prodMk (X := fun v ↦ v) (Y := fun v ↦ v) measurable_id measurable_id]
  exact Measure.map_id

/-- Second marginal of the diagonal coupling `g.map (fun v ↦ (v, v))` equals `g`. -/
@[simp]
theorem snd_map_diag {E : Type*} [MeasurableSpace E] (g : Measure E) :
    (g.map fun v ↦ (v, v)).snd = g := by
  rw [Measure.snd_map_prodMk (X := fun v ↦ v) (Y := fun v ↦ v) measurable_id measurable_id]
  exact Measure.map_id

/-- Joint covariance of the diagonal coupling equals `measureVariance g`. -/
theorem jointCovariance_map_diag {g : Measure (EuclideanSpace ℝ (Fin d))} :
    jointCovariance (g.map fun v ↦ (v, v)) = measureVariance g := by
  rw [jointCovariance_def, fst_map_diag, snd_map_diag,
    integral_map (φ := fun v ↦ (v, v)) (f := fun p ↦ inner ℝ p.1 p.2)
      (measurable_id.prodMk measurable_id).aemeasurable
      (continuous_fst.inner (𝕜 := ℝ) continuous_snd).aestronglyMeasurable]
  simp only [real_inner_self_eq_norm_sq, measureVariance_def, secondMoment_def]

/-- Pearson correlation of the diagonal coupling equals `1` whenever `0 < measureVariance g`. -/
theorem jointCorrelation_map_diag {g : Measure (EuclideanSpace ℝ (Fin d))}
    (hpos : 0 < measureVariance g) : jointCorrelation (g.map fun v ↦ (v, v)) = 1 := by
  rw [jointCorrelation_def, jointCovariance_map_diag, fst_map_diag, snd_map_diag,
    ← sq, Real.sqrt_sq hpos.le, div_self hpos.ne']

/-- Conditional first moment `∫ w, w ∂(lam.condKernel v)` via kernel disintegration. -/
noncomputable def condFirstMoment
    (lam : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure lam] (v : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∫ w, w ∂(lam.condKernel v)
theorem condFirstMoment_def
    (lam : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure lam] :
    condFirstMoment lam = fun v ↦ ∫ w, w ∂(lam.condKernel v) := by rfl
@[simp, grind =]
theorem condFirstMoment_apply
    (lam : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure lam] (v : EuclideanSpace ℝ (Fin d)) :
    condFirstMoment lam v = ∫ w, w ∂(lam.condKernel v) := by rfl

/-- Kernel disintegration `lam.fst ⊗ₘ lam.condKernel = lam` on Euclidean space pairs. -/
theorem compProd_fst_condKernel_eq
    (lam : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure lam] :
    lam.fst ⊗ₘ lam.condKernel = lam := lam.disintegrate lam.condKernel

/-- Integrability of `condFirstMoment lam` with respect to `lam.fst` under compact ball support. -/
theorem integrable_condFirstMoment
    {lam : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure lam] {R : ℝ} (hlam : IsSupportedInBall lam R) :
    Integrable (condFirstMoment lam) lam.fst := by
  exact (hlam.integrable_of_continuous continuous_snd).integral_condKernel

/-- Law of total expectation `∫ v, condFirstMoment lam v ∂lam.fst = firstMoment lam.snd`. -/
theorem integral_condFirstMoment_eq_firstMoment_snd
    {lam : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure lam] {R : ℝ} (hlam : IsSupportedInBall lam R) :
    ∫ v, condFirstMoment lam v ∂lam.fst = firstMoment lam.snd := by
  rw [← integral_snd_eq_firstMoment_snd]
  exact lam.integral_condKernel (hlam.integrable_of_continuous continuous_snd)

/-- Tower identity `∫ v, inner ℝ v (condFirstMoment lam v) ∂lam.fst = ∫ p, inner ℝ p.1 p.2 ∂lam`. -/
theorem integral_inner_condFirstMoment_eq
    {lam : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure lam] {R : ℝ} (hlam : IsSupportedInBall lam R) :
    ∫ v, inner ℝ v (condFirstMoment lam v) ∂lam.fst = ∫ p, inner ℝ p.1 p.2 ∂lam := by
  have hsnd := hlam.integrable_of_continuous continuous_snd
  have hcongr : (∫ v, inner ℝ v (condFirstMoment lam v) ∂lam.fst) =
      ∫ v, ∫ w, inner ℝ v w ∂(lam.condKernel v) ∂lam.fst :=
    integral_congr_ae
      (hsnd.condKernel_ae.mono fun v hv ↦ ((innerSL ℝ v).integral_comp_comm hv).symm)
  rw [hcongr, lam.integral_condKernel (f := fun p ↦ inner ℝ p.1 p.2)
    (hlam.integrable_of_continuous (continuous_fst.inner (𝕜 := ℝ) continuous_snd))]

end MomentsAndDisintegration

section NonlocalDrift

variable {d : ℕ}

private lemma abs_le_max_of_mem_Icc {a b x : ℝ} (hx : x ∈ Set.Icc (-a) b) :
    |x| ≤ max |a| |b| := by
  rw [abs_le]
  refine ⟨?_, hx.2.trans ((le_abs_self b).trans (le_max_right |a| |b|))⟩
  exact ((neg_le_neg (le_max_left |a| |b|)).trans (by simpa using neg_abs_le (-a))).trans hx.1

private lemma integrable_kernelDrift {X : Type*} [NormedAddCommGroup X] [ProperSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {K : X → X → ℝ}
    (hKm : Measurable (Function.uncurry K)) {a b : ℝ} (hKb : ∀ q p, K q p ∈ Set.Icc (-a) b)
    {vel : X → EuclideanSpace ℝ (Fin d)} (hvel : Continuous vel)
    {g : Measure X} [IsFiniteMeasure g] {R : ℝ} (hg : IsSupportedInBall g R) :
    Integrable (fun q ↦ ∫ p, K q p • (vel p - vel q) ∂g) g :=
  ((hg.prod hg).integrable_smul_of_continuous hKm (fun r ↦ abs_le_max_of_mem_Icc (hKb r.1 r.2))
    ((hvel.comp continuous_snd).sub (hvel.comp continuous_fst))).integral_prod_left

private lemma integral_kernelDrift_eq_zero {X : Type*} [NormedAddCommGroup X] [ProperSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {K : X → X → ℝ}
    (hKm : Measurable (Function.uncurry K)) (hKsymm : ∀ q p, K q p = K p q)
    {a b : ℝ} (hKb : ∀ q p, K q p ∈ Set.Icc (-a) b)
    {vel : X → EuclideanSpace ℝ (Fin d)} (hvel : Continuous vel)
    {g : Measure X} [IsFiniteMeasure g] {R : ℝ} (hg : IsSupportedInBall g R) :
    ∫ q, (∫ p, K q p • (vel p - vel q) ∂g) ∂g = 0 := by
  set S : EuclideanSpace ℝ (Fin d) := ∫ q, (∫ p, K q p • (vel p - vel q) ∂g) ∂g
  have hF := (hg.prod hg).integrable_smul_of_continuous hKm
    (fun r ↦ abs_le_max_of_mem_Icc (hKb r.1 r.2))
    ((hvel.comp continuous_snd).sub (hvel.comp continuous_fst))
  have hneg : S = -S := by
    calc S = ∫ p, ∫ q, K q p • (vel p - vel q) ∂g ∂g := integral_integral_swap hF
      _ = ∫ q, ∫ p, -(K q p • (vel p - vel q)) ∂g ∂g :=
          integral_congr_ae (Filter.Eventually.of_forall fun q ↦
            integral_congr_ae (Filter.Eventually.of_forall fun p ↦ by
              dsimp only; rw [hKsymm p q, ← smul_neg, neg_sub]))
      _ = -S := by simp_rw [integral_neg]; rfl
  have htwo : (2 : ℝ) • S = 0 := by rw [two_smul]; nth_rw 2 [hneg]; exact add_neg_cancel S
  exact (smul_eq_zero.mp htwo).resolve_left two_ne_zero

private lemma two_mul_integral_inner_kernelDrift {X : Type*} [NormedAddCommGroup X]
    [ProperSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] {K : X → X → ℝ}
    (hKm : Measurable (Function.uncurry K)) (hKsymm : ∀ q p, K q p = K p q)
    {a b : ℝ} (hKb : ∀ q p, K q p ∈ Set.Icc (-a) b)
    {vel : X → EuclideanSpace ℝ (Fin d)} (hvel : Continuous vel)
    {g : Measure X} [IsFiniteMeasure g] {R : ℝ} (hg : IsSupportedInBall g R) :
    2 * ∫ q, inner ℝ (vel q) (∫ p, K q p • (vel p - vel q) ∂g) ∂g =
      - ∫ q, (∫ p, ‖vel q - vel p‖ ^ 2 * K q p ∂g) ∂g := by
  have hslice : ∀ q, Integrable (fun p ↦ K q p • (vel p - vel q)) g := fun q ↦
    hg.integrable_smul_of_continuous (hKm.comp measurable_prodMk_left)
      (fun p ↦ abs_le_max_of_mem_Icc (hKb q p)) (hvel.sub continuous_const)
  have hstep1 : ∀ q, inner ℝ (vel q) (∫ p, K q p • (vel p - vel q) ∂g) =
      ∫ p, K q p * inner ℝ (vel q) (vel p - vel q) ∂g := fun q ↦ by
    simpa only [innerSL_apply_apply, inner_smul_right] using
      ((innerSL ℝ (vel q)).integral_comp_comm (hslice q)).symm
  have hG : Integrable (fun r : X × X ↦
      K r.1 r.2 * inner ℝ (vel r.1) (vel r.2 - vel r.1)) (g.prod g) :=
    (hg.prod hg).integrable_smul_of_continuous hKm (fun r ↦ abs_le_max_of_mem_Icc (hKb r.1 r.2))
      ((hvel.comp continuous_fst).inner (𝕜 := ℝ)
        ((hvel.comp continuous_snd).sub (hvel.comp continuous_fst)))
  set I := ∫ q, ∫ p, K q p * inner ℝ (vel q) (vel p - vel q) ∂g ∂g
  have hswap : I = ∫ q, ∫ p, K q p * (- inner ℝ (vel p) (vel p - vel q)) ∂g ∂g :=
    (integral_integral_swap hG).trans <| integral_congr_ae (Filter.Eventually.of_forall fun q ↦
      integral_congr_ae (Filter.Eventually.of_forall fun p ↦ by
        dsimp only; rw [hKsymm p q, ← inner_neg_right, neg_sub]))
  have hG2 : Integrable (fun q ↦ ∫ p, K q p * (- inner ℝ (vel p) (vel p - vel q)) ∂g) g :=
    ((hg.prod hg).integrable_smul_of_continuous hKm (fun r ↦ abs_le_max_of_mem_Icc (hKb r.1 r.2))
      ((hvel.comp continuous_snd).inner (𝕜 := ℝ)
        ((hvel.comp continuous_snd).sub (hvel.comp continuous_fst))).neg).integral_prod_left
  simp_rw [hstep1]
  have h2I : 2 * I = ∫ q, (∫ p, -(‖vel q - vel p‖ ^ 2 * K q p) ∂g) ∂g := by
    calc 2 * I = I + ∫ q, ∫ p, K q p * (- inner ℝ (vel p) (vel p - vel q)) ∂g ∂g := by
          rw [← hswap]; ring
      _ = ∫ q, ((∫ p, K q p * inner ℝ (vel q) (vel p - vel q) ∂g) +
            ∫ p, K q p * (- inner ℝ (vel p) (vel p - vel q)) ∂g) ∂g :=
          (integral_add hG.integral_prod_left hG2).symm
      _ = ∫ q, (∫ p, -(‖vel q - vel p‖ ^ 2 * K q p) ∂g) ∂g := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun q ↦ ?_); dsimp only
          have hs1 : Integrable (fun p ↦ K q p * inner ℝ (vel q) (vel p - vel q)) g :=
            hg.integrable_smul_of_continuous (hKm.comp measurable_prodMk_left)
              (fun p ↦ abs_le_max_of_mem_Icc (hKb q p))
              ((continuous_const (y := vel q)).inner (𝕜 := ℝ) (hvel.sub continuous_const))
          have hs2 : Integrable (fun p ↦ K q p * (- inner ℝ (vel p) (vel p - vel q))) g :=
            hg.integrable_smul_of_continuous (hKm.comp measurable_prodMk_left)
              (fun p ↦ abs_le_max_of_mem_Icc (hKb q p))
              (hvel.inner (𝕜 := ℝ) (hvel.sub continuous_const)).neg
          rw [← integral_add hs1 hs2]
          refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_); dsimp only
          have halg : inner ℝ (vel q) (vel p - vel q) - inner ℝ (vel p) (vel p - vel q) =
              - ‖vel q - vel p‖ ^ 2 := by
            rw [← inner_sub_left, ← neg_sub (vel q) (vel p), inner_neg_right,
              real_inner_self_eq_norm_sq]
          linear_combination K q p * halg
  rw [h2I]; simp_rw [integral_neg]

private lemma integral_integral_norm_sub_sq_vel_mul_bounds {X : Type*} [NormedAddCommGroup X]
    [ProperSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] {K : X → X → ℝ}
    (hKm : Measurable (Function.uncurry K)) {a b : ℝ} (hKb : ∀ q p, K q p ∈ Set.Icc (-a) b)
    {vel : X → EuclideanSpace ℝ (Fin d)} (hvel : Continuous vel)
    {g : Measure X} [IsFiniteMeasure g] {R : ℝ} (hg : IsSupportedInBall g R) :
    (-a) * ∫ q, (∫ p, ‖vel q - vel p‖ ^ 2 ∂g) ∂g ≤
        ∫ q, (∫ p, ‖vel q - vel p‖ ^ 2 * K q p ∂g) ∂g ∧
      ∫ q, (∫ p, ‖vel q - vel p‖ ^ 2 * K q p ∂g) ∂g ≤
        b * ∫ q, (∫ p, ‖vel q - vel p‖ ^ 2 ∂g) ∂g := by
  have hsq_slice : ∀ q, Integrable (fun p ↦ ‖vel q - vel p‖ ^ 2) g := fun q ↦
    hg.integrable_of_continuous (((continuous_const.sub hvel).norm).pow 2)
  have hK_slice : ∀ q, Integrable (fun p ↦ ‖vel q - vel p‖ ^ 2 * K q p) g := fun q ↦
    (hg.integrable_smul_of_continuous (q := fun p ↦ K q p) (f := fun p ↦ ‖vel q - vel p‖ ^ 2)
      (hKm.comp measurable_prodMk_left) (fun p ↦ abs_le_max_of_mem_Icc (hKb q p))
      (((continuous_const (y := vel q)).sub hvel).norm.pow 2)).congr
      (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)
  have hsq_outer : Integrable (fun q ↦ ∫ p, ‖vel q - vel p‖ ^ 2 ∂g) g :=
    ((hg.prod hg).integrable_of_continuous
      ((((hvel.comp continuous_fst).sub (hvel.comp continuous_snd)).norm).pow 2)).integral_prod_left
  have hK_outer : Integrable (fun q ↦ ∫ p, ‖vel q - vel p‖ ^ 2 * K q p ∂g) g :=
    (((hg.prod hg).integrable_smul_of_continuous (q := Function.uncurry K)
      (f := fun r : X × X ↦ ‖vel r.1 - vel r.2‖ ^ 2) hKm
      (fun r ↦ abs_le_max_of_mem_Icc (hKb r.1 r.2))
      ((((hvel.comp continuous_fst).sub (hvel.comp continuous_snd)).norm).pow 2)).congr
      (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)).integral_prod_left
  refine ⟨?_, ?_⟩ <;> rw [← integral_const_mul]
  · refine integral_mono (hsq_outer.const_mul (-a)) hK_outer fun q ↦ ?_
    dsimp only; rw [← integral_const_mul]
    exact integral_mono ((hsq_slice q).const_mul (-a)) (hK_slice q) fun p ↦ by
      dsimp only; linarith [mul_le_mul_of_nonneg_left (hKb q p).1 (sq_nonneg ‖vel q - vel p‖)]
  · refine integral_mono hK_outer (hsq_outer.const_mul b) fun q ↦ ?_
    dsimp only; rw [← integral_const_mul]
    exact integral_mono (hK_slice q) ((hsq_slice q).const_mul b) fun p ↦ by
      dsimp only; linarith [mul_le_mul_of_nonneg_left (hKb q p).2 (sq_nonneg ‖vel q - vel p‖)]

/-- Nonlocal binary interaction operator `nonlocalDrift P g v = ∫ w, P v w • (w - v) ∂g`. -/
noncomputable def nonlocalDrift (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : Measure (EuclideanSpace ℝ (Fin d))) (v : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) := ∫ w, P v w • (w - v) ∂g
theorem nonlocalDrift_def (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : Measure (EuclideanSpace ℝ (Fin d))) :
    nonlocalDrift P g = fun v ↦ ∫ w, P v w • (w - v) ∂g := by rfl
@[simp, grind =]
theorem nonlocalDrift_apply (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : Measure (EuclideanSpace ℝ (Fin d))) (v : EuclideanSpace ℝ (Fin d)) :
    nonlocalDrift P g v = ∫ w, P v w • (w - v) ∂g := by rfl

/-- Integrability of `nonlocalDrift P g` with respect to `g` for bounded measurable `P`. -/
theorem integrable_nonlocalDrift {P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hPm : Measurable (Function.uncurry P)) {a b : ℝ} (hPb : ∀ v w, P v w ∈ Set.Icc (-a) b)
    {g : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure g] {R : ℝ}
    (hg : IsSupportedInBall g R) : Integrable (nonlocalDrift P g) g := by
  exact integrable_kernelDrift hPm hPb continuous_id hg

/-- Conservation of momentum `∫ v, nonlocalDrift P g v ∂g = 0` for symmetric bounded kernels. -/
theorem integral_nonlocalDrift_eq_zero {P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hPm : Measurable (Function.uncurry P)) (hPsymm : ∀ v w, P v w = P w v) {a b : ℝ}
    (hPb : ∀ v w, P v w ∈ Set.Icc (-a) b) {g : Measure (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure g] {R : ℝ} (hg : IsSupportedInBall g R) :
    ∫ v, nonlocalDrift P g v ∂g = 0 := by
  exact integral_kernelDrift_eq_zero hPm hPsymm hPb continuous_id hg

/-- Quadratic dissipation symmetrization identity for `nonlocalDrift`. -/
theorem two_mul_integral_inner_nonlocalDrift
    {P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hPm : Measurable (Function.uncurry P)) (hPsymm : ∀ v w, P v w = P w v) {a b : ℝ}
    (hPb : ∀ v w, P v w ∈ Set.Icc (-a) b) {g : Measure (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure g] {R : ℝ} (hg : IsSupportedInBall g R) :
    2 * ∫ v, inner ℝ v (nonlocalDrift P g v) ∂g = - ∫ v, (∫ w, ‖v - w‖ ^ 2 * P v w ∂g) ∂g := by
  exact two_mul_integral_inner_kernelDrift hPm hPsymm hPb continuous_id hg

/-- Bilateral variance bounds for `∫ v, (∫ w, ‖v - w‖ ^ 2 * P v w ∂g) ∂g` when `P` takes values
in `Set.Icc (-a) b`. -/
theorem integral_integral_norm_sub_sq_mul_mem_Icc
    {P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hPm : Measurable (Function.uncurry P)) {a b : ℝ} (hPb : ∀ v w, P v w ∈ Set.Icc (-a) b)
    {g : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure g] {R : ℝ}
    (hg : IsSupportedInBall g R) :
    (∫ v, (∫ w, ‖v - w‖ ^ 2 * P v w ∂g) ∂g) ∈
      Set.Icc (-2 * a * measureVariance g) (2 * b * measureVariance g) := by
  obtain ⟨hlow, hhigh⟩ := integral_integral_norm_sub_sq_vel_mul_bounds hPm hPb continuous_id hg
  dsimp only [id_eq] at hlow hhigh
  rw [integral_integral_norm_sub_sq_eq_two_mul_measureVariance hg] at hlow hhigh
  exact ⟨by linarith, by linarith⟩

/-- Negated bilateral variance bounds for `- ∫ v, (∫ w, ‖v - w‖ ^ 2 * P v w ∂g) ∂g`. -/
theorem neg_integral_integral_norm_sub_sq_mul_mem_Icc
    {P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hPm : Measurable (Function.uncurry P)) {a b : ℝ} (hPb : ∀ v w, P v w ∈ Set.Icc (-a) b)
    {g : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure g] {R : ℝ}
    (hg : IsSupportedInBall g R) :
    (- ∫ v, (∫ w, ‖v - w‖ ^ 2 * P v w ∂g) ∂g) ∈
      Set.Icc (-2 * b * measureVariance g) (2 * a * measureVariance g) := by
  obtain ⟨h₁, h₂⟩ := integral_integral_norm_sub_sq_mul_mem_Icc hPm hPb hg
  exact ⟨by linarith, by linarith⟩

/-- Bilateral variance bounds for `2 * ∫ v, inner ℝ v (nonlocalDrift P g v) ∂g`. -/
theorem two_mul_integral_inner_nonlocalDrift_mem_Icc
    {P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hPm : Measurable (Function.uncurry P)) (hPsymm : ∀ v w, P v w = P w v) {a b : ℝ}
    (hPb : ∀ v w, P v w ∈ Set.Icc (-a) b) {g : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure g] {R : ℝ} (hg : IsSupportedInBall g R) :
    (2 * ∫ v, inner ℝ v (nonlocalDrift P g v) ∂g) ∈
      Set.Icc (-2 * b * measureVariance g) (2 * a * measureVariance g) := by
  rw [two_mul_integral_inner_nonlocalDrift hPm hPsymm hPb hg]
  exact neg_integral_integral_norm_sub_sq_mul_mem_Icc hPm hPb hg

/-- Kinetic phase-space nonlocal alignment operator `∫ p, P x p.1 • (p.2 - v) ∂g`. -/
noncomputable def kineticNonlocalDrift (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
    (x v : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) := ∫ p, P x p.1 • (p.2 - v) ∂g
theorem kineticNonlocalDrift_def (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    kineticNonlocalDrift P g = fun x v ↦ ∫ p, P x p.1 • (p.2 - v) ∂g := by rfl
@[simp, grind =]
theorem kineticNonlocalDrift_apply (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
    (x v : EuclideanSpace ℝ (Fin d)) :
    kineticNonlocalDrift P g x v = ∫ p, P x p.1 • (p.2 - v) ∂g := by rfl

private lemma measurable_uncurry_posKernel
    {P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hPm : Measurable (Function.uncurry P)) :
    Measurable (Function.uncurry
      fun q p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ P q.1 p.1) :=
  hPm.comp ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))

/-- Integrability of `fun q ↦ kineticNonlocalDrift P g q.1 q.2` for bounded measurable `P`. -/
theorem integrable_kineticNonlocalDrift
    {P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hPm : Measurable (Function.uncurry P)) {a b : ℝ} (hPb : ∀ x y, P x y ∈ Set.Icc (-a) b)
    {g : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure g]
    {R : ℝ} (hg : IsSupportedInBall g R) :
    Integrable (fun q ↦ kineticNonlocalDrift P g q.1 q.2) g := by
  exact integrable_kernelDrift (measurable_uncurry_posKernel hPm) (fun q p ↦ hPb q.1 p.1)
    continuous_snd hg

/-- Conservation of mean velocity momentum `∫ q, kineticNonlocalDrift P g q.1 q.2 ∂g = 0`. -/
theorem integral_kineticNonlocalDrift_eq_zero
    {P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hPm : Measurable (Function.uncurry P)) (hPsymm : ∀ x y, P x y = P y x) {a b : ℝ}
    (hPb : ∀ x y, P x y ∈ Set.Icc (-a) b)
    {g : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure g]
    {R : ℝ} (hg : IsSupportedInBall g R) : ∫ q, kineticNonlocalDrift P g q.1 q.2 ∂g = 0 := by
  exact integral_kernelDrift_eq_zero (measurable_uncurry_posKernel hPm) (fun q p ↦ hPsymm q.1 p.1)
    (fun q p ↦ hPb q.1 p.1) continuous_snd hg

/-- Kinetic quadratic velocity dissipation symmetrization identity. -/
theorem two_mul_integral_inner_kineticNonlocalDrift
    {P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hPm : Measurable (Function.uncurry P)) (hPsymm : ∀ x y, P x y = P y x) {a b : ℝ}
    (hPb : ∀ x y, P x y ∈ Set.Icc (-a) b)
    {g : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure g] {R : ℝ}
    (hg : IsSupportedInBall g R) : 2 * ∫ q, inner ℝ q.2 (kineticNonlocalDrift P g q.1 q.2) ∂g =
      - ∫ q, (∫ p, ‖q.2 - p.2‖ ^ 2 * P q.1 p.1 ∂g) ∂g := by
  exact two_mul_integral_inner_kernelDrift (measurable_uncurry_posKernel hPm)
    (fun q p ↦ hPsymm q.1 p.1) (fun q p ↦ hPb q.1 p.1) continuous_snd hg

/-- Bilateral velocity-variance bounds for `kineticNonlocalDrift` via `measureVariance g.snd`. -/
theorem two_mul_integral_inner_kineticNonlocalDrift_mem_Icc
    {P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hPm : Measurable (Function.uncurry P)) (hPsymm : ∀ x y, P x y = P y x) {a b : ℝ}
    (hPb : ∀ x y, P x y ∈ Set.Icc (-a) b)
    {g : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure g]
    {R : ℝ} (hg : IsSupportedInBall g R) :
    (2 * ∫ q, inner ℝ q.2 (kineticNonlocalDrift P g q.1 q.2) ∂g) ∈
      Set.Icc (-2 * b * measureVariance g.snd) (2 * a * measureVariance g.snd) := by
  rw [two_mul_integral_inner_kineticNonlocalDrift hPm hPsymm hPb hg]
  obtain ⟨hlow, hhigh⟩ := integral_integral_norm_sub_sq_vel_mul_bounds
    (measurable_uncurry_posKernel hPm) (fun q p ↦ hPb q.1 p.1) continuous_snd hg
  have hsnd_eq : (∫ q, (∫ p, ‖q.2 - p.2‖ ^ 2 ∂g) ∂g) = 2 * measureVariance g.snd := by
    have hinner : ∀ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        (∫ p, ‖q.2 - p.2‖ ^ 2 ∂g) = ∫ w, ‖q.2 - w‖ ^ 2 ∂g.snd := fun q ↦
      (integral_map measurable_snd.aemeasurable
        (((continuous_const.sub continuous_id).norm).pow 2).aestronglyMeasurable).symm
    simp_rw [hinner]
    have hf_aesm : AEStronglyMeasurable (fun v ↦ ∫ w, ‖v - w‖ ^ 2 ∂g.snd) g.snd :=
      ((hg.snd.prod hg.snd).integrable_of_continuous
        (((continuous_fst.sub continuous_snd).norm).pow 2)).integral_prod_left.aestronglyMeasurable
    rw [(integral_map measurable_snd.aemeasurable hf_aesm).symm, ← Measure.snd,
      integral_integral_norm_sub_sq_eq_two_mul_measureVariance hg.snd]
  rw [hsnd_eq] at hlow hhigh
  exact ⟨by linarith, by linarith⟩

end NonlocalDrift

end Papers.arxiv_2101_01970
