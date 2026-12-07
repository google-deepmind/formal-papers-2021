module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rangel Baldasso, Roberto I. Oliveira, Alan
   Pereira, Guilherme Reis, "A proof of Sanov's Theorem via discretizations", arXiv:2112.04280v2,
   https://arxiv.org/abs/2112.04280v1, DOI: https://doi.org/10.1007/s10959-022-01174-0. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.LargeDeviations.BoundedLipschitzMetric
public import PaperLib.Probability.LargeDeviations.Sanov
public import Mathlib.Probability.Distributions.Gaussian.Real

import TauCeti.InformationTheory.KullbackLeibler.Variational

/-!
# Preliminaries for Sanov's Theorem via Discretizations

Lean 4 formalization of Sections 1 and 2 of Rangel Baldasso, Roberto I. Oliveira, Alan Pereira,
and Guilherme Reis, *A proof of Sanov's Theorem via discretizations*
(`Sanov.tex`, `arXiv:2112.04280`):

1. **Empirical measures** (`\eqref{eq:DefLn}`, lines 59–61): 0-indexed `empiricalMeasure` for
   `n + 1` observations (`n : ℕ`), normalized Dirac sum representation, and measurability.
2. **Variational relative entropy, entropy inequality, and integral formula**
   (`\eqref{eq:variational}`, `\eqref{eq:entropy_inequality}`, `\label{lemma:entropy}`, lines
   63–65 and 147–160): Donsker–Varadhan variational relative entropy `relEntropyVar`, identification
   with `InformationTheory.klDiv` and `TauCeti.Probability.sanovRate`, the extended-real and real
   entropy inequalities, the `klFun` Lebesgue-integral characterization, and the guarded Bochner
   integral `(dυ/dμ) * log (dυ/dμ)` characterization with exact finiteness equivalence.
3. **Large deviation principle and bounded-Lipschitz weak metrization** (`\label{def:LDP}` and
   Section 2 coupling lemma, lines 98–143): `SatisfiesLDP` at speed `((n + 1 : ℝ≥0))⁻¹`,
   equivalence with `TauCeti.Probability.HasLDP` under lower semicontinuity, weak-topology
   metrization by `boundedLipDist`, and the truncated coupling estimate
   `d_BL(μ, ν) ≤ E[min(d(X, Y), 2)]`.
4. **Non-vacuity witnesses on `ℝ`**: explicit verification on `gaussianReal 0 1` and
   `gaussianReal 1 1` (plus singular Dirac `Measure.dirac 0`) matching `relEntropyVar`,
   `sanovRate`, `∫ (dυ/dμ) * log (dυ/dμ) dμ`, `entropy_inequality`, `boundedLipDist`, and
   `SatisfiesLDP`.

## Main declarations

- `Papers.arxiv_2112_04280.empiricalMeasure_eq_average_dirac`,
  `Papers.arxiv_2112_04280.measurable_empiricalMeasure_of_measurable`
- `Papers.arxiv_2112_04280.relEntropyVar`,
  `Papers.arxiv_2112_04280.relEntropyVar_def`,
  `Papers.arxiv_2112_04280.relEntropyVar_eq_klDiv`,
  `Papers.arxiv_2112_04280.relEntropyVar_eq_sanovRate`,
  `Papers.arxiv_2112_04280.relEntropyVar_self`,
  `Papers.arxiv_2112_04280.relEntropyVar_eq_zero_iff`,
  `Papers.arxiv_2112_04280.relEntropyVar_of_not_ac`
- `Papers.arxiv_2112_04280.entropy_inequality_ennreal`,
  `Papers.arxiv_2112_04280.entropy_inequality`,
  `Papers.arxiv_2112_04280.entropy_inequality_ereal`
- `Papers.arxiv_2112_04280.lemma_entropy_integral_formula`,
  `Papers.arxiv_2112_04280.relEntropyVar_eq_lintegral_klFun`,
  `Papers.arxiv_2112_04280.sanovRate_ne_top_iff_ac_and_integrable_rnDeriv_mul_log`,
  `Papers.arxiv_2112_04280.relEntropyVar_ne_top_iff_ac_and_integrable_rnDeriv_mul_log`,
  `Papers.arxiv_2112_04280.sanovRate_ne_top_and_toReal_eq_integral_rnDeriv_mul_log`,
  `Papers.arxiv_2112_04280.relEntropyVar_ne_top_and_toReal_eq_integral_rnDeriv_mul_log`
- `Papers.arxiv_2112_04280.SatisfiesLDP`,
  `Papers.arxiv_2112_04280.satisfiesLDP_def`,
  `Papers.arxiv_2112_04280.hasLDP_iff_satisfiesLDP_of_lowerSemicontinuous`
- `Papers.arxiv_2112_04280.boundedLipDist_eq_sSup_lipschitzWith`,
  `Papers.arxiv_2112_04280.boundedLipDist_weak_metrization`,
  `Papers.arxiv_2112_04280.boundedLipDist_le_expectation_min_dist_two`,
  `Papers.arxiv_2112_04280.boundedLipDist_le_integral_min_dist_two_coupling`
- `Papers.arxiv_2112_04280.relEntropyVar_gaussianReal_one_zero`,
  `Papers.arxiv_2112_04280.boundedLipDist_gaussianReal_zero_one_bounds`,
  `Papers.arxiv_2112_04280.satisfiesLDP_const_gaussianReal`,
  `Papers.arxiv_2112_04280.relEntropyVar_dirac_gaussianReal_eq_top`,
  `Papers.arxiv_2112_04280.empiricalMeasure_eval_real_witness`

## Source correspondence

- `Sanov.tex` (lines 54–164):
  - Eq. (1.1) (lines 59–61): `TauCeti.Probability.empiricalMeasure`,
    `Papers.arxiv_2112_04280.empiricalMeasure_eq_average_dirac`,
    `Papers.arxiv_2112_04280.measurable_empiricalMeasure_of_measurable`.
  - Eq. (1.2) (lines 63–65): `Papers.arxiv_2112_04280.relEntropyVar`,
    `Papers.arxiv_2112_04280.relEntropyVar_def`,
    `Papers.arxiv_2112_04280.relEntropyVar_eq_klDiv`,
    `Papers.arxiv_2112_04280.relEntropyVar_eq_sanovRate`.
  - Definition 2.1 (lines 98–111): `Papers.arxiv_2112_04280.SatisfiesLDP`,
    `Papers.arxiv_2112_04280.satisfiesLDP_def`,
    `Papers.arxiv_2112_04280.hasLDP_iff_satisfiesLDP_of_lowerSemicontinuous`.
  - Weak topology and bounded-Lipschitz metric (lines 113–124):
    `MeasureTheory.boundedLipDist`, `MeasureTheory.isOpen_boundedLipBall`,
    `MeasureTheory.isClosed_boundedLipClosedBall`, `MeasureTheory.boundedLipDist_le_two`,
    `Papers.arxiv_2112_04280.boundedLipDist_eq_sSup_lipschitzWith`,
    `Papers.arxiv_2112_04280.boundedLipDist_weak_metrization`.
  - Lemma 2.2 (lines 127–132):
    `Papers.arxiv_2112_04280.boundedLipDist_le_expectation_min_dist_two`,
    `Papers.arxiv_2112_04280.boundedLipDist_le_integral_min_dist_two_coupling`.
  - Eq. (2.8) (lines 148–150):
    `Papers.arxiv_2112_04280.entropy_inequality_ennreal`,
    `Papers.arxiv_2112_04280.entropy_inequality`,
    `Papers.arxiv_2112_04280.entropy_inequality_ereal`.
  - Lemma 2.3 (lines 152–160):
    `Papers.arxiv_2112_04280.lemma_entropy_integral_formula`,
    `Papers.arxiv_2112_04280.relEntropyVar_eq_lintegral_klFun`,
    `Papers.arxiv_2112_04280.sanovRate_ne_top_iff_ac_and_integrable_rnDeriv_mul_log`,
    `Papers.arxiv_2112_04280.relEntropyVar_ne_top_iff_ac_and_integrable_rnDeriv_mul_log`,
    `Papers.arxiv_2112_04280.sanovRate_ne_top_and_toReal_eq_integral_rnDeriv_mul_log`,
    `Papers.arxiv_2112_04280.relEntropyVar_ne_top_and_toReal_eq_integral_rnDeriv_mul_log`,
    `Papers.arxiv_2112_04280.relEntropyVar_of_not_ac`.
-/

@[expose] public section

namespace Papers.arxiv_2112_04280

open Filter Function InformationTheory MeasureTheory ProbabilityTheory Set Topology
  TauCeti.Probability
open scoped ENNReal NNReal

/-! ### 1. Empirical Measure -/

section EmpiricalMeasure

variable {M Ω : Type*} [MeasurableSpace M]

/-- Normalized Dirac-average expansion of the empirical probability measure of `n + 1` samples
`X 0 ω, ..., X n ω`: `(empiricalMeasure (fun k ↦ X k ω) n : Measure M)` equals
`(n + 1)⁻¹ • ∑ i ∈ Finset.range (n + 1), Measure.dirac (X i ω)`. -/
theorem empiricalMeasure_eq_average_dirac (X : ℕ → Ω → M) (n : ℕ) (ω : Ω) :
    (empiricalMeasure (fun k ↦ X k ω) n : Measure M) =
      ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.range (n + 1), Measure.dirac (X i ω) := by
  rw [empiricalMeasure_toMeasure, Finset.smul_sum]

/-- Measurability of the empirical probability measure `ω ↦ empiricalMeasure (fun k ↦ X k ω) n`
whenever each observation `X k : Ω → M` is measurable. -/
theorem measurable_empiricalMeasure_of_measurable [MeasurableSpace Ω] {X : ℕ → Ω → M}
    (hX : ∀ k, Measurable (X k)) (n : ℕ) :
    Measurable fun ω ↦ empiricalMeasure (fun k ↦ X k ω) n :=
  measurable_empiricalMeasure n fun k _ ↦ hX k

end EmpiricalMeasure

/-! ### 2. Variational Relative Entropy, Entropy Inequality, and Integral Formula -/

section RelativeEntropy

variable {M : Type*} [MeasurableSpace M]

/-- Variational relative entropy between Borel probability measures `υ` and `μ` on `M`:
`sup { ∫ f dυ - log ∫ exp f dμ | f measurable and bounded }`, taking values in `[0, ∞]`
(`ℝ≥0∞`). -/
noncomputable def relEntropyVar (υ μ : ProbabilityMeasure M) : ℝ≥0∞ :=
  ⨆ (f : M → ℝ) (_ : Measurable f) (_ : ∃ C, ∀ x, |f x| ≤ C),
    ENNReal.ofReal
      (∫ x, f x ∂(υ : Measure M) - Real.log (∫ x, Real.exp (f x) ∂(μ : Measure M)))

/-- Definitional expansion of `relEntropyVar`. -/
theorem relEntropyVar_def (υ μ : ProbabilityMeasure M) :
    relEntropyVar υ μ =
      ⨆ (f : M → ℝ) (_ : Measurable f) (_ : ∃ C, ∀ x, |f x| ≤ C),
        ENNReal.ofReal
          (∫ x, f x ∂(υ : Measure M) - Real.log (∫ x, Real.exp (f x) ∂(μ : Measure M))) :=
  rfl

/-- Equivalence between the variational relative entropy `relEntropyVar υ μ` and Mathlib's
Kullback–Leibler divergence `InformationTheory.klDiv (υ : Measure M) (μ : Measure M)`. -/
theorem relEntropyVar_eq_klDiv (υ μ : ProbabilityMeasure M) :
    relEntropyVar υ μ = klDiv (υ : Measure M) (μ : Measure M) :=
  TauCeti.klDiv_eq_iSup_integral_sub_log_integral_exp.symm

/-- Equivalence between `relEntropyVar υ μ` and `sanovRate μ υ` (note the argument order:
`sanovRate μ υ = klDiv (υ : Measure M) (μ : Measure M)`). -/
theorem relEntropyVar_eq_sanovRate (υ μ : ProbabilityMeasure M) :
    relEntropyVar υ μ = sanovRate μ υ := by
  rw [relEntropyVar_eq_klDiv, sanovRate_def]

/-- The variational relative entropy of a probability measure relative to itself is zero. -/
@[simp]
theorem relEntropyVar_self (μ : ProbabilityMeasure M) : relEntropyVar μ μ = 0 := by
  rw [relEntropyVar_eq_sanovRate, sanovRate_self]

/-- The variational relative entropy `relEntropyVar υ μ` vanishes if and only if `υ = μ`. -/
@[simp, grind =]
theorem relEntropyVar_eq_zero_iff {υ μ : ProbabilityMeasure M} :
    relEntropyVar υ μ = 0 ↔ υ = μ := by
  rw [relEntropyVar_eq_sanovRate, sanovRate_eq_zero_iff]

/-- When `υ` is not absolutely continuous with respect to `μ`, `relEntropyVar υ μ = ⊤`. -/
theorem relEntropyVar_of_not_ac {υ μ : ProbabilityMeasure M}
    (h : ¬ ((υ : Measure M) ≪ (μ : Measure M))) :
    relEntropyVar υ μ = ⊤ := by
  rw [relEntropyVar_eq_sanovRate]
  exact sanovRate_of_not_ac h

/-- Extended-real entropy inequality: for any bounded measurable function `f : M → ℝ`,
`ENNReal.ofReal (∫ f dυ - Real.log ∫ exp f dμ) ≤ sanovRate μ υ`. -/
theorem entropy_inequality_ennreal (υ μ : ProbabilityMeasure M) {f : M → ℝ}
    (hf : Measurable f) (hf_bdd : ∃ C, ∀ x, |f x| ≤ C) :
    ENNReal.ofReal
        (∫ x, f x ∂(υ : Measure M) - Real.log (∫ x, Real.exp (f x) ∂(μ : Measure M))) ≤
      sanovRate μ υ := by
  rw [← relEntropyVar_eq_sanovRate, relEntropyVar_def]
  exact le_iSup₂_of_le f hf (le_iSup_of_le hf_bdd le_rfl)

/-- Real-valued entropy inequality: whenever `sanovRate μ υ ≠ ⊤`, for every bounded measurable
function `f : M → ℝ`, `∫ f dυ ≤ (sanovRate μ υ).toReal + Real.log (∫ exp f dμ)`. -/
theorem entropy_inequality (υ μ : ProbabilityMeasure M) {f : M → ℝ}
    (hf : Measurable f) (hf_bdd : ∃ C, ∀ x, |f x| ≤ C) (hfin : sanovRate μ υ ≠ ⊤) :
    ∫ x, f x ∂(υ : Measure M) ≤
      (sanovRate μ υ).toReal + Real.log (∫ x, Real.exp (f x) ∂(μ : Measure M)) := by
  have hle : ∫ x, f x ∂(υ : Measure M) - Real.log (∫ x, Real.exp (f x) ∂(μ : Measure M)) ≤
      (sanovRate μ υ).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal hfin).mp (entropy_inequality_ennreal υ μ hf hf_bdd)
  linarith

/-- Unconditional `EReal`-valued entropy inequality: for any bounded measurable function
`f : M → ℝ` (including when `sanovRate μ υ = ⊤`),
`(∫ f dυ : EReal) ≤ (sanovRate μ υ : EReal) + (Real.log ∫ exp f dμ : EReal)`. -/
theorem entropy_inequality_ereal (υ μ : ProbabilityMeasure M) {f : M → ℝ}
    (hf : Measurable f) (hf_bdd : ∃ C, ∀ x, |f x| ≤ C) :
    ((∫ x, f x ∂(υ : Measure M) : ℝ) : EReal) ≤
      (sanovRate μ υ : EReal) + (Real.log (∫ x, Real.exp (f x) ∂(μ : Measure M)) : EReal) := by
  by_cases hfin : sanovRate μ υ = ⊤
  · rw [hfin, EReal.coe_ennreal_top, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
    exact le_top
  · rw [← EReal.coe_ennreal_toReal hfin, ← EReal.coe_add, EReal.coe_le_coe_iff]
    exact entropy_inequality υ μ hf hf_bdd hfin

/-- Integral formulation of relative entropy: unconditionally in `ℝ≥0∞`, `sanovRate μ υ` equals
`∫⁻ x, ENNReal.ofReal (klFun ((υ.rnDeriv μ x).toReal)) ∂μ` when `υ ≪ μ`, and `⊤` otherwise. -/
theorem lemma_entropy_integral_formula (μ υ : ProbabilityMeasure M) :
    sanovRate μ υ =
      @ite ℝ≥0∞ ((υ : Measure M) ≪ (μ : Measure M)) (Classical.propDecidable _)
        (∫⁻ x, ENNReal.ofReal
          (InformationTheory.klFun (((υ : Measure M).rnDeriv (μ : Measure M) x).toReal))
          ∂(μ : Measure M))
        ⊤ := by
  classical
  rw [sanovRate_def, klDiv_eq_lintegral_klFun]

/-- Variational relative entropy `relEntropyVar υ μ` in `klFun` Lebesgue-integral form. -/
theorem relEntropyVar_eq_lintegral_klFun (υ μ : ProbabilityMeasure M) :
    relEntropyVar υ μ =
      @ite ℝ≥0∞ ((υ : Measure M) ≪ (μ : Measure M)) (Classical.propDecidable _)
        (∫⁻ x, ENNReal.ofReal
          (InformationTheory.klFun (((υ : Measure M).rnDeriv (μ : Measure M) x).toReal))
          ∂(μ : Measure M))
        ⊤ := by
  rw [relEntropyVar_eq_sanovRate, lemma_entropy_integral_formula]

/-- Finiteness characterization of `sanovRate μ υ`: `sanovRate μ υ ≠ ⊤` if and only if `υ ≪ μ`
and `(dυ/dμ) * log (dυ/dμ)` is `μ`-integrable. -/
theorem sanovRate_ne_top_iff_ac_and_integrable_rnDeriv_mul_log (μ υ : ProbabilityMeasure M) :
    sanovRate μ υ ≠ ⊤ ↔
      (υ : Measure M) ≪ (μ : Measure M) ∧
        Integrable (fun x ↦ ((υ : Measure M).rnDeriv (μ : Measure M) x).toReal *
          Real.log ((υ : Measure M).rnDeriv (μ : Measure M) x).toReal) (μ : Measure M) := by
  rw [sanovRate_def, klDiv_ne_top_iff]
  exact and_congr_right fun h ↦ (integrable_rnDeriv_mul_log_iff h).symm

/-- Finiteness characterization of `relEntropyVar υ μ`: `relEntropyVar υ μ ≠ ⊤` if and only if
`υ ≪ μ` and `(dυ/dμ) * log (dυ/dμ)` is `μ`-integrable. -/
theorem relEntropyVar_ne_top_iff_ac_and_integrable_rnDeriv_mul_log (υ μ : ProbabilityMeasure M) :
    relEntropyVar υ μ ≠ ⊤ ↔
      (υ : Measure M) ≪ (μ : Measure M) ∧
        Integrable (fun x ↦ ((υ : Measure M).rnDeriv (μ : Measure M) x).toReal *
          Real.log ((υ : Measure M).rnDeriv (μ : Measure M) x).toReal) (μ : Measure M) := by
  rw [relEntropyVar_eq_sanovRate]
  exact sanovRate_ne_top_iff_ac_and_integrable_rnDeriv_mul_log μ υ

/-- Literal `(dυ/dμ) * log (dυ/dμ)` Bochner-integral formula for `sanovRate μ υ` when `υ ≪ μ`
and the integrand is `μ`-integrable. -/
theorem sanovRate_ne_top_and_toReal_eq_integral_rnDeriv_mul_log {μ υ : ProbabilityMeasure M}
    (hac : (υ : Measure M) ≪ (μ : Measure M))
    (hint : Integrable (fun x ↦ ((υ : Measure M).rnDeriv (μ : Measure M) x).toReal *
      Real.log ((υ : Measure M).rnDeriv (μ : Measure M) x).toReal) (μ : Measure M)) :
    sanovRate μ υ ≠ ⊤ ∧
      (sanovRate μ υ).toReal =
        ∫ x, ((υ : Measure M).rnDeriv (μ : Measure M) x).toReal *
          Real.log ((υ : Measure M).rnDeriv (μ : Measure M) x).toReal ∂(μ : Measure M) := by
  have hne : sanovRate μ υ ≠ ⊤ :=
    (sanovRate_ne_top_iff_ac_and_integrable_rnDeriv_mul_log μ υ).mpr ⟨hac, hint⟩
  refine ⟨hne, ?_⟩
  rw [sanovRate_def, toReal_klDiv_of_measure_eq hac (by simp), integral_rnDeriv_mul_log hac]

/-- Literal `(dυ/dμ) * log (dυ/dμ)` Bochner-integral formula for `relEntropyVar υ μ` when
`υ ≪ μ` and the integrand is `μ`-integrable. -/
theorem relEntropyVar_ne_top_and_toReal_eq_integral_rnDeriv_mul_log {υ μ : ProbabilityMeasure M}
    (hac : (υ : Measure M) ≪ (μ : Measure M))
    (hint : Integrable (fun x ↦ ((υ : Measure M).rnDeriv (μ : Measure M) x).toReal *
      Real.log ((υ : Measure M).rnDeriv (μ : Measure M) x).toReal) (μ : Measure M)) :
    relEntropyVar υ μ ≠ ⊤ ∧
      (relEntropyVar υ μ).toReal =
        ∫ x, ((υ : Measure M).rnDeriv (μ : Measure M) x).toReal *
          Real.log ((υ : Measure M).rnDeriv (μ : Measure M) x).toReal ∂(μ : Measure M) := by
  rw [relEntropyVar_eq_sanovRate]
  exact sanovRate_ne_top_and_toReal_eq_integral_rnDeriv_mul_log hac hint

end RelativeEntropy

/-! ### 3. Large Deviation Principle and Bounded-Lipschitz Metric -/

section LargeDeviationPrinciple

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]

/-- A sequence of measures `P : ℕ → Measure X` satisfies the large deviation principle at speed
`((n + 1 : ℝ≥0))⁻¹` with rate function `I : X → ℝ≥0∞` if open sets satisfy the logarithmic lower
bound and closed sets satisfy the logarithmic upper bound. -/
structure SatisfiesLDP (P : ℕ → Measure X) (I : X → ℝ≥0∞) : Prop where
  /-- Open-set asymptotic logarithmic lower bound. -/
  lower_bound : ∀ O : Set X, IsOpen O →
    -((⨅ x ∈ O, I x : ℝ≥0∞) : EReal) ≤
      liminf (fun n : ℕ ↦ (((((n + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) : EReal) * ENNReal.log (P n O))
        atTop
  /-- Closed-set asymptotic logarithmic upper bound. -/
  upper_bound : ∀ C : Set X, IsClosed C →
    limsup (fun n : ℕ ↦ (((((n + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) : EReal) * ENNReal.log (P n C))
        atTop ≤
      -((⨅ x ∈ C, I x : ℝ≥0∞) : EReal)

/-- Definitional characterization of `SatisfiesLDP`. -/
theorem satisfiesLDP_def (P : ℕ → Measure X) (I : X → ℝ≥0∞) :
    SatisfiesLDP P I ↔
      (∀ O : Set X, IsOpen O →
        -((⨅ x ∈ O, I x : ℝ≥0∞) : EReal) ≤
          liminf (fun n : ℕ ↦ (((((n + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) : EReal) * ENNReal.log (P n O))
            atTop) ∧
      (∀ C : Set X, IsClosed C →
        limsup (fun n : ℕ ↦ (((((n + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) : EReal) * ENNReal.log (P n C))
            atTop ≤
          -((⨅ x ∈ C, I x : ℝ≥0∞) : EReal)) :=
  ⟨fun h ↦ ⟨h.1, h.2⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

/-- Bridge between `TauCeti.Probability.HasLDP` at speed `((n + 1 : ℝ≥0))⁻¹` and `SatisfiesLDP`
whenever the rate function `I` is lower semicontinuous. -/
theorem hasLDP_iff_satisfiesLDP_of_lowerSemicontinuous {P : ℕ → Measure X} {I : X → ℝ≥0∞}
    (hI : LowerSemicontinuous I) :
    HasLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹) P I ↔ SatisfiesLDP P I :=
  ⟨fun h ↦ ⟨h.lower_bound, h.upper_bound⟩, fun h ↦ ⟨hI, h.lower_bound, h.upper_bound⟩⟩

end LargeDeviationPrinciple

section WeakTopologyAndBoundedLipschitz

/-- Supremum characterization of the bounded-Lipschitz metric `d_BL(μ, υ)` over `1`-Lipschitz
functions bounded by `1`. -/
theorem boundedLipDist_eq_sSup_lipschitzWith {M : Type*} [PseudoMetricSpace M] [MeasurableSpace M]
    (μ υ : ProbabilityMeasure M) :
    boundedLipDist (μ : Measure M) (υ : Measure M) =
      sSup { r : ℝ | ∃ f : M → ℝ, LipschitzWith 1 f ∧ (∀ x, |f x| ≤ 1) ∧
        r = |∫ x, f x ∂(υ : Measure M) - ∫ x, f x ∂(μ : Measure M)| } := by
  rw [boundedLipDist_def]
  congr 1
  ext r
  simp only [Set.mem_ofPred_eq, Metric.mem_lipschitzUnitSet_iff_lipschitzWith_one, Real.norm_eq_abs,
    abs_sub_comm]
  constructor
  · rintro ⟨f, ⟨hf1, hf2⟩, rfl⟩
    exact ⟨f, hf1, hf2, rfl⟩
  · rintro ⟨f, hf1, hf2, rfl⟩
    exact ⟨f, ⟨hf1, hf2⟩, rfl⟩

/-- Weak-topology metrization by the bounded-Lipschitz metric on `ProbabilityMeasure M` over a
Polish Borel pseudometric space `M`: convergence in the weak topology holds if and only if
`boundedLipDist (μs i : Measure M) (μ : Measure M) → 0`. -/
theorem boundedLipDist_weak_metrization {M ι : Type*} [PseudoMetricSpace M] [PolishSpace M]
    [MeasurableSpace M] [BorelSpace M] {l : Filter ι} {μs : ι → ProbabilityMeasure M}
    {μ : ProbabilityMeasure M} :
    Tendsto μs l (𝓝 μ) ↔
      Tendsto (fun i ↦ boundedLipDist (μs i : Measure M) (μ : Measure M)) l (𝓝 0) :=
  tendsto_probabilityMeasure_iff_tendsto_boundedLipDist

/-- Coupling bound for the bounded-Lipschitz metric: for any coupling `(X, Y)` of probability
distributions `μ` and `ν` on a Polish Borel metric space `M`,
`boundedLipDist (μ : Measure M) (ν : Measure M) ≤ ∫ ω, min (dist (X ω) (Y ω)) 2 ∂P`. -/
theorem boundedLipDist_le_expectation_min_dist_two {M Ω : Type*} [MetricSpace M] [PolishSpace M]
    [MeasurableSpace M] [BorelSpace M] [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → M} {μ ν : ProbabilityMeasure M}
    (hX : HasLaw X (μ : Measure M) P) (hY : HasLaw Y (ν : Measure M) P) :
    boundedLipDist (μ : Measure M) (ν : Measure M) ≤ ∫ ω, min (dist (X ω) (Y ω)) 2 ∂P := by
  let X' : Ω → M := hX.aemeasurable.mk X
  let Y' : Ω → M := hY.aemeasurable.mk Y
  have hX' : HasLaw X' (μ : Measure M) P := hX.congr hX.aemeasurable.ae_eq_mk.symm
  have hY' : HasLaw Y' (ν : Measure M) P := hY.congr hY.aemeasurable.ae_eq_mk.symm
  refine (boundedLipDist_le_integral_min_two_of_hasLaw
    hX.aemeasurable.measurable_mk hY.aemeasurable.measurable_mk hX' hY').trans_eq ?_
  refine integral_congr_ae ?_
  filter_upwards [hX.aemeasurable.ae_eq_mk, hY.aemeasurable.ae_eq_mk] with ω hωX hωY
  rw [hωX, hωY]

/-- Plan-coupling bound for the bounded-Lipschitz metric: for any coupling `π` of `μ` and `ν` on
a Polish Borel metric space `M`,
`boundedLipDist (μ : Measure M) (ν : Measure M) ≤ ∫ z, min (dist z.1 z.2) 2 ∂π`. -/
theorem boundedLipDist_le_integral_min_dist_two_coupling {M : Type*} [MetricSpace M] [PolishSpace M]
    [MeasurableSpace M] [BorelSpace M] {μ ν : ProbabilityMeasure M} {π : Measure (M × M)}
    (hπ : TauCeti.IsCoupling π (μ : Measure M) (ν : Measure M)) :
    boundedLipDist (μ : Measure M) (ν : Measure M) ≤ ∫ z, min (dist z.1 z.2) 2 ∂π :=
  boundedLipDist_le_integral_min_two_of_isCoupling hπ

end WeakTopologyAndBoundedLipschitz

/-! ### 4. Non-Vacuity Witnesses on `ℝ` -/

section Witnesses

private lemma gaussianReal_one_one_ac_zero_one :
    gaussianReal 1 1 ≪ gaussianReal 0 1 :=
  (gaussianReal_absolutelyContinuous 1 one_ne_zero).trans
    (gaussianReal_absolutelyContinuous' 0 one_ne_zero)

private lemma rnDeriv_gaussianReal_one_one_zero_one :
    (gaussianReal 1 1).rnDeriv (gaussianReal 0 1) =ᵐ[gaussianReal 0 1]
      fun x ↦ ENNReal.ofReal (Real.exp (x - 1 / 2)) := by
  have hdiv := Measure.rnDeriv_eq_div
    (gaussianReal_absolutelyContinuous 1 one_ne_zero)
    (gaussianReal_absolutelyContinuous 0 one_ne_zero)
  have h0_ac := gaussianReal_absolutelyContinuous 0 one_ne_zero
  filter_upwards [hdiv, h0_ac (rnDeriv_gaussianReal 1 1),
    h0_ac (rnDeriv_gaussianReal 0 1)] with x hx h1 h0
  rw [hx, h1, h0, gaussianPDF_def, gaussianPDF_def,
    ← ENNReal.ofReal_div_of_pos (gaussianPDFReal_pos 0 1 x one_ne_zero)]
  congr 1
  simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one]
  have hsqrt : √(2 * Real.pi) ≠ 0 := by positivity
  have hexp0 : Real.exp (-x ^ 2 / 2) ≠ 0 := (Real.exp_pos _).ne'
  rw [div_eq_mul_inv, mul_inv, inv_inv, mul_assoc, mul_left_comm (Real.exp _),
    ← mul_assoc (√(2 * Real.pi))⁻¹, inv_mul_cancel₀ hsqrt, one_mul,
    ← div_eq_mul_inv, ← Real.exp_sub]
  congr 1
  ring

private lemma llr_gaussianReal_one_one_zero_one :
    llr (gaussianReal 1 1) (gaussianReal 0 1) =ᵐ[gaussianReal 1 1] fun x ↦ x - 1 / 2 := by
  filter_upwards [gaussianReal_one_one_ac_zero_one rnDeriv_gaussianReal_one_one_zero_one] with x hx
  simp only [llr_def, hx, ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_exp]

/-- Concrete Gaussian relative-entropy witness on `ℝ`: between `N(1, 1)` and `N(0, 1)`, the
variational relative entropy, Sanov rate, and Bochner integral of `(dυ/dμ) * log (dυ/dμ)` are
all finite and equal to `1 / 2`, and `entropy_inequality` holds on bounded observables. -/
theorem relEntropyVar_gaussianReal_one_zero :
    let μ₀ : ProbabilityMeasure ℝ := (gaussianReal 0 1).toProbabilityMeasure
    let μ₁ : ProbabilityMeasure ℝ := (gaussianReal 1 1).toProbabilityMeasure
    Integrable (fun x ↦ ((μ₁ : Measure ℝ).rnDeriv (μ₀ : Measure ℝ) x).toReal *
        Real.log ((μ₁ : Measure ℝ).rnDeriv (μ₀ : Measure ℝ) x).toReal) (μ₀ : Measure ℝ) ∧
      sanovRate μ₀ μ₁ ≠ ⊤ ∧
      relEntropyVar μ₁ μ₀ = sanovRate μ₀ μ₁ ∧
      (sanovRate μ₀ μ₁).toReal = 1 / 2 ∧
      (sanovRate μ₀ μ₁).toReal =
        ∫ x, ((μ₁ : Measure ℝ).rnDeriv (μ₀ : Measure ℝ) x).toReal *
          Real.log ((μ₁ : Measure ℝ).rnDeriv (μ₀ : Measure ℝ) x).toReal ∂(μ₀ : Measure ℝ) ∧
      relEntropyVar μ₁ μ₀ = ENNReal.ofReal (1 / 2) ∧
      ∫ x, Real.sin x ∂(μ₁ : Measure ℝ) ≤
        (sanovRate μ₀ μ₁).toReal + Real.log (∫ x, Real.exp (Real.sin x) ∂(μ₀ : Measure ℝ)) := by
  let μ₀ : ProbabilityMeasure ℝ := (gaussianReal 0 1).toProbabilityMeasure
  let μ₁ : ProbabilityMeasure ℝ := (gaussianReal 1 1).toProbabilityMeasure
  have hac : (μ₁ : Measure ℝ) ≪ (μ₀ : Measure ℝ) := gaussianReal_one_one_ac_zero_one
  have hid : Integrable (fun x : ℝ ↦ x) (gaussianReal 1 1) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  have hsub : Integrable (fun x : ℝ ↦ x - 1 / 2) (gaussianReal 1 1) :=
    hid.sub (integrable_const (1 / 2))
  have hllr_int : Integrable (llr (μ₁ : Measure ℝ) (μ₀ : Measure ℝ)) (μ₁ : Measure ℝ) :=
    (integrable_congr llr_gaussianReal_one_one_zero_one).mpr hsub
  have hint : Integrable (fun x ↦ ((μ₁ : Measure ℝ).rnDeriv (μ₀ : Measure ℝ) x).toReal *
      Real.log ((μ₁ : Measure ℝ).rnDeriv (μ₀ : Measure ℝ) x).toReal) (μ₀ : Measure ℝ) :=
    (integrable_rnDeriv_mul_log_iff hac).mpr hllr_int
  obtain ⟨hne, htoReal⟩ := sanovRate_ne_top_and_toReal_eq_integral_rnDeriv_mul_log hac hint
  have hint_val :
      ∫ x, ((μ₁ : Measure ℝ).rnDeriv (μ₀ : Measure ℝ) x).toReal *
        Real.log ((μ₁ : Measure ℝ).rnDeriv (μ₀ : Measure ℝ) x).toReal ∂(μ₀ : Measure ℝ) =
        1 / 2 := by
    rw [integral_rnDeriv_mul_log hac]
    change ∫ x, llr (gaussianReal 1 1) (gaussianReal 0 1) x ∂(gaussianReal 1 1) = 1 / 2
    rw [integral_congr_ae llr_gaussianReal_one_one_zero_one,
      integral_sub hid (integrable_const (1 / 2)), integral_const, probReal_univ, smul_eq_mul,
      one_mul]
    change ∫ x : ℝ, x ∂(gaussianReal 1 1) - 1 / 2 = 1 / 2
    rw [integral_id_gaussianReal]
    norm_num
  have hhalf : (sanovRate μ₀ μ₁).toReal = 1 / 2 := htoReal.trans hint_val
  refine ⟨hint, hne, relEntropyVar_eq_sanovRate μ₁ μ₀, hhalf, htoReal, ?_, ?_⟩
  · rw [relEntropyVar_eq_sanovRate, ← hhalf, ENNReal.ofReal_toReal hne]
  · exact entropy_inequality μ₁ μ₀ Real.continuous_sin.measurable ⟨1, Real.abs_sin_le_one⟩ hne

/-- Concrete coupling and metric bounds for `boundedLipDist` on `ℝ` between `N(0, 1)` and
`N(1, 1)`: `0 < boundedLipDist (gaussianReal 0 1) (gaussianReal 1 1) ≤ 1`, proved via the
shift coupling `(X, X + 1)` and `boundedLipDist_le_expectation_min_dist_two`. -/
theorem boundedLipDist_gaussianReal_zero_one_bounds :
    let μ₀ : ProbabilityMeasure ℝ := (gaussianReal 0 1).toProbabilityMeasure
    let μ₁ : ProbabilityMeasure ℝ := (gaussianReal 1 1).toProbabilityMeasure
    0 < boundedLipDist (μ₀ : Measure ℝ) (μ₁ : Measure ℝ) ∧
      boundedLipDist (μ₀ : Measure ℝ) (μ₁ : Measure ℝ) ≤ 1 := by
  let μ₀ : ProbabilityMeasure ℝ := (gaussianReal 0 1).toProbabilityMeasure
  let μ₁ : ProbabilityMeasure ℝ := (gaussianReal 1 1).toProbabilityMeasure
  refine ⟨?_, ?_⟩
  · rw [boundedLipDist_pos_iff]
    intro h
    have heq := gaussianReal_ext_iff.mp h
    norm_num at heq
  · have hX : HasLaw (fun x : ℝ ↦ x) (μ₀ : Measure ℝ) (gaussianReal 0 1) :=
      ⟨aemeasurable_id, Measure.map_id⟩
    have hY : HasLaw (fun x : ℝ ↦ x + 1) (μ₁ : Measure ℝ) (gaussianReal 0 1) := by
      simpa [μ₁] using gaussianReal_add_const hX 1
    have hle := boundedLipDist_le_expectation_min_dist_two hX hY
    refine hle.trans_eq ?_
    have hconst : (fun x : ℝ ↦ min (dist x (x + 1)) 2) = fun _ ↦ (1 : ℝ) := by
      ext x
      rw [Real.dist_eq]
      norm_num
    rw [hconst, integral_const, probReal_univ, smul_eq_mul, mul_one]

/-- Concrete `SatisfiesLDP` and `HasLDP` witness on `ℝ`: the constant sequence
`n ↦ gaussianReal 0 1` satisfies `SatisfiesLDP` and `HasLDP` with identically zero rate
function `fun _ ↦ 0`. -/
theorem satisfiesLDP_const_gaussianReal :
    SatisfiesLDP (fun _ : ℕ ↦ gaussianReal 0 1) (fun _ : ℝ ↦ 0) ∧
      HasLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
        (fun _ : ℕ ↦ gaussianReal 0 1) (fun _ : ℝ ↦ 0) := by
  have hs : SatisfiesLDP (fun _ : ℕ ↦ gaussianReal 0 1) (fun _ : ℝ ↦ 0) := by
    refine ⟨fun O hO ↦ ?_, fun C _ ↦ ?_⟩
    · rcases O.eq_empty_or_nonempty with rfl | hOne
      · simp
      · have hpos : (gaussianReal 0 1) O ≠ 0 := fun h0 ↦
          (hO.measure_pos volume hOne).ne'
            ((gaussianReal_absolutelyContinuous' 0 one_ne_zero) h0)
        have htop : (gaussianReal 0 1) O ≠ ⊤ := measure_ne_top _ _
        have hinf : (⨅ x ∈ O, (0 : ℝ≥0∞)) = 0 := by
          obtain ⟨x₀, hx₀⟩ := hOne
          exact le_antisymm (biInf_le (fun _ ↦ (0 : ℝ≥0∞)) hx₀) bot_le
        rw [hinf, EReal.coe_ennreal_zero, neg_zero]
        have htend : Tendsto
            (fun n : ℕ ↦ (((((n + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) : EReal) *
              ENNReal.log ((gaussianReal 0 1) O)) atTop (𝓝 0) := by
          rw [ENNReal.log_pos_real hpos htop]
          have hreal : Tendsto
              (fun n : ℕ ↦ (((n + 1 : ℝ≥0))⁻¹ : ℝ) *
                Real.log ((gaussianReal 0 1) O).toReal) atTop (𝓝 0) := by
            have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
              by simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
            simpa using (h0.mul_const (Real.log ((gaussianReal 0 1) O).toReal))
          refine (EReal.tendsto_coe.mpr hreal).congr fun n ↦ ?_
          rw [← EReal.coe_mul]
          push_cast
          rfl
        exact htend.liminf_eq.ge
    · rcases C.eq_empty_or_nonempty with rfl | hCne
      · have hconst :
            (fun n : ℕ ↦ (((((n + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) : EReal) *
              ENNReal.log ((gaussianReal 0 1) ∅)) = fun _ ↦ (⊥ : EReal) := by
          ext n
          simp only [measure_empty, ENNReal.log_zero]
          exact EReal.mul_bot_of_pos (EReal.coe_pos.mpr (by positivity))
        rw [hconst, limsup_const_bot]
        exact bot_le
      · have hinf : (⨅ x ∈ C, (0 : ℝ≥0∞)) = 0 := by
          obtain ⟨x₀, hx₀⟩ := hCne
          exact le_antisymm (biInf_le (fun _ ↦ (0 : ℝ≥0∞)) hx₀) bot_le
        rw [hinf, EReal.coe_ennreal_zero, neg_zero]
        refine (limsup_le_limsup (Eventually.of_forall fun n ↦ ?_)).trans_eq (limsup_const 0)
        exact mul_nonpos_of_nonneg_of_nonpos
          (EReal.coe_nonneg.mpr (((n + 1 : ℝ≥0))⁻¹).coe_nonneg)
          (ENNReal.log_le_zero_iff.mpr prob_le_one)
  exact ⟨hs, (hasLDP_iff_satisfiesLDP_of_lowerSemicontinuous lowerSemicontinuous_const).mpr hs⟩

/-- Singular relative-entropy witness on `ℝ`: the Dirac mass `Measure.dirac 0` is not absolutely
continuous with respect to `gaussianReal 0 1`, so `relEntropyVar` equals `⊤`. -/
theorem relEntropyVar_dirac_gaussianReal_eq_top :
    relEntropyVar (Measure.dirac (0 : ℝ)).toProbabilityMeasure
      (gaussianReal 0 1).toProbabilityMeasure = ⊤ := by
  refine relEntropyVar_of_not_ac fun hac ↦ ?_
  have hnull : (gaussianReal 0 1) {(0 : ℝ)} = 0 :=
    (nullSingletonClass_gaussianReal (μ := 0) one_ne_zero).measure_singleton 0
  have hdirac : (Measure.dirac (0 : ℝ)) {(0 : ℝ)} = 0 := hac hnull
  simp at hdirac

/-- Coordinate empirical-measure witness on `ℕ → ℝ`: coordinate projections give a measurable
empirical-measure map whose value equals the normalized Dirac sum. -/
theorem empiricalMeasure_eval_real_witness (n : ℕ) :
    Measurable (fun ω : ℕ → ℝ ↦ empiricalMeasure (fun k ↦ ω k) n) ∧
      ∀ ω : ℕ → ℝ, (empiricalMeasure (fun k ↦ ω k) n : Measure ℝ) =
        ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.range (n + 1), Measure.dirac (ω i) :=
  ⟨measurable_empiricalMeasure_of_measurable (fun k ↦ measurable_pi_apply k) n,
    fun ω ↦ empiricalMeasure_eq_average_dirac (fun k (x : ℕ → ℝ) ↦ x k) n ω⟩

end Witnesses

end Papers.arxiv_2112_04280
