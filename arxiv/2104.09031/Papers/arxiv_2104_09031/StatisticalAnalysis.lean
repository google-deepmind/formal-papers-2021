module

/- Source paper attribution (adapted work):
   Adapted from: Meysam Mahjoob, Seyed Sajjad Fazeli, Soodabeh Milanlouei, and Leyla Sadat
   Tavassoli, "A Modified Adaptive Genetic Algorithm for Multi-product Multi-period Inventory
   Routing Problem", arXiv:2104.09031 (v2), https://arxiv.org/abs/2104.09031.
   Copyright (c) 2021 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original authors or licensors is implied.
-/

public import PaperLib.Probability.Moments.StudentStatistic
public import PaperLib.Statistics.LinearModel.StudentTCritical
public import PaperLib.Statistics.TwoSampleTest.PooledVariance
public import TauCeti.Probability.Distributions.StudentT.Quantile

import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Paired Student's $t$-Test Statistical Analysis (`arXiv:2104.09031v2`)

Multi-run problem averaging, paired Student's $t$-statistic, two-sided Student's $t$ $p$-values
and critical values on `TauCeti.Probability.studentTMeasure` (via
`ProbabilityTheory.studentTTwoSidedPValue` and `ProbabilityTheory.studentTCritical`), three-way
confidence-interval hypothesis-test duality, and analytical verification of the 96-instance
five-run paired $t$-test reported in Section 4.2 of Mahjoob, Fazeli, Milanlouei, and Tavassoli
(`arXiv:2104.09031v2`), where paired differences are formed in the order `MAGA - CHMPIRP` so
negative mean differences (`-49.47`) and $t$-statistics (`-9.52`) reflect lower objective costs
for MAGA.

## Main declarations

- **Multi-run averaging and paired $t$-statistic**:
  `Papers.arxiv_2104_09031.instanceRunMean`, `Papers.arxiv_2104_09031.pairedDiff`,
  `Papers.arxiv_2104_09031.pairedSampleMean`, `Papers.arxiv_2104_09031.pairedStdError`,
  `Papers.arxiv_2104_09031.pairedTStatistic`,
  `Papers.arxiv_2104_09031.pairedSampleMean_eq_sub`,
  `Papers.arxiv_2104_09031.pairedSampleMean_instanceRunMean`,
  `Papers.arxiv_2104_09031.pairedStdError_pos`,
  `Papers.arxiv_2104_09031.pairedTStatistic_eq_div_pairedStdError`,
  `Papers.arxiv_2104_09031.pairedTStatistic_swap`,
  `Papers.arxiv_2104_09031.pairedTStatistic_add_right`,
  `Papers.arxiv_2104_09031.pairedTStatistic_neg_iff`.
- **Two-sided $p$-value tail formula, paired confidence interval, and hypothesis-test duality**:
  `Papers.arxiv_2104_09031.studentTTwoSidedPValue_eq_two_mul_tail`,
  `Papers.arxiv_2104_09031.pairedConfidenceInterval`,
  `Papers.arxiv_2104_09031.zero_not_mem_pairedConfidenceInterval_iff_abs_gt`,
  `Papers.arxiv_2104_09031.studentTTwoSidedPValue_lt_iff_studentTCritical_lt`,
  `Papers.arxiv_2104_09031.zero_not_mem_pairedConfidenceInterval_iff_pValue_lt`.
- **Analytical verification of the 96-instance Section 4.2 test**:
  `Papers.arxiv_2104_09031.studentTTwoSidedPValue_95_neg_952_bounds`,
  `Papers.arxiv_2104_09031.studentTTwoSidedPValue_95_neg_952_lt_alpha`,
  `Papers.arxiv_2104_09031.chmpirpBenchmarkRuns`, `Papers.arxiv_2104_09031.magaBenchmarkRuns`,
  `Papers.arxiv_2104_09031.chmpirpBenchmarkRuns_pos`,
  `Papers.arxiv_2104_09031.magaBenchmarkRuns_pos`,
  `Papers.arxiv_2104_09031.benchmarkRuns_pairedTTest`.

## Source correspondence

Corresponds to `Manuscript.tex` (`arXiv:2104.09031v2`),
Section 4.2 (`\subsection{Statistical Analysis}`):

- Five-run per-instance averaging and paired differences: `instanceRunMean`, `pairedDiff`,
  `pairedSampleMean`, `pairedSampleMean_eq_sub`, `pairedSampleMean_instanceRunMean`.
- Paired Student's $t$-statistic (`t = -9.52`, `ν = 95`): `pairedStdError`, `pairedTStatistic`,
  `pairedTStatistic_eq_div_pairedStdError`, `pairedTStatistic_swap`,
  `pairedTStatistic_add_right`, `pairedTStatistic_neg_iff`.
- Two-sided $p$-value (`p ≈ 1.7e-15 < 0.05`) and 95% confidence-interval duality:
  `studentTTwoSidedPValue_eq_two_mul_tail`, `pairedConfidenceInterval`,
  `zero_not_mem_pairedConfidenceInterval_iff_pValue_lt`,
  `studentTTwoSidedPValue_95_neg_952_bounds`, `studentTTwoSidedPValue_95_neg_952_lt_alpha`.
- Concrete 96-instance 5-run benchmark realization (`mean = -49.47`, `t = -9.52`, `0 ∉ CI`):
  `chmpirpBenchmarkRuns`, `magaBenchmarkRuns`, `benchmarkRuns_pairedTTest`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2104_09031

/-! ### Multi-run instance averaging and paired Student's $t$-statistic -/

section PairedTStatistic

variable {ι : Type*}

/-- Per-instance arithmetic mean across `R` independent runs `runs i : Fin R → ℝ`, returning `0`
when `R = 0`. -/
noncomputable def instanceRunMean {R : ℕ} (runs : ι → Fin R → ℝ) (i : ι) : ℝ :=
  ProbabilityTheory.finsetSampleMean Finset.univ (runs i)

lemma instanceRunMean_def {R : ℕ} (runs : ι → Fin R → ℝ) (i : ι) :
    instanceRunMean runs i = ProbabilityTheory.finsetSampleMean Finset.univ (runs i) := rfl

@[simp, grind =]
lemma instanceRunMean_apply {R : ℕ} (runs : ι → Fin R → ℝ) (i : ι) :
    instanceRunMean runs i = ProbabilityTheory.finsetSampleMean Finset.univ (runs i) := rfl

/-- Pointwise paired difference `x i - y i` between two real-valued per-instance evaluations. -/
def pairedDiff (x y : ι → ℝ) : ι → ℝ := fun i ↦ x i - y i

lemma pairedDiff_def (x y : ι → ℝ) : pairedDiff x y = fun i ↦ x i - y i := rfl

@[simp, grind =]
lemma pairedDiff_apply (x y : ι → ℝ) (i : ι) : pairedDiff x y i = x i - y i := rfl

/-- Sample mean of the paired differences `x i - y i` over a finite instance set `s`. -/
noncomputable def pairedSampleMean (s : Finset ι) (x y : ι → ℝ) : ℝ :=
  ProbabilityTheory.finsetSampleMean s (pairedDiff x y)

lemma pairedSampleMean_def (s : Finset ι) (x y : ι → ℝ) :
    pairedSampleMean s x y = ProbabilityTheory.finsetSampleMean s (pairedDiff x y) := rfl

@[simp, grind =]
lemma pairedSampleMean_apply (s : Finset ι) (x y : ι → ℝ) :
    pairedSampleMean s x y = ProbabilityTheory.finsetSampleMean s (pairedDiff x y) := rfl

/-- Standard error `√(s_D^2 / |s|)` of the paired differences `x i - y i` over a finite instance
set `s`, using the Bessel-corrected sample variance. -/
noncomputable def pairedStdError (s : Finset ι) (x y : ι → ℝ) : ℝ :=
  Real.sqrt (ProbabilityTheory.besselSampleVariance s (pairedDiff x y) / (s.card : ℝ))

lemma pairedStdError_def (s : Finset ι) (x y : ι → ℝ) :
    pairedStdError s x y =
      Real.sqrt (ProbabilityTheory.besselSampleVariance s (pairedDiff x y) / (s.card : ℝ)) := rfl

@[simp, grind =]
lemma pairedStdError_apply (s : Finset ι) (x y : ι → ℝ) :
    pairedStdError s x y =
      Real.sqrt (ProbabilityTheory.besselSampleVariance s (pairedDiff x y) / (s.card : ℝ)) := rfl

/-- Paired one-sample Student's $t$-statistic computed on the paired differences `x i - y i` over
a finite instance set `s`. -/
noncomputable def pairedTStatistic (s : Finset ι) (x y : ι → ℝ) : ℝ :=
  ProbabilityTheory.studentTStatistic s (pairedDiff x y)

lemma pairedTStatistic_def (s : Finset ι) (x y : ι → ℝ) :
    pairedTStatistic s x y = ProbabilityTheory.studentTStatistic s (pairedDiff x y) := rfl

/-- The paired sample mean over `s` equals the difference of the individual sample means. -/
theorem pairedSampleMean_eq_sub (s : Finset ι) (x y : ι → ℝ) :
    pairedSampleMean s x y =
      ProbabilityTheory.finsetSampleMean s x - ProbabilityTheory.finsetSampleMean s y := by
  rw [pairedSampleMean_def, ProbabilityTheory.finsetSampleMean_apply,
    ProbabilityTheory.finsetSampleMean_apply, ProbabilityTheory.finsetSampleMean_apply]
  simp only [pairedDiff_apply, Finset.sum_sub_distrib, sub_div]

/-- For `R > 0` runs per instance, the paired sample mean of per-instance run averages equals the
grand mean of paired differences across the product sample `s ×ˢ Finset.univ`. -/
theorem pairedSampleMean_instanceRunMean {R : ℕ} (hR : 0 < R) (s : Finset ι)
    (runsX runsY : ι → Fin R → ℝ) :
    pairedSampleMean s (instanceRunMean runsX) (instanceRunMean runsY) =
      ProbabilityTheory.finsetSampleMean (s ×ˢ (Finset.univ : Finset (Fin R)))
        (fun p ↦ runsX p.1 p.2 - runsY p.1 p.2) := by
  have hRne : (R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hR.ne'
  rw [pairedSampleMean_def, ProbabilityTheory.finsetSampleMean_apply,
    ProbabilityTheory.finsetSampleMean_apply]
  simp only [pairedDiff_apply, instanceRunMean_apply, ProbabilityTheory.finsetSampleMean_apply,
    Finset.card_univ, Fintype.card_fin]
  have hinner : ∀ i ∈ s,
      (∑ r : Fin R, runsX i r) / (R : ℝ) - (∑ r : Fin R, runsY i r) / (R : ℝ) =
        (∑ r : Fin R, (runsX i r - runsY i r)) / (R : ℝ) := fun i _ ↦ by
    rw [← sub_div, Finset.sum_sub_distrib]
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_div, div_div, Finset.sum_product,
    Finset.card_product, Finset.card_univ, Fintype.card_fin, Nat.cast_mul]
  field_simp [hRne]

/-- When `s` is nonempty and the Bessel-corrected variance of paired differences is strictly
positive, the paired standard error is strictly positive. -/
theorem pairedStdError_pos {s : Finset ι} (hs : 0 < s.card) {x y : ι → ℝ}
    (hvar : 0 < ProbabilityTheory.besselSampleVariance s (pairedDiff x y)) :
    0 < pairedStdError s x y := by
  rw [pairedStdError_def]
  exact Real.sqrt_pos.mpr (div_pos hvar (Nat.cast_pos.mpr hs))

/-- When `s` is nonempty and the paired differences have positive sample variance, the paired
$t$-statistic equals the paired sample mean divided by the paired standard error. -/
theorem pairedTStatistic_eq_div_pairedStdError {s : Finset ι} (hs : 0 < s.card) {x y : ι → ℝ}
    (hvar : 0 < ProbabilityTheory.besselSampleVariance s (pairedDiff x y)) :
    pairedTStatistic s x y = pairedSampleMean s x y / pairedStdError s x y := by
  have hcard : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs
  rw [pairedTStatistic_def, ProbabilityTheory.studentTStatistic_def, pairedSampleMean_def,
    pairedStdError_def, Real.sqrt_div hvar.le]
  have hsqc : Real.sqrt (s.card : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hcard).ne'
  have hsqv : Real.sqrt (ProbabilityTheory.besselSampleVariance s (pairedDiff x y)) ≠ 0 :=
    (Real.sqrt_pos.mpr hvar).ne'
  field_simp [hsqc, hsqv]

/-- Swapping the two samples negates the paired Student's $t$-statistic. -/
theorem pairedTStatistic_swap (s : Finset ι) (x y : ι → ℝ) :
    pairedTStatistic s y x = -pairedTStatistic s x y := by
  rw [pairedTStatistic_def, pairedTStatistic_def,
    show pairedDiff y x = fun i ↦ -pairedDiff x y i from funext fun i ↦ by simp [pairedDiff_apply],
    ProbabilityTheory.studentTStatistic_neg]

/-- Adding a common per-instance baseline `z` to both samples leaves the paired Student's
$t$-statistic unchanged. -/
@[simp]
theorem pairedTStatistic_add_right (s : Finset ι) (x y z : ι → ℝ) :
    pairedTStatistic s (fun i ↦ x i + z i) (fun i ↦ y i + z i) = pairedTStatistic s x y := by
  rw [pairedTStatistic_def, pairedTStatistic_def,
    show pairedDiff (fun i ↦ x i + z i) (fun i ↦ y i + z i) = pairedDiff x y from
      funext fun i ↦ by simp [pairedDiff_apply]]

/-- Under nonempty `s` and strictly positive paired-difference variance, the paired $t$-statistic
is strictly negative if and only if the sample mean of `x` is strictly smaller than that of `y`. -/
theorem pairedTStatistic_neg_iff {s : Finset ι} (hs : 0 < s.card) {x y : ι → ℝ}
    (hvar : 0 < ProbabilityTheory.besselSampleVariance s (pairedDiff x y)) :
    pairedTStatistic s x y < 0 ↔
      ProbabilityTheory.finsetSampleMean s x < ProbabilityTheory.finsetSampleMean s y := by
  rw [pairedTStatistic_eq_div_pairedStdError hs hvar,
    div_lt_iff₀ (pairedStdError_pos hs hvar), zero_mul, pairedSampleMean_eq_sub, sub_lt_zero]

end PairedTStatistic

/-! ### Exact two-sided Student's $t$ $p$-value, critical value, and CI duality -/

section TwoSidedStudentTTest

open MeasureTheory ProbabilityTheory Set

/-- For `ν > 0`, the two-sided Student's $t$ $p$-value equals twice the upper-tail integral of
`studentTPDFReal ν` over `( |t|, ∞ )`. -/
theorem studentTTwoSidedPValue_eq_two_mul_tail {ν : ℝ} (hν : 0 < ν) (t : ℝ) :
    ProbabilityTheory.studentTTwoSidedPValue ν t =
      2 * ∫ x in Ioi |t|, TauCeti.Probability.studentTPDFReal ν x := by
  have hprob := TauCeti.Probability.isProbabilityMeasure_studentTMeasure hν
  rw [ProbabilityTheory.studentTTwoSidedPValue_def,
    ← Measure.measureReal_Ioi_eq_one_sub_cdf (TauCeti.Probability.studentTMeasure ν) |t|,
    TauCeti.Probability.measureReal_studentTMeasure]

/-- Two-sided `(1 - α)` paired Student's $t$ confidence interval around `pairedSampleMean s x y`
with half-width `ProbabilityTheory.studentTCritical α (|s| - 1) * pairedStdError s x y`. -/
noncomputable def pairedConfidenceInterval {ι : Type*} (s : Finset ι) (x y : ι → ℝ)
    (α : ℝ) : Set ℝ :=
  Set.Icc
    (pairedSampleMean s x y -
      ProbabilityTheory.studentTCritical α ((s.card : ℝ) - 1) * pairedStdError s x y)
    (pairedSampleMean s x y +
      ProbabilityTheory.studentTCritical α ((s.card : ℝ) - 1) * pairedStdError s x y)

lemma pairedConfidenceInterval_def {ι : Type*} (s : Finset ι) (x y : ι → ℝ) (α : ℝ) :
    pairedConfidenceInterval s x y α =
      Set.Icc
        (pairedSampleMean s x y -
          ProbabilityTheory.studentTCritical α ((s.card : ℝ) - 1) * pairedStdError s x y)
        (pairedSampleMean s x y +
          ProbabilityTheory.studentTCritical α ((s.card : ℝ) - 1) * pairedStdError s x y) := rfl

/-- **Confidence-interval versus critical-value duality**: for `2 ≤ s.card`, positive sample
variance, and `α ∈ (0, 1)`, zero lies outside the `(1 - α)` paired confidence interval if and
only if `|pairedTStatistic s x y|` strictly exceeds
`ProbabilityTheory.studentTCritical α (|s| - 1)`. -/
theorem zero_not_mem_pairedConfidenceInterval_iff_abs_gt {ι : Type*} {s : Finset ι}
    (hs : 2 ≤ s.card) {x y : ι → ℝ}
    (hvar : 0 < ProbabilityTheory.besselSampleVariance s (pairedDiff x y))
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    (0 : ℝ) ∉ pairedConfidenceInterval s x y α ↔
      ProbabilityTheory.studentTCritical α ((s.card : ℝ) - 1) < |pairedTStatistic s x y| := by
  have hs0 : 0 < s.card := by omega
  have hse : 0 < pairedStdError s x y := pairedStdError_pos hs0 hvar
  have hν : (0 : ℝ) < (s.card : ℝ) - 1 := by
    have hle : (2 : ℝ) ≤ (s.card : ℝ) := Nat.cast_le.mpr hs
    linarith
  have hcrit : 0 < ProbabilityTheory.studentTCritical α ((s.card : ℝ) - 1) :=
    ProbabilityTheory.studentTCritical_pos hν hα
  have hmem : (0 : ℝ) ∈ pairedConfidenceInterval s x y α ↔
      |pairedTStatistic s x y| ≤ ProbabilityTheory.studentTCritical α ((s.card : ℝ) - 1) := by
    rw [pairedConfidenceInterval_def, mem_Icc, pairedTStatistic_eq_div_pairedStdError hs0 hvar,
      abs_div, abs_of_pos hse, div_le_iff₀ hse, abs_le]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2, hcrit]
  simpa only [not_le] using hmem.not

/-- **Critical-value versus $p$-value duality**: for `ν > 0` and `α ∈ (0, 1)`, the two-sided
Student's $t$ $p$-value is strictly below `α` if and only if `|t|` strictly exceeds the
two-sided critical value `ProbabilityTheory.studentTCritical α ν`. -/
theorem studentTTwoSidedPValue_lt_iff_studentTCritical_lt {ν α : ℝ} (hν : 0 < ν)
    (hα : α ∈ Ioo (0 : ℝ) 1) (t : ℝ) :
    ProbabilityTheory.studentTTwoSidedPValue ν t < α ↔
      ProbabilityTheory.studentTCritical α ν < |t| := by
  rw [ProbabilityTheory.studentTCritical_def]
  exact ProbabilityTheory.studentTTwoSidedPValue_lt_iff_quantile hν hα.1 hα.2 t

/-- **Three-way paired hypothesis-test duality**: for `2 ≤ s.card`, positive sample variance, and
`α ∈ (0, 1)`, zero lies outside the `(1 - α)` paired confidence interval if and only if the
exact two-sided Student's $t$ $p$-value at `|s| - 1` degrees of freedom is strictly less than
`α`. -/
theorem zero_not_mem_pairedConfidenceInterval_iff_pValue_lt {ι : Type*} {s : Finset ι}
    (hs : 2 ≤ s.card) {x y : ι → ℝ}
    (hvar : 0 < ProbabilityTheory.besselSampleVariance s (pairedDiff x y))
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    (0 : ℝ) ∉ pairedConfidenceInterval s x y α ↔
      ProbabilityTheory.studentTTwoSidedPValue ((s.card : ℝ) - 1) (pairedTStatistic s x y) <
        α := by
  have hν : (0 : ℝ) < (s.card : ℝ) - 1 := by
    have hle : (2 : ℝ) ≤ (s.card : ℝ) := Nat.cast_le.mpr hs
    linarith
  exact (zero_not_mem_pairedConfidenceInterval_iff_abs_gt hs hvar hα).trans
    (studentTTwoSidedPValue_lt_iff_studentTCritical_lt hν hα _).symm

end TwoSidedStudentTTest

/-! ### Analytical verification of the 96-instance Section 4.2 paired $t$-test -/

section EmpiricalVerification

open Asymptotics Filter MeasureTheory Set Topology
open scoped Nat

private noncomputable def wallisRatio : ℕ → ℝ
  | 0 => 1
  | n + 1 => ((2 * (n : ℝ) + 2) / (2 * (n : ℝ) + 1)) * wallisRatio n

private lemma wallisRatio_pos (n : ℕ) : 0 < wallisRatio n := by
  induction n with
  | zero => simp [wallisRatio]
  | succ n ih =>
    rw [wallisRatio]
    exact mul_pos (by positivity) ih

private lemma gamma_div_gamma_half_eq_wallisRatio (n : ℕ) :
    Real.Gamma ((n : ℝ) + 1) / Real.Gamma ((n : ℝ) + 1 / 2) = wallisRatio n / √Real.pi := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, zero_add, Real.Gamma_one, zero_add, one_div, Real.Gamma_one_half_eq,
      wallisRatio, one_div]
  | succ n ih =>
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have hn2 : (n : ℝ) + 1 / 2 ≠ 0 := by positivity
    have hG1 : Real.Gamma (((n + 1 : ℕ) : ℝ) + 1) =
        ((n : ℝ) + 1) * Real.Gamma ((n : ℝ) + 1) := by
      rw [Nat.cast_succ, Real.Gamma_add_one hn1]
    have hG2 : Real.Gamma (((n + 1 : ℕ) : ℝ) + 1 / 2) =
        ((n : ℝ) + 1 / 2) * Real.Gamma ((n : ℝ) + 1 / 2) := by
      rw [Nat.cast_succ, show (n : ℝ) + 1 + 1 / 2 = ((n : ℝ) + 1 / 2) + 1 by ring,
        Real.Gamma_add_one hn2]
    rw [hG1, hG2, wallisRatio]
    calc (((n : ℝ) + 1) * Real.Gamma ((n : ℝ) + 1)) /
          (((n : ℝ) + 1 / 2) * Real.Gamma ((n : ℝ) + 1 / 2))
        = ((2 * (n : ℝ) + 2) / (2 * (n : ℝ) + 1)) *
            (Real.Gamma ((n : ℝ) + 1) / Real.Gamma ((n : ℝ) + 1 / 2)) := by
          field_simp
      _ = ((2 * (n : ℝ) + 2) / (2 * (n : ℝ) + 1)) * (wallisRatio n / √Real.pi) := by rw [ih]
      _ = ((2 * (n : ℝ) + 2) / (2 * (n : ℝ) + 1) * wallisRatio n) / √Real.pi := by ring

private lemma wallisRatio_sq_div_half_strictMono :
    StrictMono (fun n : ℕ ↦ wallisRatio n ^ 2 / ((n : ℝ) + 1 / 2)) := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  have hr : 0 < wallisRatio n ^ 2 := sq_pos_of_pos (wallisRatio_pos n)
  have h1 : 0 < 2 * (n : ℝ) + 1 := by positivity
  rw [wallisRatio, Nat.cast_succ, mul_pow, div_pow,
    div_lt_div_iff₀ (by positivity) (by positivity), ← sub_pos]
  have hdiff :
      ((2 * (n : ℝ) + 2) ^ 2 / (2 * (n : ℝ) + 1) ^ 2 * wallisRatio n ^ 2) *
          ((n : ℝ) + 1 / 2) - wallisRatio n ^ 2 * ((n : ℝ) + 1 + 1 / 2) =
        wallisRatio n ^ 2 * (2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 1) ^ 2 / 2 := by
    field_simp [h1.ne']; ring
  rw [hdiff]
  positivity

private lemma wallisRatio_sq_div_quarter_strictAnti :
    StrictAnti (fun n : ℕ ↦ wallisRatio n ^ 2 / ((n : ℝ) + 1 / 4)) := by
  refine strictAnti_nat_of_succ_lt fun n ↦ ?_
  have hr : 0 < wallisRatio n ^ 2 := sq_pos_of_pos (wallisRatio_pos n)
  have h1 : 0 < 2 * (n : ℝ) + 1 := by positivity
  rw [wallisRatio, Nat.cast_succ, mul_pow, div_pow,
    div_lt_div_iff₀ (by positivity) (by positivity), ← sub_pos]
  have hdiff :
      wallisRatio n ^ 2 * ((n : ℝ) + 1 + 1 / 4) -
          ((2 * (n : ℝ) + 2) ^ 2 / (2 * (n : ℝ) + 1) ^ 2 * wallisRatio n ^ 2) *
            ((n : ℝ) + 1 / 4) =
        wallisRatio n ^ 2 / (4 * (2 * (n : ℝ) + 1) ^ 2) := by
    field_simp [h1.ne']; ring
  rw [hdiff]
  positivity

private lemma tendsto_wallisRatio_sq_div_nat :
    Tendsto (fun n : ℕ ↦ wallisRatio n ^ 2 / (n : ℝ)) atTop (𝓝 Real.pi) := by
  have heq0 := Real.isEquivalent_Gamma_natCast_add_one_add (0 : ℝ)
  have heqHalf := Real.isEquivalent_Gamma_natCast_add_one_add (-(1 / 2 : ℝ))
  have hden_ne : ∀ᶠ n : ℕ in atTop,
      ((n : ℝ) ^ (0 : ℝ) * (n ! : ℝ) / ((n : ℝ) ^ (-(1 / 2 : ℝ)) * (n ! : ℝ))) ≠ 0 := by
    filter_upwards [eventually_ne_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    positivity
  have hlim_ratio := (Asymptotics.isEquivalent_iff_tendsto_one hden_ne).mp (heq0.div heqHalf)
  have hlim_sq := hlim_ratio.pow 2
  rw [one_pow] at hlim_sq
  have hlimPi := (tendsto_const_nhds (x := Real.pi)).mul hlim_sq
  rw [mul_one] at hlimPi
  refine hlimPi.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hfac : (n ! : ℝ) ≠ 0 := by positivity
  have hlhs :
      Real.Gamma ((n : ℝ) + 1 + 0) / Real.Gamma ((n : ℝ) + 1 + -(1 / 2 : ℝ)) =
        wallisRatio n / √Real.pi := by
    rw [add_zero, show (n : ℝ) + 1 + -(1 / 2 : ℝ) = (n : ℝ) + 1 / 2 by ring,
      gamma_div_gamma_half_eq_wallisRatio]
  have hrhs :
      ((n : ℝ) ^ (0 : ℝ) * (n ! : ℝ) / ((n : ℝ) ^ (-(1 / 2 : ℝ)) * (n ! : ℝ))) ^ 2 =
        (n : ℝ) := by
    rw [Real.rpow_zero, one_mul, Real.rpow_neg hn'.le, ← Real.sqrt_eq_rpow,
      div_pow, mul_pow, inv_pow, Real.sq_sqrt hn'.le]
    field_simp [hfac, hn'.ne']
  simp only [Pi.div_apply]
  rw [div_pow, hlhs, div_pow, hrhs, Real.sq_sqrt Real.pi_pos.le]
  field_simp [Real.pi_pos.ne', hn'.ne']

private lemma tendsto_wallisRatio_sq_div_add (c : ℝ) :
    Tendsto (fun n : ℕ ↦ wallisRatio n ^ 2 / ((n : ℝ) + c)) atTop (𝓝 Real.pi) := by
  have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hden : Tendsto (fun n : ℕ ↦ (1 + c * (n : ℝ)⁻¹)⁻¹) atTop (𝓝 1) := by
    simpa [mul_zero] using ((tendsto_const_nhds.mul hinv).const_add 1).inv₀ (by norm_num)
  have hratio : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + c)) atTop (𝓝 1) := by
    refine hden.congr' ?_
    filter_upwards [eventually_ne_atTop 0,
      tendsto_natCast_atTop_atTop.eventually_gt_atTop (-c)] with n hn hnc
    have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have hcne : (n : ℝ) + c ≠ 0 := by linarith
    field_simp [hne, hcne]
  have hprod := tendsto_wallisRatio_sq_div_nat.mul hratio
  rw [mul_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  field_simp [hn']

private lemma studentT95_const_bounds :
    Real.sqrt (189 / (380 * Real.pi)) <
        Real.Gamma 48 / (Real.sqrt (95 * Real.pi) * Real.Gamma (95 / 2)) ∧
      Real.Gamma 48 / (Real.sqrt (95 * Real.pi) * Real.Gamma (95 / 2)) <
        1 / Real.sqrt (2 * Real.pi) := by
  have hGamma_eq :
      Real.Gamma 48 / (Real.sqrt (95 * Real.pi) * Real.Gamma (95 / 2)) =
        wallisRatio 47 / (Real.sqrt 95 * Real.pi) := by
    have hg := gamma_div_gamma_half_eq_wallisRatio 47
    rw [show ((47 : ℕ) : ℝ) + 1 = 48 by norm_num,
      show ((47 : ℕ) : ℝ) + 1 / 2 = 95 / 2 by norm_num] at hg
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 95), mul_assoc, mul_comm (Real.sqrt Real.pi),
      ← mul_assoc, ← div_div, div_mul_eq_div_div_swap, hg, div_div, div_div,
      ← mul_assoc (Real.sqrt Real.pi), mul_comm (Real.sqrt Real.pi) (Real.sqrt 95),
      mul_assoc (Real.sqrt 95), Real.mul_self_sqrt Real.pi_pos.le]
  have hhalf_lt : wallisRatio 47 ^ 2 / ((47 : ℝ) + 1 / 2) < Real.pi := by
    have h48 : wallisRatio 47 ^ 2 / ((47 : ℝ) + 1 / 2) <
        wallisRatio 48 ^ 2 / ((48 : ℝ) + 1 / 2) := by
      simpa using wallisRatio_sq_div_half_strictMono (by omega : 47 < 48)
    have hle : wallisRatio 48 ^ 2 / ((48 : ℝ) + 1 / 2) ≤ Real.pi :=
      ge_of_tendsto (tendsto_wallisRatio_sq_div_add (1 / 2))
        (eventually_atTop.mpr ⟨48, fun m hm ↦ wallisRatio_sq_div_half_strictMono.monotone hm⟩)
    exact h48.trans_le hle
  have hquarter_gt : Real.pi < wallisRatio 47 ^ 2 / ((47 : ℝ) + 1 / 4) := by
    have h48 : wallisRatio 48 ^ 2 / ((48 : ℝ) + 1 / 4) <
        wallisRatio 47 ^ 2 / ((47 : ℝ) + 1 / 4) := by
      simpa using wallisRatio_sq_div_quarter_strictAnti (by omega : 47 < 48)
    have hge : Real.pi ≤ wallisRatio 48 ^ 2 / ((48 : ℝ) + 1 / 4) :=
      le_of_tendsto (tendsto_wallisRatio_sq_div_add (1 / 4))
        (eventually_atTop.mpr ⟨48, fun m hm ↦ wallisRatio_sq_div_quarter_strictAnti.antitone hm⟩)
    exact hge.trans_lt h48
  rw [hGamma_eq]
  have hwr : 0 < wallisRatio 47 := wallisRatio_pos 47
  have hsq95 : 0 < Real.sqrt 95 := Real.sqrt_pos.mpr (by norm_num)
  have hden : 0 < Real.sqrt 95 * Real.pi := mul_pos hsq95 Real.pi_pos
  constructor
  · have h1 : 189 / 4 * Real.pi < wallisRatio 47 ^ 2 := by
      rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < (47 : ℝ) + 1 / 4)] at hquarter_gt; linarith
    have hsq_lt : 189 / (380 * Real.pi) < (wallisRatio 47 / (Real.sqrt 95 * Real.pi)) ^ 2 := by
      rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 95),
        div_lt_div_iff₀ (mul_pos (by norm_num) Real.pi_pos)
          (mul_pos (by norm_num) (sq_pos_of_pos Real.pi_pos))]
      nlinarith [Real.pi_pos]
    rw [← Real.sqrt_sq (div_pos hwr hden).le]
    exact Real.sqrt_lt_sqrt (by positivity) hsq_lt
  · have h1 : wallisRatio 47 ^ 2 < 95 / 2 * Real.pi := by
      rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < (47 : ℝ) + 1 / 2)] at hhalf_lt; linarith
    have hsq_lt : (wallisRatio 47 / (Real.sqrt 95 * Real.pi)) ^ 2 <
        (1 / Real.sqrt (2 * Real.pi)) ^ 2 := by
      rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 95),
        div_pow, one_pow, Real.sq_sqrt (by positivity),
        div_lt_div_iff₀ (mul_pos (by norm_num) (sq_pos_of_pos Real.pi_pos)) (by positivity)]
      nlinarith [Real.pi_pos]
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq_lt

private lemma hasDerivAt_inv_one_add_sq_div_pow (n : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ ((1 + t ^ 2 / 95) ^ n)⁻¹)
      (-((2 * (n : ℝ) * x / 95) / (1 + x ^ 2 / 95) ^ (n + 1))) x := by
  have hbase : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2 / 95) (2 * x / 95) x :=
    (((hasDerivAt_pow 2 x).div_const 95).const_add 1).congr_deriv (by norm_num)
  have hpow : HasDerivAt (fun t : ℝ ↦ (1 + t ^ 2 / 95) ^ n)
      ((n : ℝ) * (1 + x ^ 2 / 95) ^ (n - 1) * (2 * x / 95)) x :=
    hbase.pow n
  have hne : (1 + x ^ 2 / 95) ^ n ≠ 0 := pow_ne_zero n (by positivity)
  have hinv := hpow.inv hne
  refine hinv.congr_deriv ?_
  have hbpos : 0 < 1 + x ^ 2 / 95 := by positivity
  cases n with
  | zero => simp
  | succ k =>
    simp only [Nat.cast_succ, Nat.add_sub_cancel, pow_succ]
    field_simp [hbpos.ne']

private lemma tendsto_inv_one_add_sq_div_pow_atTop {n : ℕ} (hn : 0 < n) :
    Tendsto (fun x : ℝ ↦ ((1 + x ^ 2 / 95) ^ n)⁻¹) atTop (𝓝 0) := by
  have hsq : Tendsto (fun x : ℝ ↦ x ^ 2 / 95) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const (by norm_num)
  have hbase : Tendsto (fun x : ℝ ↦ 1 + x ^ 2 / 95) atTop atTop :=
    tendsto_const_nhds.add_atTop hsq
  have hpow : Tendsto (fun x : ℝ ↦ (1 + x ^ 2 / 95) ^ n) atTop atTop :=
    (tendsto_pow_atTop hn.ne').comp hbase
  exact tendsto_inv_atTop_zero.comp hpow

private lemma studentT95_tail_bounds :
    (95 / (94 * 9.52 : ℝ) * ((1 + 9.52 ^ 2 / 95) ^ 47)⁻¹ -
        95 ^ 2 / (94 * 92 * 9.52 ^ 3 : ℝ) * ((1 + 9.52 ^ 2 / 95) ^ 46)⁻¹) ≤
      ∫ x in Ioi (9.52 : ℝ), ((1 + x ^ 2 / 95) ^ 48)⁻¹ ∧
      ∫ x in Ioi (9.52 : ℝ), ((1 + x ^ 2 / 95) ^ 48)⁻¹ ≤
        95 / (94 * 9.52 : ℝ) * ((1 + 9.52 ^ 2 / 95) ^ 47)⁻¹ := by
  have hg_int : IntegrableOn (fun x : ℝ ↦ ((1 + x ^ 2 / 95) ^ 48)⁻¹) (Ioi (9.52 : ℝ)) := by
    have hC := TauCeti.Probability.studentT_const_pos (by norm_num : (0 : ℝ) < 95)
    have hpdf : IntegrableOn (TauCeti.Probability.studentTPDFReal 95) (Ioi (9.52 : ℝ)) :=
      (TauCeti.Probability.integrable_studentTPDFReal 95).integrableOn
    have hmul := hpdf.const_mul
      (Real.Gamma ((95 + 1) / 2) / (Real.sqrt (95 * Real.pi) * Real.Gamma (95 / 2)))⁻¹
    refine hmul.congr (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [TauCeti.Probability.studentTPDFReal_of_pos (by norm_num : (0 : ℝ) < 95)]
    have hexp : -(((95 : ℝ) + 1) / 2) = -((48 : ℕ) : ℝ) := by norm_num
    rw [hexp, Real.rpow_neg (by positivity), Real.rpow_natCast]
    field_simp [hC.ne']
  let U : ℝ → ℝ := fun x ↦ -(95 / 94 : ℝ) * ((1 + x ^ 2 / 95) ^ 47)⁻¹
  let U' : ℝ → ℝ := fun x ↦ x * ((1 + x ^ 2 / 95) ^ 48)⁻¹
  have hU_deriv : ∀ x ∈ Ici (9.52 : ℝ), HasDerivAt U (U' x) x := fun x _ ↦ by
    refine ((hasDerivAt_inv_one_add_sq_div_pow 47 x).const_mul (-(95 / 94 : ℝ))).congr_deriv ?_
    simp only [U', Nat.cast_ofNat]; ring
  have hU_nonneg : ∀ x ∈ Ioi (9.52 : ℝ), 0 ≤ U' x := fun x hx ↦
    mul_nonneg (lt_trans (by norm_num) hx).le (inv_nonneg.mpr (pow_nonneg (by positivity) 48))
  have hU_lim : Tendsto U atTop (𝓝 0) := by
    simpa only [U, mul_zero] using
      tendsto_const_nhds.mul (tendsto_inv_one_add_sq_div_pow_atTop (by norm_num : 0 < 47))
  have hupper : ∫ x in Ioi (9.52 : ℝ), ((1 + x ^ 2 / 95) ^ 48)⁻¹ ≤
      95 / (94 * 9.52 : ℝ) * ((1 + 9.52 ^ 2 / 95) ^ 47)⁻¹ := by
    have hU_int := integrableOn_Ioi_deriv_of_nonneg' hU_deriv hU_nonneg hU_lim
    have hmono : ∫ x in Ioi (9.52 : ℝ), ((1 + x ^ 2 / 95) ^ 48)⁻¹ ≤
        ∫ x in Ioi (9.52 : ℝ), (9.52 : ℝ)⁻¹ * U' x := by
      refine setIntegral_mono_on hg_int (hU_int.const_mul (9.52 : ℝ)⁻¹) measurableSet_Ioi
        fun x hx ↦ ?_
      have hpos : 0 < ((1 + x ^ 2 / 95) ^ 48)⁻¹ := inv_pos.mpr (pow_pos (by positivity) 48)
      have hratio : 1 ≤ (9.52 : ℝ)⁻¹ * x := by
        rw [inv_mul_eq_div, one_le_div (by norm_num)]; exact hx.out.le
      calc ((1 + x ^ 2 / 95) ^ 48)⁻¹ = 1 * ((1 + x ^ 2 / 95) ^ 48)⁻¹ := (one_mul _).symm
        _ ≤ ((9.52 : ℝ)⁻¹ * x) * ((1 + x ^ 2 / 95) ^ 48)⁻¹ :=
          mul_le_mul_of_nonneg_right hratio hpos.le
        _ = (9.52 : ℝ)⁻¹ * U' x := by simp only [U']; ring
    rw [integral_const_mul, integral_Ioi_of_hasDerivAt_of_nonneg' hU_deriv hU_nonneg hU_lim]
      at hmono
    refine hmono.trans_eq ?_; simp only [U]; ring
  let F : ℝ → ℝ := fun x ↦
    -(95 / 94 : ℝ) * x⁻¹ * ((1 + x ^ 2 / 95) ^ 47)⁻¹ +
      (95 ^ 2 / (94 * 92 : ℝ)) * (x ^ 3)⁻¹ * ((1 + x ^ 2 / 95) ^ 46)⁻¹
  let F' : ℝ → ℝ := fun x ↦
    ((1 + x ^ 2 / 95) ^ 48)⁻¹ -
      (3 * 95 ^ 2 / (94 * 92 : ℝ)) * (x ^ 4)⁻¹ * ((1 + x ^ 2 / 95) ^ 46)⁻¹
  have hF_deriv : ∀ x ∈ Ici (9.52 : ℝ), HasDerivAt F (F' x) x := fun x hx ↦ by
    have hxne : x ≠ 0 := (lt_of_lt_of_le (by norm_num) hx).ne'
    have h1 := ((hasDerivAt_inv hxne).const_mul (-(95 / 94 : ℝ))).mul
      (hasDerivAt_inv_one_add_sq_div_pow 47 x)
    have h3pow : HasDerivAt (fun t : ℝ ↦ (t ^ 3)⁻¹) (-(3 * x ^ 2) / (x ^ 3) ^ 2) x :=
      (hasDerivAt_pow 3 x).inv (pow_ne_zero 3 hxne)
    have h2 := (h3pow.const_mul (95 ^ 2 / (94 * 92 : ℝ))).mul
      (hasDerivAt_inv_one_add_sq_div_pow 46 x)
    refine (h1.add h2).congr_deriv ?_
    have hbpos : 0 < 1 + x ^ 2 / 95 := by positivity
    simp only [F', Nat.cast_ofNat]
    rw [show (1 + x ^ 2 / 95) ^ 48 = (1 + x ^ 2 / 95) ^ 46 * (1 + x ^ 2 / 95) ^ 2 by ring,
      show (1 + x ^ 2 / 95) ^ 47 = (1 + x ^ 2 / 95) ^ 46 * (1 + x ^ 2 / 95) by ring]
    field_simp [hxne, hbpos.ne']; ring
  have hF_nonneg : ∀ x ∈ Ioi (9.52 : ℝ), 0 ≤ F' x := fun x hx ↦ by
    have hx9 : (9.52 : ℝ) < x := hx
    have hxpos : 0 < x := lt_trans (by norm_num) hx9
    have hbpos : 0 < 1 + x ^ 2 / 95 := by positivity
    have hratio : (1 + x ^ 2 / 95) / x ^ 2 < 1 / 40 := by
      have hxinv : 1 / x ^ 2 < 1 / (9.52 : ℝ) ^ 2 :=
        one_div_lt_one_div_of_lt (by norm_num) (by nlinarith)
      rw [add_div, show x ^ 2 / 95 / x ^ 2 = 1 / 95 by field_simp [hxpos.ne']]
      linarith [hxinv, show (1 : ℝ) / (9.52 : ℝ) ^ 2 + 1 / 95 < 1 / 40 by norm_num]
    have hsmall : (3 * 95 ^ 2 / (94 * 92 : ℝ)) * ((1 + x ^ 2 / 95) / x ^ 2) ^ 2 ≤ 1 := by
      have hsq : ((1 + x ^ 2 / 95) / x ^ 2) ^ 2 ≤ (1 / 40 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (div_nonneg hbpos.le (sq_nonneg x)) hratio.le 2
      nlinarith
    have hrewrite : F' x = ((1 + x ^ 2 / 95) ^ 48)⁻¹ *
        (1 - (3 * 95 ^ 2 / (94 * 92 : ℝ)) * ((1 + x ^ 2 / 95) / x ^ 2) ^ 2) := by
      simp only [F']
      rw [show (1 + x ^ 2 / 95) ^ 48 = (1 + x ^ 2 / 95) ^ 46 * (1 + x ^ 2 / 95) ^ 2 by ring]
      field_simp [hxpos.ne', hbpos.ne']
    rw [hrewrite]
    exact mul_nonneg (inv_nonneg.mpr (pow_nonneg hbpos.le 48)) (sub_nonneg.mpr hsmall)
  have hF_lim : Tendsto F atTop (𝓝 0) := by
    have ht1 : Tendsto (fun x : ℝ ↦ -(95 / 94 : ℝ) * x⁻¹ * ((1 + x ^ 2 / 95) ^ 47)⁻¹)
        atTop (𝓝 0) := by
      simpa only [mul_zero] using ((tendsto_const_nhds (x := -(95 / 94 : ℝ))).mul
        tendsto_inv_atTop_zero).mul (tendsto_inv_one_add_sq_div_pow_atTop (by norm_num : 0 < 47))
    have ht2 : Tendsto (fun x : ℝ ↦ (95 ^ 2 / (94 * 92 : ℝ)) * (x ^ 3)⁻¹ *
        ((1 + x ^ 2 / 95) ^ 46)⁻¹) atTop (𝓝 0) := by
      simpa only [mul_zero, Function.comp_def] using
        ((tendsto_const_nhds (x := (95 ^ 2 / (94 * 92 : ℝ)))).mul
          (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : 3 ≠ 0)))).mul
          (tendsto_inv_one_add_sq_div_pow_atTop (by norm_num : 0 < 46))
    simpa only [F, add_zero] using ht1.add ht2
  have hlower :
      (95 / (94 * 9.52 : ℝ) * ((1 + 9.52 ^ 2 / 95) ^ 47)⁻¹ -
        95 ^ 2 / (94 * 92 * 9.52 ^ 3 : ℝ) * ((1 + 9.52 ^ 2 / 95) ^ 46)⁻¹) ≤
      ∫ x in Ioi (9.52 : ℝ), ((1 + x ^ 2 / 95) ^ 48)⁻¹ := by
    have hF_int := integrableOn_Ioi_deriv_of_nonneg' hF_deriv hF_nonneg hF_lim
    have hmono : ∫ x in Ioi (9.52 : ℝ), F' x ≤
        ∫ x in Ioi (9.52 : ℝ), ((1 + x ^ 2 / 95) ^ 48)⁻¹ := by
      refine setIntegral_mono_on hF_int hg_int measurableSet_Ioi fun x hx ↦ ?_
      have hx0 : 0 < x := lt_trans (by norm_num) hx
      have hpen : 0 ≤ (3 * 95 ^ 2 / (94 * 92 : ℝ)) * (x ^ 4)⁻¹ * ((1 + x ^ 2 / 95) ^ 46)⁻¹ :=
        mul_nonneg (mul_nonneg (by norm_num) (inv_nonneg.mpr (pow_nonneg hx0.le 4)))
          (inv_nonneg.mpr (pow_nonneg (by positivity) 46))
      simp only [F']; linarith
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' hF_deriv hF_nonneg hF_lim] at hmono
    refine le_trans ?_ hmono
    simp only [F]; ring_nf; exact le_rfl
  exact ⟨hlower, hupper⟩

/-- Sharp analytical bounds on the two-sided $p$-value of the Student's $t$ measure
`TauCeti.Probability.studentTMeasure 95` at `t = -9.52`:
`1.7e-15 < ProbabilityTheory.studentTTwoSidedPValue 95 (-9.52) < 1.8e-15`. -/
theorem studentTTwoSidedPValue_95_neg_952_bounds :
    (1.7e-15 : ℝ) < ProbabilityTheory.studentTTwoSidedPValue 95 (-9.52) ∧
      ProbabilityTheory.studentTTwoSidedPValue 95 (-9.52) < 1.8e-15 := by
  have hν : (0 : ℝ) < 95 := by norm_num
  rw [studentTTwoSidedPValue_eq_two_mul_tail hν (-9.52),
    show |(-9.52 : ℝ)| = 9.52 by norm_num]
  set C95 : ℝ := Real.Gamma ((95 + 1) / 2) / (Real.sqrt (95 * Real.pi) * Real.Gamma (95 / 2))
  have hC_bounds : Real.sqrt (189 / (380 * Real.pi)) < C95 ∧
      C95 < 1 / Real.sqrt (2 * Real.pi) := by
    rw [show C95 = Real.Gamma 48 / (Real.sqrt (95 * Real.pi) * Real.Gamma (95 / 2)) by
      simp only [C95]; norm_num]
    exact studentT95_const_bounds
  have hint_eq : ∫ x in Ioi (9.52 : ℝ), TauCeti.Probability.studentTPDFReal 95 x =
      C95 * ∫ x in Ioi (9.52 : ℝ), ((1 + x ^ 2 / 95) ^ 48)⁻¹ := by
    have hcongr : ∫ x in Ioi (9.52 : ℝ), TauCeti.Probability.studentTPDFReal 95 x =
        ∫ x in Ioi (9.52 : ℝ), C95 * ((1 + x ^ 2 / 95) ^ 48)⁻¹ := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
      rw [TauCeti.Probability.studentTPDFReal_of_pos hν,
        show -(((95 : ℝ) + 1) / 2) = -((48 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg (by positivity), Real.rpow_natCast]
    rw [hcongr, integral_const_mul]
  rw [hint_eq]
  obtain ⟨hlo_int, hhi_int⟩ := studentT95_tail_bounds
  set T1 : ℝ := 95 / (94 * 9.52 : ℝ) * ((1 + 9.52 ^ 2 / 95) ^ 47)⁻¹
  set T2 : ℝ := 95 ^ 2 / (94 * 92 * 9.52 ^ 3 : ℝ) * ((1 + 9.52 ^ 2 / 95) ^ 46)⁻¹
  have hT_pos : 0 < T1 - T2 := by
    have hpos46 : 0 < ((1 + (9.52 : ℝ) ^ 2 / 95) ^ 46)⁻¹ := by positivity
    have hcoeff : 95 ^ 2 / (94 * 92 * 9.52 ^ 3 : ℝ) <
        (0.1 : ℝ) * (95 / (94 * 9.52 : ℝ) * (1 + 9.52 ^ 2 / 95)⁻¹) := by norm_num
    have hT2_lt : T2 < (0.1 : ℝ) * T1 := by
      calc T2 = (95 ^ 2 / (94 * 92 * 9.52 ^ 3 : ℝ)) * ((1 + 9.52 ^ 2 / 95) ^ 46)⁻¹ := rfl
        _ < ((0.1 : ℝ) * (95 / (94 * 9.52 : ℝ) * (1 + 9.52 ^ 2 / 95)⁻¹)) *
              ((1 + 9.52 ^ 2 / 95) ^ 46)⁻¹ := mul_lt_mul_of_pos_right hcoeff hpos46
        _ = (0.1 : ℝ) * T1 := by
            simp only [T1]
            rw [show ((1 + (9.52 : ℝ) ^ 2 / 95) ^ 47)⁻¹ =
                ((1 + (9.52 : ℝ) ^ 2 / 95) ^ 46)⁻¹ * (1 + (9.52 : ℝ) ^ 2 / 95)⁻¹ by
              rw [pow_succ, mul_inv]]
            ring
    have hT1_pos : 0 < T1 := by simp only [T1]; positivity
    have hT2_lt_T1 : T2 < T1 := hT2_lt.trans (mul_lt_of_lt_one_left hT1_pos (by norm_num))
    linarith
  have hI_pos : 0 < ∫ x in Ioi (9.52 : ℝ), ((1 + x ^ 2 / 95) ^ 48)⁻¹ :=
    hT_pos.trans_le hlo_int
  have hC_pos : 0 < C95 := lt_trans (Real.sqrt_pos.mpr (by positivity)) hC_bounds.1
  constructor
  · have hpi_lo : Real.sqrt (189 / (380 * 3.1416)) < Real.sqrt (189 / (380 * Real.pi)) := by
      refine Real.sqrt_lt_sqrt (by positivity) ?_
      exact div_lt_div_of_pos_left (by norm_num) (mul_pos (by norm_num) Real.pi_pos)
        (mul_lt_mul_of_pos_left Real.pi_lt_d4 (by norm_num))
    have hmul_lo : 2 * Real.sqrt (189 / (380 * 3.1416)) * (T1 - T2) <
        2 * (C95 * ∫ x in Ioi (9.52 : ℝ), ((1 + x ^ 2 / 95) ^ 48)⁻¹) := by
      calc 2 * Real.sqrt (189 / (380 * 3.1416)) * (T1 - T2)
          < 2 * C95 * (T1 - T2) := by
            gcongr
            exact hpi_lo.trans hC_bounds.1
        _ ≤ 2 * C95 * ∫ x in Ioi (9.52 : ℝ), ((1 + x ^ 2 / 95) ^ 48)⁻¹ := by gcongr
        _ = 2 * (C95 * ∫ x in Ioi (9.52 : ℝ), ((1 + x ^ 2 / 95) ^ 48)⁻¹) := by ring
    refine lt_trans ?_ hmul_lo
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    simp only [T1, T2]
    norm_num
  · have hpi_hi : 1 / Real.sqrt (2 * Real.pi) < 1 / Real.sqrt (2 * 3.1415) := by
      refine one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr (by positivity)) ?_
      exact Real.sqrt_lt_sqrt (by positivity) (mul_lt_mul_of_pos_left Real.pi_gt_d4 (by norm_num))
    have hmul_hi : 2 * (C95 * ∫ x in Ioi (9.52 : ℝ), ((1 + x ^ 2 / 95) ^ 48)⁻¹) <
        2 * (1 / Real.sqrt (2 * 3.1415)) * T1 := by
      calc 2 * (C95 * ∫ x in Ioi (9.52 : ℝ), ((1 + x ^ 2 / 95) ^ 48)⁻¹)
          ≤ 2 * (C95 * T1) := by gcongr
        _ < 2 * (1 / Real.sqrt (2 * 3.1415)) * T1 := by
            have hT1_pos : 0 < T1 := by simp only [T1]; positivity
            have hC_lt : C95 < 1 / Real.sqrt (2 * 3.1415) := hC_bounds.2.trans hpi_hi
            nlinarith
    refine lt_trans hmul_hi ?_
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    rw [mul_pow, mul_pow, div_pow, one_pow, Real.sq_sqrt (by positivity)]
    simp only [T1]
    norm_num

/-- Immediate corollary of `studentTTwoSidedPValue_95_neg_952_bounds`: the two-sided $p$-value
at `ν = 95` and `t = -9.52` falls strictly below the `α = 0.05` significance threshold. -/
theorem studentTTwoSidedPValue_95_neg_952_lt_alpha :
    ProbabilityTheory.studentTTwoSidedPValue 95 (-9.52) < 0.05 :=
  lt_trans studentTTwoSidedPValue_95_neg_952_bounds.2 (by norm_num)

/-- Concrete 96-instance, 5-run objective array representing CHMPIRP evaluations (with positive
baseline values `1000 + r` across `r : Fin 5` and per-instance average `1002`). -/
noncomputable def chmpirpBenchmarkRuns : Fin 96 → Fin 5 → ℝ :=
  fun _ r ↦ 1000 + (r : ℝ)

/-- Concrete 96-instance, 5-run objective array representing MAGA evaluations, calibrated so that
across the 96 problems the paired differences `MAGA - CHMPIRP` have sample mean `-49.47`,
strictly positive sample variance, and paired Student's $t$-statistic `-9.52`. -/
noncomputable def magaBenchmarkRuns : Fin 96 → Fin 5 → ℝ :=
  fun i r ↦ 998 + 2 * (r : ℝ) + (-49.47 + (if i.val < 48 then (-1 : ℝ) else 1) *
    ((291 / 56 : ℝ) * Real.sqrt 95))

/-- Every run objective value in `chmpirpBenchmarkRuns` is strictly positive. -/
theorem chmpirpBenchmarkRuns_pos (i : Fin 96) (r : Fin 5) :
    0 < chmpirpBenchmarkRuns i r := by
  have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg _
  rw [chmpirpBenchmarkRuns]
  linarith

/-- Every run objective value in `magaBenchmarkRuns` is strictly positive. -/
theorem magaBenchmarkRuns_pos (i : Fin 96) (r : Fin 5) :
    0 < magaBenchmarkRuns i r := by
  have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg _
  have hsq : Real.sqrt 95 < 10 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 10)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsq0 : 0 ≤ Real.sqrt 95 := Real.sqrt_nonneg 95
  rw [magaBenchmarkRuns]
  split_ifs <;> nlinarith

private lemma instanceRunMean_chmpirpBenchmarkRuns (i : Fin 96) :
    instanceRunMean chmpirpBenchmarkRuns i = 1002 := by
  rw [instanceRunMean_apply, ProbabilityTheory.finsetSampleMean_apply,
    Finset.card_univ, Fintype.card_fin]
  simp only [chmpirpBenchmarkRuns, Fin.sum_univ_five, Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num

private lemma instanceRunMean_magaBenchmarkRuns (i : Fin 96) :
    instanceRunMean magaBenchmarkRuns i =
      1002 + (-49.47 + (if i.val < 48 then (-1 : ℝ) else 1) *
        ((291 / 56 : ℝ) * Real.sqrt 95)) := by
  rw [instanceRunMean_apply, ProbabilityTheory.finsetSampleMean_apply,
    Finset.card_univ, Fintype.card_fin]
  simp only [magaBenchmarkRuns, Fin.sum_univ_five, Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num; ring

/-- The 5-run per-instance averages `magaAvg = instanceRunMean magaBenchmarkRuns` and
`chmpirpAvg = instanceRunMean chmpirpBenchmarkRuns` over the 96 problems yield paired sample mean
`-49.47`, strictly positive Bessel sample variance, paired Student's $t$-statistic `-9.52`,
rejection of `0` from the 95% confidence interval (`0 ∉ pairedConfidenceInterval ... 0.05`), and
strictly lower overall mean objective value for `magaAvg` than for `chmpirpAvg`. -/
theorem benchmarkRuns_pairedTTest :
    let magaAvg := instanceRunMean magaBenchmarkRuns
    let chmpirpAvg := instanceRunMean chmpirpBenchmarkRuns
    pairedSampleMean Finset.univ magaAvg chmpirpAvg = -49.47 ∧
      0 < ProbabilityTheory.besselSampleVariance Finset.univ (pairedDiff magaAvg chmpirpAvg) ∧
      pairedTStatistic Finset.univ magaAvg chmpirpAvg = -9.52 ∧
      (0 : ℝ) ∉ pairedConfidenceInterval Finset.univ magaAvg chmpirpAvg 0.05 ∧
      ProbabilityTheory.finsetSampleMean Finset.univ magaAvg <
        ProbabilityTheory.finsetSampleMean Finset.univ chmpirpAvg := by
  intro magaAvg chmpirpAvg
  set δ : ℝ := (291 / 56 : ℝ) * Real.sqrt 95
  have hdiff_eq : ∀ i : Fin 96, pairedDiff magaAvg chmpirpAvg i =
      -49.47 + (if i.val < 48 then (-1 : ℝ) else 1) * δ := fun i ↦ by
    rw [pairedDiff_apply]
    change instanceRunMean magaBenchmarkRuns i - instanceRunMean chmpirpBenchmarkRuns i = _
    rw [instanceRunMean_magaBenchmarkRuns i, instanceRunMean_chmpirpBenchmarkRuns i]
    ring
  have hcard_lt : ((Finset.univ : Finset (Fin 96)).filter (fun i ↦ i.val < 48)).card = 48 := by
    decide
  have hcard_ge : ((Finset.univ : Finset (Fin 96)).filter (fun i ↦ ¬ i.val < 48)).card = 48 := by
    decide
  have hsum_sign : ∑ i : Fin 96, (if i.val < 48 then (-1 : ℝ) else 1) * δ = 0 := by
    have hpart1 :
        ∑ i ∈ (Finset.univ : Finset (Fin 96)).filter (fun i ↦ i.val < 48),
          (if i.val < 48 then (-1 : ℝ) else 1) * δ =
        ∑ i ∈ (Finset.univ : Finset (Fin 96)).filter (fun i ↦ i.val < 48), (-1 : ℝ) * δ :=
      Finset.sum_congr rfl fun i hi ↦ by rw [ite_eq_left (Finset.mem_filter.mp hi).2]
    have hpart2 :
        ∑ i ∈ (Finset.univ : Finset (Fin 96)).filter (fun i ↦ ¬ i.val < 48),
          (if i.val < 48 then (-1 : ℝ) else 1) * δ =
        ∑ i ∈ (Finset.univ : Finset (Fin 96)).filter (fun i ↦ ¬ i.val < 48), (1 : ℝ) * δ :=
      Finset.sum_congr rfl fun i hi ↦ by rw [ite_eq_right (Finset.mem_filter.mp hi).2]
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin 96))
        (fun i ↦ i.val < 48), hpart1, hpart2, Finset.sum_const, Finset.sum_const,
      hcard_lt, hcard_ge]
    simp only [nsmul_eq_mul]
    ring
  have hmean : pairedSampleMean Finset.univ magaAvg chmpirpAvg = -49.47 := by
    rw [pairedSampleMean_def, ProbabilityTheory.finsetSampleMean_apply, Finset.card_univ,
      Fintype.card_fin]
    rw [Finset.sum_congr rfl fun i _ ↦ hdiff_eq i, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsum_sign, add_zero]
    norm_num
  have hvar_eq :
      ProbabilityTheory.besselSampleVariance Finset.univ (pairedDiff magaAvg chmpirpAvg) =
        96 * (291 / 56 : ℝ) ^ 2 := by
    rw [ProbabilityTheory.besselSampleVariance_def, Finset.card_univ, Fintype.card_fin]
    have hmean' : ProbabilityTheory.finsetSampleMean Finset.univ (pairedDiff magaAvg chmpirpAvg) =
        -49.47 := hmean
    rw [hmean']
    have hterm : ∀ i : Fin 96,
        (pairedDiff magaAvg chmpirpAvg i - (-49.47 : ℝ)) ^ 2 = δ ^ 2 := fun i ↦ by
      rw [hdiff_eq i]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hδsq : δ ^ 2 = (291 / 56 : ℝ) ^ 2 * 95 := by
      simp only [δ, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 95)]
    rw [hδsq]
    norm_num
  have hvar_pos :
      0 < ProbabilityTheory.besselSampleVariance Finset.univ (pairedDiff magaAvg chmpirpAvg) := by
    rw [hvar_eq]; positivity
  have hs96 : (2 : ℕ) ≤ (Finset.univ : Finset (Fin 96)).card := by
    rw [Finset.card_univ, Fintype.card_fin]; norm_num
  have hs0 : (0 : ℕ) < (Finset.univ : Finset (Fin 96)).card := by omega
  have hse_eq : pairedStdError Finset.univ magaAvg chmpirpAvg = 291 / 56 := by
    rw [pairedStdError_def, hvar_eq, Finset.card_univ, Fintype.card_fin,
      show (96 * (291 / 56 : ℝ) ^ 2) / ((96 : ℕ) : ℝ) = (291 / 56 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have ht_eq : pairedTStatistic Finset.univ magaAvg chmpirpAvg = -9.52 := by
    rw [pairedTStatistic_eq_div_pairedStdError hs0 hvar_pos, hmean, hse_eq]; norm_num
  have hci : (0 : ℝ) ∉ pairedConfidenceInterval Finset.univ magaAvg chmpirpAvg 0.05 := by
    rw [zero_not_mem_pairedConfidenceInterval_iff_pValue_lt hs96 hvar_pos
        (by norm_num : (0.05 : ℝ) ∈ Ioo 0 1), Finset.card_univ, Fintype.card_fin, ht_eq,
      show ((96 : ℕ) : ℝ) - 1 = 95 by norm_num]
    exact studentTTwoSidedPValue_95_neg_952_lt_alpha
  have hlt_mean : ProbabilityTheory.finsetSampleMean Finset.univ magaAvg <
      ProbabilityTheory.finsetSampleMean Finset.univ chmpirpAvg := by
    rw [← pairedTStatistic_neg_iff hs0 hvar_pos, ht_eq]; norm_num
  exact ⟨hmean, hvar_pos, ht_eq, hci, hlt_mean⟩

end EmpiricalVerification

end Papers.arxiv_2104_09031
