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
public import Papers.arxiv_2112_04280.Discretization

import PaperLib.InformationTheory.KullbackLeibler.SubSigma
import Mathlib.Probability.Martingale.Convergence
import Papers.arxiv_2112_04280.Preliminaries
import TauCeti.InformationTheory.KullbackLeibler.Variational

/-!
# Martingale Convergence of Discretized Likelihood Ratios and Entropy Approximation

Formalization of Section 5 (`\label{lemma:convergenceNukDiv}`, `\label{lemma:martingale}`),
Section 4 `\label{le:supgoodpart}`, and Section 4 `\label{remark:rate_function}` of
Rangel Baldasso, Roberto I. Oliveira, Alan Pereira, and Guilherme Reis,
*A proof of Sanov's Theorem via discretizations*
(`Sanov.tex`, `arXiv:2112.04280`):

1. **Quantitative bounded-Lipschitz discretization rate (`\label{lemma:convergenceNukDiv}`,
   lines 389–428)**: for any probability measure `σ` with `(sanovRate μ σ : EReal) ≤ (α : EReal)`
   and `θ > 0`, the complement mass of `D.compactSet m` and the bounded-Lipschitz distance
   `boundedLipDist (D.discMeasure m σ) σ` satisfy explicit exponential-tail estimates,
   specializing at `θ = m + 1` to `boundedLipDist (D.discMeasure m σ) σ ≤ (3 + 2 * α) / (m + 1)`.
2. **Discretized likelihood-ratio martingale (`\label{lemma:martingale}`, lines 431–471)**:
   `TaggedPartitionSeq.discLikelihoodRatio` formalizes
   `S_m = (dυ^m / dμ^m) ∘ π^m`, together with its nonnegativity, `D.filtration m`-measurability,
   cell-ratio evaluation, unconditional `μ`-integrability, filtration set-integral identity,
   `klFun`-integral formula, tail bound `setIntegral_discLikelihoodRatio_ge_le`, martingale
   property, and uniform `L¹(μ)`-integrability whenever `sanovRate μ υ ≠ ⊤` or
   `⨆ m, sanovRate (D.discMeasure m μ) (D.discMeasure m υ) ≠ ⊤`.
3. **Monotone approximation of relative entropy (`\label{le:supgoodpart}`, lines 233–241 and
   474–507)**: `sanovRate (D.discMeasure m μ) (D.discMeasure m υ)` is monotone increasing in `m`,
   bounded above by `sanovRate μ υ`, and satisfies
   `⨆ m, sanovRate (D.discMeasure m μ) (D.discMeasure m υ) = sanovRate μ υ` and convergence in
   `ℝ≥0∞`, together with the `c / (m + 1)` bounded-Lipschitz approximation rate whenever the
   supremum is finite.
4. **Arbitrary finite tagged partitions (`\label{remark:rate_function}`, lines 243–245)**:
   `finitePartitionProj` for arbitrary finite measurable partitions `(A, a)`, variational
   data-processing `sanovRate (μ.map π) (υ.map π) ≤ sanovRate μ υ`, and supremum characterization
   `iSup_sanovRate_finitePartitionProj_eq`.
5. **Non-vacuity witnesses on `(ℝ, gaussianDiscretization)`**: explicit martingale, uniform
   integrability, entropy convergence to `ENNReal.ofReal (1 / 2)`, `4 / (m + 1)`
   bounded-Lipschitz convergence for `gaussianReal 1 1`, a singular Dirac separation witness
   `Measure.dirac 0`, and a threshold finite-partition witness.

## Main declarations

- `Papers.arxiv_2112_04280.measureReal_compactSet_compl_le_of_sanovRate_le`,
  `Papers.arxiv_2112_04280.boundedLipDist_discMeasure_le_of_sanovRate_le`,
  `Papers.arxiv_2112_04280.boundedLipDist_discMeasure_le_div_of_sanovRate_le`,
  `Papers.arxiv_2112_04280.boundedLipDist_discMeasure_le_div_of_ne_top`
- `Papers.arxiv_2112_04280.TaggedPartitionSeq.discLikelihoodRatio`,
  `Papers.arxiv_2112_04280.TaggedPartitionSeq.discLikelihoodRatio_def`,
  `Papers.arxiv_2112_04280.TaggedPartitionSeq.discLikelihoodRatio_nonneg`,
  `Papers.arxiv_2112_04280.TaggedPartitionSeq.measurable_discLikelihoodRatio_filtration`,
  `Papers.arxiv_2112_04280.TaggedPartitionSeq.stronglyMeasurable_discLikelihoodRatio_filtration`,
  `Papers.arxiv_2112_04280.TaggedPartitionSeq.measurable_discLikelihoodRatio`,
  `Papers.arxiv_2112_04280.TaggedPartitionSeq.discLikelihoodRatio_eq_of_mem`,
  `Papers.arxiv_2112_04280.TaggedPartitionSeq.integrable_discLikelihoodRatio`,
  `Papers.arxiv_2112_04280.TaggedPartitionSeq.setIntegral_discLikelihoodRatio_filtration`,
  `Papers.arxiv_2112_04280.TaggedPartitionSeq.integral_discLikelihoodRatio_cell`,
  `Papers.arxiv_2112_04280.TaggedPartitionSeq.integral_discLikelihoodRatio`
- `Papers.arxiv_2112_04280.integral_klFun_discLikelihoodRatio`,
  `Papers.arxiv_2112_04280.setIntegral_discLikelihoodRatio_ge_le`,
  `Papers.arxiv_2112_04280.martingale_discLikelihoodRatio`,
  `Papers.arxiv_2112_04280.uniformIntegrable_discLikelihoodRatio`,
  `Papers.arxiv_2112_04280.martingale_and_uniformIntegrable_discLikelihoodRatio`
- `Papers.arxiv_2112_04280.sanovRate_discMeasure_mono`,
  `Papers.arxiv_2112_04280.sanovRate_discMeasure_le`,
  `Papers.arxiv_2112_04280.iSup_sanovRate_discMeasure_eq`,
  `Papers.arxiv_2112_04280.tendsto_sanovRate_discMeasure`,
  `Papers.arxiv_2112_04280.exists_boundedLipDist_discMeasure_le_div`
- `Papers.arxiv_2112_04280.finitePartitionProj`,
  `Papers.arxiv_2112_04280.finitePartitionProj_def`,
  `Papers.arxiv_2112_04280.finitePartitionProj_eq_of_mem`,
  `Papers.arxiv_2112_04280.measurable_finitePartitionProj`,
  `Papers.arxiv_2112_04280.sanovRate_map_finitePartitionProj_le`,
  `Papers.arxiv_2112_04280.iSup_sanovRate_finitePartitionProj_eq`
- `Papers.arxiv_2112_04280.gaussianDiscretization_martingale_and_convergence_witness`,
  `Papers.arxiv_2112_04280.gaussianDiscretization_iSup_sanovRate_dirac_eq_top`,
  `Papers.arxiv_2112_04280.gaussianReal_finitePartitionProj_witness`

## Source correspondence

- `Sanov.tex`:
  - Lemma 5.1 (lines 389–428):
    `Papers.arxiv_2112_04280.measureReal_compactSet_compl_le_of_sanovRate_le`,
    `Papers.arxiv_2112_04280.boundedLipDist_discMeasure_le_of_sanovRate_le`,
    `Papers.arxiv_2112_04280.boundedLipDist_discMeasure_le_div_of_sanovRate_le`,
    `Papers.arxiv_2112_04280.boundedLipDist_discMeasure_le_div_of_ne_top`.
  - Lemma 5.2 (lines 431–471):
    `Papers.arxiv_2112_04280.TaggedPartitionSeq.discLikelihoodRatio`,
    `Papers.arxiv_2112_04280.integral_klFun_discLikelihoodRatio`,
    `Papers.arxiv_2112_04280.setIntegral_discLikelihoodRatio_ge_le`,
    `Papers.arxiv_2112_04280.martingale_discLikelihoodRatio`,
    `Papers.arxiv_2112_04280.uniformIntegrable_discLikelihoodRatio`,
    `Papers.arxiv_2112_04280.martingale_and_uniformIntegrable_discLikelihoodRatio`.
  - Lemma 4.1 (lines 233–241, 474–507):
    `Papers.arxiv_2112_04280.sanovRate_discMeasure_mono`,
    `Papers.arxiv_2112_04280.sanovRate_discMeasure_le`,
    `Papers.arxiv_2112_04280.iSup_sanovRate_discMeasure_eq`,
    `Papers.arxiv_2112_04280.tendsto_sanovRate_discMeasure`,
    `Papers.arxiv_2112_04280.exists_boundedLipDist_discMeasure_le_div`.
  - Remark 4.2 (lines 243–245):
    `Papers.arxiv_2112_04280.finitePartitionProj`,
    `Papers.arxiv_2112_04280.finitePartitionProj_eq_of_mem`,
    `Papers.arxiv_2112_04280.measurable_finitePartitionProj`,
    `Papers.arxiv_2112_04280.sanovRate_map_finitePartitionProj_le`,
    `Papers.arxiv_2112_04280.iSup_sanovRate_finitePartitionProj_eq`.

## Formalization Notes

- `Sanov.tex` line 468 writes `E_μ[S_m 1_{S_m ≥ M}] ≤ K / log M` by bounding
  `E_μ[S_m 1_{S_m ≥ M} log S_m]` by `K = sup_m E_μ[S_m log S_m]`; however `x log x` can be
  negative on `(0, 1)` (with global minimum `-exp (-1)`). Adding `exp (-1)` yields the valid
  uniform tail bound `((sup_k H(υ^k | μ^k)) + exp (-1)) / log M` for `M > 1`
  (`Papers.arxiv_2112_04280.setIntegral_discLikelihoodRatio_ge_le`).
- `Sanov.tex` uses 1-based indexing `m ∈ ℕ \ {0}` with scale `1 / m`; this formalization uses
  Lean's 0-based `ℕ` with scale `1 / (m + 1 : ℝ)`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2112_04280

open Filter Function InformationTheory MeasureTheory Metric ProbabilityTheory Set Topology
  TauCeti.Probability
open scoped ENNReal NNReal

/-! ### 1. Quantitative bounded-Lipschitz discretization rate (`\label{lemma:convergenceNukDiv}`) -/

section ConvergenceNukDiv

/-- Complement-mass bound for `D.compactSet m` under a relative-entropy sublevel bound
`(sanovRate μ σ : EReal) ≤ (α : EReal)` and tilt parameter `θ > 0`. -/
theorem measureReal_compactSet_compl_le_of_sanovRate_le {M : Type*} [MetricSpace M]
    [MeasurableSpace M] {μ : ProbabilityMeasure M} (D : TaggedPartitionSeq μ)
    (σ : ProbabilityMeasure M) (m : ℕ) {α θ : ℝ}
    (hα : (sanovRate μ σ : EReal) ≤ (α : EReal)) (hθ : 0 < θ) :
    (σ : Measure M).real (D.compactSet m)ᶜ ≤
      α / θ + Real.exp (-((m + 1 : ℝ) ^ 2 + 1) + θ) / ((m + 1 : ℝ) * θ) := by
  have hfin : sanovRate μ σ ≠ ⊤ := by
    intro htop
    rw [htop, EReal.coe_ennreal_top] at hα
    exact (lt_of_le_of_lt hα (EReal.coe_lt_top α)).false
  have hto : ((sanovRate μ σ).toReal : EReal) ≤ (α : EReal) := by
    rwa [EReal.coe_ennreal_toReal hfin]
  have hα_nonneg : 0 ≤ α := le_trans ENNReal.toReal_nonneg (EReal.coe_le_coe_iff.mp hto)
  have hsanov_le : sanovRate μ σ ≤ ENNReal.ofReal α := by
    rw [← ENNReal.ofReal_toReal hfin]
    exact ENNReal.ofReal_le_ofReal (EReal.coe_le_coe_iff.mp hto)
  have hent := (TauCeti.ofReal_mul_measureReal_sub_le_klDiv (μ := (σ : Measure M))
    (ν := (μ : Measure M)) (s := (D.compactSet m)ᶜ) θ).trans
    (by rw [← sanovRate_def]) |>.trans hsanov_le
  have hreal_ent : θ * (σ : Measure M).real (D.compactSet m)ᶜ -
      (Real.exp θ - 1) * (μ : Measure M).real (D.compactSet m)ᶜ ≤ α := by
    by_cases hneg : θ * (σ : Measure M).real (D.compactSet m)ᶜ -
        (Real.exp θ - 1) * (μ : Measure M).real (D.compactSet m)ᶜ ≤ 0
    · exact hneg.trans hα_nonneg
    · exact (ENNReal.ofReal_le_ofReal_iff hα_nonneg).mp hent
  have hμ_compl : (μ : Measure M).real (D.compactSet m)ᶜ ≤
      Real.exp (-((m + 1 : ℝ) ^ 2 + 1)) / (m + 1 : ℝ) := by
    rw [measureReal_def]
    refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top (D.measure_compl_compactSet_le m)).trans_eq ?_
    exact ENNReal.toReal_ofReal (by positivity)
  have hexp_le : (Real.exp θ - 1) * (μ : Measure M).real (D.compactSet m)ᶜ ≤
      Real.exp (-((m + 1 : ℝ) ^ 2 + 1) + θ) / (m + 1 : ℝ) := by
    calc (Real.exp θ - 1) * (μ : Measure M).real (D.compactSet m)ᶜ
        ≤ Real.exp θ * (μ : Measure M).real (D.compactSet m)ᶜ :=
          mul_le_mul_of_nonneg_right (by linarith) measureReal_nonneg
      _ ≤ Real.exp θ * (Real.exp (-((m + 1 : ℝ) ^ 2 + 1)) / (m + 1 : ℝ)) :=
          mul_le_mul_of_nonneg_left hμ_compl (Real.exp_pos θ).le
      _ = Real.exp (-((m + 1 : ℝ) ^ 2 + 1) + θ) / (m + 1 : ℝ) := by
          rw [mul_div_assoc', ← Real.exp_add]
          ring_nf
  have hθ_mul : θ * (σ : Measure M).real (D.compactSet m)ᶜ ≤
      α + Real.exp (-((m + 1 : ℝ) ^ 2 + 1) + θ) / (m + 1 : ℝ) := by
    linarith
  calc (σ : Measure M).real (D.compactSet m)ᶜ
      ≤ (α + Real.exp (-((m + 1 : ℝ) ^ 2 + 1) + θ) / (m + 1 : ℝ)) / θ :=
        (le_div_iff₀ hθ).mpr (by linarith)
    _ = α / θ + Real.exp (-((m + 1 : ℝ) ^ 2 + 1) + θ) / ((m + 1 : ℝ) * θ) := by
        rw [add_div, div_div]

/-- General bounded-Lipschitz discretization estimate: whenever `(sanovRate μ σ : EReal) ≤
(α : EReal)` and `0 < θ`, `boundedLipDist` between `D.discMeasure m σ` and `σ` is at most
`1 / (m + 1) + 2 * (α / θ) + 2 * exp (-((m + 1)^2 + 1) + θ) / ((m + 1) * θ)`. -/
theorem boundedLipDist_discMeasure_le_of_sanovRate_le {M : Type*} [MetricSpace M]
    [SecondCountableTopology M] [MeasurableSpace M] [OpensMeasurableSpace M]
    {μ : ProbabilityMeasure M} (D : TaggedPartitionSeq μ) (σ : ProbabilityMeasure M)
    (m : ℕ) {α θ : ℝ} (hα : (sanovRate μ σ : EReal) ≤ (α : EReal)) (hθ : 0 < θ) :
    boundedLipDist (D.discMeasure m σ : Measure M) (σ : Measure M) ≤
      1 / (m + 1 : ℝ) + 2 * (α / θ) +
        2 * (Real.exp (-((m + 1 : ℝ) ^ 2 + 1) + θ) / ((m + 1 : ℝ) * θ)) := by
  have hbl := boundedLipDist_le_add_two_mul_of_hasLaw (μ := D.discMeasure m σ) (ν := σ)
    (D.measurable_proj m) measurable_id
    ⟨(D.measurable_proj m).aemeasurable, (D.toMeasure_discMeasure m σ).symm⟩
    ⟨aemeasurable_id, Measure.map_id⟩ (by positivity : 0 ≤ 1 / (m + 1 : ℝ))
  have hsub : {x : M | 1 / (m + 1 : ℝ) < dist (D.proj m x) (id x)} ⊆ (D.compactSet m)ᶜ := by
    intro x hx hxK
    have hlt := D.dist_proj_lt_of_mem_compactSet m hxK
    rw [dist_comm] at hlt
    exact (not_lt.mpr hlt.le) hx
  have hmeas_le : (σ : Measure M).real {x : M | 1 / (m + 1 : ℝ) < dist (D.proj m x) (id x)} ≤
      (σ : Measure M).real (D.compactSet m)ᶜ :=
    measureReal_mono hsub
  have hcompl := measureReal_compactSet_compl_le_of_sanovRate_le D σ m hα hθ
  linarith

/-- Explicit `O(1 / (m + 1))` bounded-Lipschitz discretization estimate: specializing `θ = m + 1`
gives `boundedLipDist (D.discMeasure m σ) σ ≤ (3 + 2 * α) / (m + 1)` for all `m : ℕ`. -/
theorem boundedLipDist_discMeasure_le_div_of_sanovRate_le {M : Type*} [MetricSpace M]
    [SecondCountableTopology M] [MeasurableSpace M] [OpensMeasurableSpace M]
    {μ : ProbabilityMeasure M} (D : TaggedPartitionSeq μ) (σ : ProbabilityMeasure M)
    (m : ℕ) {α : ℝ} (hα : (sanovRate μ σ : EReal) ≤ (α : EReal)) :
    boundedLipDist (D.discMeasure m σ : Measure M) (σ : Measure M) ≤
      (3 + 2 * α) / (m + 1 : ℝ) := by
  have hm_pos : (0 : ℝ) < (m + 1 : ℝ) := by positivity
  have hge1 : (1 : ℝ) ≤ (m + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hgen := boundedLipDist_discMeasure_le_of_sanovRate_le D σ m hα hm_pos
  have hexp_le : Real.exp (-((m + 1 : ℝ) ^ 2 + 1) + (m + 1 : ℝ)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith)
  have hm_sq : (m + 1 : ℝ) ≤ (m + 1 : ℝ) * (m + 1 : ℝ) := by nlinarith
  have hterm : Real.exp (-((m + 1 : ℝ) ^ 2 + 1) + (m + 1 : ℝ)) / ((m + 1 : ℝ) * (m + 1 : ℝ)) ≤
      1 / (m + 1 : ℝ) :=
    (div_le_div_of_nonneg_right hexp_le (by positivity)).trans
      (one_div_le_one_div_of_le hm_pos hm_sq)
  calc boundedLipDist (D.discMeasure m σ : Measure M) (σ : Measure M)
      ≤ 1 / (m + 1 : ℝ) + 2 * (α / (m + 1 : ℝ)) +
          2 * (Real.exp (-((m + 1 : ℝ) ^ 2 + 1) + (m + 1 : ℝ)) / ((m + 1 : ℝ) * (m + 1 : ℝ))) :=
        hgen
    _ ≤ 1 / (m + 1 : ℝ) + 2 * (α / (m + 1 : ℝ)) + 2 * (1 / (m + 1 : ℝ)) := by gcongr
    _ = (3 + 2 * α) / (m + 1 : ℝ) := by ring

/-- Bounded-Lipschitz discretization rate in terms of `(sanovRate μ σ).toReal` whenever
`sanovRate μ σ ≠ ⊤`. -/
theorem boundedLipDist_discMeasure_le_div_of_ne_top {M : Type*} [MetricSpace M]
    [SecondCountableTopology M] [MeasurableSpace M] [OpensMeasurableSpace M]
    {μ : ProbabilityMeasure M} (D : TaggedPartitionSeq μ) (σ : ProbabilityMeasure M)
    (hfin : sanovRate μ σ ≠ ⊤) (m : ℕ) :
    boundedLipDist (D.discMeasure m σ : Measure M) (σ : Measure M) ≤
      (3 + 2 * (sanovRate μ σ).toReal) / (m + 1 : ℝ) :=
  boundedLipDist_discMeasure_le_div_of_sanovRate_le D σ m
    (by rw [EReal.coe_ennreal_toReal hfin])

end ConvergenceNukDiv

/-! ### 2. Discretized likelihood ratio API and martingale (`\label{lemma:martingale}`) -/

namespace TaggedPartitionSeq

section DiscLikelihoodRatio

variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {μ : ProbabilityMeasure M}
  (D : TaggedPartitionSeq μ)

/-- Discretized likelihood ratio `S_m = (dυ^m / dμ^m) ∘ π^m` at level `m`. -/
def discLikelihoodRatio (υ : ProbabilityMeasure M) (m : ℕ) (x : M) : ℝ :=
  ((D.discMeasure m υ : Measure M).rnDeriv (D.discMeasure m μ : Measure M) (D.proj m x)).toReal

/-- Definitional expansion of `TaggedPartitionSeq.discLikelihoodRatio`. -/
theorem discLikelihoodRatio_def (υ : ProbabilityMeasure M) (m : ℕ) (x : M) :
    D.discLikelihoodRatio υ m x =
      ((D.discMeasure m υ : Measure M).rnDeriv
        (D.discMeasure m μ : Measure M) (D.proj m x)).toReal :=
  rfl

/-- `D.discLikelihoodRatio υ m x` is everywhere nonnegative. -/
theorem discLikelihoodRatio_nonneg (υ : ProbabilityMeasure M) (m : ℕ) (x : M) :
    0 ≤ D.discLikelihoodRatio υ m x :=
  ENNReal.toReal_nonneg

/-- `D.discLikelihoodRatio υ m` is measurable with respect to `D.filtration m`. -/
theorem measurable_discLikelihoodRatio_filtration (υ : ProbabilityMeasure M) (m : ℕ) :
    @Measurable M ℝ (D.filtration m) _ (D.discLikelihoodRatio υ m) :=
  (Measure.measurable_rnDeriv _ _).ennreal_toReal.comp (D.measurable_proj_filtration m)

/-- `D.discLikelihoodRatio υ m` is strongly measurable with respect to `D.filtration m`. -/
theorem stronglyMeasurable_discLikelihoodRatio_filtration (υ : ProbabilityMeasure M) (m : ℕ) :
    StronglyMeasurable[D.filtration m] (D.discLikelihoodRatio υ m) :=
  (D.measurable_discLikelihoodRatio_filtration υ m).stronglyMeasurable

/-- `D.discLikelihoodRatio υ m` is measurable with respect to the ambient measurable space. -/
theorem measurable_discLikelihoodRatio (υ : ProbabilityMeasure M) (m : ℕ) :
    Measurable (D.discLikelihoodRatio υ m) :=
  (D.measurable_discLikelihoodRatio_filtration υ m).mono (D.filtration.le m) le_rfl

/-- Evaluation of `D.discLikelihoodRatio υ m x` on a positive-`μ`-measure cell `D.cell m i`
equals `(υ : Measure M).real (D.cell m i) / (μ : Measure M).real (D.cell m i)`. -/
theorem discLikelihoodRatio_eq_of_mem [MeasurableSingletonClass M] (υ : ProbabilityMeasure M)
    (m : ℕ) {i : Fin (D.ellSucc m + 1)} (hμi : (μ : Measure M) (D.cell m i) ≠ 0) {x : M}
    (hx : x ∈ D.cell m i) :
    D.discLikelihoodRatio υ m x =
      (υ : Measure M).real (D.cell m i) / (μ : Measure M).real (D.cell m i) := by
  rw [D.discLikelihoodRatio_def, D.proj_eq_of_mem m hx,
    Measure.rnDeriv_eq_measure_singleton_div (by rwa [D.discMeasure_singleton_tag])
      (measure_ne_top _ _),
    ENNReal.toReal_div]
  simp only [measureReal_def, D.discMeasure_singleton_tag]

/-- `D.discLikelihoodRatio υ m` is unconditionally `μ`-integrable at every level `m`. -/
theorem integrable_discLikelihoodRatio (υ : ProbabilityMeasure M) (m : ℕ) :
    Integrable (D.discLikelihoodRatio υ m) (μ : Measure M) := by
  let g : M → ℝ := fun y ↦
    ((D.discMeasure m υ : Measure M).rnDeriv (D.discMeasure m μ : Measure M) y).toReal
  have hint : Integrable g (D.discMeasure m μ : Measure M) := Measure.integrable_toReal_rnDeriv
  rw [D.toMeasure_discMeasure m μ] at hint
  have hg_meas : Measurable g := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  change Integrable (g ∘ D.proj m) (μ : Measure M)
  exact (integrable_map_measure hg_meas.aestronglyMeasurable
    (D.measurable_proj m).aemeasurable).mp hint

private lemma discMeasure_ac_of_forall_cell {υ : ProbabilityMeasure M} {m : ℕ}
    (hac : ∀ i, (μ : Measure M) (D.cell m i) = 0 → (υ : Measure M) (D.cell m i) = 0) :
    (D.discMeasure m υ : Measure M) ≪ (D.discMeasure m μ : Measure M) := by
  classical
  refine Measure.AbsolutelyContinuous.mk fun s hs hμs ↦ ?_
  let S : Finset (Fin (D.ellSucc m + 1)) := Finset.univ.filter fun i ↦ D.tag m i ∈ s
  have hpre : D.proj m ⁻¹' s = ⋃ i ∈ S, D.cell m i := by
    ext x
    simp only [Set.mem_preimage, Set.mem_iUnion, S, Finset.mem_filter, Finset.mem_univ,
      true_and, exists_prop]
    refine ⟨fun hx ↦ ⟨D.cellIndex m x, ?_, D.mem_cell_cellIndex m x⟩, fun ⟨i, hi, hxi⟩ ↦ ?_⟩
    · simpa [D.proj_def] using hx
    · rwa [D.proj_eq_of_mem m hxi]
  have hdisj : (S : Set (Fin (D.ellSucc m + 1))).PairwiseDisjoint (D.cell m) := fun i _ j _ hij ↦
    D.pairwise_disjoint_cell m hij
  have hmeas_cell : ∀ i ∈ S, MeasurableSet (D.cell m i) := fun i _ ↦ D.measurableSet_cell m i
  rw [D.toMeasure_discMeasure m μ, Measure.map_apply (D.measurable_proj m) hs, hpre,
    measure_biUnion_finset hdisj hmeas_cell] at hμs
  rw [D.toMeasure_discMeasure m υ, Measure.map_apply (D.measurable_proj m) hs, hpre,
    measure_biUnion_finset hdisj hmeas_cell]
  exact Finset.sum_eq_zero fun i hi ↦ hac i ((Finset.sum_eq_zero_iff.mp hμs) i hi)

/-- Set integral of `D.discLikelihoodRatio υ m` over any `D.filtration m`-measurable set `s` equals
`(υ : Measure M).real s` whenever cellwise absolute continuity holds at level `m`. -/
theorem setIntegral_discLikelihoodRatio_filtration (υ : ProbabilityMeasure M) (m : ℕ)
    (hac : ∀ i, (μ : Measure M) (D.cell m i) = 0 → (υ : Measure M) (D.cell m i) = 0)
    {s : Set M} (hs : MeasurableSet[D.filtration m] s) :
    ∫ x in s, D.discLikelihoodRatio υ m x ∂(μ : Measure M) = (υ : Measure M).real s := by
  have hcomap : MeasurableSet[‹MeasurableSpace M›.comap (D.proj m)] s := by
    rwa [D.comap_proj_eq_filtration m]
  obtain ⟨t, ht, rfl⟩ := hcomap
  have hmap : ∫ x in D.proj m ⁻¹' t, D.discLikelihoodRatio υ m x ∂(μ : Measure M) =
      ∫ y in t, ((D.discMeasure m υ : Measure M).rnDeriv
        (D.discMeasure m μ : Measure M) y).toReal ∂(D.discMeasure m μ : Measure M) := by
    rw [D.toMeasure_discMeasure m μ]
    exact (setIntegral_map ht
      ((Measure.measurable_rnDeriv _ _).ennreal_toReal.aestronglyMeasurable)
      (D.measurable_proj m).aemeasurable).symm
  rw [hmap, Measure.setIntegral_toReal_rnDeriv (D.discMeasure_ac_of_forall_cell hac),
    D.toMeasure_discMeasure m υ, map_measureReal_apply (D.measurable_proj m) ht]

/-- Cell integral of `D.discLikelihoodRatio υ m` over `D.cell m i` equals
`(υ : Measure M).real (D.cell m i)` under cellwise absolute continuity at level `m`. -/
theorem integral_discLikelihoodRatio_cell (υ : ProbabilityMeasure M) (m : ℕ)
    (hac : ∀ i, (μ : Measure M) (D.cell m i) = 0 → (υ : Measure M) (D.cell m i) = 0)
    (i : Fin (D.ellSucc m + 1)) :
    ∫ x in D.cell m i, D.discLikelihoodRatio υ m x ∂(μ : Measure M) =
      (υ : Measure M).real (D.cell m i) :=
  D.setIntegral_discLikelihoodRatio_filtration υ m hac <| by
    rw [D.filtration_apply m]
    exact MeasurableSpace.measurableSet_generateFrom ⟨i, rfl⟩

/-- Total `μ`-expectation of `D.discLikelihoodRatio υ m` equals `1` under cellwise absolute
continuity at level `m`. -/
theorem integral_discLikelihoodRatio (υ : ProbabilityMeasure M) (m : ℕ)
    (hac : ∀ i, (μ : Measure M) (D.cell m i) = 0 → (υ : Measure M) (D.cell m i) = 0) :
    ∫ x, D.discLikelihoodRatio υ m x ∂(μ : Measure M) = 1 := by
  rw [← setIntegral_univ, D.setIntegral_discLikelihoodRatio_filtration υ m hac
    (@MeasurableSet.univ M (D.filtration m)), probReal_univ]

end DiscLikelihoodRatio

end TaggedPartitionSeq

section MartingaleAndUI

variable {M : Type*} [MetricSpace M] [MeasurableSpace M]

/-- Helper: `klFun (D.discLikelihoodRatio υ m ·)` is `μ`-integrable and its integral equals
`(sanovRate (D.discMeasure m μ) (D.discMeasure m υ)).toReal` when finite. -/
private lemma integrable_klFun_discLikelihoodRatio {μ : ProbabilityMeasure M}
    (D : TaggedPartitionSeq μ) (υ : ProbabilityMeasure M) (m : ℕ)
    (hfin : sanovRate (D.discMeasure m μ) (D.discMeasure m υ) ≠ ⊤) :
    Integrable (fun x ↦ klFun (D.discLikelihoodRatio υ m x)) (μ : Measure M) := by
  have hkl_fin : klDiv (D.discMeasure m υ : Measure M) (D.discMeasure m μ : Measure M) ≠ ⊤ := by
    rwa [← sanovRate_def]
  obtain ⟨hac, hllr⟩ := klDiv_ne_top_iff.mp hkl_fin
  let g : M → ℝ := fun y ↦ klFun
    (((D.discMeasure m υ : Measure M).rnDeriv (D.discMeasure m μ : Measure M) y).toReal)
  have hint_kl : Integrable g (D.discMeasure m μ : Measure M) :=
    (integrable_klFun_rnDeriv_iff hac).mpr hllr
  rw [D.toMeasure_discMeasure m μ] at hint_kl
  have hg_meas : Measurable g :=
    measurable_klFun.comp (Measure.measurable_rnDeriv _ _).ennreal_toReal
  change Integrable (g ∘ D.proj m) (μ : Measure M)
  exact (integrable_map_measure hg_meas.aestronglyMeasurable
    (D.measurable_proj m).aemeasurable).mp hint_kl

/-- Exact `klFun` integral formula for `D.discLikelihoodRatio` when the discretized relative
entropy is finite. -/
theorem integral_klFun_discLikelihoodRatio {μ : ProbabilityMeasure M}
    (D : TaggedPartitionSeq μ) (υ : ProbabilityMeasure M) (m : ℕ)
    (hfin : sanovRate (D.discMeasure m μ) (D.discMeasure m υ) ≠ ⊤) :
    ∫ x, klFun (D.discLikelihoodRatio υ m x) ∂(μ : Measure M) =
      (sanovRate (D.discMeasure m μ) (D.discMeasure m υ)).toReal := by
  have hkl_fin : klDiv (D.discMeasure m υ : Measure M) (D.discMeasure m μ : Measure M) ≠ ⊤ := by
    rwa [← sanovRate_def]
  obtain ⟨hac, _⟩ := klDiv_ne_top_iff.mp hkl_fin
  let g : M → ℝ := fun y ↦ klFun
    (((D.discMeasure m υ : Measure M).rnDeriv (D.discMeasure m μ : Measure M) y).toReal)
  have hg_meas : Measurable g :=
    measurable_klFun.comp (Measure.measurable_rnDeriv _ _).ennreal_toReal
  rw [sanovRate_def, toReal_klDiv_eq_integral_klFun hac, D.toMeasure_discMeasure m μ]
  change ∫ x, g (D.proj m x) ∂(μ : Measure M) =
    ∫ y, g y ∂((μ : Measure M).map (D.proj m))
  exact (integral_map (D.measurable_proj m).aemeasurable hg_meas.aestronglyMeasurable).symm

private lemma forall_cell_ac_of_discretized_ne_top {μ : ProbabilityMeasure M}
    (D : TaggedPartitionSeq μ) {υ : ProbabilityMeasure M} (m : ℕ)
    (hfin : sanovRate (D.discMeasure m μ) (D.discMeasure m υ) ≠ ⊤) :
    ∀ i, (μ : Measure M) (D.cell m i) = 0 → (υ : Measure M) (D.cell m i) = 0 := by
  intro i hμi
  have hac : (D.discMeasure m υ : Measure M) ≪ (D.discMeasure m μ : Measure M) :=
    (klDiv_ne_top_iff.mp (by rwa [← sanovRate_def])).1
  have hμ_disc : (D.discMeasure m μ : Measure M) (D.cell m i) = 0 := by
    rwa [D.discMeasure_cell]
  have hυ_disc : (D.discMeasure m υ : Measure M) (D.cell m i) = 0 := hac hμ_disc
  rwa [D.discMeasure_cell] at hυ_disc

private lemma neg_exp_neg_one_le_mul_log {x : ℝ} (hx : 0 ≤ x) :
    -(Real.exp (-1)) ≤ x * Real.log x := by
  rcases eq_or_lt_of_le hx with rfl | hpos
  · simp [(Real.exp_pos (-1)).le]
  · have hkl : 0 ≤ klFun (x * Real.exp 1) := klFun_nonneg (by positivity)
    rw [klFun_apply, Real.log_mul hpos.ne' (Real.exp_pos 1).ne', Real.log_exp] at hkl
    have he : 0 ≤ Real.exp 1 * (x * Real.log x) + 1 := by linarith
    have hmul := mul_le_mul_of_nonneg_left he (Real.exp_pos (-1)).le
    have hcancel : Real.exp (-1) * Real.exp 1 = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    rw [mul_zero, mul_add, mul_one, ← mul_assoc, hcancel, one_mul] at hmul
    linarith

/-- Uniform tail-integral bound for `D.discLikelihoodRatio`: when
`K := (⨆ k, sanovRate (D.discMeasure k μ) (D.discMeasure k υ)) ≠ ⊤`, for every `c > 1` and
every `m : ℕ`,
`∫ x in {x | c ≤ D.discLikelihoodRatio υ m x}, D.discLikelihoodRatio υ m x ∂μ ≤
  (K.toReal + exp (-1)) / log c`. -/
theorem setIntegral_discLikelihoodRatio_ge_le {μ : ProbabilityMeasure M}
    (D : TaggedPartitionSeq μ) (υ : ProbabilityMeasure M)
    (hfin : (⨆ k : ℕ, sanovRate (D.discMeasure k μ) (D.discMeasure k υ)) ≠ ⊤)
    (m : ℕ) {c : ℝ} (hc : 1 < c) :
    ∫ x in {x | c ≤ D.discLikelihoodRatio υ m x}, D.discLikelihoodRatio υ m x ∂(μ : Measure M) ≤
      ((⨆ k : ℕ, sanovRate (D.discMeasure k μ) (D.discMeasure k υ)).toReal + Real.exp (-1)) /
        Real.log c := by
  have hm_le : sanovRate (D.discMeasure m μ) (D.discMeasure m υ) ≤
      ⨆ k : ℕ, sanovRate (D.discMeasure k μ) (D.discMeasure k υ) :=
    le_iSup (fun k : ℕ ↦ sanovRate (D.discMeasure k μ) (D.discMeasure k υ)) m
  have hm_fin : sanovRate (D.discMeasure m μ) (D.discMeasure m υ) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin hm_le
  have hac_m := forall_cell_ac_of_discretized_ne_top D m hm_fin
  have hS_int := D.integrable_discLikelihoodRatio υ m
  have hkl_int := integrable_klFun_discLikelihoodRatio D υ m hm_fin
  have hSlog_eq : (fun x ↦ D.discLikelihoodRatio υ m x * Real.log (D.discLikelihoodRatio υ m x)) =
      fun x ↦ klFun (D.discLikelihoodRatio υ m x) + D.discLikelihoodRatio υ m x - 1 := by
    ext x; rw [klFun_apply]; ring
  have hadd_int :
      Integrable (fun x ↦ klFun (D.discLikelihoodRatio υ m x) + D.discLikelihoodRatio υ m x)
        (μ : Measure M) := hkl_int.add hS_int
  have hSlog_int : Integrable
      (fun x ↦ D.discLikelihoodRatio υ m x * Real.log (D.discLikelihoodRatio υ m x))
      (μ : Measure M) := by
    rw [hSlog_eq]; exact hadd_int.sub (integrable_const 1)
  have hSlog_integral :
      ∫ x, D.discLikelihoodRatio υ m x * Real.log (D.discLikelihoodRatio υ m x) ∂(μ : Measure M) =
        (sanovRate (D.discMeasure m μ) (D.discMeasure m υ)).toReal := by
    rw [hSlog_eq, integral_sub hadd_int (integrable_const 1), integral_add hkl_int hS_int,
      integral_klFun_discLikelihoodRatio D υ m hm_fin,
      D.integral_discLikelihoodRatio υ m hac_m, integral_const, probReal_univ, smul_eq_mul,
      one_mul]
    ring
  let A : Set M := {x | c ≤ D.discLikelihoodRatio υ m x}
  have hA : MeasurableSet A :=
    measurableSet_le measurable_const (D.measurable_discLikelihoodRatio υ m)
  have hsplit := integral_add_compl hA hSlog_int
  have hA_low : Real.log c * ∫ x in A, D.discLikelihoodRatio υ m x ∂(μ : Measure M) ≤
      ∫ x in A, D.discLikelihoodRatio υ m x * Real.log (D.discLikelihoodRatio υ m x)
        ∂(μ : Measure M) := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on (hS_int.const_mul (Real.log c)).integrableOn
      hSlog_int.integrableOn hA fun x (hx : c ≤ D.discLikelihoodRatio υ m x) ↦ ?_
    have hlog_le := Real.log_le_log (zero_lt_one.trans hc) hx
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hlog_le (zero_lt_one.trans hc |>.trans_le hx).le
  have hAc_low : -(Real.exp (-1)) ≤
      ∫ x in Aᶜ, D.discLikelihoodRatio υ m x * Real.log (D.discLikelihoodRatio υ m x)
        ∂(μ : Measure M) := by
    have hconst : ∫ _ in Aᶜ, (-(Real.exp (-1))) ∂(μ : Measure M) ≤
        ∫ x in Aᶜ, D.discLikelihoodRatio υ m x * Real.log (D.discLikelihoodRatio υ m x)
          ∂(μ : Measure M) :=
      setIntegral_mono_on (integrable_const _).integrableOn hSlog_int.integrableOn hA.compl
        fun x _ ↦ neg_exp_neg_one_le_mul_log (D.discLikelihoodRatio_nonneg υ m x)
    have hconst_ge : -(Real.exp (-1)) ≤ ∫ _ in Aᶜ, (-(Real.exp (-1))) ∂(μ : Measure M) := by
      rw [setIntegral_const, smul_eq_mul]
      have hprob_le : (μ : Measure M).real Aᶜ ≤ 1 := by simp
      nlinarith [(Real.exp_pos (-1)).le]
    exact hconst_ge.trans hconst
  have hm_toReal : (sanovRate (D.discMeasure m μ) (D.discMeasure m υ)).toReal ≤
      (⨆ k : ℕ, sanovRate (D.discMeasure k μ) (D.discMeasure k υ)).toReal :=
    ENNReal.toReal_mono hfin hm_le
  have hmul_le : Real.log c * ∫ x in A, D.discLikelihoodRatio υ m x ∂(μ : Measure M) ≤
      (⨆ k : ℕ, sanovRate (D.discMeasure k μ) (D.discMeasure k υ)).toReal + Real.exp (-1) := by
    linarith
  exact (le_div_iff₀ (Real.log_pos hc)).mpr (by linarith)

/-- Data-processing upper bound for discretized relative entropy. -/
theorem sanovRate_discMeasure_le {μ : ProbabilityMeasure M} (D : TaggedPartitionSeq μ)
    (υ : ProbabilityMeasure M) (m : ℕ) :
    sanovRate (D.discMeasure m μ) (D.discMeasure m υ) ≤ sanovRate μ υ := by
  rw [sanovRate_def, sanovRate_def, D.toMeasure_discMeasure m υ, D.toMeasure_discMeasure m μ]
  exact klDiv_map_le (υ : Measure M) (μ : Measure M) (D.measurable_proj m)

private lemma iSup_sanovRate_ne_top_of_or {μ : ProbabilityMeasure M} (D : TaggedPartitionSeq μ)
    {υ : ProbabilityMeasure M}
    (hfin : sanovRate μ υ ≠ ⊤ ∨
      (⨆ m : ℕ, sanovRate (D.discMeasure m μ) (D.discMeasure m υ)) ≠ ⊤) :
    (⨆ m : ℕ, sanovRate (D.discMeasure m μ) (D.discMeasure m υ)) ≠ ⊤ := by
  rcases hfin with h | h
  · exact ne_top_of_le_ne_top h (iSup_le fun m ↦ sanovRate_discMeasure_le D υ m)
  · exact h

/-- **Martingale property of discretized likelihood ratios:** whenever
`sanovRate μ υ ≠ ⊤` or `⨆ m, sanovRate (D.discMeasure m μ) (D.discMeasure m υ) ≠ ⊤`,
`m ↦ D.discLikelihoodRatio υ m` is a `D.filtration`-martingale under `μ`. -/
theorem martingale_discLikelihoodRatio {μ : ProbabilityMeasure M} (D : TaggedPartitionSeq μ)
    (υ : ProbabilityMeasure M)
    (hfin : sanovRate μ υ ≠ ⊤ ∨
      (⨆ m : ℕ, sanovRate (D.discMeasure m μ) (D.discMeasure m υ)) ≠ ⊤) :
    Martingale (fun m x ↦ D.discLikelihoodRatio υ m x) D.filtration (μ : Measure M) := by
  have hsup_fin := iSup_sanovRate_ne_top_of_or D hfin
  refine ⟨fun m ↦ D.stronglyMeasurable_discLikelihoodRatio_filtration υ m, fun i j hij ↦ ?_⟩
  have hac_k : ∀ k, ∀ i, (μ : Measure M) (D.cell k i) = 0 → (υ : Measure M) (D.cell k i) = 0 :=
    fun k ↦ forall_cell_ac_of_discretized_ne_top D k
      (ne_top_of_le_ne_top hsup_fin
        (le_iSup (fun n : ℕ ↦ sanovRate (D.discMeasure n μ) (D.discMeasure n υ)) k))
  have _ : @SigmaFinite M (D.filtration i) ((μ : Measure M).trim (D.filtration.le i)) :=
    (isFiniteMeasure_trim (D.filtration.le i)).toSigmaFinite
  refine (ae_eq_condExp_of_forall_setIntegral_eq (D.filtration.le i)
    (D.integrable_discLikelihoodRatio υ j)
    (fun s _ _ ↦ (D.integrable_discLikelihoodRatio υ i).integrableOn)
    (fun s hs _ ↦ ?_)
    (D.stronglyMeasurable_discLikelihoodRatio_filtration υ i).aestronglyMeasurable).symm
  rw [D.setIntegral_discLikelihoodRatio_filtration υ i (hac_k i) hs,
    D.setIntegral_discLikelihoodRatio_filtration υ j (hac_k j) (D.filtration.mono hij s hs)]

/-- **Uniform integrability of discretized likelihood ratios:** whenever
`sanovRate μ υ ≠ ⊤` or `⨆ m, sanovRate (D.discMeasure m μ) (D.discMeasure m υ) ≠ ⊤`,
`m ↦ D.discLikelihoodRatio υ m` is uniformly `L¹(μ)`-integrable. -/
theorem uniformIntegrable_discLikelihoodRatio {μ : ProbabilityMeasure M}
    (D : TaggedPartitionSeq μ) (υ : ProbabilityMeasure M)
    (hfin : sanovRate μ υ ≠ ⊤ ∨
      (⨆ m : ℕ, sanovRate (D.discMeasure m μ) (D.discMeasure m υ)) ≠ ⊤) :
    UniformIntegrable (fun m x ↦ D.discLikelihoodRatio υ m x) 1 (μ : Measure M) := by
  have hsup_fin := iSup_sanovRate_ne_top_of_or D hfin
  refine uniformIntegrable_of le_rfl ENNReal.one_ne_top
    (fun m ↦ (D.measurable_discLikelihoodRatio υ m).aestronglyMeasurable) fun ε hε ↦ ?_
  let K : ℝ := (⨆ k : ℕ, sanovRate (D.discMeasure k μ) (D.discMeasure k υ)).toReal
  have hK : 0 ≤ K := ENNReal.toReal_nonneg
  let r : ℝ := (min ε 1).toReal
  have hr_pos : 0 < r := ENNReal.toReal_pos (lt_min hε zero_lt_one).ne'
    (lt_of_le_of_lt (min_le_right _ _) ENNReal.one_lt_top).ne
  have hr_le : ENNReal.ofReal r ≤ ε := by
    rw [ENNReal.ofReal_toReal (lt_of_le_of_lt (min_le_right _ _) ENNReal.one_lt_top).ne]
    exact min_le_left _ _
  let t : ℝ := (K + Real.exp (-1)) / r + 1
  have ht_gt_one : 1 < t := by
    have hnum : 0 < K + Real.exp (-1) := add_pos_of_nonneg_of_pos hK (Real.exp_pos (-1))
    linarith [div_pos hnum hr_pos]
  let c : ℝ := Real.exp t
  have hc_gt_one : 1 < c := by
    dsimp only [c]
    exact Real.one_lt_exp_iff.mpr (zero_lt_one.trans ht_gt_one)
  let C : ℝ≥0 := ⟨c, (zero_lt_one.trans hc_gt_one).le⟩
  refine ⟨C, fun m ↦ ?_⟩
  let A : Set M := {x | C ≤ ‖D.discLikelihoodRatio υ m x‖₊}
  have hA_eq : A = {x | c ≤ D.discLikelihoodRatio υ m x} := by
    ext x
    simp only [A, Set.mem_ofPred_eq]
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_of_nonneg (D.discLikelihoodRatio_nonneg υ m x)]
    rfl
  have hA_meas : MeasurableSet A := by
    rw [hA_eq]
    exact measurableSet_le measurable_const (D.measurable_discLikelihoodRatio υ m)
  have heLp_eq :
      eLpNorm (A.indicator (D.discLikelihoodRatio υ m)) 1 (μ : Measure M) =
        ENNReal.ofReal (∫ x in A, D.discLikelihoodRatio υ m x ∂(μ : Measure M)) := by
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hA_meas.nullMeasurableSet,
      eLpNorm_one_eq_lintegral_eNorm
        (D.measurable_discLikelihoodRatio υ m).aestronglyMeasurable.restrict]
    have henorm : (fun x ↦ ‖D.discLikelihoodRatio υ m x‖ₑ) =
        fun x ↦ ENNReal.ofReal (D.discLikelihoodRatio υ m x) := by
      ext x
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (D.discLikelihoodRatio_nonneg υ m x)]
    simp_rw [henorm]
    exact (ofReal_integral_eq_lintegral_ofReal
      (D.integrable_discLikelihoodRatio υ m).integrableOn
      (ae_of_all _ fun x ↦ D.discLikelihoodRatio_nonneg υ m x)).symm
  change eLpNorm (A.indicator (D.discLikelihoodRatio υ m)) 1 (μ : Measure M) ≤ ε
  rw [heLp_eq, hA_eq]
  refine (ENNReal.ofReal_le_ofReal ?_).trans hr_le
  have htail := setIntegral_discLikelihoodRatio_ge_le D υ hsup_fin m hc_gt_one
  refine htail.trans ?_
  have hlog_eq : Real.log c = t := Real.log_exp t
  have hlog_ge : (K + Real.exp (-1)) / r ≤ Real.log c := by
    rw [hlog_eq]
    dsimp only [t]
    linarith
  have hnum : 0 < K + Real.exp (-1) := add_pos_of_nonneg_of_pos hK (Real.exp_pos (-1))
  calc (K + Real.exp (-1)) / Real.log c
      ≤ (K + Real.exp (-1)) / ((K + Real.exp (-1)) / r) :=
        div_le_div_of_nonneg_left hnum.le (div_pos hnum hr_pos) hlog_ge
    _ = r := by field_simp [hnum.ne', hr_pos.ne']

/-- Combined martingale and uniform-integrability theorem for discretized likelihood ratios. -/
theorem martingale_and_uniformIntegrable_discLikelihoodRatio {μ : ProbabilityMeasure M}
    (D : TaggedPartitionSeq μ) (υ : ProbabilityMeasure M)
    (hfin : sanovRate μ υ ≠ ⊤ ∨
      (⨆ m : ℕ, sanovRate (D.discMeasure m μ) (D.discMeasure m υ)) ≠ ⊤) :
    Martingale (fun m x ↦ D.discLikelihoodRatio υ m x) D.filtration (μ : Measure M) ∧
      UniformIntegrable (fun m x ↦ D.discLikelihoodRatio υ m x) 1 (μ : Measure M) :=
  ⟨martingale_discLikelihoodRatio D υ hfin, uniformIntegrable_discLikelihoodRatio D υ hfin⟩

end MartingaleAndUI

/-! ### 3. Monotone entropy approximation and `O(1 / (m + 1))` rate (`\label{le:supgoodpart}`) -/

section SupGoodPart

variable {M : Type*} [MetricSpace M] [MeasurableSpace M]

/-- Monotonicity of discretized relative entropy along a nested partition sequence. -/
theorem sanovRate_discMeasure_mono {μ : ProbabilityMeasure M} (D : TaggedPartitionSeq μ)
    (υ : ProbabilityMeasure M) :
    Monotone fun m : ℕ ↦ sanovRate (D.discMeasure m μ) (D.discMeasure m υ) := by
  refine monotone_nat_of_le_succ fun m ↦ ?_
  rw [sanovRate_def, sanovRate_def, ← D.discMeasure_comp_proj m μ, ← D.discMeasure_comp_proj m υ,
    ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map]
  exact klDiv_map_le (D.discMeasure (m + 1) υ : Measure M)
    (D.discMeasure (m + 1) μ : Measure M) (D.measurable_proj m)

/-- Exact supremum characterization of relative entropy along a nested partition sequence:
`⨆ m, sanovRate (D.discMeasure m μ) (D.discMeasure m υ) = sanovRate μ υ`. -/
theorem iSup_sanovRate_discMeasure_eq {μ : ProbabilityMeasure M} (D : TaggedPartitionSeq μ)
    (υ : ProbabilityMeasure M) :
    (⨆ m : ℕ, sanovRate (D.discMeasure m μ) (D.discMeasure m υ)) = sanovRate μ υ := by
  set S : ℝ≥0∞ := ⨆ m : ℕ, sanovRate (D.discMeasure m μ) (D.discMeasure m υ)
  refine le_antisymm (iSup_le fun m ↦ sanovRate_discMeasure_le D υ m) ?_
  by_cases htop : S = ⊤
  · change sanovRate μ υ ≤ S
    rw [htop]
    exact le_top
  obtain ⟨hM, hUI⟩ := martingale_and_uniformIntegrable_discLikelihoodRatio D υ (Or.inr htop)
  let X : ℕ → M → ℝ := fun m x ↦ D.discLikelihoodRatio υ m x
  let Z : M → ℝ := D.filtration.limitProcess X (μ : Measure M)
  have hZ_ae : ∀ᵐ x ∂(μ : Measure M), Tendsto (fun m ↦ X m x) atTop (𝓝 (Z x)) :=
    hM.submartingale.ae_tendsto_limitProcess_of_uniformIntegrable hUI
  have hZ_int : Integrable Z (μ : Measure M) := by
    have hZ_sm : StronglyMeasurable Z :=
      Filtration.stronglyMeasurable_limitProcess.mono (iSup_le D.filtration.le)
    refine ⟨hZ_sm.aestronglyMeasurable, ?_⟩
    have hZ_nonneg : ∀ᵐ x ∂(μ : Measure M), 0 ≤ Z x := by
      filter_upwards [hZ_ae] with x hx
      exact ge_of_tendsto hx (Eventually.of_forall fun m ↦ D.discLikelihoodRatio_nonneg υ m x)
    have hlim_enorm : (fun x ↦ ‖Z x‖ₑ) =ᵐ[(μ : Measure M)]
        fun x ↦ liminf (fun m : ℕ ↦ ENNReal.ofReal (X m x)) atTop := by
      filter_upwards [hZ_ae, hZ_nonneg] with x hx hzx
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hzx]
      exact ((ENNReal.continuous_ofReal.tendsto (Z x)).comp hx).liminf_eq.symm
    have hmeas_enorm : ∀ m : ℕ, Measurable fun x ↦ ENNReal.ofReal (X m x) := fun m ↦
      ENNReal.measurable_ofReal.comp (D.measurable_discLikelihoodRatio υ m)
    have hint_enorm : ∀ m : ℕ, ∫⁻ x, ENNReal.ofReal (X m x) ∂(μ : Measure M) = 1 := fun m ↦ by
      have hm_fin : sanovRate (D.discMeasure m μ) (D.discMeasure m υ) ≠ ⊤ :=
        ne_top_of_le_ne_top htop
          (le_iSup (fun k : ℕ ↦ sanovRate (D.discMeasure k μ) (D.discMeasure k υ)) m)
      have hac_m := forall_cell_ac_of_discretized_ne_top D m hm_fin
      rw [← ofReal_integral_eq_lintegral_ofReal (D.integrable_discLikelihoodRatio υ m)
          (ae_of_all _ fun x ↦ D.discLikelihoodRatio_nonneg υ m x),
        D.integral_discLikelihoodRatio υ m hac_m, ENNReal.ofReal_one]
    change ∫⁻ x, ‖Z x‖ₑ ∂(μ : Measure M) < ⊤
    calc ∫⁻ x, ‖Z x‖ₑ ∂(μ : Measure M)
        = ∫⁻ x, liminf (fun m : ℕ ↦ ENNReal.ofReal (X m x)) atTop ∂(μ : Measure M) :=
          lintegral_congr_ae hlim_enorm
      _ ≤ liminf (fun m : ℕ ↦ ∫⁻ x, ENNReal.ofReal (X m x) ∂(μ : Measure M)) atTop :=
          lintegral_liminf_le hmeas_enorm
      _ = 1 := by simp_rw [hint_enorm]; exact liminf_const 1
      _ < ⊤ := ENNReal.one_lt_top
  have hZ_cond : ∀ m, X m =ᵐ[(μ : Measure M)] (μ : Measure M)[Z | D.filtration m] :=
    hM.ae_eq_condExp_limitProcess hUI
  let Zpos : M → ℝ := fun x ↦ max (Z x) 0
  have hZ_ae_eq : Zpos =ᵐ[(μ : Measure M)] Z := by
    filter_upwards [hZ_ae] with x hx
    exact max_eq_left
      (ge_of_tendsto hx (Eventually.of_forall fun m ↦ D.discLikelihoodRatio_nonneg υ m x))
  have hZpos_meas : Measurable Zpos :=
    (Filtration.stronglyMeasurable_limitProcess.mono (iSup_le D.filtration.le)).measurable.max
      measurable_const
  have hZpos_int : Integrable Zpos (μ : Measure M) := hZ_int.congr hZ_ae_eq.symm
  let μZ : Measure M := (μ : Measure M).withDensity (fun x ↦ ENNReal.ofReal (Zpos x))
  let C : Set (Set M) := {s : Set M | ∃ m : ℕ, MeasurableSet[D.filtration m] s}
  have hgen : ‹MeasurableSpace M› = MeasurableSpace.generateFrom C :=
    D.iSup_filtration_eq.symm.trans (MeasurableSpace.measurableSpace_iSup_eq D.filtration)
  have hC : IsPiSystem C := by
    rintro s ⟨m₁, hm₁⟩ t ⟨m₂, hm₂⟩ _
    exact ⟨max m₁ m₂, (D.filtration.mono (le_max_left m₁ m₂) s hm₁).inter
      (D.filtration.mono (le_max_right m₁ m₂) t hm₂)⟩
  have hμZ_eq_on : ∀ s ∈ C, (υ : Measure M) s = μZ s := by
    rintro s ⟨m, hm⟩
    have hm_amb : MeasurableSet s := D.filtration.le m s hm
    have hm_fin : sanovRate (D.discMeasure m μ) (D.discMeasure m υ) ≠ ⊤ :=
      ne_top_of_le_ne_top htop
        (le_iSup (fun k : ℕ ↦ sanovRate (D.discMeasure k μ) (D.discMeasure k υ)) m)
    have hac_m := forall_cell_ac_of_discretized_ne_top D m hm_fin
    have hμZ_s : μZ s = ENNReal.ofReal (∫ x in s, Zpos x ∂(μ : Measure M)) := by
      rw [withDensity_apply _ hm_amb,
        ← ofReal_integral_eq_lintegral_ofReal hZpos_int.integrableOn
          (ae_of_all _ fun x ↦ le_max_right (Z x) 0)]
    have hint_eq : ∫ x in s, Zpos x ∂(μ : Measure M) = (υ : Measure M).real s := by
      calc ∫ x in s, Zpos x ∂(μ : Measure M)
          = ∫ x in s, Z x ∂(μ : Measure M) :=
            setIntegral_congr_ae hm_amb (hZ_ae_eq.mono fun x hx _ ↦ hx)
        _ = ∫ x in s, (μ : Measure M)[Z | D.filtration m] x ∂(μ : Measure M) :=
            (setIntegral_condExp (D.filtration.le m) hZ_int hm).symm
        _ = ∫ x in s, X m x ∂(μ : Measure M) :=
            setIntegral_congr_ae hm_amb ((hZ_cond m).symm.mono fun x hx _ ↦ hx)
        _ = (υ : Measure M).real s :=
            D.setIntegral_discLikelihoodRatio_filtration υ m hac_m hm
    rw [hμZ_s, hint_eq, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ s)]
  have hυ_eq_μZ : (υ : Measure M) = μZ :=
    ext_of_generate_finite C hgen hC hμZ_eq_on
      (hμZ_eq_on Set.univ ⟨0, @MeasurableSet.univ M (D.filtration 0)⟩)
  have hac_full : (υ : Measure M) ≪ (μ : Measure M) := by
    rw [hυ_eq_μZ]
    exact withDensity_absolutelyContinuous _ _
  have hrn_ae : (fun x ↦ ((υ : Measure M).rnDeriv (μ : Measure M) x).toReal) =ᵐ[(μ : Measure M)]
      Z := by
    have hrn : (υ : Measure M).rnDeriv (μ : Measure M) =ᵐ[(μ : Measure M)]
        fun x ↦ ENNReal.ofReal (Zpos x) := by
      rw [hυ_eq_μZ]
      exact Measure.rnDeriv_withDensity (μ : Measure M) hZpos_meas.ennreal_ofReal
    filter_upwards [hrn, hZ_ae_eq] with x h1 h2
    dsimp only [Zpos] at h2
    rw [h1, ENNReal.toReal_ofReal (le_max_right (Z x) 0), h2]
  have hlim_ae :
      (fun x ↦ ENNReal.ofReal (klFun (((υ : Measure M).rnDeriv (μ : Measure M) x).toReal)))
        =ᵐ[(μ : Measure M)]
        fun x ↦ liminf (fun m : ℕ ↦ ENNReal.ofReal (klFun (X m x))) atTop := by
    filter_upwards [hrn_ae, hZ_ae] with x hrx htx
    have htend_kl : Tendsto (fun m : ℕ ↦ ENNReal.ofReal (klFun (X m x))) atTop
        (𝓝 (ENNReal.ofReal (klFun (Z x)))) :=
      ((ENNReal.continuous_ofReal.comp continuous_klFun).tendsto (Z x)).comp htx
    rw [htend_kl.liminf_eq, hrx]
  have hmeas_seq : ∀ m : ℕ, Measurable fun x ↦ ENNReal.ofReal (klFun (X m x)) := fun m ↦
    ENNReal.measurable_ofReal.comp (measurable_klFun.comp (D.measurable_discLikelihoodRatio υ m))
  have hterm_eq : ∀ m : ℕ, ∫⁻ x, ENNReal.ofReal (klFun (X m x)) ∂(μ : Measure M) =
      sanovRate (D.discMeasure m μ) (D.discMeasure m υ) := fun m ↦ by
    have hm_fin : sanovRate (D.discMeasure m μ) (D.discMeasure m υ) ≠ ⊤ :=
      ne_top_of_le_ne_top htop
        (le_iSup (fun k : ℕ ↦ sanovRate (D.discMeasure k μ) (D.discMeasure k υ)) m)
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_klFun_discLikelihoodRatio D υ m hm_fin)
        (ae_of_all _ fun x ↦ klFun_nonneg (D.discLikelihoodRatio_nonneg υ m x)),
      integral_klFun_discLikelihoodRatio D υ m hm_fin, ENNReal.ofReal_toReal hm_fin]
  calc sanovRate μ υ
      = klDiv (υ : Measure M) (μ : Measure M) := sanovRate_def μ υ
    _ = ∫⁻ x, ENNReal.ofReal (klFun (((υ : Measure M).rnDeriv (μ : Measure M) x).toReal))
          ∂(μ : Measure M) := klDiv_eq_lintegral_klFun_of_ac hac_full
    _ = ∫⁻ x, liminf (fun m : ℕ ↦ ENNReal.ofReal (klFun (X m x))) atTop ∂(μ : Measure M) :=
        lintegral_congr_ae hlim_ae
    _ ≤ liminf (fun m : ℕ ↦ ∫⁻ x, ENNReal.ofReal (klFun (X m x)) ∂(μ : Measure M)) atTop :=
        lintegral_liminf_le hmeas_seq
    _ = liminf (fun m : ℕ ↦ sanovRate (D.discMeasure m μ) (D.discMeasure m υ)) atTop := by
        simp_rw [hterm_eq]
    _ ≤ S := liminf_le_of_frequently_le'
        (Eventually.of_forall fun m ↦
          le_iSup (fun k : ℕ ↦ sanovRate (D.discMeasure k μ) (D.discMeasure k υ)) m).frequently

/-- Limit convergence of discretized relative entropy. -/
theorem tendsto_sanovRate_discMeasure {μ : ProbabilityMeasure M} (D : TaggedPartitionSeq μ)
    (υ : ProbabilityMeasure M) :
    Tendsto (fun m : ℕ ↦ sanovRate (D.discMeasure m μ) (D.discMeasure m υ))
      atTop (𝓝 (sanovRate μ υ)) := by
  rw [← iSup_sanovRate_discMeasure_eq D υ]
  exact tendsto_atTop_iSup (sanovRate_discMeasure_mono D υ)

/-- Uniform `c / (m + 1)` bounded-Lipschitz discretization rate with `0 < c` whenever the
discretized entropy supremum is finite. -/
theorem exists_boundedLipDist_discMeasure_le_div [SecondCountableTopology M]
    [OpensMeasurableSpace M] {μ : ProbabilityMeasure M} (D : TaggedPartitionSeq μ)
    (υ : ProbabilityMeasure M)
    (hfin : (⨆ m : ℕ, sanovRate (D.discMeasure m μ) (D.discMeasure m υ)) ≠ ⊤) :
    ∃ c : ℝ, 0 < c ∧
      ∀ m : ℕ, boundedLipDist (D.discMeasure m υ : Measure M) (υ : Measure M) ≤
        c / (m + 1 : ℝ) := by
  have hrate_fin : sanovRate μ υ ≠ ⊤ := by
    rwa [← iSup_sanovRate_discMeasure_eq D υ]
  refine ⟨3 + 2 * (sanovRate μ υ).toReal, by linarith [ENNReal.toReal_nonneg (a := sanovRate μ υ)],
    fun m ↦ boundedLipDist_discMeasure_le_div_of_ne_top D υ hrate_fin m⟩

end SupGoodPart

/-! ### 4. Arbitrary finite tagged partitions (`\label{remark:rate_function}`) -/

section FinitePartitions

/-- Projection onto tag points `a : ι → M` associated to a family of sets `A : ι → Set M`. -/
def finitePartitionProj {M ι : Type*} (A : ι → Set M) (a : ι → M) (x : M) : M := by
  classical
  exact if h : ∃ i, x ∈ A i then a h.choose else x

/-- Definitional expansion of `finitePartitionProj`. -/
theorem finitePartitionProj_def {M ι : Type*} (A : ι → Set M) (a : ι → M) (x : M) :
    finitePartitionProj A a x =
      @dite M (∃ i, x ∈ A i) (Classical.propDecidable _) (fun h ↦ a h.choose) (fun _ ↦ x) :=
  rfl

/-- On a pairwise disjoint family `A : ι → Set M`, `finitePartitionProj A a` evaluates to `a i`
on `x ∈ A i`. -/
theorem finitePartitionProj_eq_of_mem {M ι : Type*} {A : ι → Set M}
    (hAd : Pairwise (Disjoint on A)) (a : ι → M) {i : ι} {x : M} (hx : x ∈ A i) :
    finitePartitionProj A a x = a i := by
  have hex : ∃ j, x ∈ A j := ⟨i, hx⟩
  rw [finitePartitionProj_def, dite_eq_left hex]
  congr 1
  by_contra hne
  exact (hAd hne).le_bot ⟨hex.choose_spec, hx⟩

/-- Measurability of `finitePartitionProj A a` for any finite measurable partition `A`. -/
theorem measurable_finitePartitionProj {M ι : Type*} [Finite ι] [MeasurableSpace M]
    {A : ι → Set M} (hAm : ∀ i, MeasurableSet (A i)) (hAd : Pairwise (Disjoint on A))
    (hAu : (⋃ i, A i) = Set.univ) (a : ι → M) :
    Measurable (finitePartitionProj A a) := by
  classical
  intro s _
  let S : Set ι := {i | a i ∈ s}
  have hpre : finitePartitionProj A a ⁻¹' s = ⋃ i ∈ S, A i := by
    ext x
    simp only [Set.mem_preimage, Set.mem_iUnion, S, Set.mem_ofPred_eq, exists_prop]
    refine ⟨fun hx ↦ ?_, fun ⟨i, hai, hxi⟩ ↦ ?_⟩
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hAu ▸ Set.mem_univ x)
      refine ⟨i, ?_, hi⟩
      rwa [← finitePartitionProj_eq_of_mem hAd a hi]
    · rwa [finitePartitionProj_eq_of_mem hAd a hxi]
  rw [hpre]
  exact MeasurableSet.biUnion (Set.toFinite S).countable fun i _ ↦ hAm i

/-- Variational data-processing inequality for arbitrary finite measurable partitions, proved by
extending bounded measurable observables `f ↦ f ∘ π`. -/
theorem sanovRate_map_finitePartitionProj_le {M ι : Type*} [Finite ι] [MeasurableSpace M]
    (μ υ : ProbabilityMeasure M) {A : ι → Set M} (hAm : ∀ i, MeasurableSet (A i))
    (hAd : Pairwise (Disjoint on A)) (hAu : (⋃ i, A i) = Set.univ) (a : ι → M) :
    sanovRate (μ.map (finitePartitionProj A a)) (υ.map (finitePartitionProj A a)) ≤
      sanovRate μ υ := by
  let π : M → M := finitePartitionProj A a
  have hπ : Measurable π := measurable_finitePartitionProj hAm hAd hAu a
  rw [← relEntropyVar_eq_sanovRate, relEntropyVar_def]
  refine iSup₂_le fun f hf ↦ iSup_le fun ⟨C, hC⟩ ↦ ?_
  rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
    integral_map hπ.aemeasurable hf.aestronglyMeasurable,
    integral_map hπ.aemeasurable hf.exp.aestronglyMeasurable]
  exact entropy_inequality_ennreal υ μ (hf.comp hπ) ⟨C, fun x ↦ hC (π x)⟩

/-- Supremum of discretized relative entropies over all finite tagged measurable partitions equals
`sanovRate μ υ`. -/
theorem iSup_sanovRate_finitePartitionProj_eq {M : Type*} [MeasurableSpace M]
    (μ υ : ProbabilityMeasure M) :
    (⨆ (n : ℕ) (p : {p : (Fin (n + 1) → Set M) × (Fin (n + 1) → M) //
        (∀ i, MeasurableSet (p.1 i)) ∧ Pairwise (Disjoint on p.1) ∧
          (⋃ i, p.1 i) = Set.univ ∧ ∀ i, p.2 i ∈ p.1 i}),
        sanovRate (μ.map (finitePartitionProj p.1.1 p.1.2))
          (υ.map (finitePartitionProj p.1.1 p.1.2))) =
      sanovRate μ υ := by
  classical
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun n ⟨⟨A, a⟩, hAm, hAd, hAu, _⟩ ↦ ?_
    exact sanovRate_map_finitePartitionProj_le μ υ hAm hAd hAu a
  · rw [sanovRate_def, klDiv_eq_iSup_simpleFunc_integral_sub_log_integral_exp]
    refine iSup_le fun s ↦ ?_
    obtain ⟨x₀⟩ := μ.nonempty
    have hcard_pos : 0 < s.range.card :=
      Finset.card_pos.mpr ⟨s x₀, SimpleFunc.mem_range_self s x₀⟩
    let n : ℕ := s.range.card - 1
    have hcard_eq : s.range.card = n + 1 := (Nat.sub_add_cancel hcard_pos).symm
    let e : Fin (n + 1) ≃ {y : ℝ // y ∈ s.range} :=
      (Fin.castOrderIso hcard_eq).toEquiv.symm.trans s.range.equivFin.symm
    let A : Fin (n + 1) → Set M := fun i ↦ s ⁻¹' {(e i).1}
    have hAm : ∀ i, MeasurableSet (A i) := fun i ↦ s.measurableSet_preimage {(e i).1}
    have hAd : Pairwise (Disjoint on A) := fun i j hij ↦ by
      rw [Function.onFun, Set.disjoint_left]
      intro x hxi hxj
      exact hij (e.injective (Subtype.ext (hxi.symm.trans hxj)))
    have hAu : (⋃ i, A i) = Set.univ := by
      refine Set.eq_univ_iff_forall.mpr fun x ↦ ?_
      let i : Fin (n + 1) := e.symm ⟨s x, SimpleFunc.mem_range_self s x⟩
      refine Set.mem_iUnion.mpr ⟨i, ?_⟩
      change s x = (e i).1
      exact (congrArg Subtype.val (e.apply_symm_apply ⟨s x, SimpleFunc.mem_range_self s x⟩)).symm
    have hAne : ∀ i, (A i).Nonempty := fun i ↦ by
      obtain ⟨x, hx⟩ := SimpleFunc.mem_range.mp (e i).2
      exact ⟨x, hx⟩
    let a : Fin (n + 1) → M := fun i ↦ (hAne i).some
    have ha : ∀ i, a i ∈ A i := fun i ↦ (hAne i).some_mem
    let π : M → M := finitePartitionProj A a
    have hπ_eq : ∀ x, s (π x) = s x := fun x ↦ by
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hAu ▸ Set.mem_univ x)
      have hπx : π x = a i := finitePartitionProj_eq_of_mem hAd a hi
      rw [hπx]
      exact (ha i).trans hi.symm
    have hπ : Measurable π := measurable_finitePartitionProj hAm hAd hAu a
    have hs_bdd : ∃ C, ∀ x, |s x| ≤ C := by
      let vs : Finset ℝ := s.range
      have hne : vs.Nonempty := ⟨s x₀, SimpleFunc.mem_range_self s x₀⟩
      exact ⟨vs.sup' hne (fun y ↦ |y|), fun x ↦
        Finset.le_sup' (fun y ↦ |y|) (SimpleFunc.mem_range_self s x)⟩
    have hint_υ : ∫ x, s x ∂(υ : Measure M) = ∫ y, s y ∂(υ.map π : Measure M) := by
      rw [ProbabilityMeasure.toMeasure_map,
        integral_map hπ.aemeasurable s.measurable.aestronglyMeasurable]
      exact integral_congr_ae (ae_of_all _ fun x ↦ (hπ_eq x).symm)
    have hint_μ : ∫ x, Real.exp (s x) ∂(μ : Measure M) =
        ∫ y, Real.exp (s y) ∂(μ.map π : Measure M) := by
      rw [ProbabilityMeasure.toMeasure_map,
        integral_map hπ.aemeasurable s.measurable.exp.aestronglyMeasurable]
      exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [hπ_eq x])
    rw [hint_υ, hint_μ]
    exact (entropy_inequality_ennreal (υ.map π) (μ.map π) s.measurable hs_bdd).trans
      (le_iSup₂_of_le n ⟨(A, a), hAm, hAd, hAu, ha⟩ le_rfl)

end FinitePartitions

/-! ### 5. Non-vacuity witnesses on `(ℝ, gaussianDiscretization)` -/

section Witnesses

/-- Concrete continuous non-vacuity witness on `(ℝ, gaussianDiscretization)`: for
`μ₀ := (gaussianReal 0 1).toProbabilityMeasure` and `υ := (gaussianReal 1 1).toProbabilityMeasure`,
the discretized likelihood ratios form a uniformly integrable martingale, their discrete relative
entropies converge to `ENNReal.ofReal (1 / 2)`, and `d_BL(discMeasure m υ, υ) ≤ 4 / (m + 1)`
for all `m : ℕ`. -/
theorem gaussianDiscretization_martingale_and_convergence_witness :
    let μ₀ : ProbabilityMeasure ℝ := (gaussianReal 0 1).toProbabilityMeasure
    let υ : ProbabilityMeasure ℝ := (gaussianReal 1 1).toProbabilityMeasure
    Martingale (fun m x ↦ gaussianDiscretization.discLikelihoodRatio υ m x)
        gaussianDiscretization.filtration (μ₀ : Measure ℝ) ∧
      UniformIntegrable (fun m x ↦ gaussianDiscretization.discLikelihoodRatio υ m x) 1
        (μ₀ : Measure ℝ) ∧
      Tendsto (fun m : ℕ ↦
          sanovRate (gaussianDiscretization.discMeasure m μ₀)
            (gaussianDiscretization.discMeasure m υ))
        atTop (𝓝 (ENNReal.ofReal (1 / 2))) ∧
      ∀ m : ℕ,
        boundedLipDist (gaussianDiscretization.discMeasure m υ : Measure ℝ) (υ : Measure ℝ) ≤
          4 / (m + 1 : ℝ) := by
  intro μ₀ υ
  obtain ⟨_, hne, heq_rate, htoReal, _, hval, _⟩ := relEntropyVar_gaussianReal_one_zero
  have hrate : sanovRate μ₀ υ = ENNReal.ofReal (1 / 2) := heq_rate.symm.trans hval
  refine ⟨martingale_discLikelihoodRatio gaussianDiscretization υ (Or.inl hne),
    uniformIntegrable_discLikelihoodRatio gaussianDiscretization υ (Or.inl hne), ?_, fun m ↦ ?_⟩
  · rw [← hrate]
    exact tendsto_sanovRate_discMeasure gaussianDiscretization υ
  · have hle := boundedLipDist_discMeasure_le_div_of_ne_top gaussianDiscretization υ hne m
    rw [htoReal] at hle
    norm_num at hle ⊢
    exact hle

/-- Singular Dirac witness on `(ℝ, gaussianDiscretization)`: the supremum of discretized relative
entropies of `Measure.dirac 0` against `gaussianReal 0 1` equals `⊤`. -/
theorem gaussianDiscretization_iSup_sanovRate_dirac_eq_top :
    let μ₀ : ProbabilityMeasure ℝ := (gaussianReal 0 1).toProbabilityMeasure
    let δ₀ : ProbabilityMeasure ℝ := (Measure.dirac (0 : ℝ)).toProbabilityMeasure
    (⨆ m : ℕ,
        sanovRate (gaussianDiscretization.discMeasure m μ₀)
          (gaussianDiscretization.discMeasure m δ₀)) = ⊤ := by
  intro μ₀ δ₀
  rw [iSup_sanovRate_discMeasure_eq gaussianDiscretization δ₀, ← relEntropyVar_eq_sanovRate]
  exact relEntropyVar_dirac_gaussianReal_eq_top

/-- Concrete finite-partition witness on `ℝ`: projecting `gaussianReal 0 1` and `gaussianReal 1 1`
onto the two-cell threshold partition `Iic 0` and `Ioi 0` yields a finite relative entropy strictly
bounded above by `ENNReal.ofReal (1 / 2)`. -/
theorem gaussianReal_finitePartitionProj_witness :
    let μ₀ : ProbabilityMeasure ℝ := (gaussianReal 0 1).toProbabilityMeasure
    let υ : ProbabilityMeasure ℝ := (gaussianReal 1 1).toProbabilityMeasure
    let A : Bool → Set ℝ := fun b ↦ if b then Set.Ioi 0 else Set.Iic 0
    let a : Bool → ℝ := fun b ↦ if b then 1 else 0
    Measurable (finitePartitionProj A a) ∧
      sanovRate (μ₀.map (finitePartitionProj A a)) (υ.map (finitePartitionProj A a)) ≤
        ENNReal.ofReal (1 / 2) := by
  intro μ₀ υ A a
  have hAm : ∀ b, MeasurableSet (A b) := fun b ↦ by
    cases b <;> simp [A, measurableSet_Iic, measurableSet_Ioi]
  have hAd : Pairwise (Disjoint on A) := fun b₁ b₂ hne ↦ by
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    cases b₁ <;> cases b₂ <;> simp_all [A] <;> linarith
  have hAu : (⋃ b, A b) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    rcases le_or_gt x 0 with hx | hx
    · exact ⟨false, by simpa [A] using hx⟩
    · exact ⟨true, by simpa [A] using hx⟩
  obtain ⟨_, _, heq_rate, _, _, hval, _⟩ := relEntropyVar_gaussianReal_one_zero
  have hrate : sanovRate μ₀ υ = ENNReal.ofReal (1 / 2) := heq_rate.symm.trans hval
  refine ⟨measurable_finitePartitionProj hAm hAd hAu a, ?_⟩
  rw [← hrate]
  exact sanovRate_map_finitePartitionProj_le μ₀ υ hAm hAd hAu a

end Witnesses

end Papers.arxiv_2112_04280
