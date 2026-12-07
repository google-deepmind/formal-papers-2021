module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masanari Kimura, Hideitsu Hino,
   "$\alpha$-Geodesical Skew Divergence", arXiv:2103.17060 (v4),
   https://arxiv.org/abs/2103.17060, DOI: https://doi.org/10.3390/e23050528. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.NonnegProbDensity.Basic

/-!
# Probability Densities and Classical Divergences

This module re-exports the foundational probability-density carriers and classical statistical
divergences for Section 1 of Kimura and Hino, *$\alpha$-Geodesical Skew Divergence*,
`arXiv:2103.17060v4`, under standard Lean axioms. The shared density carriers and divergences
are imported from `PaperLib.InformationTheory.KullbackLeibler.NonnegProbDensity.Basic`, and
`klIntegral` aliases `InformationTheory.densityKLDiv`.

Every density-level divergence and norm is connected directly to its canonical measure-theoretic
counterpart (`InformationTheory.klDiv`, `InformationTheory.jensenShannonDiv`,
`InformationTheory.jeffreysDiv`, and `MeasureTheory.tvDist`) via
`MeasureTheory.Measure.withDensity`.

## Main declarations

- `Papers.arxiv_2103_17060.PosProbDensity`, `Papers.arxiv_2103_17060.NonnegProbDensity`:
  strictly positive ($\mathcal{P}$) and nonnegative ($\mathcal{P}_+$) $\mu$-integrable probability
  densities with canonical `toMeasure` bridges to probability measures and `tvDist`.
- `Papers.arxiv_2103_17060.klDivergence`, `Papers.arxiv_2103_17060.klIntegral`,
  `Papers.arxiv_2103_17060.jensenShannonDivergence`,
  `Papers.arxiv_2103_17060.jeffreysDivergence`, `Papers.arxiv_2103_17060.skewDivergence`,
  `Papers.arxiv_2103_17060.skewIntegral`: classical divergences (`klIntegral` aliasing
  `InformationTheory.densityKLDiv`) and their integral formulas, symmetry, and bounds
  ($0 \le D_{\mathrm{JS}}[p \Vert q] \le \log 2$).
- `Papers.arxiv_2103_17060.boolPosDensity`, `Papers.arxiv_2103_17060.finPosDensity`: concrete
  strictly positive probability densities on `Bool` and `Fin n` under counting measure.

## Source correspondence

- `preprint.tex` lines 89–99: $\mathcal{P}$ (`PosProbDensity`) and $\mathcal{P}_+$
  (`NonnegProbDensity`).
- `preprint.tex` lines 103–165: Kullback–Leibler, Jensen–Shannon (including eq. 129), Jeffreys, and
  skew divergences.

## Formalization Notes

None.
-/

public section

open MeasureTheory InformationTheory PaperLib.InformationTheory Real Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2103_17060

export PaperLib.InformationTheory
  (NonnegProbDensity instCoeFunNonnegProbDensity instIsProbabilityMeasureNonnegToMeasure
   PosProbDensity instCoeFunPosProbDensity instIsProbabilityMeasurePosToMeasure
   boolPosDensity boolPosDensity_apply finPosDensity finPosDensity_apply
   klDivergence klDivergence_def klDivergence_self klDivergence_ne_top_iff
   toReal_klDivergence jensenShannonDivergence jensenShannonDivergence_def
   jensenShannonDivergence_comm jensenShannonDivergence_self
   jensenShannonDivergence_bounds jensenShannonDivergence_eq_integral
   jeffreysDivergence jeffreysDivergence_def jeffreysDivergence_eq_add
   jeffreysDivergence_comm skewDivergence skewDivergence_def skewIntegral skewIntegral_def)

namespace NonnegProbDensity
export PaperLib.InformationTheory.NonnegProbDensity
  (mk toFun nonneg' integrable' integral_eq_one' ext ext_iff
   nonneg integrable integral_eq_one toMeasure toMeasure_def
   toMeasure_absolutelyContinuous measure_ne_zero
   toMeasure_absolutelyContinuous_pos toMeasure_eq_withDensity_pos
   rnDeriv_toMeasure_ae_eq llr_toMeasure_ae_eq)
end NonnegProbDensity

namespace PosProbDensity
export PaperLib.InformationTheory.PosProbDensity
  (mk toFun pos' integrable' integral_eq_one' ext ext_iff
   pos nonneg ne_zero integrable integral_eq_one toNonneg
   coe_toNonneg toNonneg_apply toMeasure toMeasure_def
   toNonneg_toMeasure mix mix_apply absolutelyContinuous_of_pos
   tvDist_toMeasure_eq_integral mix_toMeasure)
end PosProbDensity

section ClassicalDivergences

variable {X : Type*} [MeasurableSpace X]

/-- Real-valued Bochner integral $\int_{\mathcal{X}} p(x) \log(p(x) / q(x)) \, d\mu(x)$
representing the Kullback–Leibler divergence when integrable; aliases
`InformationTheory.densityKLDiv`. -/
@[nolint defsWithUnderscore]
noncomputable abbrev klIntegral (μ : Measure X) (p q : X → ℝ) : ℝ :=
  InformationTheory.densityKLDiv μ p q

/-- Definitional unfolding of `klIntegral` as a Bochner integral. -/
theorem klIntegral_def (μ : Measure X) (p q : X → ℝ) :
    klIntegral μ p q = ∫ x, p x * Real.log (p x / q x) ∂μ :=
  densityKLDiv_def μ p q

/-- Self-divergence `klIntegral μ p p` vanishes. -/
theorem klIntegral_self (μ : Measure X) (p : X → ℝ) :
    klIntegral μ p p = 0 :=
  densityKLDiv_self μ p

/-- Nonnegativity of `klIntegral μ p q` (Gibbs' inequality) when `klDivergence p q ≠ ∞`. -/
theorem klIntegral_nonneg {μ : Measure X} (p : NonnegProbDensity μ) (q : PosProbDensity μ)
    (hfin : klDivergence p q ≠ ∞) : 0 ≤ klIntegral μ p q :=
  p.densityKLDiv_nonneg q hfin

/-- Representation of $D_{\mathrm{JS}}[p \Vert q]$ as the average of two KL integrals against the
midpoint mixture $(p + q) / 2$ (`preprint.tex` line 119). -/
theorem jensenShannonDivergence_eq_half_add_klIntegral {μ : Measure X} (p q : PosProbDensity μ)
    (hhalf : (2⁻¹ : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩) :
    jensenShannonDivergence p q =
      2⁻¹ * (klIntegral μ p (p.mix (2⁻¹ : ℝ) hhalf q) +
        klIntegral μ q (p.mix (2⁻¹ : ℝ) hhalf q)) :=
  jensenShannonDivergence_eq_half_add_densityKLDiv p q hhalf

end ClassicalDivergences

end Papers.arxiv_2103_17060
