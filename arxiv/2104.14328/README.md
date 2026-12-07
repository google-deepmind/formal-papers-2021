# Formalization of `arXiv:2104.14328`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization under standard Lean axioms of:

> Doheon Kim, Myeong-Su Lee, and Seok-Bae Yun,
> *Entropy production estimate for the ES-BGK model with the correct Prandtl number*,
> Journal of Mathematical Analysis and Applications (2022), `arXiv:2104.14328`.

## Source & Attribution

- **Title**: *Entropy production estimate for the ES-BGK model with the correct Prandtl number*
- **Author(s)**: Doheon Kim, Myeong-Su Lee, Seok-Bae Yun
- **Copyright**: Copyright © 2022 Doheon Kim, Myeong-Su Lee, Seok-Bae Yun (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.14328 (`arXiv:2104.14328v1`); DOI: https://doi.org/10.1016/j.jmaa.2022.126323; Journal of Mathematical Analysis and Applications
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Architecture

### Shared `PaperLib` Foundations

1. [`PaperLib.Analysis.Real.SymmetricCubicExtremum`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Real/SymmetricCubicExtremum.lean):
   Three-variable AM–GM equality characterization, depressed cubic root uniqueness for $t^2 - t^3 = k$, and Barbara's (2005) sharp symmetric cubic extremum bounds on $xy + yz + zx$ with fixed $x + y + z$ and $xyz$ (``).
2. [`PaperLib.InformationTheory.Entropy.GaussianBoltzmann`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/InformationTheory/Entropy/GaussianBoltzmann.lean):
   Covariance nondegeneracy (`MeasureTheory.posDef_covMatrix_of_absolutelyContinuous`, `TauCeti.Probability.posDef_densityCovMatrix`), `Matrix.isotropicBlend` spectral positivity down to $-(d - 1)^{-1}$, scaled multivariate Gaussian moments and Boltzmann entropy (including Yun's determinant-ratio formula), the ALPP H-ordering and KL–Boltzmann bridges, supporting-line entropy production inequality with compact-support sharpness counterexample, Gaussian lower-bound integrability criterion, and strict anisotropic bimodal witness.

### Paper Modules (`Papers.arxiv_2104_14328`)

- [`Papers.arxiv_2104_14328`](Papers/arxiv_2104_14328/): Top-level umbrella module re-exporting all three paper modules.
- [`OneDimOpt.lean`](Papers/arxiv_2104_14328/OneDimOpt.lean): One-dimensional variational ratio `oneDimRatio` and optimal constant `optConst` (``), explicit upper bound $C_\nu \le \frac{1}{3}\nu^2(5 - 2\nu) < 1$ (``(1) & lines 145–146), strict improvement over Yun's $\max\{-2\nu, \nu\}$, and the exact `` characterizations at $\nu = 0$, $\nu = -1/2$, and via the unique critical point on $(-1/2, 0) \cup (0, 1)$.
- [`ThreeVarReduction.lean`](Papers/arxiv_2104_14328/ThreeVarReduction.lean): Three-variable eigenvalue functional `threeVarRatio` on `anisoTripleSet` and `twoEqualTripleSet`, Barbara 3-to-2 reduction (``), scaling reduction to `oneDimRatio` (``), numerator comparison `threeVarNum_le_optConst_mul_threeVarDen`, and concrete benchmark witnesses at `(2, 1, 1)` and `(1, 2, 3)`.
- [`MainTheorem.lean`](Papers/arxiv_2104_14328/MainTheorem.lean): Physical ES-BGK functionals on `EuclideanSpace ℝ (Fin 3)` (`temp`, `tempTensor`, `collisionFreq`, `ellipsoidalGaussian`, `boltzmannEntropy`, `relBoltzmannEntropy`, `entropyProduction`), moment conservation (lines 94–98), Yun entropy formulas (lines 330–333), Maxwellian comparison (``, lines 270–276), ALPP ordering (line 301), relaxation dissipation (lines 99–103), main estimate (``(2): `entropyProduction_le`, `entropyProduction_le_upperBound`), velocity-slice Gaussian lower-bound corollary (lines 146–148), joint non-vacuity witness `exists_anisotropic_bimodal_entropyProduction_witness`, and sharpness counterexample `exists_compact_support_entropyProduction_gt`.

## Faithfulness, Generalizations & Guarded Totalizations

- **Collision-frequency exponents**: `collisionFreq` and `entropyProduction_le` hold for all real exponents `α, β : ℝ`, strictly generalizing $\alpha, \beta \ge 0$ in the paper.
- **Velocity-slice formulation of the Gaussian lower-bound remark (lines 146–148)**: Stated for velocity slices `f : EuclideanSpace ℝ (Fin 3) → ℝ` with `f(1 + ‖v‖² + |log f|) ∈ L¹(ℝ³)` and `f(v) ≥ a exp(-b ‖v‖²)`, matching the physical velocity-space integrability assumption (a velocity-uniform constant Gaussian cannot integrate over unbounded time/space $[0,\infty)_t \times \mathbb{R}^3_x$).
- **Totalized-value guards**:
  - `optConst` uses `sSup (oneDimRatio ν '' Set.Ioi 0)` with explicit `BddAbove` and `Nonempty` proofs.
  - Scaling reduction `image_twoEqual_threeVarRatio_eq_oneDimRatio` explicitly guards `-1 / 2 ≤ ν ≤ 1`.
  - Under Mathlib's totalized `Real.log 0 = 0`, `entropyProduction_le` and `integral_ellipsoidalGaussian_sub_mul_log_nonpos` include `∀ᵐ v, 0 < f v` (reflecting the well-definedness of $\ln f$ in ``), proven sharp by `exists_compact_support_entropyProduction_gt`.
- **Minor source proof typo (non-formalization notes)**: Lines 491 and 501 of `Entropy_production_optimal.tex` print $(1 + 2\nu)/2$ instead of $(1 + 2\nu)/3$ inside intermediate algebra for ``, whereas `\eqref{cnux}`, line 489, line 528, and Section 4 all use $(1 + 2\nu)/3$. All source theorem statements are valid as stated (`## Formalization Notes`: `None.`).
