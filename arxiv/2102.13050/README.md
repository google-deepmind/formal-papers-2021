# The Fractal Dimension of Product Sets

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Machiel van Frankenhuijsen and Clayton Moore Williams, *The Fractal Dimension of Product Sets* (`arXiv:2102.13050v2`, 2022-03-15), inside `namespace Papers.arxiv_2102_13050`.

## Source & Attribution

- **Title**: *The Fractal Dimension of Product Sets*
- **Author(s)**: Machiel van Frankenhuijsen, Clayton Moore Williams
- **Copyright**: Copyright © 2021 Machiel van Frankenhuijsen, Clayton Moore Williams (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2102.13050 (`arXiv:2102.13050v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes all definitions, lemmas, theorems, corollaries, algorithms, and explicit constructions in the compiled preprint `arXiv:2102.13050v2` (`main.tex`), proved unconditionally in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) using canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:

- **Standard Minkowski dimension and product-summability** (`MinkowskiDimension`, `CubeCovering`, `DyadicCubes`, `ProductDimension`): Euclidean product sets `euclideanProdSet`, `IsProductSummable` (Definition 1.1, together with the empty-set obstruction `not_isProductSummableAll_of_empty_const`), ball and cube covering numbers `ballCoverNumber` and `cubeCoverNumber` (Definition 2.1), standard and upper Minkowski dimension (Definition 2.2, Eq. (1)), doubling inequality (Lemma 2.3), half-open dyadic cubes `dyadicCube` and two-sided bounds `2^{-n} N_A(2^{-k}) ≤ S_A(2^{-k}) ≤ 2^n N_A(2^{-k})` (Lemma 2.4), dyadic-ratio computation of standard Minkowski dimension (Lemma 2.5), exact product multiplicativity `S_{A×B}(2^{-k}) = S_A(2^{-k}) S_B(2^{-k})` (Lemma 2.6), and standard product additivity (Corollary 2.6.1).
- **Filters, ultrafilters, and nonstandard Minkowski dimension** (`UltrafilterLimits`, `NonstandardMinkowski`): proper filters and non-principal ultrafilters (Definitions 3.1–3.2), ultrafilter union dichotomy (Lemma 3.3), filter chain unions (Lemma 3.4), Zorn's-lemma construction `exists_nonprincipal_ultrafilter` (Lemma 3.5), bisection nested-interval limits (Algorithm 3.1), open-interval limit characterization (Theorem 3.6), bounded ultrafilter algebraic homomorphism (Lemma 3.7), nonstandard Minkowski dimension `nonstdMinkowskiDim` (Definition 3.9, Eq. (2)), agreement with standard Minkowski dimension, and exact product-summability `nonstdMinkowskiDim_euclideanProdSet_of_ultrafilter` for arbitrary ultrafilters `Q : Ultrafilter ℕ` (Theorem 3.10).
- **Generalized Falconer construction and Hausdorff comparison** (`MinkowskiOuterContent`, `BaseDigitSets`, `FalconerProduct`): base-`d` digit-support sets `baseSet d S` (Section 4, Eqs. (3)–(4)), sumset identity `A + B = [0, 1]`, freedom counts `freedomCount`, alternating block partition `falconerBlockA` / `falconerBlockB`, explicit initial blocks (`A₁ = {1}`, `B₁ = {2}`, `A₂ = {3, 4}`, `B₂ = {5, 6, 7, 8}` in 0-indexed `ℕ`), `dimH (A × B) = 1` and `HasMinkowskiDim (A × B) 1`, refutations of `IsProductSummable` for `dimH` and `upperMinkowskiDim`, realization of every value `α ∈ [0, 1]` as `nonstdMinkowskiDim Q ε (falconerSetA d)` by sequence selection, and `dimH A ≤ ENNReal.ofReal (upperMinkowskiDim A)` (Theorem 4.1, Eq. (6)).

## Formalization Notes

During formalization, a few standard implicit hypotheses and finite-scale details from the preprint were made explicit or refined without weakening any of the paper's conclusions:

- **Nonemptiness in product-summability (Definition 1.1, Corollary 2.6.1, Theorem 3.10)**: Because `∅ × B = ∅`, a real-valued dimension function `f` satisfying `f(A × B) = f(A) + f(B)` for all bounded sets including `∅` would be forced to vanish on every bounded set `B` (formalized in `not_isProductSummableAll_of_empty_const` and `not_isProductSummableAll_nonstdMinkowskiDim`). Accordingly, `IsProductSummable`, Corollary 2.6.1 (`hasMinkowskiDim_euclideanProdSet`, `minkowskiDim_euclideanProdSet`), and Theorem 3.10 (`nonstdMinkowskiDim_euclideanProdSet`, `nonstdMinkowskiDim_euclideanProdSet_of_ultrafilter`) include the explicit nonemptiness hypotheses `A.Nonempty` and `B.Nonempty`.
- **Nonempty chain hypothesis in Lemma 3.4**: The union of an empty chain of filters is empty and therefore does not contain the ambient set `X`. The formalization (`sUnionChainFilter`, `sUnionChainFilter_neBot`, `sUnionChainFilter_le_cofinite`) makes the implicit nonemptiness of the chain explicit via `hC : C.Nonempty`.
- **Finite-scale covering bounds in Section 4 (Eq. (5) and Eq. (7))**: For scales `d^{-(m+1)} < ε ≤ d^{-m}`, the covering number `N_S(ε)` of `baseSet d S` can differ from `d^{f_S(m)}` by a bounded multiplicative factor depending on cover alignment, so Eq. (5) holds up to a constant factor and Eq. (7) holds in the limit `ε → 0⁺` rather than as an exact identity at every finite scale. The formalization proves the exact multiplicative covering sandwich `d^{f_S(m)} / 3 ≤ N_S(ε) ≤ d · d^{f_S(m)}` (`cubeCoverNumber_baseSet_bounds`, `ballCoverNumber_baseSet_bounds`) and the resulting asymptotic sum-to-`1` limit (`tendsto_minkowskiLogRatio_baseSet_add_compl`), from which all dimension, non-product-summability, and `[0, 1]` scale-realization results in Section 4 follow verbatim.
- **Standing conventions in Section 3.2**: The standing boundedness assumption for sequences in Lemma 3.7 (`limUnder_add_eq_of_isBounded`, generalized to `Q`-eventually bounded sequences) and the standing free-ultrafilter assumption (`Q.IsFree`) for agreement with standard Minkowski dimension in Definition 3.9 (`HasMinkowskiDim.nonstdMinkowskiDim_eq`) are stated explicitly as hypotheses.

## Scope

- **Compiled source coverage**: Covers every compiled mathematical statement and construction in `main.tex` (`arXiv:2102.13050v2`, 2022-03-15); the decorative ORCID badge `orcid.pdf` and bundled `arxiv-style` template sample `template.pdf` are outside the paper's mathematical content.
- **Key `arXiv:2102.13050v2` formulation details**: The formalization follows the `v2` (`main.tex`) presentation throughout, including cube-based covering numbers (Definition 2.1), the doubling bound (Lemma 2.3), half-open dyadic cubes with two-sided `2^{-n}`–`2^n` bounds (Lemma 2.4), the dyadic characterization of standard Minkowski dimension (Lemma 2.5), half-open product multiplicativity (Lemma 2.6), open-interval neighborhoods in the ultrafilter-limit characterization (Theorem 3.6), the explicit additive homomorphism (Lemma 3.7), boundedness in the nonstandard Minkowski dimension (Definition 3.9), the explicit initial Falconer blocks and `[0, 1]` scale-freedom construction in Section 4, and the Hausdorff-vs-upper-Minkowski comparison (Theorem 4.1 in Section 4.1).
- **Retained supplementary `v1` results**: For completeness and backward compatibility, the package also retains verified modules and illustrations from `arXiv:2102.13050v1` that do not appear in compiled `v2` `main.tex` (with zero weakening of any `v2` result):
  - `MinkowskiOuterContent.lean`: covering dimension `minkowskiCoverDim`, Minkowski `s`-dimensional outer content `minkowskiOuterContent`, and countable subadditivity failure on `ℚ ∩ [0, 1]` (supporting `dimH_le_upperMinkowskiDim`).
  - `CubeOuterContent.lean`: `v1` Section 2 cube outer content `cubeOuterContent`, two-sided comparison with `minkowskiOuterContent`, and planar counterexamples on `[0, 1]^2`.
  - `CubeCovering.lean`, `DyadicCubes.lean`, `UltrafilterLimits.lean`: ball-vs-cube comparisons, closed dyadic cubes `closedDyadicCoverNumber`, motivating sharpness illustrations (`dyadic_cubes_lemma_lower_counterexample`, `dyadic_cubes_lemma_upper_counterexample`, `closedDyadicCoverNumber_prod_counterexample`), and closed-interval limit boundary counterexample (`limUnder_closed_interval_counterexample`).
  - `NonstandardMinkowskiInvariance.lean` and `NonstandardMinkowskiCounterexamples.lean`: `v1` Section 5 monotonicity, finite-union stability, Lipschitz/bi-Lipschitz/isometry invariance, and shift/scale-sequence counterexamples.
  - `RationalDimensions.lean`: `v1` Section 4.2 (`baseRestrictedSet`, ternary `cantorSet`, `euclideanPowSet`, rational and `ε`-close dimensions in `ℝⁿ`).
- **Indexing convention**: `baseSet d S` and `falconerBlockA` / `falconerBlockB` use `0`-indexed `ℕ` digit positions (`0, 1, 2, 3, ...`), corresponding to `1`-indexed positions (`1, 2, 3, 4, ...`) in `main.tex`; hence `falconerBlockA 0 = Set.Ico 0 1`, `falconerBlockB 0 = Set.Ico 1 2`, `falconerBlockA 1 = Set.Ico 2 4`, and `falconerBlockB 1 = Set.Ico 4 8` match `A₁ = {1}`, `B₁ = {2}`, `A₂ = {3, 4}`, `B₂ = {5, 6, 7, 8}`, and all asymptotic freedom densities and covering bounds (`d^{-(m+1)} < ε ≤ d^{-m}`) are exact.

## Section-to-Module Mapping

| Source Section (`main.tex` `v2`) | Statements / Key Declarations | Lean Module(s) |
|---|---|---|
| Section 1 (Definition 1.1) | `euclideanProdSet`, `IsProductSummable` | `Papers.arxiv_2102_13050.MinkowskiDimension` |
| Section 2 (Definitions 2.1–2.2, Eq. (1)) | `ballCoverNumber`, `upperMinkowskiDim`, `lowerMinkowskiDim`, `HasMinkowskiDim`, `minkowskiDim` | `Papers.arxiv_2102_13050.MinkowskiDimension` |
| Section 2 (Lemma 2.3) | `centeredCube`, `cubeCoverNumber`, `cubeCoverNumber_le_two_pow_mul_cubeCoverNumber_two_mul`, `dyadicScale`, `dyadicCube`, `dyadicCoverNumber`, `dyadicCoverNumber_two_pow_neg_succ_le` | `Papers.arxiv_2102_13050.CubeCovering` |
| Section 2 (Lemmas 2.4–2.6) | `dyadicCoverNumber_two_pow_neg_bounds`, `tendsto_dyadicLogRatio_minkowskiDim_of_scale`, `dyadicCoverNumber_two_pow_neg_euclideanProdSet` | `Papers.arxiv_2102_13050.DyadicCubes` |
| Section 2 (Corollary 2.6.1) | `minkowskiDim_euclideanProdSet`, `hasMinkowskiDim_euclideanProdSet` | `Papers.arxiv_2102_13050.ProductDimension` |
| Section 3.1–3.2 (Definitions 3.1–3.2, Lemmas 3.3–3.5, Algorithm 3.1, Theorem 3.6, Lemma 3.7) | `exists_nonprincipal_ultrafilter`, `isUltrafilterNestedLimit_bisection_of_Ioo`, `limUnder_eq_iff_forall_open_interval`, `nonstdFunLimitMap`, `limUnder_add_eq_of_isBounded` | `Papers.arxiv_2102_13050.UltrafilterLimits` |
| Section 3.2 (Definition 3.9, Eq. (2), Theorem 3.10) | `nonstdMinkowskiDim`, `HasMinkowskiDim.nonstdMinkowskiDim_eq`, `nonstdMinkowskiDim_euclideanProdSet_of_ultrafilter`, `isProductSummable_nonstdMinkowskiDim` | `Papers.arxiv_2102_13050.NonstandardMinkowski` |
| Section 4 (Eqs. (3)–(5), (7)) | `baseSet`, `freedomCount`, `baseSet_sum_eq_unitInterval`, `falconerBlockA` / `falconerBlockB`, `falconerSetA` / `falconerSetB`, `exists_seq_nonstdMinkowskiDim_falconerSetA_eq`, `not_isProductSummable_dimH`, `not_isProductSummable_upperMinkowskiDim` | `Papers.arxiv_2102_13050.BaseDigitSets`, `Papers.arxiv_2102_13050.FalconerProduct` |
| Section 4.1 (Theorem 4.1, Eq. (6)) | `dimH_le_upperMinkowskiDim`, `dimH_le_upperMinkowskiDim_euclidean` | `Papers.arxiv_2102_13050.MinkowskiOuterContent`, `Papers.arxiv_2102_13050.FalconerProduct` |
| Supplementary (`v1` Sections 1.1–1.2, 2, 4.2, 5) | `minkowskiCoverDim`, `minkowskiOuterContent`, `cubeOuterContent`, `nonstdMinkowskiDim_mono`/`_image_of_biLipschitzOnWith`, shift/sequence counterexamples, `baseRestrictedSet`, `cantorSet`, `euclideanPowSet` | `Papers.arxiv_2102_13050.MinkowskiOuterContent`, `Papers.arxiv_2102_13050.CubeOuterContent`, `Papers.arxiv_2102_13050.NonstandardMinkowskiInvariance`, `Papers.arxiv_2102_13050.NonstandardMinkowskiCounterexamples`, `Papers.arxiv_2102_13050.RationalDimensions` |

## Verification

Build the full package and run linters and module-system checks via:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2102_13050
```
