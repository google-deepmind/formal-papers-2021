# Bohr Neighborhoods in Generalized Difference Sets (`arXiv:2108.01302v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of John T. Griesmer, *Bohr neighborhoods in generalized difference sets* (`arXiv:2108.01302v1`, `BohrNhoodsGeneralDiffs.tex`), proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

## Source & Attribution

- **Title**: *Bohr Neighborhoods in Generalized Difference Sets*
- **Author(s)**: John T. Griesmer
- **Copyright**: Copyright © 2022 John T. Griesmer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.01302 (`arXiv:2108.01302`); DOI: https://doi.org/10.37236/10622; The Electronic Journal of Combinatorics
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Namespace

- **Formalized source**: Compiled body of `BohrNhoodsGeneralDiffs.tex` (`arXiv:2108.01302v1`, lines 52–558; commented draft notes after line 564 are not part of the compiled paper).
- **Completeness**: All compiled definitions, lemmas, propositions, theorems, corollaries, and remarks are formalized unconditionally under standard Lean axioms, including a complete proof of the quantitative Bergelson–Ruzsa theorem (Theorem 1.2) on `ℤ` with explicit rank and radius bounds depending only on `r, s, t, d*(A)`.
- **Canonical shared carriers**: Bohr neighborhoods, Følner densities, and translation-invariant means are stated directly on shared `PaperLib` carriers: `TopologicalAddGroup.ContainsBohrSet` (`BohrNeighborhood.lean`), `AddCommGroup.IsFolnerSeq`, `AddCommGroup.folnerUpperDensity`, and `AddCommGroup.upperBanachDensity` (`FolnerDensity.lean`), and `lp.DiscreteMean` with `Semigroup.IsLeftInvariantMean` (`InvariantMean.lean`).
- **Namespace**: Every declaration in `Papers/arxiv_2108_01302/*.lean` lives inside `namespace Papers.arxiv_2108_01302` (with sub-namespaces `WeakMixingCounterexamples` for weak-mixing counterexamples and `FactorCounterexamples` for scoped counterexample instances), exported via `Papers/arxiv_2108_01302.lean`.
- **Precision clarifications**: Machine-checked counterexamples and sharp repaired statements for intermediate lemmas and remarks are documented in [Formalization Notes](#formalization-notes) below. Theorem 1.3, Corollary 1.4, and Theorem 1.2 all hold unconditionally as stated.

## Paper-to-Lean Correspondence

| Paper Result (`BohrNhoodsGeneralDiffs.tex`) | Lean Declaration(s) (`Papers.arxiv_2108_01302.*`) | Module |
|---|---|---|
| Remark 1.1 | `isBohrNeighborhoodOfZero_support_of_isTrigPolynomial`, `isBohrNeighborhoodOfZero_support_of_isUniformlyAlmostPeriodic` | `BohrNeighborhood` |
| Theorem 1.2 | `exists_bohrSet_bergelsonRuzsa_strict_int`, `exists_bohrSet_bergelsonRuzsa_int`, `containsBohrSetOfRank_bergelsonRuzsa_int` | `MainTheorem`, `BergelsonRuzsaQuant` |
| Theorem 1.3 | `isBohrNeighborhoodOfZero_generalizedDiffSet`, `isBohrNeighborhoodOfZero_strictGeneralizedDiffSet_of_infinite` | `MainTheorem` |
| Corollary 1.4 (`\mathbb{F}_p^\omega`) | `isBohrNeighborhoodOfZero_strictSumset_finsupp_zmod` | `MainTheorem` |
| Remark 1.5 (pair reordering) | `isBohrNeighborhoodOfZero_generalizedDiffSet_of_exists_pair`, `isBohrNeighborhoodOfZero_strictGeneralizedDiffSet_of_exists_pair_infinite` | `MainTheorem` |
| Remark 1.6(i)–(iii) (sharpness) | `generalizedDiffSet_one_neg_one_eq_diff`, `generalizedDiffSet_p_one_neg_one_subset_diff`, `not_isBohrNeighborhoodOfZero_odd_threeFold` | `MainTheorem`, `BohrNeighborhood` |
| Lemma 1.7 | `isBohrNeighborhoodOfZero_zsmul_of_finiteIndex` | `BohrNeighborhood` |
| Lemma 1.8 | `exists_haarConv_reduction_of_infinite` (and finite-`G` counterexample `not_exists_haarConv_reduction_finite`) | `MainTheorem`, `HaarConvolution` |
| Lemma 2.1 | `zsmul_convSupportSet_subset_strictGeneralizedDiffSet`, `zsmul_convDensitySet_subset_strictGeneralizedDiffSet` (and literal distinctness counterexamples `not_zsmul_rawConvSupportSet_subset_generalizedDiffSet`, `not_zsmul_rawConvDensitySet_subset_generalizedDiffSet`) | `Correspondence` |
| Theorem 2.2 | `exists_kronecker_iteratedFolnerLimit`, `exists_kronecker_iteratedFolnerLimit_const` | `DynamicalReduction`, `IteratedFolnerStep` |
| Remark 2.3 | `exists_dynamicalCorr_pos_of_iteratedFolnerLimit_pos` (and finite-`G` counterexamples `not_positiveLimitImpliesPositive_finite`, `not_positiveLimitImpliesPositive_convShifts_finite`) | `DynamicalPositivity` |
| Proposition 2.4 | `exists_ergodic_correspondence` | `Correspondence`, `InvariantMean` |
| Corollary 2.5 | `exists_ergodic_convDensity_ge` | `Correspondence` |
| Lemma 3.1 | `finrank_actionInvariantSubspace_le_index`, `hasFinitelyManyErgodicComponents_of_finiteIndex` | `FactorAlgebra` |
| Theorem 3.2 | `tendsto_folnerAverage_unitaryInvariantProjection` | `MeanErgodic` |
| Corollary 3.3 | `tendsto_folnerAverage_actionInvariantProjection` | `MeanErgodic` |
| Observation 3.4 | `exists_invariant_partition_projection_eq` | `FactorAlgebra` |
| Lemma 3.5 | `tendstoInDensity_integral_mul_koopman_of_mem_weakMixing`, `tendstoInDensity_norm_actionInvariantProjection_mul` | `WeakMixing`, `WeakMixingCounterexamples` |
| Lemma 3.6 | `tendsto_norm_folnerAverage_zero_of_vanDerCorput` | `WeakMixing` |
| Lemma 3.7 | `tendsto_folnerAverage_ap_mul_wm_zero`, `tendsto_folnerAverage_ap_mul_wm_zero_of_memLp_top` | `WeakMixing`, `WeakMixingCounterexamples` |
| Lemma 3.8 | `tendsto_folnerAverage_mul_wm_zero_of_ergodic` | `WeakMixing`, `WeakMixingCounterexamples` |
| Section 3.3 (Discrete spectrum / Eq. (3.1)) | `exists_kroneckerIso_of_discreteSpectrum`, `tendsto_folnerAverage_prod_groupRotation` | `KroneckerFactor`, `GroupRotationAvg` |
| Theorem 3.9 | `exists_factor_ae_eq_subSigmaAlgebra`, `exists_factor_measurableSet_iff_of_nullComplete` | `FactorAlgebra` |
| Section 3.5 (Kronecker factor & `P_{\mathcal{AP}}`) | `exists_kroneckerFactor_of_separable`, `exists_kroneckerFactor_for_finFamily`, `almostPeriodicProjection_mem_Icc_ae`, `integral_almostPeriodicProjection` | `KroneckerFactor`, `KroneckerProjection` |

## Formalization Notes

All main results of `arXiv:2108.01302v1` (Theorem 1.2, Theorem 1.3, Corollary 1.4, and Remarks 1.5–1.6) hold unconditionally as stated. For the intermediate statements below in `BohrNhoodsGeneralDiffs.tex` (`arXiv:2108.01302v1`), the formalization provides both machine-checked counterexamples to the literal wording (under standard Lean axioms) and the sharp repaired statements used in the downstream proofs:

- **Lemma 1.8 (`BohrNhoodsGeneralDiffs.tex:145`, `arXiv:2108.01302v1`)**: When `G` is finite and `|A| < d`, the strict distinct-summand set is empty so `c · A = {0}`. On `G = ZMod 5` with `c = ![1, 2, 2]` and `A = {0, 1}`, all hypotheses (1)–(3) of Theorem 1.3 hold and `d*(A) = 2/5 > 0`, yet for every compact Hausdorff abelian group `(K, m)` with dense homomorphism `ρ : ZMod 5 →+ K` and measurable `f' : K → [0, 1]` of integral `2/5`, the support of the Haar convolution contains a nonzero element whose `2`-multiple lies outside `{0}` (`not_exists_haarConv_reduction_finite`, `MainTheorem`, without adding `SecondCountableTopology` or `MeasurableAdd₂` existential requirements). Adding `[Infinite G]` yields the sharp repair into the strict distinct-summand set (`exists_haarConv_reduction_of_infinite`, `MainTheorem`). Theorem 1.3 itself holds unconditionally for all countable abelian groups (`isBohrNeighborhoodOfZero_generalizedDiffSet`), since `{0}` is a Bohr neighborhood of `0` in every finite discrete abelian group.
- **Lemma 2.1 (`BohrNhoodsGeneralDiffs.tex:180`, `arXiv:2108.01302v1`)**: The sets `J₀` (`BohrNhoodsGeneralDiffs.tex:183`) and `\tilde{J}₀` (`BohrNhoodsGeneralDiffs.tex:192`) require only mutual distinctness of `c_i • g_i` (`1 ≤ i ≤ d - 1`), which neither guarantees `c_d • g_i ≠ c_d • g_j` nor rules out collisions with the `d`-th shift `t - ∑_{i < d} c_i • g_i`. Both literal inclusions fail (`not_zsmul_rawConvSupportSet_subset_generalizedDiffSet` on `ℤ` and `not_zsmul_rawConvDensitySet_subset_generalizedDiffSet` on `ZMod 5`, `Correspondence`). Requiring injectivity of all `d` convolution shifts `convShifts c g t` yields the sharp inclusions `zsmul_convSupportSet_subset_strictGeneralizedDiffSet` and `zsmul_convDensitySet_subset_strictGeneralizedDiffSet` (`Correspondence`). Note also that `BohrNhoodsGeneralDiffs.tex:191` writes `g_{t-1}` for `g_{d-1}`.
- **Remark 2.3 (`BohrNhoodsGeneralDiffs.tex:236`, `arXiv:2108.01302v1`)**: On a finite group, an iterated Følner average over `F_n = G` can remain positive solely from coinciding shifts even when no distinct-shift tuple has positive correlation. This obstruction is verified on the nontrivial group `G = ZMod 5` (`c = ![1, 1, 3]`, `A = {0}`, `t = 0`) in `not_positiveLimitImpliesPositive_finite` and for the shift-injective variant in `not_positiveLimitImpliesPositive_convShifts_finite` (`DynamicalPositivity`). Under `[Infinite G]`, collision loci have zero upper Banach density along each Følner average, giving the sharp shift-injective extraction `exists_dynamicalCorr_pos_of_iteratedFolnerLimit_pos` (`DynamicalPositivity`).
- **Lemma 3.8 (`BohrNhoodsGeneralDiffs.tex:436`, `arXiv:2108.01302v1`)**: The proof invokes ergodicity of `(X, μ, T)` at `BohrNhoodsGeneralDiffs.tex:453` to apply Lemma 3.1 to `(b - a) G`, while the statement omits ergodicity; without it the conclusion fails even for bounded functions (`WeakMixingCounterexamples.exists_nonErgodic_bounded_rothReduce_ne_zero`). In addition, `BohrNhoodsGeneralDiffs.tex:437` writes `a, b ∈ G` for `a, b ∈ ℤ`, and pointwise products of general `L²` functions need not lie in `L²` (`WeakMixingCounterexamples.exists_ergodic_unbounded_rothReduce_not_memLp_two`). Assuming ergodicity, `a, b ∈ ℤ`, and `L^∞` boundedness yields `tendsto_folnerAverage_mul_wm_zero_of_ergodic` (`WeakMixing`).
- **Lemmas 3.5(ii) and 3.7 (`BohrNhoodsGeneralDiffs.tex:400, 420`, `arXiv:2108.01302v1`)**: Pointwise products of arbitrary `L²(μ)` functions lie in `L¹(μ)` rather than `L²(μ)`, as witnessed by `WeakMixingCounterexamples.exists_mem_weakMixing_not_memLp_two_mul` and `WeakMixingCounterexamples.exists_ap_wm_not_memLp_two_mul` (`WeakMixingCounterexamples`). Assuming pointwise `L²`-integrability or `L^∞` boundedness (matching the `[0, 1]`-valued functions in the paper's application) yields `tendstoInDensity_norm_actionInvariantProjection_mul`, `tendstoInDensity_norm_actionInvariantProjection_mul_of_memLp_top_left`, `tendsto_folnerAverage_ap_mul_wm_zero`, and `tendsto_folnerAverage_ap_mul_wm_zero_of_memLp_top` (`WeakMixing`).
- **Theorem 3.9 (`BohrNhoodsGeneralDiffs.tex:481`, `arXiv:2108.01302v1`)**: Because equivalence modulo `μ`-null sets is closed under symmetric difference with arbitrary `μ`-null sets, the literal biconditional in the first sentence requires `μ`-null-completeness of the invariant sub-`σ`-algebra (`not_exists_factor_iff_of_incomplete_sigmaAlgebra`, `FactorAlgebra`, using scoped instances in `FactorCounterexamples`). As clarified by the second sentence of Theorem 3.9, the sub-`σ`-algebras coincide modulo `μ`-null sets (`exists_factor_ae_eq_subSigmaAlgebra`), and the literal biconditional holds whenever the sub-`σ`-algebra is `μ`-null-complete (`exists_factor_measurableSet_iff_of_nullComplete`, `exists_factor_measurableSet_iff_of_measure_eq_zero`, `FactorAlgebra`).
- **Minor typographical clarifications (`BohrNhoodsGeneralDiffs.tex`, `arXiv:2108.01302v1`)**: Line 284 writes `Φ_n` for `F_n`; line 363 writes `(1 / μ(B_i)) 1_{B_i}` for `(1 / √(μ(B_i))) 1_{B_i}`; line 374 writes `1 / F_n` for `1 / |F_n|`; line 467 writes `lim_{N → ∞}` for `lim_{n → ∞}`; line 540 writes `T_{c_{d-1} g_{d-1}} f_d'` where line 542 uses `T_{-c_{d-1} g_{d-1}} f_d'`; and line 553 writes `+ c_{d-1} s_{d-1}` for `- c_{d-1} s_{d-1}`.

## Module Overview

- `Papers/arxiv_2108_01302.lean`: top-level export module importing all 18 leaf modules.
- `BohrNeighborhood.lean`: continuous characters, Bohr neighborhoods via `TopologicalAddGroup.ContainsBohrSet`, trigonometric polynomials, uniformly almost periodic functions, Remark 1.1, Lemma 1.7, quantitative `ℤ` Bohr scaling, generalized difference sets, permutation invariance, and odd-integer sharpness.
- `FolnerDensity.lean`: Følner sequences and upper Banach density via `AddCommGroup.IsFolnerSeq`, `AddCommGroup.folnerUpperDensity`, and `AddCommGroup.upperBanachDensity`, finite/infinite-index subgroup densities, and convergence to zero in density.
- `InvariantMean.lean`: translation-invariant means on `ℓ^∞(G)` via `lp.DiscreteMean` and `Semigroup.IsLeftInvariantMean`, weak* compactness and Krein–Milman existence of extreme invariant means attaining upper Banach density, and Scholium 4.4 of Björklund–Fish.
- `FactorAlgebra.lean`: Koopman unitary operators, invariant subspaces and projections, Lemma 3.1, Observation 3.4, factor maps, and Theorem 3.9 (with counterexample under `FactorCounterexamples` and repaired statements).
- `Correspondence.lean`: Lemma 2.1 (convolution indicators, Banach densities, literal distinctness counterexamples, and shift-injective repairs), Proposition 2.4, and Corollary 2.5.
- `MeanErgodic.lean`: Theorem 3.2, Corollary 3.3, eigenfunctions, almost-periodic and weak-mixing subspaces, and twisted Koopman actions.
- `WeakMixing.lean`: Lemma 3.5, Lemma 3.6, repaired Lemma 3.7, and repaired Lemma 3.8.
- `WeakMixingCounterexamples.lean`: four counterexamples in sub-namespace `WeakMixingCounterexamples` establishing sharpness of the hypotheses in Lemmas 3.5(ii), 3.7, and 3.8.
- `GroupRotation.lean`: compact abelian group harmonic analysis, Følner equidistribution, and bounded trigonometric polynomial approximation.
- `GroupRotationAvg.lean`: `L²` multiple ergodic averages for compact abelian group rotations.
- `HaarConvolution.lean`: real-valued rotation integral averages and Haar multilinear convolutions (uniform almost periodicity and positivity at `0`).
- `BergelsonRuzsaQuant.lean`: quantitative Roth/corners lower bound and Fourier Bohr extraction on monothetic compact abelian group rotations for Theorem 1.2.
- `KroneckerProjection.lean`: positivity, `[0, 1]`-preservation, and integral preservation of `almostPeriodicProjection`, point spectrum, and countable eigenvalue subgroups.
- `KroneckerFactor.lean`: compact dual Kronecker groups, finite-family and separable Kronecker factor theorems, and Halmos–von Neumann `L²` isomorphism.
- `IteratedFolnerStep.lean`: dynamical correlations, iterated Følner limits, and inductive reduction steps replacing factors by their almost-periodic projections.
- `DynamicalReduction.lean`: Theorem 2.2 (Kronecker-factor reduction of iterated Følner limits of dynamical correlations).
- `DynamicalPositivity.lean`: Remark 2.3 (finite-group counterexamples on `ZMod 5` and sharp `[Infinite G]` shift-injective positivity extraction).
- `MainTheorem.lean`: Lemma 1.8 (finite-group counterexample on `ZMod 5` and sharp `[Infinite G]` reduction), Theorem 1.3, Remark 1.5, Corollary 1.4, Remark 1.6(ii), Theorem 1.2, and intended-domain non-vacuity benchmarks (`benchmark_generalizedDiffSet_even_int`, `benchmark_strictSumset_finsupp_zmod3`).
