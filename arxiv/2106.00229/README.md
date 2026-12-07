# Formalization of arXiv:2106.00229 — *Infinitesimals via Cauchy sequences: Refining the classical equivalence*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Paper**: Emanuele Bottazzi and Mikhail G. Katz, *Infinitesimals via Cauchy sequences: Refining the classical equivalence*, De Gruyter *Open Mathematics* **19** (2021), 477–483 ([arXiv:2106.00229](https://arxiv.org/abs/2106.00229), DOI `10.1515/math-2021-0048`)
- **Source**: `main.tex` (`arXiv:2106.00229v1`)
- **Root umbrella**: `Papers/arxiv_2106_00229.lean` (`Papers.arxiv_2106_00229`)
- **`PaperLib` foundations reused**:
  - `PaperLib.Order.Filter.BoundedUltralimit` (`Ultrafilter.IsFree`, bounded family ultralimits)
  - `PaperLib.Order.Filter.RapidUltrafilter` (`Ultrafilter.IsPPoint`, `Ultrafilter.IsQPoint`, `Ultrafilter.IsSelective`, Rudin's Continuum Hypothesis existence, ZFC non-P-point ultrafilter existence)
  - `PaperLib.ModelTheory.Saturation.SIntegrability` and `TopologicalMonad` (`Ultrafilter.starSet`, `Ultrafilter.monadSet`, `Ultrafilter.nearstandard`, `Ultrafilter.st`)
  - `PaperLib.SetTheory.BanachBiorthogonalConsistency.MartinsAxiom` (`Cardinal.ContinuumHypothesis`)
- **Verification**: `0` errors, `0` warnings, `0` `sorry`s, standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). In ZFC the existence of P-point ultrafilters on $\mathbb{N}$ is independent (Shelah; Rudin under $\mathrm{CH}$): all P-point and selective characterizations in Section 3 are proved unconditionally in ZFC for arbitrary ultrafilters `U : Ultrafilter ℕ`, complemented by both unconditional ZFC non-P-point witnesses (`Papers.arxiv_2106_00229.exists_isFree_and_not_isPPoint_and_not_surjective_toFiniteHyperreal`) and explicit `Cardinal.ContinuumHypothesis`-conditional positive P-point witnesses (`Papers.arxiv_2106_00229.exists_isPPoint_of_continuumHypothesis`, `Papers.arxiv_2106_00229.exists_ppoint_hyperreal_decomposition_of_continuumHypothesis`).

## Source & Attribution

- **Title**: *Infinitesimals via Cauchy sequences: Refining the classical equivalence*
- **Author(s)**: Emanuele Bottazzi, Mikhail G. Katz
- **Copyright**: Copyright © 2021 Emanuele Bottazzi, Mikhail G. Katz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.00229 (`arXiv:2106.00229v1`); DOI: https://doi.org/10.1515/math-2021-0048; arXiv math.LO (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** `Cardinal.ContinuumHypothesis` (`PaperLib.SetTheory.BanachBiorthogonalConsistency.MartinsAxiom`) passed explicitly as a `Prop` hypothesis in `Papers.arxiv_2106_00229.exists_isPPoint_of_continuumHypothesis`, `Papers.arxiv_2106_00229.exists_isSelective_of_continuumHypothesis`, and `Papers.arxiv_2106_00229.exists_ppoint_hyperreal_decomposition_of_continuumHypothesis`.

## Mathematical Overview & Highlights

1. **Section 1 — Peano's 1910 Ring of *Fini* (`PeanoFine.lean`)**:
   - Models Peano's collection $Pe = \{\mathrm{fine}(f) : \mathbb{N} \to \mathbb{R}\}$ (`\eqref{e11c}`) directly on Mathlib's filter-germ commutative ring `Filter.Germ (Filter.atTop : Filter ℕ) ℝ` (`PeanoFini`, `peanoFine`), verifying agreement with equivalence modulo the Fréchet cofinite filter (`peanoFine_eq_iff_cofinite`, Footnote 1).
   - Formalizes Peano's eventual strict inequality `PeanoStrictLt` ($\forall^\infty n,\; f(n) < g(n)$) and induced partial order `PeanoLe`, proves strictness over the pointwise `≤ᶠ[atTop]` order (`exists_lt_and_not_peanoStrictLt`) and non-totality (`exists_incomparable_peanoFini`), embeds $\mathbb{R}$ as constant germs (`peanoOfRealOrderRingHom`), exhibits the infinite element $f(n) = n$ (`peanoStrictLt_const_peanoNatCast`) and positive infinitesimal $g(n) = n^{-1}$ (`peanoStrictLt_zero_peanoInvNat`, `peanoStrictLt_peanoInvNat_const`), proves failure of the Archimedean property (`not_archimedean_peanoFini`), and constructs explicit zero divisors (`exists_zero_divisors_peanoFini`, `not_isDomain_peanoFini`).
2. **Section 2 — Ultrafilter-Refined Cauchy Quotient $D_U$, Shadow Epimorphism, and Infinitesimal Ideal (`Defs.lean`, `CauchyQuotient.lean`, `InfinitesimalIdeal.lean`)**:
   - Constructs the subring $C \subseteq \mathbb{R}^{\mathbb{N}}$ of real Cauchy sequences (`realCauchySubring`), the classical limit homomorphism `cauchyLimRingHom : realCauchySubring →+* ℝ` (with classical quotient `realCauchyQuotKerEquivReal : C / \ker(\lim) ≃+* ℝ`), the ultrafilter congruence `cauchyUltrafilterRingCon U` (`\eqref{e11b}`: $u \sim_U v \iff \{i \in \mathbb{N} : u_i = v_i\} \in U$), and the linearly ordered integral domain `CauchyUltrafilterQuot U` ($D_U = C / \!\sim_U$).
   - Proves that $\mathrm{fine}(u) = \mathrm{fine}(v) \implies u \sim_U v$ holds if and only if $U$ is free (`cauchyQuotMk_eq_of_peanoFine_eq`, `forall_peanoFine_eq_imp_cauchyQuotMk_eq_iff_isFree`), constructs the injective ordered-ring monomorphism `toFiniteHyperreal U : CauchyUltrafilterQuot U →+*o ArchimedeanClass.FiniteElement (Filter.Germ (U : Filter ℕ) ℝ)`, and establishes that the classical limit descends to $D_U$ if and only if $U$ is free (`forall_cauchyUltrafilter_lim_eq_iff_isFree`).
   - Defines the shadow epimorphism `shadowRingHom U hU : CauchyUltrafilterQuot U →+* ℝ` (`\eqref{e11}`), proves the factorization $\mathbf{sh} \circ \pi_U = \lim$ (`shadowRingHom_comp_cauchyQuotMk`), compatibility with both `ArchimedeanClass.stdPart` and `Ultrafilter.st`, maximality of the infinitesimal ideal $I_U = \ker(\mathbf{sh})$ generated by null sequences (`mem_infinitesimalIdeal_iff_exists_null_seq`, `isMaximal_infinitesimalIdeal`), quotient isomorphism $D_U / I_U \simeq+* \mathbb{R}$ (`cauchyQuotModInfinitesimalEquivReal`), and positive infinitesimal witness $((i + 1)^{-1})$ (`invSuccRealCauchy`).
3. **Section 3 & Section 4 — P-Points, Theorem 3.2, Corollary 3.3, Cleave's Hypothesis, and Selective Ultrafilters (`PPointIsomorphism.lean`, `HyperrealDecomposition.lean`)**:
   - Proves `isPPoint_iff_partition`, identifying `Ultrafilter.IsPPoint` from `PaperLib` with Definition 3.1's countable-partition criterion, and bridges `Cardinal.ContinuumHypothesis` to Rudin's existence of selective and P-point ultrafilters (`exists_isSelective_of_continuumHypothesis`, `exists_isPPoint_of_continuumHypothesis`).
   - Proves Theorem 3.2 (``) in both unconditional binder-free form (`isPPoint_iff_exists_ringEquiv_finiteHyperreal_stdPart`, valid for every `U : Ultrafilter ℕ`) and shadow-intertwining form (`isPPoint_iff_exists_ringEquiv_finiteHyperreal_shadow`), alongside a valuation-ring obstruction (`valuationRing_cauchyUltrafilterQuot_iff_isPPoint`) showing that when a free ultrafilter $U$ is not a P-point, $D_U$ is not even abstractly ring-isomorphic to the valuation ring of finite hyperreals, nor is `toFiniteHyperreal U` surjective (`not_surjective_toFiniteHyperreal_of_not_isPPoint`, `exists_isFree_and_not_isPPoint_and_not_surjective_toFiniteHyperreal`).
   - Synthesizes a 7-way `List.TFAE` (`isPPoint_tfae`) uniting `U.IsPPoint`, Definition 3.1's countable-partition condition, Choquet's bounded-sequence Cauchy-restriction property, surjectivity of `toFiniteHyperreal U`, shadow-preserving isomorphism, `ValuationRing (CauchyUltrafilterQuot U)`, and Cutland et al.'s Cleave-hypothesis characterization (`isPPoint_iff_cleave_hypothesis`), plus Benci–Di Nasso's selective-ultrafilter characterizations via monotone restrictions and strictly decreasing null sequences (`isSelective_iff_forall_isBounded_exists_monotoneOn_or_antitoneOn`, `isSelective_iff_forall_pos_infinitesimal_exists_strictAnti_tendsto_zero`).
   - Proves Corollary 3.3 (`disjoint_embeddedCauchySubring_invNonzeroInfinitesimals`, `embeddedCauchySubring_union_invNonzeroInfinitesimals_of_isPPoint`), its sharp converse (`embeddedCauchySubring_union_invNonzeroInfinitesimals_eq_univ_iff`), and the representation of elements of $I_U^{-1}$ by sequences tending to infinity (`exists_tendsto_abs_atTop_of_mem_invNonzeroInfinitesimals`, `archimedeanClassMk_neg_of_tendsto_abs_atTop`).
4. **Section 3 — Infinitesimal Calculus on $[0, 1]$ (`InfinitesimalDifferentiation.lean`, `InfinitesimalIntegration.lean`, `HyperrealDecomposition.lean`)**:
   - Formalizes continuous function extension $f^*$ on $[0, 1]^*$ via Cauchy sequences (`compContinuousOnUnitCauchy`, `toGermRingHom_cauchyQuotMk_compContinuousOnUnitCauchy`, `shadowRingHom_cauchyQuotMk_compContinuousOnUnitCauchy`), derivatives at $x \in [0, 1]$ as shadows of nonzero infinitesimal difference quotients (`stdPart_hyperrealDiffQuotient_eq_of_hasDerivWithinAt`, `stdPart_hyperrealDiffQuotient_eq_derivWithin`, `shadowRingHom_cauchyQuotMk_cauchyDiffQuotientSeq`), and definite integrals $\int_0^1 f(x)\,dx$ as shadows of hyperfinite Riemann sums $\sum_{i=1}^\mu f^*(i/\mu)\,\mu^{-1}$ for infinite hypernaturals $\mu$ (`stdPart_hyperfiniteRightRiemannSum_eq_intervalIntegral`, `shadowRingHom_cauchyQuotMk_cauchyRightRiemannSumSeq`), verified jointly on $f(t) = t^2$ over `Filter.hyperfilter ℕ` (`hyperfilter_sq_unitIcc_calculus_witness`).

## Source-to-Lean Correspondence

| Paper Item (`main.tex`) | Lean Module(s) | Key Declarations (`Papers.arxiv_2106_00229.*`) |
| :--- | :--- | :--- |
| Sec. 1, Eq. `\eqref{e11c}`, Footnote 1, Peano's *fini* ring, strict order, infinite & infinitesimal elements, non-Archimedeanity, zero divisors (lines 124, 134–160) | `PeanoFine.lean` | `PeanoFini`, `peanoFine`, `peanoFine_eq_iff`, `peanoFine_eq_iff_cofinite`, `PeanoStrictLt`, `PeanoLe`, `peanoOfRealOrderRingHom`, `peanoNatCast`, `peanoInvNat`, `peanoStrictLt_const_peanoNatCast`, `peanoStrictLt_zero_peanoInvNat`, `peanoStrictLt_peanoInvNat_const`, `not_archimedean_peanoFini`, `exists_zero_divisors_peanoFini`, `not_isDomain_peanoFini` |
| Sec. 2, Classical Cauchy subring $C \subseteq \mathbb{R}^{\mathbb{N}}$ & limit homomorphism $C \to \mathbb{R}$ (lines 178–193, 257–258) | `Defs.lean`, `CauchyQuotient.lean` | `realCauchySubring`, `mem_realCauchySubring_iff_exists_tendsto`, `cauchyLimRingHom`, `cauchyLimRingHom_eq_iff_tendsto_sub_zero`, `realCauchyQuotKerEquivReal` |
| Sec. 2, Eq. `\eqref{e11b}`, Peano *fine* refinement, ordered integral domain $D_U = C / \!\sim_U$, monomorphism $D_U \to \mathbb{R}^{\mathbb{N}} / U$ (lines 183–185, 194–212, 297–299) | `Defs.lean`, `CauchyQuotient.lean` | `cauchyUltrafilterRingCon`, `CauchyUltrafilterQuot`, `cauchyQuotMk`, `cauchyQuotMk_eq_of_peanoFine_eq`, `toGermOrderRingHom`, `toFiniteHyperreal` |
| Sec. 2, Eq. `\eqref{e11}`, shadow epimorphism $\mathbf{sh} : D_U \to \mathbb{R}$, factorization $C \to D_U \to \mathbb{R}$, null sequences & infinitesimal ideal $I_U$ (lines 186–189, 212–219, 301) | `CauchyQuotient.lean`, `InfinitesimalIdeal.lean` | `forall_cauchyUltrafilter_lim_eq_iff_isFree`, `shadowOrderRingHom`, `shadowRingHom`, `shadowRingHom_comp_cauchyQuotMk`, `shadowRingHom_surjective`, `stdPart_toGermRingHom_eq_shadowRingHom`, `infinitesimalIdeal`, `mem_infinitesimalIdeal_iff_exists_null_seq`, `isMaximal_infinitesimalIdeal`, `cauchyQuotModInfinitesimalEquivReal` |
| Sec. 3, Def. 3.1 & Rudin $\mathrm{CH}$ existence of P-points (lines 233–251) | `PPointIsomorphism.lean` | `Ultrafilter.IsPPoint` (`PaperLib`), `isPPoint_iff_partition`, `exists_isPPoint_of_continuumHypothesis`, `exists_isSelective_of_continuumHypothesis` |
| Sec. 3, Thm. 3.2 (``) & non-P-point failure of surjectivity (lines 261–299) | `PPointIsomorphism.lean` | `isPPoint_iff_exists_ringEquiv_finiteHyperreal_stdPart`, `isPPoint_iff_exists_ringEquiv_finiteHyperreal_shadow`, `cauchyQuotOrderRingIsoFiniteHyperreal`, `isPPoint_iff_forall_isBounded_exists_cauchySeq_restrict`, `valuationRing_cauchyUltrafilterQuot_iff_isPPoint`, `not_surjective_toFiniteHyperreal_of_not_isPPoint`, `exists_isFree_and_not_isPPoint_and_not_surjective_toFiniteHyperreal`, `isPPoint_tfae` |
| Sec. 3, Cor. 3.3 ($D_U \sqcup I_U^{-1} = \mathbb{R}^{\mathbb{N}} / U$) & representation of $I_U^{-1}$ by sequences tending to infinity (lines 301–310, 343–346) | `HyperrealDecomposition.lean` | `embeddedCauchySubring`, `invNonzeroInfinitesimals`, `disjoint_embeddedCauchySubring_invNonzeroInfinitesimals`, `embeddedCauchySubring_union_invNonzeroInfinitesimals_of_isPPoint`, `embeddedCauchySubring_union_invNonzeroInfinitesimals_eq_univ_iff`, `exists_tendsto_abs_atTop_of_mem_invNonzeroInfinitesimals`, `archimedeanClassMk_neg_of_tendsto_abs_atTop` |
| Sec. 3, Continuous extension $f^*$ on $[0, 1]^*$, derivative shadow, and hyperfinite Riemann-sum integral shadow (lines 313–327) | `InfinitesimalDifferentiation.lean`, `InfinitesimalIntegration.lean`, `HyperrealDecomposition.lean` | `exists_mem_realCauchySubring_mem_Icc_of_mem_starSet`, `compContinuousOnUnitCauchy`, `toGermRingHom_cauchyQuotMk_compContinuousOnUnitCauchy`, `stdPart_hyperrealDiffQuotient_eq_of_hasDerivWithinAt`, `shadowRingHom_cauchyQuotMk_cauchyDiffQuotientSeq`, `stdPart_hyperfiniteRightRiemannSum_eq_intervalIntegral`, `shadowRingHom_cauchyQuotMk_cauchyRightRiemannSumSeq`, `hyperfilter_sq_unitIcc_calculus_witness` |
| Sec. 3, Cleave's hypothesis (Cutland et al.) & Benci–Di Nasso selective ultrafilter characterizations (lines 293–294, 329–336) | `PPointIsomorphism.lean`, `HyperrealDecomposition.lean` | `isPPoint_iff_cleave_hypothesis`, `isSelective_iff_forall_isBounded_exists_monotoneOn_or_antitoneOn`, `isSelective_iff_forall_pos_infinitesimal_exists_strictAnti_tendsto_zero`, `exists_ppoint_hyperreal_decomposition_of_continuumHypothesis` |

## Formalization Notes

None.

## Module Breakdown

| Module | Lines |
| :--- | ---: |
| `Papers/arxiv_2106_00229/Defs.lean` | 245 |
| `Papers/arxiv_2106_00229/PeanoFine.lean` | 574 |
| `Papers/arxiv_2106_00229/CauchyQuotient.lean` | 556 |
| `Papers/arxiv_2106_00229/InfinitesimalIdeal.lean` | 347 |
| `Papers/arxiv_2106_00229/PPointIsomorphism.lean` | 588 |
| `Papers/arxiv_2106_00229/HyperrealDecomposition.lean` | 700 |
| `Papers/arxiv_2106_00229/InfinitesimalDifferentiation.lean` | 572 |
| `Papers/arxiv_2106_00229/InfinitesimalIntegration.lean` | 572 |
| `Papers/arxiv_2106_00229.lean` | 125 |
| **Total (`Papers/arxiv-2106.00229*`)** | **4,279** |
