# Urns & Tubes

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Bart Jacobs, *Urns & Tubes* (`arXiv:2110.02155v2`).

## Formalization Notes

The following four statement discrepancies in Bart Jacobs, *Urns & Tubes* (`arXiv:2110.02155v2`,
`urns-tubes_issue_4_4.tex`) were encountered during formalization and are recorded below alongside
their Lean counterexamples and amended statements.

1. **Section 3.1, Equation (3) (Pascal's rule)**
   - **Source statement**: Prints Pascal's rule as
     $$\binom{n}{m} + \binom{n}{m+1} = \binom{n+1}{m}$$
     with lower index $m$ on the right-hand side instead of $m + 1$.
   - **Counterexample & amended statement**: `Papers.arxiv_2110_02155.pascal_rule_errata_counterexample`
     (`MultinomialDraws.lean`) verifies at $(n, m) = (3, 1)$ that
     $\binom{3}{1} + \binom{3}{2} = 6 \ne 4 = \binom{4}{1}$, paired with the standard identity
     $\binom{n}{m} + \binom{n}{m+1} = \binom{n+1}{m+1}$.

2. **Section 7, Definition 4 item (1) and Section 7.2, Display (17)**
   - **Source statement**: States that for a finite set $X$ with $|X| \ge 2$, a nonzero tube
     multiset $\tau \in \mathcal{M}_*(X)$, and an arbitrary distribution $\omega \in \mathcal{D}(X)$,
     the negative multinomial weights $\mathsl{nmn}(\omega, \tau)(k)$ form a probability
     distribution on $\mathbb{N}$ (arguing in Section 7.2 that infinite non-halting transitions
     are impossible). Unlike Section 7.2's negative Pólya model (Display (19)), which explicitly
     restricts to $\mathrm{supp}(\tau) \subseteq \mathrm{supp}(\upsilon)$, no support condition is
     placed on $\omega$. When $\omega(x) = 0$ for some $x \in \mathrm{supp}(\tau)$, colour $x$ has
     probability zero on every draw, so $\mathsl{nmn}(\omega, \tau)(k) = 0$ for all $k \in \mathbb{N}$
     and the total mass is $0$.
   - **Counterexample & amended statement**: `Papers.arxiv_2110_02155.negMultinomial_eq_zero_of_not_supp`
     and `Papers.arxiv_2110_02155.negMultinomial_zero_of_not_supp` (`NegativeMMO.lean`) verify on
     $X = \mathrm{Fin}\ 2$ ($|X| = 2$), $\tau = 1|0\rangle + 1|1\rangle \ne 0$, and
     $\omega = 1|0\rangle \in \mathcal{D}(X)$ that every weight vanishes and the total sum is $0$.
     `Papers.arxiv_2110_02155.hasSum_negMultinomial`, `sum_negMultinomial_eq_one`, and
     `negMultinomialPMF` prove normalization to $1$ under the necessary and sufficient support
     inclusion `(τ.support : Set X) ⊆ ω.support`.

3. **Section 8, Proposition 13**
   - **Source statement**: States that for any $k_1, \dots, k_\ell \in \mathbb{N}$,
     $K \le \sum_i k_i$, and any $r \in [0, 1]$, conditioning the parallel binomial product
     $\omega = \bigotimes_i \mathsl{bn}[k_i](r)$ on $\mathsl{sum}_K$ yields the multivariate
     hypergeometric distribution (cancelling $r^K (1-r)^{(\sum_i k_i) - K}$ in the proof), whereas
     Section 8 defines $\omega|_p$ only when the validity $\omega \models p$ is nonzero.
     At $r = 0$ (when $0 < K$) and $r = 1$ (when $K < \sum_i k_i$), the validity
     $\omega \models \mathsl{sum}_K = \mathsl{bn}[\sum_i k_i](r)(K)$ vanishes.
   - **Counterexample & amended statement**:
     `Papers.arxiv_2110_02155.prodFinPMF_binomialPMF_validity_zero_endpoints`
     (`BinomialConditioning.lean`) verifies on $\ell = 2$, $k = (1, 1)$, and $K = 1 \le 2$ that
     $\omega \models \mathsl{sum}_1 = 0$ at both $r = 0$ and $r = 1$. The validity identity
     `validity_prodFinPMF_binomialPMF` is proved unconditionally for all $r \in [0, 1]$,
     `validity_prodFinPMF_binomialPMF_ne_zero_iff` characterizes non-vanishing exactly, and
     `condPred_prodFinPMF_binomialPMF_apply` / `condPred_prodFinPMF_binomialPMF_map_ofFinTuple`
     prove the conditioned distribution identity for $0 < r < 1$ (as well as
     `condPred_prodFinPMF_binomialPMF_apply_of_ne_zero` whenever validity is nonzero).

4. **Section 8, Proposition 14**
   - **Source statement**: States that for $k_1, \dots, k_\ell \in \mathbb{N}$ (forming a non-empty
     urn $\sum_i k_i |i\rangle$ per Section 4.3), $K \ge \sum_i k_i$, and arbitrary
     $r \in [0, 1]$, conditioning the parallel negative binomial product
     $\bigotimes_i \mathsl{nbn}[k_i](r)$ on $\mathsl{sum}_K$ yields the multivariate Pólya
     distribution $\mathsl{pl}[K - \sum_i k_i](\sum_i k_i |i\rangle)$. At $r = 0$ with $k_i > 0$,
     every negative binomial weight $\bibinom{k_i}{n} r^{k_i} (1-r)^n$ vanishes so
     $\mathsl{nbn}[k_i](0)$ has total mass $0$; and at $r = 1$ with $K > \sum_i k_i$, the validity
     $\omega \models \mathsl{sum}_K$ equals $0$.
   - **Counterexamples & amended statement**:
     `Papers.arxiv_2110_02155.negBinomialWeight_zero_eq_zero` (`MultinomialDraws.lean`) and
     `Papers.arxiv_2110_02155.prodFinPMF_negBinomialPMF_validity_zero_at_one`
     (`BinomialConditioning.lean`, on $\ell = 2$, $k = (1, 1)$, $K = 3 \ge 2$ at $r = 1$) witness
     vanishing at the two endpoints $r \in \{0, 1\}$. `validity_prodFinPMF_negBinomialPMF` holds for
     all $0 < r \le 1$, `validity_prodFinPMF_negBinomialPMF_ne_zero_iff` characterizes non-zero
     validity, and `condPred_prodFinPMF_negBinomialPMF_apply_add` /
     `condPred_prodFinPMF_negBinomialPMF_map_tsub` establish the conditioning identity for
     $0 < r < 1$ (under Section 4.3's standing non-empty urn condition `ofFinTuple k ≠ 0`).

## Source & Attribution

- **Title**: *Urns & Tubes*
- **Author(s)**: Bart Jacobs
- **Copyright**: Copyright © 2021 Bart Jacobs (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.02155 (`arXiv:2110.02155v2`); DOI: https://doi.org/10.32408/compositionality-4-4; *Compositionality*, Volume 4 (2022) (December 28, 2022) `compositionality:13518`
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from the source paper. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every formalizable definition, worked numerical example, Figure 1 benchmark, intermediate lemma,
proposition, theorem, and corollary in Sections 2–9 of `arXiv:2110.02155v2` (Sections 1 and 10 are
introductory and concluding prose) is formalized inside `namespace Papers.arxiv_2110_02155` and
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external
axiom pillars or unproved conditional hypotheses. The three external bar-chart plot graphics
included in Section 7, Example 4 (`negmulnom.png`, `neghypgeom.png`, and `negpolya.png`, which
carry no closed-form formulas beyond Equation `(15)`) are visual illustrations outside formalization
scope; Equation `(15)` itself is verified in `negative_dst_example_five`.

- **Canonical carriers**:
  - Finite multisets $\mathcal{M}(X)$ over an arbitrary colour type $X$ are represented by Mathlib's
    finitely supported functions `X →₀ ℕ`, with size `Finsupp.degree`, multinomial coefficient
    `Finsupp.multinomial`, and multichoose coefficient `Nat.multichoose`.
  - Discrete probability distributions $\mathcal{D}(X)$ and $\mathcal{D}_\infty(\mathbb{N})$ are
    represented by Mathlib's `PMF`, with `binomialPMF` bridged directly to
    `ProbabilityTheory.binomial` (`toMeasure_binomialPMF_eq_binomial` and
    `binomialPMF_eq_toPMF_binomial`).
- **Statement discrepancies**: Four minor statement discrepancies in `arXiv:2110.02155v2` — a
  typographical lower index in the displayed Pascal rule of Section 3.1, an omitted support
  inclusion $\mathrm{supp}(\tau) \subseteq \mathrm{supp}(\omega)$ for negative multinomial
  normalization in Section 7, and the boundary cases $r \in \{0, 1\}$ in the parallel binomial and
  negative binomial conditioning propositions of Section 8 — are documented with Lean
  counterexamples and sharp hypotheses in `## Formalization Notes`.

## Section-to-Module Mapping

| Paper Section | Module | Main Declarations |
|:--- |:--- |:--- |
| Section 3.1 (Multisets, factorials, multinomials, orders, Vandermonde & Pólya counting) | `MultisetDraws.lean` | `multisetFactorial`, `drawsSupp`, `drawsOfSize`, `acc`, `accFiber`, `card_accFiber`, `sum_drawsSupp_multinomial_mul_prod`, `DrawsLe`, `drawsLeFinset`, `FullyBelow`, `unitMultiset`, `multisetChoose`, `sum_drawsLeFinset_multisetChoose`, `multisetMultichoose`, `sum_drawsSupp_multisetMultichoose` |
| Sections 3.2 & 5 (`Flrn`, product distributions, MMO iteration) | `ProductAndMMO.lean` | `flrnPMF`, `prodPMFPair`, `iidPMF`, `prodFinPMF`, `mmoIter`, `mmoIter_succ_inl`, `mmoIter_succ_inr`, `mmoIter_add`, `mmoIter_succ_inr_eq_sum_range` |
| Sections 3.1, 4.1 & 8 (Pascal rule check, `accPrefix`, multinomial, binomial & negative binomial) | `MultinomialDraws.lean` | `pascal_rule_errata_counterexample`, `accPrefix`, `multinomialPMF`, `multinomialPMF_example_three`, `binaryPMF`, `binomialPMF`, `toMeasure_binomialPMF_eq_binomial`, `binomialPMF_eq_toPMF_binomial`, `negBinomialPMF`, `negBinomialWeight_zero_eq_zero` |
| Sections 4.2 & 4.3 (Hypergeometric & Pólya draw distributions) | `DrawDistributions.lean` | `hypergeometricPMF`, `hypergeometricPMF_apply_eq_sum_accFiber`, `hypergeometricPMF_example_four_six`, `polyaPMF`, `polyaPMF_apply_eq_sum_accFiber`, `polyaPMF_example_four_six` |
| Section 8 (Hypergeometric & Pólya via conditioning parallel binomials) | `BinomialConditioning.lean` | `pmfValidity`, `pmfCondPred`, `finEquivFun`, `ofFinTuple`, `sumPred`, `validity_prodFinPMF_binomialPMF`, `condPred_prodFinPMF_binomialPMF_map_ofFinTuple`, `validity_prodFinPMF_negBinomialPMF`, `condPred_prodFinPMF_negBinomialPMF_map_tsub` |
| Sections 2, 5 & 5.1 (First-full probabilities, Figure 1, Problem of Points) | `FirstFullDefs.lean` | `firstFullDraws`, `mnffProb`, `hgffProb`, `plffProb`, `firstFull_example_mulnom`, `firstFull_example_hypgeom`, `firstFull_example_polya`, `firstFullDstFig_tau1_benchmarks`, `firstFullDstFig_tau2_benchmarks`, `problem_of_points_one_two` |
| Section 6 (First-full MMOs & probability normalization) | `FirstFull.lean` | `TubeConfig`, `mnMMO`, `mnMMOIter_inl_multinomial`, `mnMMOIter_inr`, `sum_mnffProb_eq_one`, `mnffPMF`, `mnMMO_example_iterates`, `HgUrnTubes`, `hgMMO`, `hgMMOIter_inl_multiset`, `hgMMOIter_inr`, `sum_hgffProb_eq_one`, `hgffPMF`, `hgMMO_example_iterates`, `PlUrnTubes`, `plMMO`, `plMMOIter_inl_multiset`, `plMMOIter_inr`, `sum_plffProb_eq_one`, `plffPMF`, `plMMO_example_iterates` |
| Sections 7 & 7.1 (Negative draw distributions, benchmarks & single-tube reductions) | `NegativeDraws.lean` | `negDraws`, `negMultinomial`, `negHypergeometric`, `negPolya`, `committee_selection_example`, `negative_dst_example_five`, `singleTube_negMultinomial`, `singleTube_negHypergeometric`, `singleTube_negPolya` |
| Section 7.2 (Negative MMOs & convergence to distributions) | `NegativeMMO.lean` | `NegMnState`, `negMnMMO`, `negMnMMOIter_inr`, `negMnMMOIter_inl_tendsto_zero`, `hasSum_negMultinomial`, `negMultinomialPMF`, `NegHgState`, `negHgMMO`, `negHgMMOIter_inr`, `sum_negHypergeometric_eq_one`, `negHypergeometricPMF`, `NegPlState`, `negPlMMO`, `negPlMMOIter_inr`, `negPlMMOIter_inl_tendsto_zero`, `hasSum_negPolya`, `negPolyaPMF` |
| Section 9 (Bivariate number-theoretic corollaries) | `BivariateCorollaries.lean` | `bivariate_firstFull_multinomial`, `bivariate_firstFull_hypergeometric`, `bivariate_firstFull_polya`, `hasSum_bivariate_negative_multinomial`, `bivariate_negative_multinomial`, `bivariate_negative_hypergeometric`, `bivariate_negative_polya`, `bivariate_corollaries_benchmarks` |
