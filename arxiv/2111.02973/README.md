# An Equidistribution Involving Invisible Inversions (`arXiv:2111.02973v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Michael Coopman and Martin Rubey, *An equidistribution involving invisible
inversions* (`arXiv:2111.02973v1`), proved in `namespace Papers.arxiv_2111_02973` under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *An equidistribution involving invisible inversions*
- **Author(s)**: Michael Coopman, Martin Rubey
- **Copyright**: Copyright © 2021 Michael Coopman, Martin Rubey (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.02973 (`arXiv:2111.02973v1`); arXiv math.CO (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, intermediate lemmas, propositions, both explicit bijective constructions, the
refined five-statistic main theorem, the generating-function equidistribution identity, and the
involution-preimage / inverse fundamental transformation characterization from Sections 1–4 of
`arXiv:2111.02973v1` are formalized on `Equiv.Perm (Fin n)` under standard Lean axioms, with zero
external megatheorem axioms or unproved hypotheses. Zero-based indexing on `Fin n` replaces the
1-based indexing on $[n] = \{1, \dots, n\}$ in the paper via the order isomorphism between `Fin n`
and $\{1, \dots, n\}$.

## Module Guide

| Module | Paper Section(s) | Key Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2111_02973/ListRuns.lean` | Sections 1–2 | Maximal contiguous decreasing (`splitDescRuns`) and increasing (`splitAscRuns`) runs on lists over a linear order, reversal duality, and `runSortList` sorting ascending runs by minimal element. |
| `Papers/arxiv_2111_02973/PartialCycles.lean` | Section 4 | Finite partial permutations `PartialPerm n`, forward iteration `applyPow`, iterated preimages `iterPreimage` ($f^*$), self-closing and path-merging extensions, and the general cycle-maximum characterization `permOrbit_le_iff_of_selfClosePred`. |
| `Papers/arxiv_2111_02973/Statistics.lean` | Sections 1–2 | Weak deficiencies (`IsWeakDeficiencyAt`, `weakDeficiencySet`, `weakDeficiencyValues`), invisible inversions (`invisibleInversions`, `invisibleInversionCount`, `invisibleInversionBottoms`), vincular `13-2` (`vincular132`, `vincular132Count`, `vincular132Bottoms`), global ascents (`globalAscents`), left-to-right maximum values (`leftToRightMaxValues`), and cycle maxima (`cycleMaxima`). |
| `Papers/arxiv_2111_02973/Runs.lean` | Sections 1–4 | Permutation runs (`descRuns`, `ascRuns`), `runsort`, run sets (`descRunSet`, `runTopSet`, `runBottomSet`), run lookup (`descRunOf`, `runBottomOf`, `runTopOf`, `runPair`), unique bracketing descents, `remainingDescRuns`, and left-neighbor reconstruction (`descRuns_eq_of_same_left_neighbor`). |
| `Papers/arxiv_2111_02973/DescentViews.lean` | Sections 1, 3, 4 | Descent views $31\mstar 2(\pi)$ (`descentViews`, `descentViewCount`, `descentViewBottoms`), multiplicity formulas and rank bounds for `dvCount`, reversal/runsort duality `descentViewBottoms_eq_vincular132Bottoms_runsort_reverse`, and left-to-right maxima in `remainingDescRuns`. |
| `Papers/arxiv_2111_02973/Exceedances.lean` | Section 3 | Iterative construction and uniqueness of the exceedance partial bijection $\chi_e(\pi)$ (`chiE`, `chiE_dom`, `chiE_img`, `lt_of_toFun_chiE_eq_some`, `inversionBottoms_chiE`, `chiE_unique`, ``). |
| `Papers/arxiv_2111_02973/ExceedanceProperties.lean` | Section 3 | Run-set reconstruction `chiE_eq_iff_descRunSet_eq` (``), invisible-inversion-bottom multiset preservation `invisibleInversionBottoms_eq_of_agrees_chiE` (``), and global-ascent preservation `globalAscents_eq_of_agrees_chiE` (``). |
| `Papers/arxiv_2111_02973/VariantOne.lean` | Section 4, 4.1 | First-variant weak-deficiency bijection $\chi_1$ via $\tau = \sigma^* \circ \rho$ (`tauStep`, `findTauImage`, `chi1`), `` (`tauStep_eq_or_le_of_chi1Chain`), well-definedness (`chi1Chain_findTauImage_spec`, `chi1Chain_step_spec`), cycle maxima (`cycleMaxima_chi1`), and bijectivity (`chi1_injective`, `chi1_bijective`, ``). |
| `Papers/arxiv_2111_02973/VariantTwo.lean` | Section 4, 4.2 | Second-variant weak-deficiency bijection $\chi_2$ via order-index selection in $S \setminus \{\sigma^*(t)\}$ (`chi2StepVal`, `chi2`), well-definedness (`chi2Step_wellDefined`), cycle maxima (`cycleMaxima_chi2`), and bijectivity (`chi2_injective`, `chi2_bijective`, ``). |
| `Papers/arxiv_2111_02973/Equidistribution.lean` | Section 1 | Bundled bijections `chi1Equiv` and `chi2Equiv`, main five-statistic theorems `chi1Equiv_main_theorem`, `chi2Equiv_main_theorem`, and `exists_bijection_invisibleInversions` (``), composite bijections `vincularRunsortToInvisible1` / `vincularRunsortToInvisible2`, generating-function equidistribution `sum_pow_invisibleInversionCount_eq_sum_pow_vincular132Count_runsort`, and involution preimage / inverse fundamental transformation theorems (`IsShortIncreasingTopRuns`, `chi1_mul_self_eq_one_iff`, `chi2_mul_self_eq_one_iff`, `chi1_eq_chi2_of_isShortIncreasingTopRuns`, `chi1_apply_of_isShortIncreasingTopRuns`, `chi2_apply_of_isShortIncreasingTopRuns`). |
| `Papers/arxiv_2111_02973.lean` | All | Top-level umbrella module re-exporting all formalization modules. |
