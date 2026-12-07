# Tight Multiple Twins in Permutations (`arXiv:2105.02591v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Andrzej Dudek, Jarosław Grytczuk, and Andrzej Ruciński,
*Tight multiple twins in permutations* (`arXiv:2105.02591v1`).

## Source & Attribution

- **Title**: *Tight multiple twins in permutations*
- **Author(s)**: Andrzej Dudek, Jarosław Grytczuk, Andrzej Ruciński
- **Copyright**: Copyright © 2021 Andrzej Dudek, Jarosław Grytczuk, Andrzej Ruciński (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.02591 (`arXiv:2105.02591v1`); arXiv math.CO (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and this `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled definitions, lemmas, propositions, and theorems from Sections 1–6 of the preprint
(`main.tex`, `arXiv:2105.02591v1`, lines 1–1070 up to
`\end{document}`) are formalized and proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s. Permutations of $[n] = \{1, \dots, n\}$ are
represented canonically as `Equiv.Perm (Fin n)` with order-rank standardization (`standardize`),
and $o(1)$ / asymptotically almost sure (`a.a.s.`) statements are formalized via `Filter.Tendsto`
along `Filter.atTop` under `Equiv.Perm.uniformMeasure (Fin n)`. Section 7 (``) poses four
open problems (Problems 6.1–6.4) without proofs.

## Module Overview

- [`Papers/arxiv_2105_02591.lean`](Papers/arxiv_2105_02591/): Top-level root module re-exporting all
  sections of the formalization.
- [`Papers/arxiv_2105_02591/Defs.lean`](Papers/arxiv_2105_02591/Defs.lean): Order-similarity (`Similar`), canonical rank
  standardization (`standardize`), block embeddings (`IsBlockEmb`, `shiftEmb`), $r$-twin predicates
  (`HasRTwins`, `HasBlockRTwins`, `HasTightRTwins`, `HasBlockTightRTwins`), extremal parameters
  ($bt^{(r)}(\pi)$, $bt^{(r)}(n)$, $tt^{(r)}(\pi)$, $tt^{(r)}(n)$, $btt^{(r)}(\pi)$, $btt^{(r)}(n)$,
  $f(r, k)$, $r_{bt}^{(k)}(\pi)$, $r_{tt}^{(k)}(\pi)$, $r_{bt}^{(k)}(n)$, $r_{tt}^{(k)}(n)$), and
  asymptotically almost sure convergence (`Aas`) under `Equiv.Perm.uniformMeasure (Fin n)`.
- [`Papers/arxiv_2105_02591/TwinEvent.lean`](Papers/arxiv_2105_02591/TwinEvent.lean): Fixed-position twin events
  (`DisjointKFamily`, `twinEvent`) and exact combinatorial fiber-counting identities
  (`card_ordered_partitions`, `card_fiber_similar_prefix`).
- [`Papers/arxiv_2105_02591/TwinIndependence.lean`](Papers/arxiv_2105_02591/TwinIndependence.lean): Single-occurrence twin
  probability $\mathbb{P}(\mathcal{E}(A_1, \dots, A_r)) = (k!)^{-(r-1)}$ (`prob_twinEvent_eq`,
  Eq. `(2.1)`) and conditional/mutual independence bounds (`prob_twinEvent_inter_le_of_le`,
  `prob_twinEvent_inter_eq`, `twinEvent_indepSet_iInter`, Lemma `2.1`).
- [`Papers/arxiv_2105_02591/BlockTwins.lean`](Papers/arxiv_2105_02591/BlockTwins.lean): Worst-case block $r$-twin asymptotics
  $bt^{(r)}(n) = (1 + o(1)) \log n / \log \log n$ via the pigeonhole principle and the symmetric
  Lovász Local Lemma (`bt_ge_of_pigeonhole`, `bt_lt_of_lll`, `bt_asymptotic`, Theorem `3.2`).
- [`Papers/arxiv_2105_02591/TightTwinsUpper.lean`](Papers/arxiv_2105_02591/TightTwinsUpper.lean): Constant upper bound
  $tt^{(r)}(n) \le 15 r$ for all $n \ge 1$ and $r \ge 3$ via the asymmetric Lovász Local Lemma
  (`tt_le_fifteen_mul`, Theorem `4.2`).
- [`Papers/arxiv_2105_02591/TightTwinsAltBlock.lean`](Papers/arxiv_2105_02591/TightTwinsAltBlock.lean): Alternating
  reversed-block constructions proving $f(2, k) = \infty$ and $f(r, k) = \infty$ for all $r \ge 2$
  and $k \ge 3$ (`tightTwinThreshold_two_eq_top`, Proposition `4.3`;
  `tightTwinThreshold_eq_top`, Proposition `4.4`).
- [`Papers/arxiv_2105_02591/TightTwinsConstructions.lean`](Papers/arxiv_2105_02591/TightTwinsConstructions.lean): Symmetric
  diminishing-block construction proving $f(r, 2) \ge r(r + 5) - 12$ for $r \ge 3$
  (`le_tightTwinThreshold_two`, Proposition `4.5`), together with exact small thresholds
  $f(2, 2) = 6$ (`tightTwinThreshold_two_two`) and $f(3, 2) \ge 12$
  (`twelve_le_tightTwinThreshold_three_two`).
- [`Papers/arxiv_2105_02591/BlockTwinsRandom.lean`](Papers/arxiv_2105_02591/BlockTwinsRandom.lean): First- and second-moment
  asymptotics $bt^{(r)}(\Pi_n) = \left(\frac{r}{r - 1} + o(1)\right) \frac{\log n}{\log \log n}$
  a.a.s. (`btPerm_aas`, Theorem `5.1`).
- [`Papers/arxiv_2105_02591/RandomTwins.lean`](Papers/arxiv_2105_02591/RandomTwins.lean): Asymptotics of longest tight and
  block-tight $r$-twins in random permutations
  $tt^{(r)}(\Pi_n) = \left(\frac{1}{r - 1} + o(1)\right) \frac{\log n}{\log \log n} =
  btt^{(r)}(\Pi_n)$ a.a.s. (`ttPerm_aas`, `bttPerm_aas`, `ttPerm_and_bttPerm_aas`, Theorem `5.2`).
- [`Papers/arxiv_2105_02591/ThirdPointOfViewBounds.lean`](Papers/arxiv_2105_02591/ThirdPointOfViewBounds.lean): Deterministic
  multiplicity bounds $r_{bt}^{(k)}(n) \ge \lfloor (n / k - 1) / k! \rfloor + 1$
  (`le_minMaxBlockTwinMult`) and $r_{bt}^{(2)}(n) = \lfloor (n + 2) / 4 \rfloor$
  (`minMaxBlockTwinMult_two`), plus oriented tight twins (`HasOrientedTightRTwins`) and reversal
  symmetry (`hasOrientedTightRTwins_patDesc_iff`).
- [`Papers/arxiv_2105_02591/ThirdPointOfViewGrid.lean`](Papers/arxiv_2105_02591/ThirdPointOfViewGrid.lean): $6 \times 6$
  grid cell decomposition, corner matchings, and finite grid Hall expansion bounds.
- [`Papers/arxiv_2105_02591/ThirdPointOfViewMatching.lean`](Papers/arxiv_2105_02591/ThirdPointOfViewMatching.lean):
  Deterministic middle-band partition and global ascending Hall matching assembly
  (`exists_ascent_matching_of_good`).
- [`Papers/arxiv_2105_02591/ThirdPointOfView.lean`](Papers/arxiv_2105_02591/ThirdPointOfView.lean): Hypergeometric grid
  concentration and proof that a.a.s. $r_{tt}^{(2)}(\Pi_{2r}) = r$ with both $(0, 1)$- and
  $(1, 0)$-oriented tight $r$-twins (`hasTightRTwins_two_both_orientations_aas`,
  `maxTightTwinMult_two_even_aas`, Theorem `6.1`).

## Theorem Correspondence

| Paper Reference | Main Lean Declaration(s) |
| :--- | :--- |
| Eq. `(2.1)` (`\eqref{1|k!}`) | `Papers.arxiv_2105_02591.prob_twinEvent_eq` |
| Lemma `2.1` (``) | `Papers.arxiv_2105_02591.prob_twinEvent_inter_le_of_le`, `prob_twinEvent_inter_eq`, `twinEvent_indepSet_iInter` |
| Theorem `3.2` (``) | `Papers.arxiv_2105_02591.bt_asymptotic`, `bt_ge_of_pigeonhole`, `bt_lt_of_lll` |
| Theorem `4.2` (``) | `Papers.arxiv_2105_02591.tt_le_fifteen_mul` |
| Proposition `4.3` (``) | `Papers.arxiv_2105_02591.tightTwinThreshold_two_eq_top` |
| Proposition `4.4` (``) | `Papers.arxiv_2105_02591.tightTwinThreshold_eq_top` |
| Proposition `4.5` (``) | `Papers.arxiv_2105_02591.le_tightTwinThreshold_two` |
| Small values $f(2,2) = 6$, $f(3,2) \ge 12$ | `Papers.arxiv_2105_02591.tightTwinThreshold_two_two`, `twelve_le_tightTwinThreshold_three_two` |
| Theorem `5.1` (``) | `Papers.arxiv_2105_02591.btPerm_aas` |
| Theorem `5.2` (``) | `Papers.arxiv_2105_02591.ttPerm_aas`, `bttPerm_aas`, `ttPerm_and_bttPerm_aas` |
| Section 6 bounds on $r_{bt}^{(k)}(n), r_{bt}^{(2)}(n)$ | `Papers.arxiv_2105_02591.le_minMaxBlockTwinMult`, `minMaxBlockTwinMult_two` |
| Theorem `6.1` (``) | `Papers.arxiv_2105_02591.maxTightTwinMult_two_even_aas`, `hasTightRTwins_two_both_orientations_aas` |

## Formalization Notes

None.
