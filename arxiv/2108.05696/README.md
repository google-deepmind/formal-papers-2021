# Correlation Clustering with Asymmetric Classification Errors

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Jafar Jafarov, Sanchit Kalhan, Konstantin Makarychev, and
Yury Makarychev, *Correlation Clustering with Asymmetric Classification Errors* (`arXiv:2108.05696`).

All definitions, claims, lemmas, and theorems live in `namespace Papers.arxiv_2108_05696` and are
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
with zero `sorry`s and zero extra axioms.

## Source & Attribution

- **Title**: *Correlation Clustering with Asymmetric Classification Errors*
- **Author(s)**: Jafar Jafarov, Sanchit Kalhan, Konstantin Makarychev, Yury Makarychev
- **Copyright**: Copyright © 2021 Jafar Jafarov, Sanchit Kalhan, Konstantin Makarychev, Yury Makarychev (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.05696 (`arXiv:2108.05696v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

- **Covered mathematics**: Every compiled definition, algorithm, claim, lemma, and theorem in
  `main.tex` is formalized in Lean 4:
  - Section 1 (`main.tex:237-284`): asymmetric correlation clustering on complete and complete
    bipartite graphs, Theorems `thm:main`, `thm:mainBipartite`, `thm:intGap`, `thm:intGapBipartite`,
    and the remark on necessity of the positive-weight upper bound (`main.tex:245`).
  - Section 1.1 (`sec:LML`, `main.tex:293-372`): noisy-classifier ground truth log-likelihood
    equivalence with weighted MinDisagree and asymmetric weight-ordering inequalities.
  - Section 2 (`main.tex:382-461`): Algorithms 1–2 (exact Lebesgue-uniform threshold rounding
    in at most `|V|` rounds) and the metric LP relaxation (`fig:LP`, compactness/attainment,
    polynomial LP dimensions, and relaxation bound `LP* ≤ OPT`).
  - Section 3 & Appendix A (`main.tex:463-1042`, `1254-1305`): Theorem `thm:L4`, Lemma
    `lem:wr-geq-0`, Claims 1–6, both regimes `α ≤ 0.169` and `α ≥ 0.169`, and Theorem `thm:main`.
  - Section 5 (`main.tex:1116-1198`): complete bipartite rounding threshold and Theorem
    `thm:mainBipartite`.
  - Section 6 (`main.tex:1200-1249`): Lemma `lemma:gap-computation` (generalized to any
    `(D, h)`-edge expander, including `3`-regular expanders), unconditional existence of
    bounded-degree general and bipartite expanders via `CslibFrontier`, Theorems `thm:intGap` and
    `thm:intGapBipartite`, and the disjoint-copies vertex-scaling construction (`main.tex:1240`).
- **Scope notes**:
  - Section 4 (`sec:optimal`, `main.tex:1043-1114`) presents numerical LP experiments (Table 1 and
    Figure 3) comparing `A_thm` against numerically optimized threshold functions `f_opt` from
    external data files; it contains no formal theorem statements and is not formalized.
  - Theorems `thm:main` and `thm:mainBipartite` formalize the polynomial LP size (`lpNumVars`,
    `lpNumConstraints`), the exact real-valued Lebesgue-uniform rounding distribution (`algPMF`,
    terminating in at most `|V|` rounds via `algClustersPMFOn_length_le`), and the exact expected
    approximation ratios `3 + 2 log(1 / α)` and `5 + 2 log(1 / α)`; Turing-machine bit-complexity
    of solving the LP and approximating `exp` to finite precision is treated as standard background.
  - In Section 6, the paper instantiates Lemma `lemma:gap-computation` on `3`-regular (bipartite)
    expanders; we formalize Lemma `lemma:gap-computation` for arbitrary `(D, h)`-edge expanders
    (explicitly covering `D = 3`, witnessed concretely by `witness_three_regular_expander`) and
    prove Theorems `thm:intGap` and `thm:intGapBipartite` unconditionally using the finite-graph
    permutation expander construction from `CslibFrontier.Foundations.Combinatorics.Expander.Random`
    (max degree `≤ 60` general, `≤ 61` bipartite).

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2108_05696` | Root export umbrella importing all submodules. |
| `Papers.arxiv_2108_05696.Defs` | `CCInstance`, `IsAsymmetric`, `IsAsymmetricBipartite`, `clusteringCost`, `optCost`, `IsFeasibleLP`, `lpCost`, `lpOpt`, and Section 1.1 `logLikelihood`. |
| `Papers.arxiv_2108_05696.Algorithm` | Exact pivot-and-threshold rounding (`radiusPMF`, `oneStepPMF`, `algPMF`, `expectedAlgCost`) and Theorem `thm:L4` (`theorem_L4`). |
| `Papers.arxiv_2108_05696.Analysis` | `thresholdFn`, `edgeSlack`, Claims 1–6, Lemma `lem:wr-geq-0` (`lemma_wr_geq_zero`), and Theorem `thm:main` (`theorem_main`, `theorem_main_opt`). |
| `Papers.arxiv_2108_05696.Bipartite` | `bipartiteThresholdFn`, triangle-slack inequality (`lemma_bipartite_wr_geq_zero`), and Theorem `thm:mainBipartite` (`theorem_main_bipartite`, `theorem_main_bipartite_opt`). |
| `Papers.arxiv_2108_05696.Expanders` | `IsEdgeExpander`, `exists_simple_expander`, `exists_bipartite_expander`, `distLP`, LP upper bounds, and OPT lower bounds. |
| `Papers.arxiv_2108_05696.IntegralityGap` | Lemma `lemma:gap-computation`, Theorems `thm:intGap` & `thm:intGapBipartite`, `disjointCopies`, and `unbounded_gap_without_pos_upper_bound`. |
| `Papers.arxiv_2108_05696.Witnesses` | Non-degenerate joint non-vacuity witnesses on concrete finite instances. |

## Result Mapping

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2108_05696.*`) |
| :--- | :--- |
| Definition (`main.tex:237-243`) | `CCInstance.IsAsymmetric` |
| Bipartite model (`main.tex:254-255`) | `CCInstance.IsAsymmetricBipartite` |
| Unbounded gap without positive upper bound (`main.tex:245`) | `unbounded_gap_without_pos_upper_bound` |
| Theorem `thm:main` (`main.tex:249-252`) | `theorem_main`, `theorem_main_opt` |
| Theorem `thm:mainBipartite` (`main.tex:256-259`) | `theorem_main_bipartite`, `theorem_main_bipartite_opt` |
| Theorem `thm:intGap` (`main.tex:267-271`) | `theorem_int_gap` |
| Theorem `thm:intGapBipartite` (`main.tex:280-284`) | `theorem_int_gap_bipartite` |
| Section 1.1 Ground Truth Model (`sec:LML`, `main.tex:293-372`) | `CCInstance.logLikelihood_eq_const_sub_clusteringCost`, `posWeight_gt_negWeight_of_lt_half`, `negWeight_gt_posWeight_of_lt_half` |
| Algorithm 1 & 2 (`alg:ApprAlg`, `alg:alg-one-step`, `main.tex:392-411`, `481-494`) | `oneStepPMF`, `algPMF`, `algClustersPMFOn_length_le`, `expectedAlgCost` |
| Section 2.1 LP Relaxation (`fig:LP`, `main.tex:424-461`) | `IsFeasibleLP`, `CCInstance.lpCost`, `CCInstance.lpOpt`, `CCInstance.exists_optimal_lp`, `CCInstance.lpOpt_le_optCost` |
| Theorem `thm:L4` (`main.tex:527-531`, Appendix A `main.tex:1255-1305`) | `theorem_L4` |
| Lemma `lem:wr-geq-0` (`main.tex:626-630`) | `lemma_wr_geq_zero` |
| Claim `cl:what_t_i_looks_like` (`main.tex:633-641`) | `claim_what_t_i_looks_like` |
| Claim `cl:negative_pays` (`main.tex:667-669`) | `claim_negative_pays` |
| Claim `positive_is_enough` (`main.tex:685-687`) | `claim_positive_is_enough`, `weight_mul_slack_pos_le_neg` |
| Claim `cl:positive_pays` (`main.tex:705-707`) | `claim_positive_pays` |
| Claim `cl:all_pay` (`main.tex:722-724`) | `claim_all_pay` |
| Claim `refined_x_2`, `refined_x_3` (`main.tex:797-803`) | `claim_refined_small_alpha` |
| Lemma `lemma:gap-computation` (`main.tex:1209-1212`, `1244-1248`) | `lemma_gap_computation`, `lemma_gap_computation_bipartite` |
| Disjoint copies scaling remark (`main.tex:1240`) | `disjointCopies_optCost`, `disjointCopies_lpOpt`, `disjointCopies_preserves_gap` |

## Upstream Reuse

This formalization directly reuses declarations from `Mathlib` and `CslibFrontier` / `Cslib`:

- `Cslib.SetPartition.instFiniteSetoid` (`CslibFrontier.Foundations.Combinatorics.SetPartition.Basic`)
- `Fintype.sum_sum_ite_eq_two_nsmul_sum_sym2` (`CslibFrontier.Foundations.Algebra.BigOperators.Sym`)
- `Cslib.Probability.PMF.uniformOfFinset` (`Cslib.Probability.PMF`)
- `Cslib.Probability.PMF.bind_apply_toReal` (`CslibFrontier.Probability.PMF`)
- `Cslib.exists_perms_card_le_mul_card_filter_notMem` (`CslibFrontier.Foundations.Combinatorics.Expander.Random`)
- `SimpleGraph.card_edist_le_le` (`CslibFrontier.Foundations.Combinatorics.SimpleGraph.Metric`)
