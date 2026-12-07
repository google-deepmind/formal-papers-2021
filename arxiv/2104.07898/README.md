# Minimum Cuts in Directed Graphs via $\sqrt{n}$ Max-Flows (`arXiv:2104.07898`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of **Ruoxu Cen, Jason Li, Danupon Nanongkai, Debmalya Panigrahi, and Thatchaphol Saranurak**, *"Minimum Cuts in Directed Graphs via $\sqrt{n}$ Max-Flows"* (`arXiv:2104.07898`).

Every compiled definition, lemma, algorithm, and theorem in `main.tex` — including the three cited external lemmas (bounded-degree expander construction, Young's multiplicative-weights packing bound, and exact Edmonds–Gabow arborescence-packing duality) — is formalized and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `namespace Papers.arxiv_2104_07898`, with zero `sorry`s and zero custom axioms.

## Source & Attribution

- **Title**: *Minimum Cuts in Directed Graphs via $\sqrt{n}$ Max-Flows*
- **Author(s)**: Ruoxu Cen, Jason Li, Danupon Nanongkai, Debmalya Panigrahi, Thatchaphol Saranurak
- **Copyright**: Copyright © 2021 Ruoxu Cen, Jason Li, Danupon Nanongkai, Debmalya Panigrahi, Thatchaphol Saranurak (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.07898 (`arXiv:2104.07898v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Library Reuse

This formalization builds directly on canonical carriers and theorems from `Mathlib`, `Cslib`, `CslibFrontier`, and `PaperLib`:

- **Weighted directed cuts (`Cslib.WeightedCut`)**: `cutWeight`, `IsNonTrivialCut`, `minCut`, `minCutBetween`, `exists_minCut_achiever`, `minCut_le_cutWeight`.
- **Directed arborescences (`Cslib.Algorithms.Lean.Arborescence`)**: `Digraph.IsOutArborescence`, `Digraph.IsBranching`, `edmondsOut`, `edmondsOut_spec` (Chu–Liu/Edmonds minimum spanning arborescence algorithm).
- **Maximum flows and residual graphs (`Cslib.Algorithms.Lean.MaxFlow`)**: `Network`, `Network.Flow`, `Network.Flow.ResReachable`, `Network.Flow.isMaxFlow_iff_not_exists_augmentingPath`, `Network.exists_maxFlow_eq_minCut`.
- **Finite probability distributions (`Cslib.Probability.PMF`)**: `PMF`, `uniformOfFintype`, `pi`, `pi_apply`, `pi_map_eval`, `PMF.toOuterMeasure_bind_apply`, `PMF.toOuterMeasure_map_apply`.
- **Explicit constant-degree expanders (`PaperLib.Combinatorics.SpectralGraph.GabberGalil`)**: Gabber–Galil 8-regular expander family on $\mathbb{Z}/m\mathbb{Z} \times \mathbb{Z}/m\mathbb{Z}$, lifted to arbitrary vertex counts $n$ with max degree $\le 9$ and expansion $\alpha_0 = 1/800$.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2104_07898.Defs` | Weighted cuts, `s`-mincuts, reversal reduction, `s`-arborescences, `k`-respecting cuts, polynomial weight bounds, and graph expansion |
| `Papers.arxiv_2104_07898.BalancedCut` | Section 2 random vertex sampling for balanced mincuts (`lemma_size_balanced`) |
| `Papers.arxiv_2104_07898.Expander` | Unconditional bounded-degree expander construction (`lemma_expander`) |
| `Papers.arxiv_2104_07898.Sparsification` | Section 3 Chernoff bounds, binomial edge sampling, and expander overlay (`lemma_sparsification`) |
| `Papers.arxiv_2104_07898.ArborescenceDuality` | Section 4 Young's packing framework (`lemma_packing`) and Lovász–Edmonds–Gabow duality (`lemma_gabow_duality`) |
| `Papers.arxiv_2104_07898.ArborescencePacking` | Section 4 MWU arborescence packing and 1-respecting sampling (`lemma_tree_packing`) |
| `Papers.arxiv_2104_07898.TreeMincut` | Section 5 centroid decomposition, integrated max-flow networks `G_i`, Algorithm `alg:tree`, and `theorem_tree_alg` |
| `Papers.arxiv_2104_07898.MainAlgorithm` | Sections 1–2 full Monte Carlo algorithm (`directedMinCutPMF`), `theorem_main_nonasymptotic`, `theorem_main_correct_whp`, `theorem_main_complexity`, and non-vacuity witnesses |
| `Papers.arxiv_2104_07898` | Thin re-export entrypoint importing all eight modules |

## Statement Mapping

Every compiled definition, lemma, theorem, and algorithm in `main.tex` maps 1:1 into `namespace Papers.arxiv_2104_07898`:

| Paper Item (`main.tex`) | Lean Declaration(s) | Module |
| :--- | :--- | :--- |
| Theorem `thm:main` (`main.tex:82-85, 147`) | `directedMinCutPMF`, `theorem_main_nonasymptotic`, `theorem_main_correct_whp`, `theorem_main_maxflow_calls`, `theorem_main_minarb_calls`, `theorem_main_complexity` | `MainAlgorithm` |
| Lemma `lem:size-balanced` (`main.tex:124-132`) | `balancedMinCutPMF`, `lemma_size_balanced`, `balancedMinCutCalls_time_le` | `BalancedCut` |
| Definition ($s$-mincut, `main.tex:135-137`) | `IsSCut`, `sMinCutValue`, `IsSMinCut`, `globalMinCut_eq_min_sMinCut_rev` | `Defs` |
| Definition ($s$-arborescence & $k$-respecting, `main.tex:141-144`) | `IsSArborescence`, `arborescenceCutEdges`, `KRespects`, `oneRespects_iff_card_eq_one` | `Defs` |
| Definition (Expander, `main.tex:158-160`) | `simpleGraphCut`, `IsExpander` | `Defs` |
| Lemma `lem:expander` (`main.tex:161-164`, Chuzhoy 2019 Thm 2.4) | `expanderAlpha`, `expanderGraph`, `lemma_expander` | `Expander` |
| Lemma `thm:sparsification` (`main.tex:168-200`) | `sparsifyParam`, `sparsifyTheta`, `sparsifyPMF`, `IsGoodSparsifier`, `lemma_sparsification` | `Sparsification` |
| Lemma `thm:tree-packing` (`main.tex:209-212, 263-279`) | `IsMinArbOracle`, `edmondsMinArbOracle`, `treePackingRounds`, `treePackingPMF`, `lemma_tree_packing` | `ArborescencePacking` |
| Definition (Packing problem, `main.tex:235-237`, Young 1995) | `IsPackingOracle`, `youngWeights`, `youngIterate`, `youngAvg` | `ArborescenceDuality` |
| Lemma `lem:packing` (`main.tex:252-255`, Young 1995 Cor. 6.3) | `lemma_packing` | `ArborescenceDuality` |
| Lemma (Arborescence duality, `main.tex:259-261`, Gabow 1995 Cor. 2.1) | `SArb`, `IsFractionalArbPacking`, `packingValue`, `edmonds_integral_arborescence_packing`, `lemma_gabow_duality` | `ArborescenceDuality` |
| Theorem `thm:tree-alg` (`main.tex:288-292, 368-387`) | `IsMaxFlowOracle`, `canonicalMaxFlowOracle`, `treeMinCutAlg`, `treeMinCutMaxFlowCalls`, `theorem_tree_alg` | `TreeMincut` |
| Algorithm `alg:tree` (`main.tex:304-335`) | `centroidLayerP`, `centroidLayerC`, `auxNetwork`, `residualCandidateCut`, `treeMinCutCandidates`, `treeMinCutAlg` | `TreeMincut` |
| Lemma `lem:tree-barS-inone` (`main.tex:355-358, 407-416`) | `lemma_tree_barS_inone` | `TreeMincut` |
| Lemma `lem:tree-fi` (`main.tex:360-364, 420-432`) | `auxNetwork_edgeCount_le`, `lemma_tree_fi` | `TreeMincut` |
| Lemma `lem:tree-barS-path` (`main.tex:391-402`) | `undirTree`, `isTree_undirTree`, `lemma_tree_barS_path` | `TreeMincut` |

## Formalization Notes

1. **Sparsification sampling rate in Lemma `thm:sparsification` (`main.tex:171` vs. `main.tex:180-181`, `arXiv:2104.07898`)**: The statement of Lemma `thm:sparsification` (`main.tex:171`) writes $p = \min\{\sqrt{n}/\lambda, 1\}$, whereas the construction and proof (`main.tex:180-181`) define $p = 1$ when $\tilde\lambda \le 2\sqrt{n}$ and $p = \sqrt{n}/\tilde\lambda$ when $\tilde\lambda > 2\sqrt{n}$ using the known estimate $\tilde\lambda \in [\lambda, 2\lambda]$. When $\tilde\lambda = 2\lambda$ and $\lambda > \sqrt{n}$, the proof's parameter $p_{\text{proof}} = \sqrt{n}/\tilde\lambda$ equals $\frac{1}{2} p_{\text{stmt}}$, so for any $\epsilon < 1/2$ the expected cut value $p_{\text{proof}} \lambda$ is strictly below $(1-\epsilon) p_{\text{stmt}} \lambda$. This discrepancy is witnessed unconditionally by `Papers.arxiv_2104_07898.sparsification_param_discrepancy_witness`. Our formalization (`sparsifyParam`, `lemma_sparsification`) implements the constructive proof's parameter $p$ (which gives $p\lambda \in [\sqrt{n}/2, 2\sqrt{n}]$ whenever $\tilde\lambda > 2\sqrt{n}$), and all downstream proofs (`lemma_tree_packing`, `theorem_main_correct_whp`) go through without modification.
2. **Sampling distribution in the proof of Lemma `thm:tree-packing` (`main.tex:270-275`, `arXiv:2104.07898`)**: In `main.tex:272, 275`, the proof refers to sampling an arborescence from the distribution specified by $\bar x / \bar\gamma$. Because $\bar x \in P$ is already normalized to sum to $1$ (`main.tex:240, 250`), $\bar x$ itself (the uniform empirical distribution over the $T$ MWU iterates) is the probability distribution, while $\bar x / \bar\gamma$ is the scaled fractional packing of total value $1/\bar\gamma \ge \lambda_H/(1+\epsilon)$. Sampling uniformly from the $T$ iterates (`treePackingPMF`) satisfies the exact expectation and Markov bounds used in `main.tex:273-275`.
3. **Black-box oracle parameterization (`main.tex:79, 118, 212, 291`)**: Matching Section 2's black-box max-flow design (`main.tex:118`), `balancedMinCutPMF`, `treePackingPMF`, `treeMinCutAlg`, and `directedMinCutPMF` accept arbitrary oracles satisfying `IsSTMinCutSolver`, `IsMinArbOracle`, and `IsMaxFlowOracle`, with unconditional verified realizations `maxFlowSTMinCutSolver`, `edmondsMinArbOracle`, and `canonicalMaxFlowOracle`. Running times are proved explicitly in terms of oracle call counts and black-box `MF(m, n)` (`balancedMinCutCalls_time_le`, `theorem_main_maxflow_calls`, `theorem_main_minarb_calls`, `theorem_main_complexity`), including the specialization $MF(m, n) = \tilde O(m + n^{3/2}) \implies \tilde O(m\sqrt{n} + n^2)$.
4. **Zero-mincut handling**: For completeness on general nonnegative integer weights (`main.tex:112-113`), `directedMinCutPMF` includes a deterministic $O(m)$ forward/backward reachability check (`zeroCutCandidate`) that certifies `minCut w = 0` with zero max-flow calls before invoking the positive-mincut balanced and unbalanced branches.

## Non-Vacuity Witnesses

Two unconditional joint-hypothesis witness theorems in `Papers.arxiv_2104_07898.MainAlgorithm` confirm that all hypotheses are jointly inhabited on non-degenerate asymmetric digraphs using the canonical verified oracles:

- `Papers.arxiv_2104_07898.nonvacuity_concrete_digraph`: concrete 4-vertex asymmetric digraph `witnessGraph` ($\lambda = 2$, unique mincut $\{0,1,2\}$, reverse cut $\{3\}$ of weight $7 \neq 2$, spanning arborescence `witnessArb`), jointly instantiating `theorem_tree_alg`, `lemma_size_balanced`, `lemma_sparsification`, `lemma_gabow_duality`, and `theorem_main_nonasymptotic`.
- `Papers.arxiv_2104_07898.nonvacuity_asymptotic_whp`: unit-weight directed cycle family `cycleGraph n` ($\lambda = 1$), proving existence of a concrete $n \ge 2$ jointly satisfying the unbalanced hypothesis of `lemma_tree_packing` and the asymptotic threshold of `theorem_main_correct_whp` ($c = 1$).
