# On Two-Pass Streaming Algorithms for Maximum Bipartite Matching (`arXiv:2107.07841`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 (`v4.36.0`) formalization of Christian Konrad and Kheeran K. Naidu, *On Two-Pass Streaming Algorithms for Maximum Bipartite Matching* (`arXiv:2107.07841`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external `megatheorem` axioms.

## Source & Attribution

- **Title**: *On Two-Pass Streaming Algorithms for Maximum Bipartite Matching*
- **Author(s)**: Christian Konrad, Kheeran K. Naidu
- **Copyright**: Copyright © 2021 Christian Konrad, Kheeran K. Naidu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.07841 (`arXiv:2107.07841v2`); arXiv:2107.07841
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

The paper studies two-pass streaming algorithms for Maximum Bipartite Matching in the natural class of **greedy-first** algorithms—algorithms that compute a maximal matching via `Greedy` in the first pass and augment it in the second pass:

1. **Lower Bound (Section 3, Theorem 1 / `thm:lb`)**: Any (possibly randomized) two-pass streaming algorithm that solely runs `Greedy` in the first pass and achieves approximation ratio $2/3 + \varepsilon$ (for any $\varepsilon > 0$) with constant error probability $\eta < 1$ requires $n^{1 + \Omega(1/\log \log n)}$ bits of space. The proof augments the Goel–Kapralov–Khanna Ruzsa-Szemerédi graph construction with disjoint paired induced matchings (`thm:RSgraphdense+perfect`), reduces the augmented one-way communication problem $\lambda^+$ (`thm:CC_lower`) to Goel–Kapralov–Khanna's problem $\lambda$ (`thm:goel-hardness`), and transfers the communication bound to randomized two-pass greedy-first streaming algorithms via Yao's averaging principle.
2. **Upper Bound (Section 4.1, Theorem 2 / `thm:ub`)**: A parameterized two-pass meta-algorithm (`alg:MainAlgo`) computes `Greedy` in pass 1, subsamples $M' \subseteq M$ independently with probability $p \in (0, 1]$, runs `Greedy_d` on the two induced subgraphs $G_L, G_R$ in pass 2, and augments $M$ along a maximum vertex-disjoint collection of 3-augmenting paths. With high probability it achieves approximation ratio `twoPassApproxRatio d p`, which attains its unique global maximum $2 - \sqrt{2} \approx 0.585786$ at $(d = 1, p = \sqrt{2} - 1)$ and $(d = 2, p = 2(\sqrt{2} - 1))$, and recovers Esfandiari et al.'s deterministic $1/2 + 1/12$ guarantee at $(d = 3, p = 1)$.
3. **Optimality of the Analysis (Section 4.2, Theorem `thm:opt_analysis`)**: On the hard input instance and stream of Figure `fig:hard-instance`, simultaneous Hoeffding interval concentration (`claim:opt`) and exact deterministic characterizations of the semi-matchings $S_L$ and $S_R$ prove that the Theorem 2 analysis is tight up to $o(1)$ whenever $p \le d(\sqrt{2} - 1)$.

## Source-to-Lean Correspondence

All declarations live inside `namespace Papers.arxiv_2107_07841` and are exported through `Papers/arxiv_2107_07841.lean`.

| Source item (`main.tex`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Algorithm 1 (`alg:greedy`, L151–164) | `greedyStep`, `greedyMatching`, `isMatching_greedyMatching`, `isMaximalMatching_greedyMatching`, `greedyMatching_prefix_maximal` | `Defs.lean` |
| Algorithm 2 (`alg:greedyd`, L167–178) | `greedySemiStep`, `greedySemiMatching`, `isSemiMatching_greedySemiMatching`, `greedySemiMatching_maximal` | `Defs.lean` |
| Theorem 1 (`thm:lb`, L192–194, L412–414) | `two_pass_greedy_streaming_lower_bound`, `yao_averaging_exists` | `LowerBound.lean` |
| Theorem 2 (`thm:ub`, L202–207, L535–548; `eqn:392`, `fig:meta_alg`) | `twoPassApproxRatio`, `two_pass_meta_algorithm_guarantee`, `twoPassApproxRatio_le_two_sub_sqrt_two`, `twoPassApproxRatio_eq_max_iff`, `twoPassApproxRatio_esfandiari` | `AlgorithmAnalysis.lean` |
| Lemma `lem:walds_eq` (L249–252) | `walds_inequality`, `walds_inequality_of_condExp`, `walds_inequality_pmf` | `Probability.lean` |
| Definition `defn:RS_graph` (L265–267) | `BipartiteGraph.IsInducedMatching`, `BipartiteGraph.IsRuzsaSzemerediGraph` | `Defs.lean` |
| Figure `fig:lambda` (L270–286) | `LambdaSetup`, `LambdaSetup.edgesE1`, `LambdaSetup.edgesE2`, `LambdaSetup.graph`, `LambdaSetup.dist`, `LambdaSetup.matchingNumber_ge` | `GoelLowerBound.lean` |
| Theorem `thm:goel-hardness` (L291–295) | `goel_one_way_quantitative`, `msg_bits_ge_of_quantitative`, `goel_one_way_lower_bound` | `GoelLowerBound.lean` |
| Lemma `lem:inducedproof` & `eq:vec_strip_separate` (L353–362) | `rs_blue_red_sep`, `no_edge_M_induced_by_M'`, `rs_cross_no_induced` | `RuzsaSzemeredi.lean` |
| Theorem `thm:RSgraphdense+perfect` (L370–374) | `exists_small_intersection_family`, `exists_rs_graph_exact_unit_frac`, `exists_ruzsaSzemeredi_near_perfect_matchings` | `RuzsaSzemerediPacking.lean`, `RuzsaSzemeredi.lean` |
| Figure `fig:lambda+` (L377–391) | `LambdaPlusSetup`, `LambdaPlusSetup.fixedP`, `LambdaPlusSetup.graphPlus`, `LambdaPlusSetup.isMaximalMatching_fixedP` | `LowerBound.lean` |
| Theorem `thm:CC_lower` (L393–408) | `exists_bob_matching_ge`, `LambdaPlusSetup.reduceProtocol`, `LambdaPlusSetup.reduceProtocol_approximates`, `exists_lambdaPlus_family`, `two_pass_cc_lower_bound` | `LowerBound.lean` |
| Algorithm 3 (`alg:MainAlgo`, L422–438) | `mainAlgoGL`, `mainAlgoGR`, `mainAlgoSL`, `mainAlgoSR`, `ThreeAugPath`, `mainAlgoCandidatePaths`, `mainAlgoMaxDisjointCount`, `mainAlgoAugment`, `mainAlgoAugment_isMatching_and_card` | `Defs.lean` |
| Lemma `lem:main_expec` (L448–477) | `expected_greedySemiMatching_ge` | `SemiMatchingAnalysis.lean` |
| Lemma `lem:main_highp` (L481–484) | `selfBounding_lower_tail`, `greedySemiMatching_self_bounding`, `greedySemiMatching_high_prob_scale`, `greedySemiMatching_high_prob` | `Probability.lean`, `SemiMatchingAnalysis.lean` |
| Lemma `lem:main_algo_guarantee` (`eq:sum_musubG`, `eqn:p`, `eqn:q`, L488–534) | `matchingNumber_GL_add_GR_ge`, `card_candidatePaths_ge`, `card_maxDisjointAugPaths_ge`, `main_algo_aug_paths_guarantee` | `AlgorithmAnalysis.lean` |
| Figure `fig:hard-instance` (L554–573) | `HardVert`, `hardInstanceM`, `hardInstanceEL`, `hardInstanceER`, `hardInstanceGraph`, `hardInstanceStream`, `isEdgeStream_hardInstance`, `greedyMatching_hardInstance`, `matchingNumber_hardInstance` | `HardInstance.lean` |
| Claim `claim:opt` (L594–602) | `hardIntervalCount`, `hard_instance_interval_concentration` | `HardInstance.lean` |
| Theorem `thm:opt_analysis` (L583–626) | `opt_analysis_upper_bound`, `opt_analysis_asymptotic_tight` | `Optimality.lean` |
| Lemma `lem:Azuma-Hoeffding` (L643–647) | `azuma_hoeffding` | `Probability.lean` |

## Module Structure

- `Papers/arxiv_2107_07841.lean`: Root barrel exporting all submodules.
- `Papers/arxiv_2107_07841/Defs.lean`: Bipartite graphs, matchings, König's vertex cover theorem, semi-matchings, Ruzsa-Szemerédi graphs, Algorithms 1–3, Bernoulli subsampling, one-way communication protocols, and two-pass greedy-first streaming models.
- `Papers/arxiv_2107_07841/Probability.lean`: Wald's inequality (general measure-theoretic, conditional-expectation, and finite-`PMF` forms), Azuma–Hoeffding's inequality, and the Boucheron–Lugosi–Massart lower-tail concentration inequality for `(1, 0)`-self-bounding functions on finite product measures.
- `Papers/arxiv_2107_07841/RuzsaSzemerediPacking.lean`: Greedy subset packing lemma yielding exponentially many balanced subsets with bounded pairwise intersections.
- `Papers/arxiv_2107_07841/RuzsaSzemeredi.lean`: Augmented Goel–Kapralov–Khanna Ruzsa-Szemerédi graph construction with disjoint paired induced matchings (`lem:inducedproof`, `thm:RSgraphdense+perfect`).
- `Papers/arxiv_2107_07841/GoelLowerBound.lean`: Hard one-way distribution $\lambda$ and unconditional proof of `thm:goel-hardness`.
- `Papers/arxiv_2107_07841/LowerBound.lean`: Augmented distribution $\lambda^+$, communication lower bound `thm:CC_lower`, Yao's averaging principle, and streaming lower bound `thm:lb` (Theorem 1).
- `Papers/arxiv_2107_07841/SemiMatchingAnalysis.lean`: Expectation bound (`lem:main_expec`) and high-probability lower-tail concentration (`lem:main_highp`) for `Greedy_d` on vertex-subsampled streams.
- `Papers/arxiv_2107_07841/AlgorithmAnalysis.lean`: Augmenting-path analysis (`lem:main_algo_guarantee`), Theorem 2 (`thm:ub`), and exact maximization of `twoPassApproxRatio`.
- `Papers/arxiv_2107_07841/HardInstance.lean`: Hard input graph and edge stream (`fig:hard-instance`) together with simultaneous interval concentration (`claim:opt`).
- `Papers/arxiv_2107_07841/Optimality.lean`: Exact deterministic analysis of $S_L$ and $S_R$ on `hardInstanceStream` and proof of `thm:opt_analysis`.
- `Papers/arxiv_2107_07841/Witnesses.lean`: Concrete non-degenerate intended-domain witnesses for Ruzsa-Szemerédi graphs, `LambdaSetup`, `LambdaPlusSetup`, Algorithms 1–3, and `TwoPassGreedyStreaming` / `RandomizedTwoPassGreedy`.

## Upstream Dependencies

This formalization builds directly on canonical upstream carriers and theorems from `Mathlib`, `TauCeti`, `Cslib`, and `CslibFrontier`:

- `Cslib.Foundations.Data.BitString` (`Cslib.BitString`) for finite bitstring messages and bounded-space state encodings.
- `CslibFrontier.Algorithms.Lean.MaxFlow.BipartiteMatching` (`CslibFrontier.MaxFlow.exists_vertex_cover_card_eq_max_matching`) for König's bipartite matching / vertex-cover duality.
- `CslibFrontier.Computability.Streaming.Basic` (`Cslib.Streaming.Algorithm`, `.state`, `.stateFrom`, `.state_append`, `.reachable`, `.SpaceLE`, `.run`) for the streaming computation model in Theorem 1.
- `CslibFrontier.Probability.Concentration` (`Cslib.Probability.PMF.pi_sum_ge_mean_add`, `pi_sum_abs_sub_mean_ge`) and `CslibFrontier.Probability.PMF.{Event,Expect,Uniform,Product}` (`PMF.pi`, `PMF.uniformOfFintype`, `toOuterMeasure_*`) for finite product probability spaces and Hoeffding tail bounds.
- `TauCeti.Probability.Moments.Azuma` (`TauCeti.Probability.azuma_hoeffding_upper`, `azuma_hoeffding_lower`) for Azuma–Hoeffding's inequality (`lem:Azuma-Hoeffding`).

## Formalization & Proof Methodology Notes

- **Concentration of `Greedy_d` (`lem:main_highp`)**: In `SemiMatchingAnalysis.lean` (`greedySemiMatching_high_prob` and `greedySemiMatching_high_prob_scale`), the lower-tail concentration bound is proved unconditionally via the Boucheron–Lugosi–Massart entropy method (`selfBounding_lower_tail` in `Probability.lean`) applied to the vertex-exposure `(1, 0)`-self-bounding property of $|{\textsc{Greedy}}_d(G[A', B])|$ (`greedySemiMatching_self_bounding`). This yields the stated high-probability bound directly under independent Bernoulli($p$) vertex subsampling with a self-contained proof. Azuma–Hoeffding's inequality (`lem:Azuma-Hoeffding`) is also formalized unconditionally in `Probability.lean` (`azuma_hoeffding`).
- **Wald's inequality (`lem:walds_eq`)**: Formalized in three forms in `Probability.lean`: an expectation-level theorem under conditional-expectation bounds (`walds_inequality_of_condExp`), a direct indicator-product form (`walds_inequality`), and a finite-`PMF` specialization (`walds_inequality_pmf`) used in `expected_greedySemiMatching_ge`.
- **Interval length in `claim:opt`**: In `HardInstance.lean`, `hardIntervalCount` counts indices $k \in \{i, \dots, j\}$ (inclusive, $j - i + 1$ vertices), matching the exact binomial expectation $p (j - i + 1)$ and implying the paper's $p(j - i) \pm \Theta(\sqrt{N \log N})$ form within $\pm 1$.

## Non-Degenerate Witnesses

`Papers/arxiv_2107_07841/Witnesses.lean` provides concrete, non-degenerate, intended-domain joint-hypothesis witnesses:

- `witnessRSGraph` & `witnessRSGraph_isRuzsaSzemeredi`: an 8-cycle $(2, 4)$-Ruzsa-Szemerédi bipartite graph on `Fin 4 × Fin 4` partitioned into four induced matchings of size 2 that pair into two disjoint perfect matchings.
- `witnessLambdaSetup`, `witnessLambdaPlusSetup`, and `witness_lambdaPlus_nondegenerate`: concrete instances of `LambdaSetup` (`N = 4, r = 2, r' = 1, t = 2`) and `LambdaPlusSetup` (`N = 4, r = 2, r' = 1, t = 1`) with nonempty `nearPerfect` and `completionF`, maximal fixed matching `|P| = 4`, and `μ(G) ≥ 5`.
- `witness_mainAlgo_augments`: concrete execution of Algorithms 1–3 on `hardInstanceGraph 3` (12 vertices, `μ(G) = 6`, first-pass greedy matching `|M| = 3`), finding a genuine 3-augmenting path in `𝒫` and augmenting `M` to a valid matching of size `≥ 4`.
- `witnessTwoPassGreedy` & `witness_streaming_nondegenerate`: concrete `TwoPassGreedyStreaming` and `RandomizedTwoPassGreedy` algorithms achieving a $1/2$-approximation on `hardInstanceGraph 2` with `SpaceLE 16 0`.

## Verification

```bash
lake build
lake exe module-system 'Papers.arxiv_2107_07841'
lake exe axioms --module 'Papers.arxiv_2107_07841'
lake exe runLinter --no-build
```
