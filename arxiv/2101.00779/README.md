# The $(t-1)$-Chromatic Ramsey Number for Paths (`arXiv:2101.00779v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *The $(t-1)$-chromatic Ramsey number for paths* by Matija Bucić and Amir Khamseh (`arXiv:2101.00779v2`).

## Source & Attribution

- **Title**: *The $(t-1)$-chromatic Ramsey number for paths*
- **Authors**: Matija Bucić and Amir Khamseh
- **Copyright**: Copyright © 2021 Matija Bucić and Amir Khamseh (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2101.00779 (`arXiv:2101.00779v2`, submitted 2021-01-04, updated 2021-06-26)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), https://creativecommons.org/licenses/by/4.0/ (legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original paper is provided without warranties of any kind (see Section 5 of CC BY 4.0, https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2101_00779.lean` and `Papers/arxiv_2101_00779/*.lean`) and companion documentation (`README.md`) are an AI-generated formalization adapted from the source preprint; mathematical definitions, statements, and proofs were translated and formalized in Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization establishes every mathematical definition, lemma, proposition, claim, and theorem in Sections 1–3 of `arXiv:2101.00779v2` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms or external assumptions:

1. **Diagonal $(t-1)$-chromatic path Ramsey formula** (Theorem 1.1): for all integers $\ell, t \ge 2$,
   $$R_{t-1}^t(P_\ell) = \ell + \left\lfloor \frac{\ell - 2}{2^t - 2} \right\rfloor.$$
2. **Asymmetric $(t-1)$-chromatic path Ramsey formula** (Theorem 3.1): for all $t \ge 3$ and sorted path orders $2 \le \ell_1 \le \ell_2 \le \dots \le \ell_t$,
   $$p(\ell_1, \dots, \ell_t) = \begin{cases} \left\lfloor \dfrac{\ell_1 + 2\ell_2 + \dots + 2^{t-1}\ell_t - 2}{2^t - 2} \right\rfloor & \text{if } \ell_t < p(\ell_1, \dots, \ell_{t-1}), \\[6pt] p(\ell_1, \dots, \ell_{t-1}) & \text{otherwise.} \end{cases}$$
3. **Supporting ingredients**:
   - Paper-independent chromatic and avoid-color Ramsey numbers $R_k^t(H)$ and $R_{t-1}^t(H_1, \dots, H_t)$ (`PaperLib/Combinatorics/Ramsey/ChromaticRamsey.lean`, recalled transparently inside `namespace Papers.arxiv_2101_00779`).
   - The Gerencsér–Gyárfás two-color path Ramsey theorem $R(P_{\ell_1}, P_{\ell_2}) = \ell_2 + \lfloor \ell_1 / 2 \rfloor - 1$ for $2 \le \ell_1 \le \ell_2$ (`PaperLib/Combinatorics/Ramsey/PathRamsey.lean` and Theorem 2.1).
   - Color-merging monotonicity $p(\ell_1, \dots, \ell_t) \le p(\ell_1, \dots, \ell_{t-1})$ and prefix stabilization when $\ell_t \ge p(\ell_1, \dots, \ell_{t-1})$ (Lemma 2.2).
   - The ordered-partition complete-graph coloring $c(uv) = \max(\pi(u), \pi(v))$ on $K_{s-1}$ proving the lower bound $p(\ell_1, \dots, \ell_t) \ge s(\ell_1, \dots, \ell_t)$ when $\ell_t < p(\ell_1, \dots, \ell_{t-1})$ (Proposition 3.2).
   - The inductive upper bound $p(\ell_1, \dots, \ell_t) \le s(\ell_1, \dots, \ell_t)$ via tuple-rearrangement path removal, coordinate deletion, color-avoiding cycle extension, and maximum monochromatic degree path rotation (Lemma 3.3, Theorem 3.4, Claim 3.5, Claim 3.6, Claim 3.7, Claim 3.8, Claim 3.9).
   - Section 4 consists of open problems (`Question 4.1` and `Question 4.2`, whose invariants $R_s^t(P_\ell)$ and $R_{t-1}^t(C_\ell)$ are represented by `Papers.arxiv_2101_00779.chromaticRamseyNumber`) together with the color-avoiding Hamiltonian path regime for $2 \le n < 2^t$ and the sharp boundary note at $n = 2^t$ recorded under `## Formalization Notes` below.

## Section-to-Module Mapping

| Paper section / label | Mathematical content | Lean module | Main declarations |
| :--- | :--- | :--- | :--- |
| §1 (Introduction) | $k$-chromatic copies and $R_k^t(H)$ | `PaperLib/Combinatorics/Ramsey/ChromaticRamsey.lean`, `Papers/arxiv_2101_00779/Defs.lean` | `SimpleGraph.EdgeLabeling.HasAtMostColorsCopy`, `SimpleGraph.IsChromaticRamsey`, `SimpleGraph.chromaticRamseyNumber` (recalled as `Papers.arxiv_2101_00779.*`) |
| §1, Theorem 1.1 | Exact diagonal formula $R_{t-1}^t(P_\ell) = \ell + \lfloor (\ell - 2)/(2^t - 2) \rfloor$ | `Papers/arxiv_2101_00779/Main.lean` | `Papers.arxiv_2101_00779.chromaticRamseyNumber_sub_one_pathGraph`, `Papers.arxiv_2101_00779.pathChromaticRamsey_const` |
| §2 (Preliminaries) | Asymmetric $R_{t-1}^t(G_1, \dots, G_t)$ and $p(\ell_1, \dots, \ell_t)$ | `PaperLib/Combinatorics/Ramsey/ChromaticRamsey.lean`, `Papers/arxiv_2101_00779/Defs.lean` | `SimpleGraph.IsAvoidColorRamsey`, `SimpleGraph.chromaticRamseySubOne`, `Papers.arxiv_2101_00779.pathChromaticRamsey` |
| §2, Theorem 2.1 | Gerencsér–Gyárfás two-color path formula $p(\ell_1, \ell_2) = \ell_2 + \lfloor \ell_1 / 2 \rfloor - 1$ | `PaperLib/Combinatorics/Ramsey/PathRamsey.lean`, `Papers/arxiv_2101_00779/UpperBoundReductions.lean` | `SimpleGraph.edgeRamseyNumber₂_pathGraph`, `Papers.arxiv_2101_00779.pathChromaticRamsey_fin_two`, `Papers.arxiv_2101_00779.pathChromaticRamsey_pair` |
| §2, Lemma 2.2 | Prefix color-merging bound and stabilization | `Papers/arxiv_2101_00779/UpperBoundReductions.lean` | `Papers.arxiv_2101_00779.pathChromaticRamsey_le_prefix`, `Papers.arxiv_2101_00779.pathChromaticRamsey_eq_prefix_of_ge` |
| §3, Theorem 3.1 | Exact asymmetric $(t-1)$-chromatic path Ramsey formula and threshold $s(\ell_1, \dots, \ell_k)$ | `Papers/arxiv_2101_00779/Defs.lean`, `Papers/arxiv_2101_00779/Main.lean` | `Papers.arxiv_2101_00779.pathRamseyBound`, `Papers.arxiv_2101_00779.pathChromaticRamsey_eq`, `Papers.arxiv_2101_00779.pathChromaticRamsey_eq_ite_pathRamseyBound` |
| §3.1, Proposition 3.2 | Ordered-partition coloring and lower bound $s(\ell) \le p(\ell)$ | `Papers/arxiv_2101_00779/LowerBound.lean` | `Papers.arxiv_2101_00779.maxPartLabeling`, `Papers.arxiv_2101_00779.card_le_max_add_two_mul_of_copy_compl_maxPartLabeling`, `Papers.arxiv_2101_00779.pathRamseyBound_le_pathChromaticRamsey` |
| §3.2, Lemma 3.3 | Small-path base case $\ell_1 \le 3 \implies p(\ell) \le s(\ell)$ | `Papers/arxiv_2101_00779/UpperBoundReductions.lean` | `Papers.arxiv_2101_00779.pathChromaticRamsey_le_pathRamseyBound_of_le_three` |
| §3.2, Theorem 3.4 & Eq. (1) | Inductive upper bound $p(\ell) \le s(\ell)$ and $\max\{s(\ell), \ell_t\}$ bound | `Papers/arxiv_2101_00779/UpperBound.lean` | `Papers.arxiv_2101_00779.pathChromaticRamsey_le_pathRamseyBound`, `Papers.arxiv_2101_00779.pathChromaticRamsey_le_max_pathRamseyBound` |
| §3.2, Claim 3.5, Claim 3.6, Claim 3.7 | Lower-order bound $\ell_t \le s(\ell)$, path-removal estimate, and coordinate-deletion reduction | `Papers/arxiv_2101_00779/UpperBoundReductions.lean`, `Papers/arxiv_2101_00779/UpperBoundSurgery.lean`, `Papers/arxiv_2101_00779/UpperBound.lean` | `Papers.arxiv_2101_00779.last_le_pathRamseyBound`, `Papers.arxiv_2101_00779.pathChromaticRamsey_sub_two_mul_le_max`, `Papers.arxiv_2101_00779.pathChromaticRamsey_remove_sub_two_mul_le_max` |
| §3.2, Claim 3.8, Claim 3.9 | Cycle-partition extension and maximum-degree path rotation | `Papers/arxiv_2101_00779/UpperBoundSurgery.lean`, `Papers/arxiv_2101_00779/UpperBound.lean` | `Papers.arxiv_2101_00779.exists_avoidColor_pathGraph_of_exists_isCycle`, `Papers.arxiv_2101_00779.exists_avoidColor_pathGraph_of_cycleGraph`, `Papers.arxiv_2101_00779.exists_avoidColor_pathGraph_of_max_degree_induce_compl` |
| §4 (Concluding remarks) | Color-avoiding Hamiltonian paths on $K_n$ ($2 \le n < 2^t$), $n = 2^t$ boundary counterexample, and concrete non-degenerate witnesses | `Papers/arxiv_2101_00779/Main.lean` | `Papers.arxiv_2101_00779.isAvoidColorRamsey_top_pathGraph_self_of_lt_two_pow`, `Papers.arxiv_2101_00779.not_isAvoidColorRamsey_top_pathGraph_two_pow`, `Papers.arxiv_2101_00779.chromaticRamseyNumber_sub_one_pathGraph_two_pow`, `Papers.arxiv_2101_00779.exists_nontrivial_cycle_and_max_degree_witness` |

## Formalization Notes

- **Section 4, Concluding remarks (`main.tex:740`, `arXiv:2101.00779v2`) — strict upper bound $n < 2^t$ for color-avoiding Hamilton paths**:
  - The compiled text remarks: *"A particularly nice instance of our result is that if $n \le 2^t$ then in any $t$ colouring of $K_n$ we can find a Hamilton path avoiding some colour."*
  - All numbered theorems, propositions, lemmas, and claims in Sections 1–3 hold verbatim, and Theorem 1.1 gives $R_{t-1}^t(P_n) = n + \lfloor (n - 2) / (2^t - 2) \rfloor$ for all $n, t \ge 2$. Evaluating this formula at the boundary $n = 2^t$ yields $\lfloor (2^t - 2) / (2^t - 2) \rfloor = 1$, so $R_{t-1}^t(P_{2^t}) = 2^t + 1 > 2^t$ (`Papers.arxiv_2101_00779.chromaticRamseyNumber_sub_one_pathGraph_two_pow`). Consequently, for every integer $t \ge 2$, the complete graph $K_{2^t}$ admits a $t$-edge-coloring containing no color-avoiding Hamilton path $P_{2^t}$ (formalized as `Papers.arxiv_2101_00779.not_isAvoidColorRamsey_top_pathGraph_two_pow` and `Papers.arxiv_2101_00779.not_isChromaticRamsey_top_sub_one_pathGraph_two_pow`, with the concrete $t = 3, n = 8$ witness `Papers.arxiv_2101_00779.not_isChromaticRamsey_top_fin_eight_pathGraph_eight`).
  - The sharp condition for $R_{t-1}^t(P_n) = n$ is the strict inequality $2 \le n < 2^t$, proved in `Papers.arxiv_2101_00779.chromaticRamseyNumber_sub_one_pathGraph_eq_self_of_lt_two_pow` and `Papers.arxiv_2101_00779.isAvoidColorRamsey_top_pathGraph_self_of_lt_two_pow`.
- **Subsection 3.2, coordinate-deletion reduction (Claim 3.7)**:
  - Claim 3.7 is stated under $2q + 2 \le \ell_1 \le \dots \le \ell_t$ and invoked in Case 2 of Claim 3.8 under the weaker condition $\ell_i \ge 2q + 2$ for all $i \neq j$ (when $j = 1$, $\ell_1$ need only satisfy $\ell_1 \ge q + 2$). Both the exact statement (`Papers.arxiv_2101_00779.pathChromaticRamsey_remove_sub_two_mul_le_max`) and the $i \neq j$ refinement (`Papers.arxiv_2101_00779.pathChromaticRamsey_remove_sub_two_mul_le_max_of_forall_ne`) hold by the paper's proof and are formalized in `Papers/arxiv_2101_00779/UpperBound.lean`.
