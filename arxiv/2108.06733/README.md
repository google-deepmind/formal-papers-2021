# Formalization of `arXiv:2108.06733v1` — *Strong Identification Codes for Graphs*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Ghurumuruhan Ganesan, *"Strong Identification Codes for Graphs"* (`arXiv:2108.06733v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All compiled theorem, lemma, and proposition statements in `arXiv:2108.06733v1` hold verbatim as stated without hypothesis modifications. For completeness, we note the following routine conventions and proof-internal typographical details:

- **Standing positive-index convention (`main.tex` line 325)**: Section 1 introduces strong identification codes with standing index assumption $r \ge 1$ (`hr : 1 ≤ r`), which is made explicit on positive-index bounds such as Theorem 1 (`Papers.arxiv_2108_06733.strongIdentifyingCodeNumber_bounds`, where $c(d, r)$ involves $(2 r)^{-1 / d}$ and the lower bound $1 / (\Delta + 1)$ uses domination).
- **Minor proof-internal typographical slips (statements unaffected)**:
  - In Section 2, Eq. (2.6) (line 399) prints $\delta_1(v, w)$ for $\delta(v, w) = \#(N[v] \setminus N[w])$, and line 402 writes $\Delta f_1 + \Delta^3 f_2$ in prose before evaluating line 423 with the closed-neighborhood upper bounds $\Delta + 1$ and $(\Delta + 1)\Delta^2 \le (\Delta + 1)^3$ (with the factor $n$ omitted on the intermediate right-hand side of line 423 and restored on line 424).
  - In Section 3, Eq. (3.3) (line 464) writes $\exp(-(n - 1) p / 4)$ when specializing Eq. (3.1) at $\varepsilon = 1 / 2$; applying multiplicative Chernoff bounds directly on `G(V, p)` establishes Lemma 3 as stated.
  - In Section 3, Theorem 2 (line 439) states the maximum-degree bound $\Delta(G) \le \max(10\log(2M(w)), 8(w + 1)) + 1$, whereas line 518 of its proof cites Lemma 3's $32\log(2M(w))$ constant and joins consecutive blocks through single vertices $u_i$. Sampling each block at mean degree $\max(6\log m, 4(w + 1))$ yields $\Delta(G_i) \le \max(10\log(2M(w)), 8(w + 1))$, and joining consecutive blocks via a matching between distinct port vertices $a_i \neq b_i$ in each block (`BlockMatchingGlue.lean`) increases every vertex degree by at most $1$, proving Theorem 2 with the exact $10\log(2M(w))$ constant stated on line 439.

## Source & Attribution

- **Title**: *Strong Identification Codes for Graphs*
- **Author**: Ghurumuruhan Ganesan (Institute of Mathematical Sciences, HBNI, Chennai)
- **Source**: https://arxiv.org/abs/2108.06733 (`arXiv:2108.06733v1`, `main.tex`); published in *Discrete Mathematics*, DOI: https://doi.org/10.1016/j.disc.2021.112475
- **Copyright**: Copyright © 2021 Ghurumuruhan Ganesan, retained under CC BY 4.0.
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — https://creativecommons.org/licenses/by/4.0/ (legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided without warranties of any kind (see Section 5 of CC BY 4.0).
- **Modifications**: This directory (`Papers/arxiv_2108_06733/`) constitutes an AI-generated Lean 4 formalization adapted from the source preprint. No endorsement by the original author is implied.

## Mathematical Scope

Every formalizable definition, observation, auxiliary inequality, lemma, and theorem in Sections 1–3 of `arXiv:2108.06733v1` is formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no imported `megatheorem`s, no conditional or open-conjecture hypotheses, and no omitted sections:

1. **Strong identification codes & strong neighborhood graphs (Section 2)**:
   - Definition 1 (Eq. (2.1)): `Papers.arxiv_2108_06733.IsStrongIdentifyingCode G r C` requiring $|(N[v] \setminus N[u]) \cap C| \ge r$ for all distinct $v \neq u$, together with domination (`SimpleGraph.IsDominatingSet`) for $r \ge 1$ on nontrivial graphs.
   - Strong neighborhood property (Eq. (2.2)): `Papers.arxiv_2108_06733.HasStrongNeighborhood G r` requiring $|N[v] \setminus N[u]| \ge r$ for all $v \neq u$, its equivalence with $V$ itself forming an identification code of index $r$, minimum-degree consequences, and minimum code cardinality `Papers.arxiv_2108_06733.strongIdentifyingCodeNumber G r` ($\theta_n(G, r)$).
   - Theorem 1 (Eq. (2.3)): `Papers.arxiv_2108_06733.strongIdentifyingCodeNumber_bounds`, proving via probabilistic alteration over `ProbabilityTheory.setBernoulli` that for every finite graph $G$ on $n = |V|$ vertices of maximum degree $\Delta \ge 2$ satisfying the $(r + d + 1)$-strong neighborhood property ($r \ge 1$, $d \ge 1$),
     $$\frac{1}{\Delta + 1} \le \frac{\theta_n(G, r)}{n} \le 1 - \frac{c(d, r)}{(\Delta + 1)^{(r + 2) / d}}, \qquad c(d, r) = d (d + 1)^{-1 - 1/d} (2 r)^{-1/d}.$$
2. **Existence of bounded-degree strong neighborhood graphs (Section 3)**:
   - Cycle and hypercube families: `Papers.arxiv_2108_06733.cycleGraph_hasStrongNeighborhood_one` ($C_n$ satisfies the $1$-strong neighborhood property for all $n \ge 4$, with sharpness counterexamples at $n = 3$ and index $2$) and `Papers.arxiv_2108_06733.hypercubeGraph_hasStrongNeighborhood` ($Q_{k + 1}$ satisfies the $k$-strong neighborhood property for every $k \in \mathbb{N}$).
   - Deviation bound (Eq. (3.1)): `Papers.arxiv_2108_06733.measureReal_abs_sum_sub_ge_le_two_mul_exp`, proving the two-sided multiplicative Chernoff inequality $\mathbb{P}(|T_L - \theta_L| \ge \theta_L \varepsilon) \le 2 \exp(-(\varepsilon^2 / 4) \theta_L)$ for sums of independent $[0, 1]$-valued and Bernoulli random variables.
   - Lemma 3: `Papers.arxiv_2108_06733.exists_connected_hasStrongNeighborhood_maxDegree_le` (and its strengthened $10 \log n$ form `Papers.arxiv_2108_06733.exists_connected_hasStrongNeighborhood_maxDegree_le_ten_log`), proved on the binomial random graph `G(V, p)` by combining multiplicative Chernoff vertex-degree concentration (`PaperLib.Probability.Concentration.MultiplicativeChernoff`, `Papers.arxiv_2108_06733.binomialRandom_real_abs_ncard_neighborSet_sub_ge_le`) with pairwise codegree Chernoff bounds and logarithmic-threshold connectivity (`PaperLib.Probability.Combinatorics.BinomialRandomGraph.Connectivity`).
   - Theorem 2: `Papers.arxiv_2108_06733.exists_connected_hasStrongNeighborhood_bounded_maxDegree`, partitioning any $V$ of cardinality $n \ge M(w) = \max(C, 160(w + 1)^2 + 1)$ ($w \ge 2$) into blocks of sizes in $[M(w), 2 M(w)]$ and linking consecutive blocks via a vertex-disjoint matching on `SimpleGraph.sigmaGraph` (`BlockMatchingGlue.lean`) to construct a connected $w$-strong-neighborhood graph with $\Delta(G) \le \max(10 \log(2 M(w)), 8(w + 1)) + 1$.
   - End-to-end joint specialization: `Papers.arxiv_2108_06733.exists_connected_bounded_degree_strongIdentifyingCode_bounds`, feeding the connected bounded-degree graphs of Theorem 2 ($w = r + d + 1$) directly into Theorem 1 to certify a uniform upper bound $< 1$ on $\theta_n(G, r) / n$ independent of $n$.

## Section-to-Module Mapping

| Module | Compiled Source (`main.tex`) | Key Declarations |
|:--- |:--- |:--- |
| [Basic.lean](Papers/arxiv_2108_06733/Basic.lean) | Section 2 (Eqs. (2.1)–(2.2), L341–368, L411) & Section 3 (L438, L510) | `Papers.arxiv_2108_06733.IsStrongIdentifyingCode`, `Papers.arxiv_2108_06733.HasStrongNeighborhood`, `Papers.arxiv_2108_06733.strongIdentifyingCodeNumber`, `Papers.arxiv_2108_06733.one_div_maxDegree_add_one_le_strongIdentifyingCodeNumber_div`, `Papers.arxiv_2108_06733.cycleGraph_hasStrongNeighborhood_one`, `Papers.arxiv_2108_06733.hypercubeGraph_hasStrongNeighborhood` |
| [StrongCodeBound.lean](Papers/arxiv_2108_06733/StrongCodeBound.lean) | Section 2, Theorem 1 (Eq. (2.3), L357–430) | `Papers.arxiv_2108_06733.strongCodeConst`, `Papers.arxiv_2108_06733.repairedStrongCode`, `Papers.arxiv_2108_06733.isStrongIdentifyingCode_repairedStrongCode`, `Papers.arxiv_2108_06733.integral_ncard_repairedStrongCode_le`, `Papers.arxiv_2108_06733.strongIdentifyingCodeNumber_bounds`, `Papers.arxiv_2108_06733.hypercubeGraph_strongIdentifyingCodeNumber_bounds` |
| [RandomStrongNeighborhood.lean](Papers/arxiv_2108_06733/RandomStrongNeighborhood.lean) | Section 3, Eq. (3.1) (L448–451) & Lemma 3 (L444–514) | `Papers.arxiv_2108_06733.measureReal_abs_sum_sub_ge_le_two_mul_exp`, `Papers.arxiv_2108_06733.strongNeighborhoodBaseConst`, `Papers.arxiv_2108_06733.exists_connected_hasStrongNeighborhood_maxDegree_le_ten_log`, `Papers.arxiv_2108_06733.exists_connected_hasStrongNeighborhood_maxDegree_le` |
| [BlockMatchingGlue.lean](Papers/arxiv_2108_06733/BlockMatchingGlue.lean) | Section 3, Proof of Theorem 2 (block partition & inter-block gluing, L516–519) | `Papers.arxiv_2108_06733.blockChainBridgeGraph`, `Papers.arxiv_2108_06733.blockChainGraph`, `Papers.arxiv_2108_06733.maxDegree_blockChainGraph_le`, `Papers.arxiv_2108_06733.blockChainGraph_connected`, `Papers.arxiv_2108_06733.blockChainGraph_hasStrongNeighborhood`, `Papers.arxiv_2108_06733.exists_connected_hasStrongNeighborhood_of_block_bound` |
| [BoundedDegreeStrong.lean](Papers/arxiv_2108_06733/BoundedDegreeStrong.lean) | Section 3, Theorem 2 (L439–442 & L516–519) & joint Section 2–3 synthesis | `Papers.arxiv_2108_06733.strongNeighborhoodThreshold`, `Papers.arxiv_2108_06733.exists_connected_hasStrongNeighborhood_bounded_maxDegree_of_ge`, `Papers.arxiv_2108_06733.exists_connected_hasStrongNeighborhood_bounded_maxDegree`, `Papers.arxiv_2108_06733.exists_connected_bounded_degree_strongIdentifyingCode_bounds`, `Papers.arxiv_2108_06733.exists_fin_connected_bounded_degree_strongIdentifyingCode_witness` |
