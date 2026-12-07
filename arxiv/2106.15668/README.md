# Two Extremal Problems in the Light of Lex Graphs

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Kristina Dedndreaj**, *Two extremal problems in the light of Lex graphs* (`arXiv:2106.15668v2`).

## Source & Attribution

- **Title**: *Two extremal problems in the light of Lex graphs*
- **Author(s)**: Kristina Dedndreaj
- **Copyright**: Copyright © 2021 Kristina Dedndreaj (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.15668 (`arXiv:2106.15668`, `arXiv:2106.15668v2`, last revised 2022-03-20); arXiv math.CO (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All declarations in `namespace Papers.arxiv_2106_15668` are proved unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems and no unproven conjecture assumptions. Including the cited Hanani–Erdős clique bound, Kruskal–Katona clique extremality of colexicographic graphs, Cutler–Radcliffe independent-set extremality of lexicographic graphs, and Dedndreaj–Tittmann's subsequent decreasing summation decomposition `sds(m, n)`, every background result and paper theorem is proved from first principles on `SimpleGraph` and `Finset`.

Minor statement and proof-level discrepancies in `arXiv:2106.15668v2` (notably the omitted lower bound $r \ge 2$ in Corollary 1 and Remark 3, and two proof-level boundary details in Theorem 4) are recorded in [Formalization Notes](#formalization-notes) alongside concrete counterexamples on $L(5, 6)$ and $L(3, 3)$ and sharp repaired statements.

## Module Map & Source Correspondence

All modules reside under `Papers/arxiv_2106_15668/` and are re-exported by `Papers/arxiv_2106_15668.lean`:

1. **`Papers/arxiv_2106_15668/ArithmeticDecomp.lean`** — *Arithmetic decompositions and `sds(m, n)` parameters*:
   - **Lemma 1** (``, `Main.tex` lines 75–84) and floor/ceiling reflection (`Main.tex` lines 263–272): `ceil_sub_half_of_fract_eq_half`, `ceil_sub_half_of_fract_ne_half`, `ceil_sub_half_eq`, `sub_ceil_sub_half_sub_eq_floor`, `nat_sub_ceil_eq_floor`.
   - **Remark 1** (``, Eqs. `\eqref{secondin}`, `\eqref{sol}`, `Main.tex` lines 61–72) and complementary Eq. (6) (`lines 100–104`): `erdosS`, `erdosT`, `eq_of_choose_two_add_eq`, `isLeast_erdosS`, `isLeast_erdosS_real`, `erdosS_eq_int_ceil`, `erdosS_spec`, `complEdges`, `indepS`, `indepT`, `indepS_eq_nat_ceil`, `indepS_eq_int_ceil`, `indepS_spec`.
   - **Lemma 2** (``, Eq. `\eqref{expansion1}`, `Main.tex` lines 158–172), **Definition 2** (``, `lines 175–177`), and **Remark 2** (``, Eqs. `\eqref{rightineq}`, `\eqref{secondsolution}`, and (11), `lines 180–200`): `IsSdsDecomp`, `existsUnique_sdsDecomp`, `sdsDepth`, `sdsLastTerm`, `sdsSeq`, `isSdsDecomp_sdsSeq`, `isLeast_sdsDepth`, `isLeast_sdsDepth_real`, `sdsDepth_eq_int_ceil`, `sdsLastTerm_eq_sub_sum`, `sdsLastTerm_cast`.
   - **Concluding Observations (1)–(2)** (`Main.tex` lines 323–328): `complEdges_eq_sds_decomp`, `indepS_indepT_of_lt`, `indepS_indepT_of_eq`, `obs_one`, `obs_one_constrained`, `sdsLastTerm_eq_iff_complEdges_eq_choose_add`, `obs_two`, `obs_two_indepS`.

2. **`Papers/arxiv_2106_15668/ColexCliqueBound.lean`** — *Colexicographic graphs and Section 1 clique/independent-set bounds*:
   - **Colexicographic initial segments and graphs**: `colexInitSeg`, `colexGraph`, `card_edgeFinset_colexGraph`, `isInitSeg_cliqueFinset_colexGraph`, `card_cliqueFinset_le_colexGraph`.
   - **Theorem 1** (``, `Main.tex` lines 53–59): `card_cliqueFinset_le_choose_add_choose` ($r \ge 3$), generalized to $r \ge 2$ in `card_cliqueFinset_le_choose_add_choose_of_two_le`, with sharpness in `card_edgeFinset_and_cliqueFinset_colexGraph`.
   - **Complementation and Theorem 2** (``, Eq. `\eqref{upperbound}`, `Main.tex` lines 88–98): `indepSetFinset_eq_cliqueFinset_compl`, `card_edgeFinset_compl`, `card_indepSetFinset_le_choose_add_choose` ($r \ge 3$), `card_indepSetFinset_le_choose_add_choose_of_two_le` ($r \ge 2$), and `card_edgeFinset_and_indepSetFinset_compl_colexGraph`.

3. **`Papers/arxiv_2106_15668/LexGraph.lean`** — *Lexicographic graphs, neighborhoods, dominating sets, and fixed-size enumeration*:
   - **Definition 1 and `L(n, m)`** (`Main.tex` lines 121–129) and **Figure 1** (``, `lines 130–153`): `lexLt_image_add_one_iff`, `lexLt_map_add_one_iff`, `lexGraph`, `cliqueFinset_two_lexGraph`, `card_edgeFinset_lexGraph`, `lexGraph_five_six_adj`, `edgeFinset_lexGraph_five_six`.
   - **Cutler–Radcliffe extremality of `L(n, m)`** (`Main.tex` line 156): `lexGraphIsoComplColexGraph`, `card_indepSetFinset_le_lexGraph`, `card_indepFinsets_le_lexGraph`, `card_indepFinsets_finset_le_lexGraph`.
   - **Depth and open-neighborhood display** (`Main.tex` lines 217–227): `lexDepth`, `lexPrefix`, `lexMiddleBlock`, `neighborFinset_lexGraph_of_lt`, `neighborFinset_lexGraph_of_eq`, `neighborFinset_lexGraph_of_mem_middle`, `neighborFinset_lexGraph_of_ge`, `neighborFinset_lexGraph`.
   - **Theorem 4** (``, `Main.tex` lines 231–249): `lexDomApex`, `lexIndepWithK`, `lexIndepTail`, `isIndepSet_subset_lexIndepWithK_or_lexIndepTail`, `isDominatingSet_lexIndepWithK`, `isDominatingSet_lexIndepTail`, `maximal_isIndepSet_lexIndepWithK`, `maximal_isIndepSet_lexIndepTail`, `indepNum_lexGraph`, `card_of_isMaximumIndepSet_lexGraph`, `isMaximumIndepSet_lexGraph_iff_of_one_lt_sdsLastTerm`, `isMaximumIndepSet_lexGraph_iff_of_sdsLastTerm_eq_one`, plus boundary witnesses `not_isIndepSet_printed_B_lexGraph_five_six` and `exists_three_isMaximumIndepSet_lexGraph_three_three`.
   - **Theorem 6** (``, `Main.tex` lines 283–302): `card_indepSetFinset_lexGraph_mem_depthVertex`, `card_indepSetFinset_lexGraph_notMem_depthVertex`, `card_indepSetFinset_lexGraph_of_two_le` ($r \ge 2$), `card_indepSetFinset_lexGraph` ($r > 2$), `card_indepSetFinset_lexGraph_five_six_one`, and closed-form total count `merrifieldSimmonsIndex_lexGraph`.

4. **`Papers/arxiv_2106_15668/ExtremalBounds.lean`** — *Sharp independence-number and fixed-size independent-set bounds*:
   - **Sharp upper bound $\alpha_u$ and Theorem 3** (``, `Main.tex` lines 106–116 and 323–328): `maxIndepNum`, `isGreatest_maxIndepNum`, `indepNum_le_maxIndepNum`, `indepNum_lexGraph_eq_maxIndepNum`, `eq_maxIndepNum_of_choose_two_sub_decomp`, `intCast_eq_maxIndepNum_of_choose_two_sub_decomp`, `eq_maxIndepNum_of_graph_decomp`, `indepS_eq_maxIndepNum_via_sds`.
   - **Theorem 5 (Hansen–Zheng bound)** (`Main.tex` lines 253–281): `indepNum_le_sub_sdsDepth`, `maxIndepNum_eq_sub_sdsDepth`, `indepNum_le_floor_sqrt`, `indepNum_le_int_floor_sqrt`, `maxIndepNum_eq_floor_sqrt`, `indepNum_lexGraph_eq_floor_sqrt`, `exists_graph_indepNum_eq_floor_sqrt`.
   - **Corollary 1** (``, Eq. `\eqref{lexbound}`, `Main.tex` lines 306–313), **Remark 3** (`lines 316–321`), and **derivation of Theorem 2 from Corollary 1** (`lines 323–328`): `card_indepSetFinset_le_sds_choose_of_two_le`, `card_indepSetFinset_le_sds_choose`, `card_edgeFinset_and_indepSetFinset_lexGraph`, `exists_graph_card_indepSetFinset_eq_sds_choose`, `counterexample_corollary_one_lexGraph_five_six`, `card_indepSetFinset_one_le_sds_iff`, `card_indepSetFinset_le_of_sds_boundary`, `sds_bound_eq_erdos_bound`, `card_indepSetFinset_le_erdos_via_sds`, and joint benchmarks `joint_benchmark_interior_5_6` and `joint_benchmark_boundary_5_7`.

## Formalization Notes

This file records minor statement and proof-step discrepancies encountered while formalizing Kristina Dedndreaj, *Two extremal problems in the light of Lex graphs* (`arXiv:2106.15668v2`, `Main.tex`). All counterexample witnesses and repaired theorems below are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Omitted Lower Bound $r \ge 2$ in Corollary 1 (``) and Remark 3

- **Source location**: `arXiv:2106.15668v2`, Section 2, Corollary 1 (``, Eq. `\eqref{lexbound}`, `Main.tex` lines 306–313) and Remark 3 (`Main.tex` lines 316–321).
- **Discrepancy**: Corollary 1 is deduced directly from Theorem 6 (``, `Main.tex` line 284, which explicitly assumes $r > 2$) and Remark 2 (``, `Main.tex` lines 180–200, which assumes $1 \le m \le \binom{n}{2}$), but the displayed statement of Corollary 1 (and its specialization in Remark 3) omits a lower bound on $r$:
  $$i_r \le \binom{n - k - p_k}{r - 1} + \binom{n - k}{r}.$$
  At $r = 1$, every simple graph $G(n, m)$ on $n$ vertices has $i_1 = n$ singleton independent sets, whereas the right-hand side evaluates to $\binom{n - k - p_k}{0} + \binom{n - k}{1} = 1 + n - k$, which is strictly smaller than $n$ whenever the depth satisfies $k \ge 2$ (i.e., $m > n - 1$). In particular, on the Figure 1 lexicographic graph $L(5, 6)$ ($n = 5$, $m = 6$, $1 \le 6 \le \binom{5}{2} = 10$), we have $k = 2$, $p_2 = 2$, and $i_1(L(5, 6)) = 5 > 4 = \binom{1}{0} + \binom{3}{1}$. By contrast, both the upper bound and its sharpness on $L(n, m)$ hold for all $r \ge 2$ (extending $r > 2$ to include $r = 2$) whenever $1 \le m \le \binom{n}{2}$.
- **Lean witnesses**:
  - `Papers.arxiv_2106_15668.counterexample_corollary_one_lexGraph_five_six` and `Papers.arxiv_2106_15668.counterexample_corollary_one_r_eq_one` (`Papers/arxiv_2106_15668/ExtremalBounds.lean`), together with `Papers.arxiv_2106_15668.card_indepSetFinset_lexGraph_five_six_one` (`Papers/arxiv_2106_15668/LexGraph.lean`), verify $i_1 = 5 > 4$ on $L(5, 6)$.
  - `Papers.arxiv_2106_15668.card_indepSetFinset_one_le_sds_iff` (`Papers/arxiv_2106_15668/ExtremalBounds.lean`) proves that at $r = 1$ and $m \ge 1$, the bound holds if and only if $k = 1$.
- **Repaired statements**: `Papers.arxiv_2106_15668.card_indepSetFinset_le_sds_choose_of_two_le` ($r \ge 2$, $m \ge 1$), `Papers.arxiv_2106_15668.card_indepSetFinset_le_sds_choose` ($r \ge 3$, $m \ge 1$), `Papers.arxiv_2106_15668.card_edgeFinset_and_indepSetFinset_lexGraph` and `Papers.arxiv_2106_15668.exists_graph_card_indepSetFinset_eq_sds_choose` (sharpness for $r \ge 2$, $1 \le m \le \binom{n}{2}$), and `Papers.arxiv_2106_15668.card_indepSetFinset_le_of_sds_boundary` (Remark 3 for $r \ge 2$, $m \ge 1$).

### 2. Shifted Index Notation for $B$ and Complete-Graph Boundary in the Proof of Theorem 4 (``)

- **Source location**: `arXiv:2106.15668v2`, Section 2, proof of Theorem 4 (``, `Main.tex` lines 237 and 248).
- **Discrepancy**:
  1. On line 237, the second vertex subset is written as $B = \{k, p_k + 1, \ldots, n\}$ rather than $B = \{k, k + p_k + 1, \ldots, n\}$. The open-neighborhood formula on line 223 ($N(k) = \{1, \ldots, k - 1\} \cup \{k + 1, \ldots, k + p_k\}$) and the cardinality statement $|B| = n - k - p_k + 1$ on line 248 both use the shifted lower endpoint $k + p_k + 1$; on $L(5, 6)$ ($k = 2, p_2 = 2$), the unshifted set $\{2, 3, 4, 5\}$ contains the edge $\{2, 3\}$, whereas $\{2, 5\}$ is an independent dominating set of size $2$.
  2. On line 248, the concluding sentence of the proof remarks: *"If $p_k = 1$ then $|B| = |C|$ and the graph has two maximum independent sets, $B$ and $C$."* Earlier in the proof (lines 237–241), the containment $I \subseteq B$ or $I \subseteq C$ is proved for independent sets with $|I| > 1$. When $1 \le m < \binom{n}{2}$ (equivalently $n - k \ge 2$) and $p_k = 1$, maximum independent sets have size $n - k \ge 2$, so $B$ and $C$ are indeed the exact two maximum independent sets. At the complete-graph boundary $m = \binom{n}{2}$ with $n \ge 3$ ($k = n - 1$, $p_k = 1$, $n - k = 1$), singletons in $A = \{1, \ldots, n - 2\}$ also have size $1 = n - k$, yielding $n$ maximum independent sets. The theorem statement itself ($\alpha(L(n, m)) = n - k$) holds unconditionally for all $1 \le m \le \binom{n}{2}$.
- **Lean witnesses and repaired statements**:
  - `Papers.arxiv_2106_15668.not_isIndepSet_printed_B_lexGraph_five_six` and `Papers.arxiv_2106_15668.lexIndepWithK` (`Papers/arxiv_2106_15668/LexGraph.lean`) for the shifted definition $B = \{k, k + p_k + 1, \ldots, n\}$.
  - `Papers.arxiv_2106_15668.exists_three_isMaximumIndepSet_lexGraph_three_three` (`Papers/arxiv_2106_15668/LexGraph.lean`) for $L(3, 3) = K_3$, paired with the sharp characterization `Papers.arxiv_2106_15668.isMaximumIndepSet_lexGraph_iff_of_sdsLastTerm_eq_one` and `Papers.arxiv_2106_15668.isMaximumIndepSet_lexGraph_iff_of_sdsLastTerm_eq_one_of_lt` ($1 \le m < \binom{n}{2}$ and $p_k = 1$) and the unconditional headline theorem `Papers.arxiv_2106_15668.indepNum_lexGraph` / `Papers.arxiv_2106_15668.card_of_isMaximumIndepSet_lexGraph`.
