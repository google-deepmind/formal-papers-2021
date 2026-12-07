# Subtrees and BC-Subtrees of Maximum Degree $\leq k$ in Trees (`arXiv:2110.03307v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yu Yang, Xiao-xiao Li, Meng-yuan Jin, Long Li, Hua Wang, and Xiao-Dong Zhang, *"Subtrees and BC-subtrees of maximum degree $\leq k$ in trees"*, `arXiv:2110.03307v1` (`ESandBCsdegk.tex`).

All declarations live in `namespace Papers.arxiv_2110_03307` and are re-exported by [`Papers.arxiv_2110_03307`](Papers/arxiv_2110_03307/).

## Source & Attribution

- **Title:** Subtrees and BC-subtrees of maximum degree $\leq k$ in trees
- **Authors:** Yu Yang, Xiao-xiao Li, Meng-yuan Jin, Long Li, Hua Wang, Xiao-Dong Zhang
- **Original source:** [`https://arxiv.org/abs/2110.03307`](https://arxiv.org/abs/2110.03307) (`arXiv:2110.03307v1`, `ESandBCsdegk.tex`)
- **Copyright:** Original paper copyright (c) 2021 the authors
- **License:** Creative Commons Attribution 4.0 International (`CC BY 4.0`, [`https://creativecommons.org/licenses/by/4.0/`](https://creativecommons.org/licenses/by/4.0/); legal code: [`https://creativecommons.org/licenses/by/4.0/legalcode`](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of warranties (CC BY 4.0 Section 5):** The original work is offered as-is and as-available, without representations or warranties of any kind.
- **Adaptation statement:** This repository contains an AI-authored Lean 4 formalization and adaptation of the mathematical definitions, theorems, algorithms, and worked examples from the original paper, with counterexample witnesses and sharp repairs noted in `## Formalization Notes`.
- **Non-endorsement:** No endorsement by the original authors or by arXiv is implied.

## Scope & Module Layout

| Module | Contents |
| --- | --- |
| [`WeightShift.lean`](Papers/arxiv_2110_03307/WeightShift.lean) | Weight-tuple shift algebra (`sumLe`, `sumPosLe`, `evalShift`, `contractStep`, `initVec`) and universal contraction shift identities |
| [`TreeTools.lean`](Papers/arxiv_2110_03307/TreeTools.lean) | Subtree inducedness, vertex/edge cardinalities, `subgraphDegree`, leaf deletion, `attachLeaf`, and `liftInduceSubgraph` |
| [`EdgeSplit.lean`](Papers/arxiv_2110_03307/EdgeSplit.lean) | Sector decomposition `hT.sector v u` / `hT.sector u v` across a tree edge and `glueAcrossEdge` subtree bijection |
| [`Defs.lean`](Papers/arxiv_2110_03307/Defs.lean) | Section 2 generating functions, weights, subtree and BC-subtree predicates, contraction operators (`subtreeContractWeight`, `bcContractOdd`, `bcContractEven`), and initial-weight specializations |
| [`SubtreeTheorems.lean`](Papers/arxiv_2110_03307/SubtreeTheorems.lean) | Theorems 3.1–3.3, Algorithms 1–3 (`algSubtreeGenFun`, `algSubtreeGenFunVert`, `algSubtreeGenFunTwoVerts`), isomorphism congruences, and exact-degree differences |
| [`BCOddEvenTheorems.lean`](Papers/arxiv_2110_03307/BCOddEvenTheorems.lean) | Theorem 5.1 and Algorithm 4 (`algOddRootGenFun`, `algEvenRootGenFun`) for odd/even rooted generating functions |
| [`BCContraction.lean`](Papers/arxiv_2110_03307/BCContraction.lean) | Theorem 5.2 (`bcGenFunContaining_leaf_contraction`, `bcGenFunTwoVerts_leaf_contraction`) |
| [`BCEdgeSplit.lean`](Papers/arxiv_2110_03307/BCEdgeSplit.lean) | Theorems 5.3–5.4 (`bcGenFun_edge_split`, `bcGenFunVert_edge_split`) and initial-weight literal corollaries |
| [`BCPathAndBase.lean`](Papers/arxiv_2110_03307/BCPathAndBase.lean) | Path base cases (`equ:bctwoverticeslongformule`, `equ:bc2twoverticeslongformule`), subsingleton base cases, isomorphism invariance, and exact-degree BC-subtree count differences |
| [`BCAlgorithms.lean`](Papers/arxiv_2110_03307/BCAlgorithms.lean) | Algorithms 5–7 (`algBCGenFun`, `algBCGenFunVert`, `algBCGenFunTwoVerts`), Sec. 5 (`L858–964`) recurrences, correctness proofs, and exact-degree specializations |
| [`Examples.lean`](Papers/arxiv_2110_03307/Examples.lean) | Section 6 Example 1 (`k = 4`, 11-vertex double star `D(4, 5)`): polynomials and counts (`446`, `406`, `165`) |
| [`Example2Defs.lean`](Papers/arxiv_2110_03307/Example2Defs.lean) | Section 6 Example 2 setup (`Ex2Vert`, 15-vertex `ex2Tree`, `ex2Tree_isTree`, induced-subgraph step and edge-split helpers) |
| [`Example2.lean`](Papers/arxiv_2110_03307/Example2.lean) | Section 6 Example 2 (`k = 3`, 15-vertex tree): rooted `o_j`/`e_j` generating functions and counts, `F_{BC_{≤ 3}}`, `η_{BC_{≤ 3}} = 146`, `η_{BC_{≤ 3}}(T; I) = 120`, repaired `F_{BC_{≤ 3}}(T; ...; A, K)` (`66`), and `≠ 42` refutations |
| [`Errata.lean`](Papers/arxiv_2110_03307/Errata.lean) | Counterexamples for the literal source slips documented below and joint non-vacuity witnesses (`nonvacuity_tree_contraction_and_edge_split`, `nonvacuity_eq_path_even`) |

## Source Correspondence

| Compiled TeX Item | Location | Lean 4 Declaration(s) (`Papers.arxiv_2110_03307`) |
| --- | --- | --- |
| Subtree sets `S_{≤ k}(T)`, `S_{≤ k}(T; V_S)`, counts `η_{≤ k}` | Sec. 2, L183–199 | `IsSubtreeMaxDeg`, `IsSubtreeMaxDegContaining`, `subtreeCount`, `subtreeCountContaining` |
| Repaired & literal odd/even rooted subtrees `S_{≤ k, o_j}(T; v)`, `S_{≤ k, e_j}(T; v)` | Sec. 2, L185–190 | `IsOddRootedSubtree`, `IsOddRootedSubtreeLit`, `IsEvenRootedSubtree` |
| BC-subtree sets `S_{BC_{≤ k}}(T)`, `S_{BC_{≤ k}}(T; V_S)`, counts `η_{BC_{≤ k}}` | Sec. 2, L193–199 | `IsBCSubtree`, `IsBCSubtreeMaxDeg`, `IsBCSubtreeMaxDegContaining`, `bcCount`, `bcCountContaining` |
| Subtree weight `ω_k(T_s)` and generating functions `F_{≤ k}(T; f, g)`, `F_{≤ k}(T; f, g; V_S)` | Sec. 2, L204–217 | `subtreeWeight`, `subtreeGenFun`, `subtreeGenFunContaining`, `subtreeGenFunVert`, `subtreeGenFunTwoVerts` |
| Odd/even rooted weights `ω_{k, o_j}^v`, `ω_{k, e_j}^v` and generating functions | Sec. 2, L220–246 | `oddRootWeight`, `evenRootWeight`, `oddRootGenFun`, `evenRootGenFun`, `oddRootGenFunRestricted`, `evenRootGenFunRestricted` |
| BC-subtree weight `ω_{bc}^k(T_2)` and generating functions `F_{BC_{≤ k}}(T; f, g; ...)` | Sec. 2, L249–276 | `bcHalfWeight`, `bcWeight`, `bcGenFun`, `bcGenFunContaining`, `bcGenFunVert`, `bcGenFunTwoVerts` |
| Initial-weight specializations `η_{≤ k}`, `η_{BC_{≤ k}}` | Sec. 2, L278–288 | `subtreeGenFun_init_eq_count`, `subtreeGenFunContaining_init_eq_count`, `bcGenFun_init_eq_count`, `bcGenFunContaining_init_eq_count`, `bcGenFun_init_eq_lit`, `oddRootGenFun_init_eq_card`, `evenRootGenFun_init_eq_card` |
| Subtree contraction `f'` (Eq. (2)) and Theorem 3.1 (`theo:subtreecondes`) | Sec. 3, L296–310 | `subtreeContractWeight`, `subtreeGenFun_leaf_contraction` |
| Theorem 3.2 (`theo:subtreekcontainon`) | Sec. 3, L409–412 | `subtreeGenFunVert_leaf_contraction` (`subtreeGenFunContaining_leaf_contraction`) |
| Theorem 3.3 (`theo:subtreekcontainontwo`) | Sec. 3, L414–417 | `subtreeGenFunTwoVerts_leaf_contraction` |
| Algorithm 1 (`Algorithm:subtreenumaxfixedk`) | Sec. 4, L427–459 | `algSubtreeGenFun`, `algSubtreeGenFun_eq`, `algSubtreeGenFun_init` |
| Algorithm 2 (`Algorithm:subtreenumaxfixedkcontavertex`) | Sec. 4, L462–492 | `algSubtreeGenFunVert`, `algSubtreeGenFunVert_eq`, `algSubtreeGenFunVert_init` |
| Algorithm 3 (`Algorithm:subtreenumaxfixedkconttwovertex`, repaired Step 4) | Sec. 4, L495–536 | `algSubtreeGenFunTwoVerts`, `algSubtreeGenFunTwoVerts_eq`, `algSubtreeGenFunTwoVerts_init` |
| BC contraction `f'_o`, `f'_e` and Theorem 5.1 (`theorem:oddeventransbcmaxk`) | Sec. 5, L546–572 | `bcContractOdd`, `bcContractEven`, `oddRootGenFun_leaf_contraction`, `evenRootGenFun_leaf_contraction` |
| Algorithm 4 (`Algorithm:degreecontibcsubtreecontfixedu`) | Sec. 5, L787–825 | `algOddRootGenFun`, `algEvenRootGenFun`, `algOddRootGenFun_eq`, `algEvenRootGenFun_eq` |
| Theorem 5.2 (`theorem:bcnumcontainfixedtwovertextheor`) | Sec. 5, L830–835 | `bcGenFunTwoVerts_leaf_contraction`, `bcGenFunContaining_leaf_contraction` |
| Theorem 5.3 (`theorem:bcnumcomputingtheor`) | Sec. 5, L839–846 | `bcGenFun_edge_split`, `bcGenFunLit_edge_split_init` |
| Theorem 5.4 (`theorem:bcnumcontainvertextheor`) | Sec. 5, L848–854 | `bcGenFunVert_edge_split`, `bcGenFunLitVert_edge_split_init` |
| Algorithm 5 (`Algorithm:degereekbcsubtreenum`, `equ:ntlongformule`) | Sec. 5, L858–905 | `algBCGenFun`, `algBCGenFun_eq`, `algBCGenFun_edge_split`, `algBCGenFun_init_eq_count` |
| Algorithm 6 (`Algorithm:BCsubtreenumaxfixedkcontavertex`, `equ:bcntlongformule`) | Sec. 5, L909–950 | `algBCGenFunVert`, `algBCGenFunVert_eq`, `algBCGenFunVert_edge_split`, `algBCGenFunVert_init_eq_count` |
| Algorithm 7 (`Algorithm:BCsubtreenumaxfixedkconttwovertex`, `equ:bctwoverticeslongformule`–`equ:bc2twoverticeslongformule`) | Sec. 5, L952–1015 | `bcGenFunTwoVerts_of_eq_path_even`, `bcGenFunTwoVerts_of_eq_path_odd`, `algBCGenFunTwoVerts`, `algBCGenFunTwoVerts_eq`, `algBCGenFunTwoVerts_init_eq_count` |
| Exact max-degree `k` counts `F_{≤ k}(·) - F_{≤ k-1}(·)`, `F_{BC_{≤ k}}(·) - F_{BC_{≤ k-1}}(·)` | Sec. 5, L1017 | `subtreeCount_succ_sub`, `subtreeGenFun_init_succ_sub`, `algSubtreeGenFun_init_succ_sub`, `bcCount_succ_sub`, `bcCountContaining_succ_sub`, `algBCGenFun_init_succ_sub`, `algBCGenFunVert_init_succ_sub`, `algBCGenFunTwoVerts_init_succ_sub` |
| Example 1 (`k = 4`, 11-vertex double star `D(4, 5)`, Fig. 1 / Fig. 1 (contd.)) | Sec. 6, L1021–1042 | `ex1Tree`, `ex1_subtreeGenFunTwoVerts`, `ex1_subtreeCountTwoVerts`, `ex1_subtreeGenFunVert`, `ex1_subtreeCountVert`, `ex1_subtreeGenFun`, `ex1_subtreeCount` |
| Example 2 (`k = 3`, 15-vertex tree, Figs. 2–4): `o_j`/`e_j`, `F_{BC_{≤ 3}}(T)`, `F_{BC_{≤ 3}}(T; I)`, repaired `F_{BC_{≤ 3}}(T; A, K)` | Sec. 6, L1045–1101 | `ex2Tree`, `ex2_oddRootGenFun_0`..`3`, `ex2_evenRootGenFun_0`..`3`, `ex2_oddRootCount_1`..`3`, `ex2_evenRootCount_0`..`3`, `ex2_bcGenFun`, `ex2_bcEdgeGenFun`, `ex2_bcCount`, `ex2_bcGenFunVert`, `ex2_bcCountVert`, `ex2_bcGenFunTwoVerts`, `ex2_bcCountTwoVerts`, `ex2_bcGenFunTwoVerts_paper_poly_ne` |

Section 6 (`L1103–1122`, Figs. `04.eps`–`05.eps`) discusses empirical Monte-Carlo ratios $r_k$ and $\tilde{r}_k$ across 3,000 random trees on $n \in \{30, \dots, 90\}$ vertices and states no formal theorems.

## Formalization Notes

1. **Root leaf exclusion in $\mathcal{S}_{\leq k, o_j}(T; v)$ (`ESandBCsdegk.tex:186`, `arXiv:2110.03307v1`):**
   - Literally quantifying $d_{T_1}(v, l) \equiv 1 \pmod 2$ over *all* $l \in L(T_1)$ forces $d_{T_1}(v, v) = 0$ to be odd whenever $\deg_{T_1}(v) = 1$, making $\mathcal{S}_{\leq k, o_1}(T; v)$ empty (`erratum1a_isOddRootedSubtreeLit_deg_one_false`). Restricting the leaf condition to $l \in L(T_1) \setminus \{v\}$ yields the intended set `IsOddRootedSubtree`, inhabited on `pathGraph 2` (`erratum1a_isOddRootedSubtree_repaired_inhabited`).
   - Likewise, the second equalities in `ESandBCsdegk.tex:244–246` between the sum over all $T_1 \in \mathcal{S}_{\leq k}(T; v)$ (`oddRootGenFun` / `evenRootGenFun`, which satisfy Theorem 5.1) and the sum restricted to $\mathcal{S}_{\leq k, o_j}(T; v)$ / $\mathcal{S}_{\leq k, e_j}(T; v)$ (`oddRootGenFunRestricted` / `evenRootGenFunRestricted`) hold at the initial vertex weights `(1, 0, \dots, 0; y, 0, \dots, 0)` (`oddRootGenFun_init_eq_restricted`, `evenRootGenFun_init_eq_restricted`), but fail for general contracted vertex weights (`erratum1b_oddRootGenFun_ne_restricted`, `erratum1b_evenRootGenFun_ne_restricted`).

2. **Summation domain of $F_{BC_{\leq k}}$ under intermediate contraction weights (`ESandBCsdegk.tex:269,274,830–854`, `arXiv:2110.03307v1`):**
   - When summing literally only over `IsBCSubtreeMaxDeg` (`bcGenFunLit*`), leaf contraction (Theorem 5.2, `L830–835`) and edge splitting (Theorems 5.3–5.4, `L839–854`) fail once non-BC subtrees carry nonzero intermediate weights after leaf contractions (and Theorem 5.2 fails even at initial weights on a 3-vertex path after contracting one end leaf, `erratum2_bcGenFunLitTwoVerts_leaf_contraction_false`, as do Theorems 5.3–5.4 on `pathGraph 2` with contracted weights, `erratum2_bcGenFunLit_edge_split_false`, `erratum2_bcGenFunLitVert_edge_split_false`).
   - Defining `bcGenFun` / `bcGenFunContaining` over all subtrees of maximum degree $\leq k$ on at least $2$ vertices (matching the initial-weight cancellation `bcGenFun_init_eq_lit`, `bcGenFunContaining_init_eq_lit`, `bcGenFunLit_edge_split_init`, `bcGenFunLitVert_edge_split_init`) makes Theorems 5.2–5.4 and Algorithms 5–7 hold unconditionally for all weight functions over any commutative semiring `R`.

3. **Missing double summation in Algorithm 3 Step 4 (`ESandBCsdegk.tex:509`, `arXiv:2110.03307v1`):**
   - Line `509` writes a single sum $\sum_{m=0}^{k-1} f(v_i)_m f(v_j)_m \cdots$ instead of the independent product $(\sum_{m=0}^{k-1} f(v_i)_m)(\sum_{m=0}^{k-1} f(v_j)_m) \cdots$ needed when connecting path endpoints $v_i, v_j$ of degrees $1 \dots k$. `erratum3_alg3_step4_literal_false` gives an explicit counterexample on `pathGraph 2` (`k = 2`), while `algSubtreeGenFunTwoVerts` implements the repaired formula and is proved equal to `subtreeGenFunTwoVerts` (`algSubtreeGenFunTwoVerts_eq`). (In Example 1, `ESandBCsdegk.tex:1039` uses the repaired independent sums.)

4. **Example 2 two-vertex BC-subtree generating function `F_{BC_{\leq 3}}(T; (1,0,0,0; y,0,0,0), z; A, K)` (`ESandBCsdegk.tex:1097,1099`, `arXiv:2110.03307v1`):**
   - At `ESandBCsdegk.tex:1097` (step $P_3$ of `02casedemobcsubtreecontr-2.eps`, Fig. 2 (contd.)), the second path parity factor uses $(y + 0)$ for $\sum_{m=0}^{k-2} f(E)_e^m = \sum_{m=0}^{1} f(E)_e^m$ (for $k = 3$) instead of the contracted even weight at $E$ ($y + y^2 z^2$), yielding the printed polynomial $3y^6 z^8 + 6y^5 z^7 + 9y^5 z^6 + 3y^4 z^6 + 15y^4 z^5 + 6y^3 z^4$ and count $\eta_{BC_{\leq 3}}(T; A, K) = 42$ at `L1099`.
   - With the exact contracted weights from Algorithm 7, `ex2_bcGenFunTwoVerts` proves
     $$6 y^3 z^4 + 15 y^4 z^5 + 6 y^4 z^6 + 9 y^5 z^6 + 12 y^5 z^7 + 3 y^5 z^8 + 6 y^6 z^8 + 6 y^6 z^9 + 3 y^7 z^{10}$$
     and `ex2_bcCountTwoVerts` gives $\eta_{BC_{\leq 3}}(T; A, K) = 66$, while `ex2_bcGenFunTwoVerts_paper_formula_ne`, `ex2_bcGenFunTwoVerts_paper_poly_ne`, and `ex2_bcCountTwoVerts_ne_paper` formally refute the printed value `42` and printed polynomial. All other printed Example 2 polynomials and counts (`F_{\leq 3, o_j/e_j}`, `F_{BC_{\leq 3}}(T)`, `η_{BC_{\leq 3}}(T) = 146`, `F_{BC_{\leq 3}}(T; I)`, `η_{BC_{\leq 3}}(T; I) = 120`, and `F_{BC_{\leq 3}}(T; (1,0,0,0; 1,0,0,0), z)`) are verified identically in `Example2.lean`.
