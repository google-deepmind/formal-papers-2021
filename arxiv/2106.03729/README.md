# Connectedness of Graphs Arising from the Dual Steenrod Algebra

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Author**: Donald M. Larson
- **Publication**: *Journal of Homotopy and Related Structures* **17** (2022), 119–132, DOI `10.1007/s40062-022-00300-3`
- **arXiv**: `arXiv:2106.03729` (staged from the licensed arXiv LaTeX source `main.tex`)

## Source & Attribution

- **Title**: *Connectedness of graphs arising from the dual Steenrod algebra*
- **Author(s)**: Donald M. Larson
- **Copyright**: Copyright © 2021 Donald M. Larson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.03729 (`arXiv:2106.03729`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes all definitions, lemmas, propositions, theorems, corollaries, and worked
examples in Sections 1–5 of `arXiv:2106.03729v1` (`main.tex`) under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` declarations,
zero external megatheorem axioms, and zero open-conjecture hypotheses. Subsection 5.4 of the paper
records open research questions rather than mathematical claims. Every paper declaration lives
strictly inside `namespace Papers.arxiv_2106_03729`.

The ambient mod-$2$ dual Steenrod algebra $\mathcal{A}^* = \mathbb{F}_2[\xi_1, \xi_2, \dots]$ is
modeled on `MvPolynomial ℕ (ZMod 2)` (`AlgebraicTopology.SteenrodHomology`) equipped with its
canonical Milnor `HopfAlgebra (ZMod 2)` structure (`PaperLib.AlgebraicTopology.CharacteristicClass.MilnorHopf`).
For each $n \ge 0$, the truncation ideal
$I(n) = (\xi_1^{2^{n+1}}, \xi_2^{2^n}, \dots, \xi_{n+1}^2, \xi_{n+2}, \xi_{n+3}, \dots)$
(`AlgebraicTopology.SteenrodHomology.truncIdeal n`) is proved to be a `HopfIdeal`, endowing the
quotient $\mathcal{A}^*(n) = \mathcal{A}^* / I(n)$ (`AlgebraicTopology.SteenrodHomology.Truncated n`)
with its quotient `HopfAlgebra (ZMod 2)` structure and canonical finite monomial $\mathbb{F}_2$-basis
(`truncBasis n`). Wood's graphs and Yearwood's upward-oriented digraphs are constructed directly as
`SimpleGraph (WoodVertex n)` and `Digraph (WoodVertex n)` on the $(n + 2)$-element vertex set
$\{2^0, 2^1, \dots, 2^{n+1}\} \subset \mathbb{N}$, using unilateral digraph theory in
`PaperLib.Combinatorics.Digraph.Unilateral` and Dirac's theorem in
`PaperLib.Combinatorics.SimpleGraph.Hamiltonian`.

Three statement discrepancies in the compiled LaTeX source `arXiv:2106.03729v1` (index orientation
between Equation (2) and Lemma 3.2 / Equations (3)–(4); the $(n + 2) / 2$ versus $n / 2$ Dirac
degree threshold in Theorem 1.4 and Subsection 4.3; and carry-free dyadic factorization versus ring
divisibility in Corollary 1.6) are documented alongside compiling counterexamples and repaired
theorems in [`## Formalization Notes`](#formalization-notes) below.

## Module Layout

| Module | Contents |
| :--- | :--- |
| `WoodConstruction.lean` | Vertex set `WoodVertex n` ($\{2^0, \dots, 2^{n+1}\}$), dyadic coefficients `dyadicCoeff` (Equations (2) and (9)), Wood's simple graph `woodGraph` and upward digraph `woodDigraph` (Subsection 2.2), Remark 2.5 (`not_isStronglyConnected_woodDigraph`), edge count via binary digit sums, single-edge monomials $\xi_i^{2^j}$ and top class $\Delta$, bijections `woodExpEquivGraph` and `woodMonomialEquivGraph`, carry-free dyadic factors `IsDyadicFactor`, Yearwood's truncated graph algebra isomorphism `woodGraphAlgebraEquiv` (Remark 2.4), and Section 2 examples (Examples 2.1–2.3). |
| `ConnectednessCriteria.lean` | Ordered $(n+2) \times (n+2)$ adjacency matrices `woodAdjMatrix` and `woodDirAdjMatrix`, Proposition 3.1, Lemma 3.2 (with counterexamples `lem_entry_literal_discrepancy`, `eqns_conn_uni_literal_discrepancy`), Theorem 1.1 (Equation (3)), Proposition 3.3, Theorem 1.3 (Equation (4)), Proposition 4.1, Proposition 4.2, Theorem 1.2, and all Section 3.3 and Subsection 4.3 tree examples (Equations (5)–(8), `exMult2bLift`, `exTree2`). |
| `HamiltonCycles.lean` | Dyadic out-degree, in-degree, and undirected degree formulas (Lemma 4.3), Dirac's theorem recall and bridge (Theorem 4.4), Theorem 1.4 Part 1 at repaired threshold $(n + 2) / 2$ (`isHamiltonian_woodGraph_of_dyadic_degree`) with non-complete witness `exDiracNonComplete2` and counterexamples at $n = 1$, $n = 3$ ($K_{2,3}$), and every $n > 0$ (`thm_ham_literal_counterexample_all_pos`), Theorem 1.4 Part 2 and path uniqueness (Equation (10), `hasDirectedHamiltonPath_woodDigraph_iff`), and Subsection 4.3 Hamilton examples (`exHam3`, `exHam3_degree_zero_lt_repaired_threshold`, `exMult2b`). |
| `HopfInterpretation.lean` | Subsection 5.2 Hopf algebra recalls (`dualSteenrod_comul_xi`, `dualSteenrod_counit_xi_succ`, `dualSteenrod_antipode_recursive`, `dualSteenrod_antipode_formula`, `truncIdeal_isHopfIdeal`), length-$2$ directed paths `LengthTwoDirectedPaths` and Theorem 1.5 Part 1 (`comul_xiTrunc_pow_two_pow_eq_sum_lengthTwoPaths`), bijection `compositionEquivDirectedPath` with `Composition i` and Theorem 1.5 Part 2 (`antipode_xiTrunc_pow_two_pow_eq_sum_directedPaths`) with witness `thm_hopf_witness_xi2_sq`, Corollary 1.6 via carry-free dyadic factors (`isUnilateral_woodDigraph_iff_antipode_dyadicFactor`, `isUnilateral_woodDigraph_iff_exists_antipode_summand_dyadicFactor`), forward ring divisibility (`exists_antipode_summand_dvd_of_isUnilateral`), and ring-divisibility counterexample `cor_hopf_ring_dvd_counterexample`. |

## Source Correspondence

| Source item (`main.tex`) | Lean declaration(s) (`Papers.arxiv_2106_03729.*`) | Notes |
| :--- | :--- | :--- |
| Section 1, Equation (1) & Subsection 5.2 (`lines 126–132, 1544–1583`) | `dualSteenrod_comul_xi`, `dualSteenrod_counit_xi_succ`, `dualSteenrod_antipode_recursive`, `dualSteenrod_antipode_formula`, `truncIdeal_isHopfIdeal` (recalling `PaperLib.AlgebraicTopology.SteenrodHomology.{truncIdeal, Truncated, truncBasis, ...}`) | Milnor Hopf algebra on $\mathcal{A}^*$, ordered-partition antipode formula (Equations (11)–(13)), Hopf ideals $I(n)$, and monomial basis of $\mathcal{A}^*(n)$. |
| Section 1, Equation (2) & Subsection 2.2 (`lines 178–181, 538–777`) | `WoodVertex`, `woodVert`, `dyadicCoeff`, `exp_val_eq_sum_dyadicCoeff`, `truncMonomial_eq_prod_dyadicCoeff`, `woodGraph`, `woodDigraph`, `woodGraph_edgeExp`, `woodGraph_topExp`, `woodMonomialEquivGraph`, `woodGraphAlgebraEquiv`, `not_isStronglyConnected_woodDigraph` | Wood's graph and digraph constructions, Examples 2.1–2.3, Remark 2.4 graph algebra `AlgEquiv`, and Remark 2.5 non-strong-connectivity. |
| Section 3, Proposition 3.1 (`lines 820–827`) | `connected_fin_iff_sum_adjMatrix_pow_pos`, `connected_iff_sum_submatrix_adjMatrix_pow_pos` | Graph connectivity via positivity of $\sum_{t=1}^{m-1} A_G^t$ above the diagonal. |
| Section 3, Lemma 3.2 (`lines 852–861`) | `woodAdjMatrix_apply_of_lt`, `woodDirAdjMatrix_apply_of_lt`, `woodAdjMatrix_apply_eq_testBit_of_lt`, `lem_entry_literal_discrepancy`, `eqns_conn_uni_literal_discrepancy` | Superdiagonal entry $(A_x)_{p, q} = a_{q, p}$ (coefficient of $2^p$ in $r_{q - p}$); see Formalization Notes Item 1. |
| Sections 1 & 3, Theorem 1.1 & Equation (3) (`lines 186–199, 874–891`) | `connTuples`, `connNumber`, `connNumber_eq_sum_woodAdjMatrix_pow`, `connected_woodGraph_iff` | Tuple-sum invariant $C(p, q)$ and connectedness criterion for `woodGraph r`. |
| Section 3, Proposition 3.3 (`lines 920–930`) | `isUnilateral_iff_sum_submatrix_adjMatrix_pow_pos` (using `Digraph.isUnilateral_fin_iff_sum_adjMatrix_pow_pos`) | Unilateral digraph characterization via $\sum_{t=1}^{m-1} A_D^t$. |
| Sections 1 & 3, Theorem 1.3 & Equation (4) (`lines 238–251, 931–963`) | `uniTuples`, `uniNumber`, `uniNumber_eq_sum_woodDirAdjMatrix_pow`, `isUnilateral_woodDigraph_iff` | Strictly increasing tuple-sum invariant $U(p, q)$ and unilaterality criterion for `woodDigraph r`. |
| Section 3.3, Examples (Equations (5)–(8), `lines 964–1052`) | `connNumber_exMult2a`, `uniNumber_exMult2a_zero_one`, `connNumber_exMult2b`, `uniNumber_exMult2b`, `not_connected_and_not_isUnilateral_exMult2bLift` | Exact evaluations on $\xi_1^6 \xi_2 \xi_3 \in \mathcal{A}^*(2)$ and $\xi_1^{15} \xi_3^2 \in \mathcal{A}^*(3)$, plus failure for $n \ge 4$. |
| Section 4.1, Propositions 4.1–4.2 & Theorem 1.2 (`lines 206–212, 1077–1110`) | `isTree_iff_card_edgeFinset`, `isTree_woodGraph_of_connected_iff`, `isTree_woodGraph_iff`, `isTree_woodGraph_exTree2`, `not_isTree_woodGraph_exMult2a` | Tree characterizations via $C(p, q) > 0$ and $\sum_{i=1}^{n+1} \alpha(r_i) = n + 1$, plus Subsection 4.3 tree examples. |
| Section 4.2, Lemma 4.3 (`lines 1139–1162`) | `outDegree_woodDigraph_woodVert`, `inDegree_woodDigraph_woodVert`, `degree_woodGraph_woodVert` | Out-degree, in-degree, and undirected degree of vertex $2^j$ via dyadic coefficients. |
| Sections 1 & 4.2, Theorem 4.4, Theorem 1.4 & Equation (10) (`lines 261–279, 1214–1318`) | `dirac_theorem`, `isHamiltonian_of_card_div_two_le_degree`, `isHamiltonian_woodGraph_of_dyadic_degree`, `thm_ham_literal_counterexample_all_pos`, `eq_ascendingWoodPath_of_isDirectedPath_length`, `hasDirectedHamiltonPath_woodDigraph_iff`, `isHamiltonian_woodGraph_exHam3`, `exHam3_degree_zero_lt_repaired_threshold`, `hasDirectedHamiltonPath_woodDigraph_exMult2b` | Dirac sufficiency at threshold $(n + 2) / 2$ (see Formalization Notes Item 2), directed Hamilton path equivalence with $\xi_1^{2^{n+1}-1} \mid x$, path uniqueness, and Subsection 4.3 examples. |
| Sections 1 & 5.3, Theorem 1.5 (`lines 289–302, 1588–1701`) | `comul_xiTrunc_pow_two_pow_eq_sum_lengthTwoPaths`, `compositionEquivDirectedPath`, `antipode_xiTrunc_pow_two_pow_eq_sum_directedPaths`, `thm_hopf_witness_xi2_sq` | Graph-theoretic formulas for $\Delta(\xi_i^{2^j})$ and $c(\xi_i^{2^j})$ in $\mathcal{A}^*(n)$, with concrete witness $\xi_2^2 \in \mathcal{A}^*(2)$. |
| Sections 1 & 5.3, Corollary 1.6 (`lines 306–314, 1703–1727`) | `isUnilateral_woodDigraph_iff_antipode_dyadicFactor`, `isUnilateral_woodDigraph_iff_exists_antipode_summand_dyadicFactor`, `exists_antipode_summand_dvd_of_isUnilateral`, `cor_hopf_ring_dvd_counterexample` | Unilaterality equivalence via carry-free dyadic factors of $x$ among summands of $c(\xi_i^{2^j})$ (see Formalization Notes Item 3). |

## Formalization Notes

Three minor statement discrepancies in `main.tex` (`arXiv:2106.03729v1`)
are resolved with compiling standard-Lean-axioms counterexamples and sharp repaired theorems:

### 1. Subscript and Bit-Index Orientation in Lemma 3.2 (`main.tex:852–861`) and Equations (3)–(4) (`main.tex:186–199, 238–251`)

- **Context (`arXiv:2106.03729v1`)**: In Section 1, Equation (2) (`main.tex:178–181`) writes
  $$r_i = \sum_{m=0}^{n+1-i} a_{n+1-m,\; n+1-i-m}\, 2^{n+1-i-m},$$
  so $a_{p', q'}$ carries its **larger** index first ($p' > q'$) and denotes the coefficient of $2^{q'}$ in $r_{p' - q'}$ (consistent with Theorem 1.4, Lemma 4.3, Equation (9), and the coefficient table at `main.tex:1374–1381`). In Lemma 3.2 (`main.tex:852–861`), for $0 \le p < q \le n + 1$, the printed text writes $(A_x)_{p, q} = a_{p, q}$ as the coefficient of $2^q$ in $r_{p - q}$, and Equations (3)–(4) write $a_{\min(p_{k-1}, p_k), \max(p_{k-1}, p_k)}$ and $a_{p_{k-1}, p_k}$. Under Wood's construction, vertices $2^p$ and $2^q$ ($p < q$) are joined iff $\xi_{q - p}^{2^p}$ appears in $x$, so $(A_x)_{p, q}$ is the coefficient of $2^p$ in $r_{q - p}$, namely $a_{q, p}$.
- **Counterexamples**: `Papers.arxiv_2106_03729.lem_entry_literal_discrepancy` and `Papers.arxiv_2106_03729.eqns_conn_uni_literal_discrepancy` (`ConnectednessCriteria.lean`) verify on $x = \xi_1 \in \mathcal{A}^*(0)$ ($n = 0, r_1 = 1$) at $(p, q) = (0, 1)$ that `woodGraph` is connected, `woodDigraph` is unilateral, and $(A_x)_{0, 1} = 1$, whereas bit $q = 1$ of $r_1 = 1$, `dyadicCoeff _ (min 0 1) (max 0 1)`, and both literal printed sums in Equations (3)–(4) vanish.
- **Repaired theorems**: `Papers.arxiv_2106_03729.woodAdjMatrix_apply_of_lt`, `woodDirAdjMatrix_apply_of_lt`, `connected_woodGraph_iff`, and `isUnilateral_woodDigraph_iff` prove Lemma 3.2 and Theorems 1.1 and 1.3 with the consistent $a_{\text{high}, \text{low}}$ ordering `(q, p)`, `(max ..., min ...)`, and `(p_k, p_{k-1})`, reproducing all numerical values in Subsection 3.3 (`connNumber_exMult2a`, `connNumber_exMult2b`, `uniNumber_exMult2b`).

### 2. Dirac Degree Threshold $(n + 2) / 2$ Versus $n / 2$ in Theorem 1.4 (`main.tex:263–273, 1117–1125, 1214–1245`) and Subsection 4.3 (`main.tex:1366–1427`)

- **Context (`arXiv:2106.03729v1`)**: Theorem 4.4 (`main.tex:1214–1220`) states Dirac's theorem with $n = |V_G|$ ($\deg(v) \ge n / 2$ for $|V_G| \ge 3$). For $x \in \mathcal{A}^*(n)$, the vertex set $V_x = \{2^0, 2^1, \dots, 2^{n+1}\}$ has cardinality $|V_x| = n + 2$, so Dirac's theorem requires $\deg(2^j) \ge (n + 2) / 2$ rather than the printed threshold $n / 2$. At the printed threshold $n / 2$, the implication fails for every $n > 0$ (e.g., for $n = 1$, the path $x = \xi_1^3 \in \mathcal{A}^*(1)$ has degrees $1, 2, 1 \ge 1/2$ and no Hamilton cycle; for $n = 3$, $x = \xi_1^2 \xi_2^3 \xi_3^3 \xi_4 \in \mathcal{A}^*(3) \cong K_{2, 3}$ has degrees $3, 3, 2, 2, 2 \ge 3/2$ and no $5$-cycle). The worked example $x = \xi_1^6 \xi_2^6 \xi_3 \xi_4 \in \mathcal{A}^*(3)$ in Subsection 4.3 (`main.tex:1366–1427`) has vertex degrees $(2, 2, 3, 3, 2)$, which fall below $(n + 2) / 2 = 5 / 2$ (`exHam3_degree_zero_lt_repaired_threshold`), yet it is genuinely Hamiltonian via the explicit $5$-cycle $2^1, 2^2, 2^4, 2^0, 2^3, 2^1$ (`isHamiltonian_woodGraph_exHam3`).
- **Counterexamples**: `Papers.arxiv_2106_03729.thm_ham_literal_counterexample_one` ($n = 1$), `thm_ham_literal_counterexample_three_k23` ($n = 3$, $K_{2, 3}$), and `thm_ham_literal_counterexample_all_pos` (every $n > 0$) in `HamiltonCycles.lean`.
- **Repaired theorems**: `Papers.arxiv_2106_03729.isHamiltonian_woodGraph_of_dyadic_degree` and `isHamiltonian_woodGraph_of_two_mul_dyadic_degree` establish Theorem 1.4 Part 1 at the sharp Dirac threshold $(n + 2) / 2$, with non-complete witness `isHamiltonian_woodGraph_exDiracNonComplete2` ($\xi_1^7 \xi_2^3 \in \mathcal{A}^*(2)$).

### 3. Carry-Free Dyadic Factorization Versus Ring Divisibility in Corollary 1.6 (`main.tex:306–314, 1703–1727`)

- **Context (`arXiv:2106.03729v1`)**: The proof of Corollary 1.6 (`main.tex:1716–1727`) identifies a directed path from $2^j$ to $2^{j+i}$ in $x^{\mathrm{dir}}$ with the corresponding path monomial summand of $c(\xi_i^{2^j})$ appearing "as a factor of $x$". Because multiplication in $\mathcal{A}^*(n)$ performs dyadic carries ($\xi_k^{2^q} \cdot \xi_k^{2^q} = \xi_k^{2^{q+1}}$, Remark 2.4, `main.tex:697–721`), subdigraph containment $m^{\mathrm{dir}} \subseteq x^{\mathrm{dir}}$ corresponds to **carry-free dyadic factorhood** (`IsDyadicFactor`) rather than ordinary ring divisibility $m \mid x$ in $\mathcal{A}^*(n)$. For $x = \xi_1^2 \xi_2 \in \mathcal{A}^*(1)$, every antipode $c(\xi_i^{2^j})$ ($c(\xi_1) = \xi_1$, $c(\xi_1^2) = \xi_1^2$, $c(\xi_2) = \xi_2 + \xi_1^3$) has a summand dividing $x$ in the ring $\mathcal{A}^*(1)$ (since $\xi_1 \cdot (\xi_1 \xi_2) = \xi_1^2 \xi_2$), yet $x^{\mathrm{dir}}$ has arcs $1 \to 4$ and $2 \to 4$ only and is not unilateral.
- **Counterexample**: `Papers.arxiv_2106_03729.cor_hopf_ring_dvd_counterexample` (`HopfInterpretation.lean`).
- **Repaired theorems**: `Papers.arxiv_2106_03729.isUnilateral_woodDigraph_iff_antipode_dyadicFactor` and `isUnilateral_woodDigraph_iff_exists_antipode_summand_dyadicFactor` establish the full equivalence via `IsDyadicFactor`, while `exists_antipode_summand_dvd_of_isUnilateral` establishes the unconditional forward implication to ordinary ring divisibility `∣` in `Truncated n`.
