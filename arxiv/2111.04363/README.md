# The Restrained Double Roman Domination and Graph Operations (`arXiv:2111.04363v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *The restrained double Roman domination and graph operations* by Zhipeng
Gao, Changqing Xi, and Jun Yue (`arXiv:2111.04363v1`), verified under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) and no additional axioms.

## Formalization Notes

The notes below record statement discrepancies and implicit boundary hypotheses identified while
formalizing *The restrained double Roman domination and graph operations* by Zhipeng Gao, Changqing
Xi, and Jun Yue (`arXiv:2111.04363v1`, `The-restrained-double-Roman-domination-number-and-graph-operations.tex`)
under standard Lean axioms. Each item below cites the compiled source location in
`arXiv:2111.04363v1`, explains the mathematical discrepancy under the paper's definitions, links the
verified Lean counterexample(s), and identifies the amended theorem proved in
`Papers.arxiv_2111_04363`.

---

### 1. Congruence Condition in $\gamma_{rdR}(P_2 \times C_{2n+1})$ (Section 4, Theorem 4.5)

- **Source location**: `arXiv:2111.04363v1`, Section 4, Theorem 4.5
  (`The-restrained-double-Roman-domination-number-and-graph-operations.tex`, lines 372–385).
- **Source statement**: For $n \ge 1$,
  $$\gamma_{rdR}(P_2 \times C_{2n+1}) = \begin{cases} 4n + 2, & n \equiv 0 \pmod{6}, \\ 4n + 4, & \text{otherwise.} \end{cases}$$
- **Note**: As noted in the paper's proof (line 384), $P_2 \times C_{2n+1}$ is isomorphic to
  the cycle $C_{4n+2}$. By Proposition 4.1(2) (``, lines 329–338), $\gamma_{rdR}(C_m) =
  m$ holds if and only if $m \equiv 0 \pmod{3}$, and equals $m + 2$ otherwise. Substituting
  $m = 4n + 2$ yields
  $$4n + 2 \equiv 0 \pmod{3} \iff n + 2 \equiv 0 \pmod{3} \iff n \equiv 1 \pmod{3},$$
  rather than $n \equiv 0 \pmod{6}$. The stated condition differs from the true value in both
  directions:
  - At $n = 1$ ($1 \not\equiv 0 \pmod{6}$), $P_2 \times C_3 \cong C_6$ has
    $\gamma_{rdR}(P_2 \times C_3) = 6 \ne 8 = 4(1) + 4$.
  - At $n = 6$ ($6 \equiv 0 \pmod{6}$), $P_2 \times C_{13} \cong C_{26}$ has
    $\gamma_{rdR}(P_2 \times C_{13}) = 28 \ne 26 = 4(6) + 2$.
- **Lean counterexamples**:
  - `Papers.arxiv_2111_04363.pathGraph_two_tensorProd_cycleGraph_three_counterexample`
    (`Papers/arxiv_2111_04363/CardinalProduct.lean`)
  - `Papers.arxiv_2111_04363.pathGraph_two_tensorProd_cycleGraph_thirteen_counterexample`
    (`Papers/arxiv_2111_04363/CardinalProduct.lean`)
- **Formalized statement**:
  `Papers.arxiv_2111_04363.restrainedDoubleRomanDominationNumber_pathGraph_two_tensorProd_oddCycle`
  proves that for every $n \ge 1$,
  $$\gamma_{rdR}(P_2 \times C_{2n+1}) = \begin{cases} 4n + 2, & n \equiv 1 \pmod{3}, \\ 4n + 4, & \text{otherwise.} \end{cases}$$

---

### 2. Star-Corona Case $p = 1$ or $q = 1$ in $\gamma_{rdR}(K_{p,q} \odot K_1)$ (Section 5, Proposition 5.10)

- **Source location**: `arXiv:2111.04363v1`, Section 5, Proposition 5.10, ``
  (`The-restrained-double-Roman-domination-number-and-graph-operations.tex`, lines 745–775; also
  referenced in the sharpness summary on line 777).
- **Source statement**: For complete bipartite graphs $K_{p,q}$ ($p, q \ge 1$),
  $$\gamma_{rdR}(K_{p,q} \odot K_1) = \begin{cases} 3(p + q), & \text{if } p = 1 \text{ or } q = 1, \\ 2(p + q + 1), & \text{otherwise.} \end{cases}$$
- **Note**: In Case 1 of the proof (line 758), $K_{1,q} \odot K_1$ is identified with the
  wounded spider $ws(1, q, q - 1)$ obtained by subdividing $q - 1$ edges of $K_{1,q}$. Under the
  definition in Section 1 (line 71), attaching a pendant leaf to the center of $K_{1,q}$ and to each
  of its $q$ leaves produces a tree of order $2(q + 1)$ obtained by subdividing $q$ of the $q + 1$
  edges of $K_{1,q+1}$, i.e., $ws(1, q + 1, q)$ rather than $ws(1, q, q - 1)$. When $p = q = 1$,
  $K_{1,1} \odot K_1 \cong P_4$ indeed has $\gamma_{rdR} = 6 = 3(1 + 1)$. However, when $p = 1$ and
  $q \ge 2$ (or symmetrically $q = 1$ and $p \ge 2$), assigning $0$ to the center $u_1$ and to
  $v_2, \dots, v_q$ (which induce a connected $K_{1,q-1}$ subgraph in $V_0$ with no isolated
  vertices), $2$ to $u'_1$ and $v_1$, $1$ to $v'_1$, and $3$ to $v'_2, \dots, v'_q$ gives a valid
  RDRD-function of weight $3q + 2 = 3(1 + q) - 1$. In particular, at $p = 1, q = 2$,
  $K_{1,2} \odot K_1 \cong P_3 \odot K_1$ has $\gamma_{rdR}(K_{1,2} \odot K_1) = 8 \ne 9 = 3(1 +
  2)$, matching Theorem 5.7 (``) at $n = 3$. Consequently, in the sharpness remark on
  line 777, $K_1$ and $K_2 = K_{1,1}$ attain the upper bound $3n$ of Theorem 5.2, whereas $K_{1,q}$
  for $q \ge 2$ gives $3n - 1$.
- **Lean counterexample**:
  `Papers.arxiv_2111_04363.completeBipartiteGraph_corona_unit_counterexample_one_two`
  (`Papers/arxiv_2111_04363/Corona.lean`)
- **Formalized statement**:
  `Papers.arxiv_2111_04363.restrainedDoubleRomanDominationNumber_completeBipartiteGraph_corona_unit`
  proves that for all $p, q \ge 1$,
  $$\gamma_{rdR}(K_{p,q} \odot K_1) = \begin{cases} 6, & p = 1 \text{ and } q = 1, \\ 3(p + q) - 1, & (p = 1 \text{ and } q \ge 2) \text{ or } (q = 1 \text{ and } p \ge 2), \\ 2(p + q + 1), & p \ge 2 \text{ and } q \ge 2. \end{cases}$$

---

### 3. Isolated Vertices in General and Iterated Coronas (Section 5, Theorems 5.1 and 5.11)

- **Source locations**:
  - `arXiv:2111.04363v1`, Section 5, Theorem 5.1
    (`The-restrained-double-Roman-domination-number-and-graph-operations.tex`, lines 587–593).
  - `arXiv:2111.04363v1`, Section 5, Theorem 5.11
    (`The-restrained-double-Roman-domination-number-and-graph-operations.tex`, lines 779–796).
- **Source statements**:
  - Theorem 5.1: *"For any connected graphs $G$ and any $H \ncong K_1$, then
    $\gamma_{rdR}(G \odot H) = 3n$, where $n = |V(G)|$."*
  - Theorem 5.11: *"For any graph $G$, $\gamma_{rdR}((G \odot K_1) \odot K_1) = 5n$, where
    $n = |V(G)|$."*
- **Note**:
  - In Theorem 5.1, the proof's upper-bound construction (line 592) assigns $3$ to every vertex of
    $G$ and $0$ to every fiber vertex in the $n$ copies of $H$. Under this assignment, $V_0$ is the
    disjoint union of $n$ copies of $H$, which contains no isolated vertices if and only if $H$ has
    no isolated vertices. If $H$ has $|V(H)| \ge 2$ ($H \ncong K_1$) and contains an isolated
    vertex, that fiber vertex has degree $1$ in $G \odot H$ and cannot receive label $0$ under an
    RDRD-function unless its base neighbor in $G$ also receives $0$. For connected $G = P_2$
    ($n = 2$) with $H = \overline{K_2}$ ($|V(H)| = 2$) or $H = P_2 \oplus P_1$ ($|V(H)| = 3$,
    $\Delta(H) = 1$), $\gamma_{rdR}(G \odot H) = 8 \ne 6 = 3n$. (If *"connected graphs"* in line 588
    is read as applying to $H$ as well as $G$, then any connected $H$ with $|V(H)| \ge 2$ is
    isolate-free and the formula holds.)
  - In Theorem 5.11, the proof's upper-bound construction (lines 783–793) assigns $0$ to every base
    vertex $u_i \in V(G)$ and $1$ or $2$ to all corona vertices. Whenever $u_i$ is isolated in $G$,
    none of its corona neighbors receives $0$, so $u_i$ is isolated in $V_0$; in fact, the 4-vertex
    gadget over any isolated vertex of $G$ forms a connected component isomorphic to $P_4$ with
    $\gamma_{rdR}(P_4) = 6$ rather than $5$. Even for connected $G = P_1 \cong K_1$ ($n = 1$),
    $\gamma_{rdR}((P_1 \odot K_1) \odot K_1) = 6 \ne 5$, and for $G = P_2 \oplus P_1$ ($n = 3$,
    $\Delta(G) = 1$), $\gamma_{rdR}((G \odot K_1) \odot K_1) = 16 \ne 15$.
- **Lean counterexamples**:
  - `Papers.arxiv_2111_04363.corona_thm51_counterexample_edgeless` and
    `Papers.arxiv_2111_04363.corona_thm51_counterexample_k2_disj_k1`
    (`Papers/arxiv_2111_04363/Corona.lean`)
  - `Papers.arxiv_2111_04363.iterated_corona_unit_counterexample_k1` and
    `Papers.arxiv_2111_04363.iterated_corona_unit_counterexample_k2_disj_k1`
    (`Papers/arxiv_2111_04363/Corona.lean`)
- **Amended statements**:
  - For Theorem 5.1, `Papers.arxiv_2111_04363.restrainedDoubleRomanDominationNumber_corona_of_not_isIsolated`
    proves $\gamma_{rdR}(G \odot H) = 3|V(G)|$ for any finite graph $G$ (without requiring $G$ to be
    connected) and any finite graph $H$ with $|V(H)| \ge 2$ and no isolated vertices, and
    `Papers.arxiv_2111_04363.restrainedDoubleRomanDominationNumber_corona_of_connected` specializes
    this to connected nontrivial $H$.
  - For Theorem 5.11,
    `Papers.arxiv_2111_04363.restrainedDoubleRomanDominationNumber_iterated_corona_unit_eq` proves
    the exact general identity
    $$\gamma_{rdR}((G \odot K_1) \odot K_1) = 5|V(G)| + |\{u \in V(G) \mid u \text{ is isolated in } G\}|$$
    for every finite graph $G$, with isolate-free and connected nontrivial specializations
    `restrainedDoubleRomanDominationNumber_iterated_corona_unit_of_not_isIsolated` and
    `restrainedDoubleRomanDominationNumber_iterated_corona_unit_of_connected`.

---

### 4. Implicit Order and Positive-Degree Hypotheses in Product Bounds (Section 3, Observation 3.3 & Section 4, Observation 4.2)

- **Source locations**:
  - `arXiv:2111.04363v1`, Section 3, Observation 3.3, ``
    (`The-restrained-double-Roman-domination-number-and-graph-operations.tex`, lines 180–185).
  - `arXiv:2111.04363v1`, Section 4, Observation 4.2
    (`The-restrained-double-Roman-domination-number-and-graph-operations.tex`, lines 341–350).
- **Note**:
  - In Observation 3.3 and Observation 4.2, the proofs derive the upper bound $\le 2nm - 2$ by
    applying Theorem 3.2 (``, line 177: $\gamma_{rdR}(G) \le 2|V(G)| - 2$ for connected
    graphs of order $|V(G)| \ge 3$) to $G \boxtimes H$ and $G \times H$ of order $nm$, leaving the
    order condition $nm \ge 3$ implicit. For connected $G = P_2$ ($n = 2$) and $H = P_1$ ($m = 1$),
    $P_2 \boxtimes P_1 \cong K_2$ is connected of order $nm = 2$ with
    $\gamma_{rdR}(P_2 \boxtimes P_1) = 3 > 2 = 2(2)(1) - 2$. Similarly, for $G = H = P_1$,
    $P_1 \times P_1 \cong P_1$ is connected of order $nm = 1$ with
    $\gamma_{rdR}(P_1 \times P_1) = 2 > 0 = 2(1)(1) - 2$. (By contrast, when $G \times H$ is
    connected and $|V(G \times H)| \ge 2$, both factors must have order at least $2$, so $nm \ge 4
    \ge 3$ holds automatically.)
  - In Observation 4.2, the proof derives the lower bound
    $\gamma_{rdR}(G \times H) \ge \lceil 3nm / (\Delta(G)\Delta(H) + 1) \rceil$ by quoting
    Volkmann's bound $\gamma_{dR}(K) \ge \lceil 3|V(K)| / (\Delta(K) + 1) \rceil$ for graphs with
    $\Delta(K) \ge 1$ (line 348) and substituting $\Delta(G \times H) = \Delta(G)\Delta(H)$. When
    one factor is edgeless, $\Delta(G)\Delta(H) = 0$ so Volkmann's hypothesis $\Delta(G \times H)
    \ge 1$ is not met: for $G = \overline{K_2}$ ($n = 2$, $\Delta(G) = 0$) and $H = C_3$ ($m = 3$,
    $\Delta(H) = 2$), $G \times H \cong \overline{K_6}$ has $\gamma_{rdR}(G \times H) = 12$, whereas
    $\lceil 3 \cdot 6 / (0 \cdot 2 + 1) \rceil = 18$.
- **Lean counterexamples**:
  - `Papers.arxiv_2111_04363.strongProd_obs_upper_counterexample`
    (`Papers/arxiv_2111_04363/StrongProduct.lean`)
  - `Papers.arxiv_2111_04363.tensorProd_obs_lower_counterexample` and
    `Papers.arxiv_2111_04363.tensorProd_obs_upper_counterexample`
    (`Papers/arxiv_2111_04363/CardinalProduct.lean`)
- **Amended statements**:
  - `Papers.arxiv_2111_04363.restrainedDoubleRomanDominationNumber_strongProd_le_two_mul_card_sub_two`
    and `Papers.arxiv_2111_04363.restrainedDoubleRomanDominationNumber_strongProd_obs_bounds`
    include `3 ≤ Fintype.card V * Fintype.card W` (while the lower bound
    `two_mul_max_packing_domination_le_strongProd` holds for all finite graphs without connectivity
    or order restrictions).
  - `Papers.arxiv_2111_04363.ceil_three_mul_card_div_maxDegree_mul_add_one_le_tensorProd` includes
    `1 ≤ G.maxDegree` and `1 ≤ H.maxDegree`, and
    `Papers.arxiv_2111_04363.restrainedDoubleRomanDominationNumber_tensorProd_le_two_mul_card_sub_two`
    (together with its `[Nontrivial (V × W)]` variant
    `restrainedDoubleRomanDominationNumber_tensorProd_le_two_mul_card_sub_two_of_nontrivial`) makes
    the order condition explicit.

## Source & Attribution

- **Title**: *The restrained double Roman domination and graph operations*
- **Author(s)**: Zhipeng Gao, Changqing Xi, Jun Yue
- **Copyright**: Copyright © 2021 Zhipeng Gao, Changqing Xi, Jun Yue (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.04363 (`arXiv:2111.04363v1`, submitted 2021-11-08); arXiv math.CO (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint `arXiv:2111.04363v1`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every section and theorem of `arXiv:2111.04363v1` (Sections 1–5) is formalized on `SimpleGraph` and
Turing-machine complexity carriers (`Turing.FinTM2` / `Computability.IsNPComplete`), including all
cited graph-theoretic bounds used in the proofs (Imrich–Klavžar strong-product domination bounds,
Mojdeh–Masoumi–Volkmann's $2n - 2$ bound and path/cycle formulas, Volkmann's maximum-degree bound,
and Anu–Lakshmanan's double Roman domination formulas on cycle, complete bipartite, and iterated
coronas). Where a source statement requires a repaired congruence or an explicit isolate-freeness,
order, or positive-degree condition, both the sharp amended theorem and compiling counterexamples to
the unamended statement are formalized; see `## Formalization Notes`.

## Section-to-Module Mapping

All declarations live in `namespace Papers.arxiv_2111_04363` and are re-exported by
[`Papers/arxiv_2111_04363.lean`](Papers/arxiv_2111_04363/):

| Source section (`arXiv:2111.04363v1`) | Module | Key formalized results |
|:--- |:--- |:--- |
| Section 1 (Introduction), Section 3 Theorem 3.2 (``), Section 4 Proposition 4.1 (``) & Volkmann's bound | [`Defs.lean`](Papers/arxiv_2111_04363/Defs.lean) | `IsDoubleRomanDominating`, `IsRestrainedDoubleRomanDominating`, `isRestrainedDoubleRomanDominating_iff_forall_not_isIsolated`, `drdWeight`, `drdLayer`, `doubleRomanDominationNumber`, `restrainedDoubleRomanDominationNumber`, spanning-subgraph antitonicity, isomorphism invariance, disjoint-sum additivity, $\gamma_{rdR}(G) \le 2n - 2$, $\lceil 3n / (\Delta(G) + 1) \rceil \le \gamma_{dR}(G)$, and exact values on $\overline{K_n}$, $K_n$, $P_n$, and $C_n$ |
| Section 2 (Complexity Result, Theorem 2.1) | [`ComplexityBasic.lean`](Papers/arxiv_2111_04363/ComplexityBasic.lean), [`Complexity.lean`](Papers/arxiv_2111_04363/Complexity.lean) | `RDRDDecisionInstance`, `encodeRDRDDecision`, `rdrdDecisionLanguage`, `chordalRDRDDecisionLanguage`, $\mathrm{NP}$ membership (`chordalRDRDDecisionLanguage_inNP`), `x3cChordalGraph` & PEO chordality (`isChordal_x3cChordalGraph`), polynomial-time many-one reduction from `X3C` (`polyTimeManyOneReducible_exactThreeCover_chordalRDRD`), and $\mathrm{NP}$-completeness (`chordalRDRDDecisionLanguage_isNPComplete`, `rdrdDecisionLanguage_isNPComplete`) |
| Section 3 (Strong Product: Theorem 3.1 ``, Observation 3.3 ``, Lemma 3.4 ``, Theorem 3.5 ``, Lemma 3.6 ``, Theorem 3.7 ``) | [`StrongProduct.lean`](Papers/arxiv_2111_04363/StrongProduct.lean) | `dominationNumber_strongProd_bounds`, `restrainedDoubleRomanDominationNumber_strongProd_obs_bounds`, `strongProdRDRD`, `restrainedDoubleRomanDominationNumber_strongProd_le_of_isMinRDRDFunction`, `restrainedDoubleRomanDominationNumber_strongProd_le_mul_sub_six`, universal-vertex & $C_3 \boxtimes C_3$ sharpness witnesses, `strongProdColWeight_triple_ge_three`, `strongProdColWeight_ends_ge_three`, and `restrainedDoubleRomanDominationNumber_pathGraph_strongProd` |
| Section 4 (Cardinal Product: Observation 4.2, Theorem 4.3, Corollary 4.4 ``, Theorem 4.5, Lemma 4.6 ``, Theorem 4.7) | [`CardinalProduct.lean`](Papers/arxiv_2111_04363/CardinalProduct.lean) | `maxDegree_tensorProd`, `ceil_three_mul_card_div_maxDegree_mul_add_one_le_tensorProd`, `restrainedDoubleRomanDominationNumber_tensorProd_le_two_mul_card_sub_two`, `pathGraphTwoTensorProdIsoSum`, `restrainedDoubleRomanDominationNumber_pathGraph_two_tensorProd_of_isTree`, `restrainedDoubleRomanDominationNumber_pathGraph_two_tensorProd_of_forall_isCycle_even`, `restrainedDoubleRomanDominationNumber_pathGraph_two_tensorProd_pathGraph`, `pathGraphTwoTensorProdOddCycleIso`, `restrainedDoubleRomanDominationNumber_pathGraph_two_tensorProd_oddCycle`, `c3TensorColWeight_lembag`, and `restrainedDoubleRomanDominationNumber_cycleGraph_three_tensorProd` |
| Section 5 (Corona Operator: Theorems 5.1–5.3 ``, Theorems 5.8–5.9 ``/``, Proposition 5.10 ``, Theorem 5.11) | [`Corona.lean`](Papers/arxiv_2111_04363/Corona.lean) | `restrainedDoubleRomanDominationNumber_corona_of_not_isIsolated`, `restrainedDoubleRomanDominationNumber_corona_of_connected`, `restrainedDoubleRomanDominationNumber_corona_unit_bounds`, `restrainedDoubleRomanDominationNumber_top_corona_unit`, `doubleRomanDominationNumber_completeBipartiteGraph_corona_unit`, `restrainedDoubleRomanDominationNumber_completeBipartiteGraph_corona_unit`, `doubleRomanDominationNumber_iterated_corona_unit`, and `restrainedDoubleRomanDominationNumber_iterated_corona_unit_eq` |
| Section 5 (Cycle and Path Coronas: Theorem 5.4 ``, Lemma 5.5 ``, Theorem 5.6 ``, Claims 5.1–5.2 ``/``, Theorem 5.7 ``) | [`CoronaCyclePath.lean`](Papers/arxiv_2111_04363/CoronaCyclePath.lean) | `seven_le_coronaUnitWeight_triple_cycleGraph`, `seven_le_coronaUnitWeight_triple_pathGraph`, `doubleRomanDominationNumber_cycleGraph_corona_unit`, `cycleGraph_corona_unit_claim_ge_nine`, `cycleGraph_corona_unit_claim_card_eq_eight`, `restrainedDoubleRomanDominationNumber_cycleGraph_corona_unit`, and `restrainedDoubleRomanDominationNumber_pathGraph_corona_unit` |
