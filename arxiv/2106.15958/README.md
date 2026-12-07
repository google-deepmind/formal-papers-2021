# Formalization of `arXiv:2106.15958v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of U. A. Rozikov and S. S. Xudayarov, *Quadratic non-stochastic operators: Examples of splitted chaos* (`arXiv:2106.15958v1`).

## Formalization Notes

The following discrepancies were identified when formalizing the compiled source `RX-nsQSO.tex` (`arXiv:2106.15958v1`) in Lean 4. Every entry below is backed by a compiling Lean counterexample on the paper's canonical simplex / planar carriers and a proved amended statement.

### 1. Section 3, Remark 3: Coordinate order in the logistic trajectory

- **Source location (`arXiv:2106.15958v1`)**: `RX-nsQSO.tex`, lines 495–496 (Eq. (3.4) and Remark 3).
- **Note**: For Eq. (3.4), $x' = x^2 + 2bxy + y^2$ and $y' = 2(1-b)xy$, the text writes that for $(x_0, 1 - x_0) \in S^1$, the trajectory has the form $(x_n, 1 - x_n)$ where $x_{n+1} = g_\mu(x_n)$ with $\mu = 2(1-b)$. In fact, substituting $x + y = 1$ gives $y' = 2(1-b)y(1-y) = g_\mu(y)$, so it is the **second** coordinate $y_n$ that follows $g_\mu$, while the first coordinate satisfies $x_n = 1 - y_n$. At $(0, 1) \in S^1$, Eq. (3.4) maps $(0, 1) \mapsto (1, 0)$, whereas $(g_\mu(0), 1 - g_\mu(0)) = (0, 1)$.
- **Lean counterexample**: `Papers.arxiv_2106_15958.oneDimCubic_remark3_coord_counterexample` (`OneDimQnSO.lean`).
- **Formalized statement**: `Papers.arxiv_2106_15958.quadOp_oneDimCubic_one_one_iterate_eq` and `Papers.arxiv_2106_15958.isTopologicalConjugacy_oneDimCubic_one_one_logistic` (`OneDimQnSO.lean`), proving that $V^n(1 - y_0, y_0) = (1 - g_\mu^n(y_0), g_\mu^n(y_0))$ via the second-coordinate homeomorphism `Papers.arxiv_2106_15958.simplexTwoHomeomorphIccSnd`.

### 2. Section 3 (Remark 3) & Section 4.1 (Eq. (4.3), Remark 4): Devaney chaos across periodic windows

- **Source location (`arXiv:2106.15958v1`)**: `RX-nsQSO.tex`, lines 496–497 (Remark 3), lines 543–544 (Eq. (4.3)), and lines 569–578 (Remark 4).
- **Note**: The text states that Eq. (3.4) generates a chaotic (Devaney chaotic, per Section 1) dynamical system for every $b \in [-1, -0.784975)$ ($\mu \in (3.56995, 4]$), and similarly that for every $a \in (1.56995, 2]$ the restriction of Eq. (4.1) to each invariant leaf $M_0, M_1, M_\omega$ is Devaney chaotic. However, the interval $(3.56995, 4]$ contains open periodic windows, such as the period-$3$ window containing $\mu = 479/125 = 3.832$ (corresponding to $b = -229/250 \in [-1, -0.784975)$ and $a = 229/125 \in (1.56995, 2]$). At this parameter, `logisticMap (479/125)` has a forward-invariant union of three closed intervals trapping an open set, so topological transitivity and Devaney chaos fail on $S^1$ and on every invariant leaf $M_0, M_1, M_\omega$ (while Li–Yorke chaos still holds via the period-$3$ orbit).
- **Lean counterexamples**:
  - 1D QnSO: `Papers.arxiv_2106_15958.not_isDevaneyChaoticOn_quadOp_oneDimCubic_neg_229_250` (alongside `Papers.arxiv_2106_15958.isLiYorkeChaoticOn_quadOp_oneDimCubic_neg_229_250`, `OneDimQnSO.lean`).
  - 2D splitted chaos: `Papers.arxiv_2106_15958.splittedChaosCubic_229_125_remark4_counterexample` (`OneDimSplittedChaos.lean`).
- **Formalized statement**: At the Misiurewicz parameter $b = -1$ / $a = 2$ ($\mu = 4$), full Devaney chaos holds unconditionally (`Papers.arxiv_2106_15958.isDevaneyChaoticOn_quadOp_oneDimCubic_neg_one` in `OneDimQnSO.lean` and `Papers.arxiv_2106_15958.splittedChaosCubic_two_splittedDevaneyChaos` in `OneDimSplittedChaos.lean`).

### 3. Section 4.1: Leaf disjointness and endpoint formula for $X \cap M_\omega$

- **Source location (`arXiv:2106.15958v1`)**: `RX-nsQSO.tex`, lines 551–554 and 575–577.
- **Discrepancies**:
  1. Line 552 writes $p_y = X \cap M_\omega$ with $\omega = (2+a)y / (1+a-(2+a)y)$ for $y \in [0, 1 - 1/(2+a)]$. At the upper endpoint $y = 1 - 1/(2+a)$, the denominator $1 + a - (2+a)y$ vanishes and $p_y = (1/(2+a), 1 - 1/(2+a), 0)$ equals the intersection $X \cap M_1$ rather than $X \cap M_\omega$ for any finite $\omega \ge 0$.
  2. Lines 554 and 575–577 describe $S^2 = M_0 \cup M_1 \cup \bigcup_{\omega \in (0,+\infty)} M_\omega$ as a partition into invariant subsets. Because $M_0, M_1, M_\omega$ all contain the fixed point $p_0 = (1, 0, 0)$, they are not pairwise disjoint; conversely, puncturing $p_0$ out yields pairwise disjoint sets, but $M_1 \setminus \{p_0\}$ is no longer forward invariant because $(0, 1, 0) \in M_1 \setminus \{p_0\}$ maps to $p_0$.
- **Lean counterexamples**: `Papers.arxiv_2106_15958.not_disjoint_splittedSetM0_splittedSetM1` and `Papers.arxiv_2106_15958.not_mapsTo_punctured_splittedSetM1` (`OneDimSplittedChaos.lean`).
- **Amended statements**: `Papers.arxiv_2106_15958.splittedSetX_inter_splittedSetM0`, `Papers.arxiv_2106_15958.splittedSetX_inter_splittedSetM1`, `Papers.arxiv_2106_15958.splittedSetX_inter_splittedSetMOmega` (for $y \in (0, 1 - 1/(2+a))$), and `Papers.arxiv_2106_15958.pairwiseDisjoint_punctured_splittedSets` (`OneDimSplittedChaos.lean`).

### 4. Section 4.2, Lemma 1: Non-invariance of $M_4$ and $M_5$

- **Source location (`arXiv:2106.15958v1`)**: `RX-nsQSO.tex`, lines 663–681 (Lemma 1).
- **Note**: Lemma 1 states that all five sets $M_1, \dots, M_5 \subseteq T$ are invariant under the planar operator $W$ (Eq. (4.7)). In fact, neither $M_4(a)$ nor $M_5(a)$ is invariant under $W$: points on the boundary $x = 0$ (i.e. $y + z = 1$) map into $M_3(a)$ in one step (as noted inside the proof on lines 675–676), and even interior points with $x > 0$ ($y + z < 1$) can reach $y' + z' = 1$ in one step and enter $M_3(a)$ on the second step (for example, at $a = 1$, $(1/3, 1/3) \in M_4(1)$ satisfies $1/3 + 1/3 < 1$, $W(1/3, 1/3) = (4/9, 5/9) \in M_4(1)$, and $W^2(1/3, 1/3) = (20/81, 40/81) \in M_3(1) \setminus M_4(1)$).
- **Lean counterexamples**: `Papers.arxiv_2106_15958.not_mapsTo_reducedPlanarOp_triM4`, `Papers.arxiv_2106_15958.not_mapsTo_reducedPlanarOp_triM5`, `Papers.arxiv_2106_15958.not_mapsTo_reducedPlanarOp_triM4_interior_two_step`, `Papers.arxiv_2106_15958.not_mapsTo_quadOp_simplexM4`, and `Papers.arxiv_2106_15958.not_mapsTo_quadOp_simplexM5` (`TwoDimNonChaotic.lean`).
- **Amended statements**: $M_3(a) \cup M_4(a)$ and $M_3(a) \cup M_5(a)$ are forward invariant under $W$ (and $\hat M_3(a) \cup \hat M_4(a)$, $\hat M_3(a) \cup \hat M_5(a)$ under $V_3$), while $M_4(a)$ and $M_5(a)$ satisfy a sharp $1$-step preservation lemma on the open region $y + z < 1$ (`Papers.arxiv_2106_15958.mapsTo_reducedPlanarOp_triM3_union_triM4`, `Papers.arxiv_2106_15958.mapsTo_reducedPlanarOp_triM3_union_triM5`, `Papers.arxiv_2106_15958.mapsTo_reducedPlanarOp_triM4_of_sum_lt_one`, `Papers.arxiv_2106_15958.mapsTo_reducedPlanarOp_triM5_of_sum_lt_one`, `TwoDimNonChaotic.lean`).

### 5. Section 4.2, Subsection 2.3, Theorem 3, and the Conjecture: Boundary orbits

- **Source location (`arXiv:2106.15958v1`)**: `RX-nsQSO.tex`, lines 698–703 (Subsection 2.3), lines 714–729 ($P_n$ and limit points on $M_4 \cup M_5$), and lines 739–755 (Theorem 3 and Conjecture).
- **Discrepancies**:
  1. **$\hat M_1$ and $\hat M_2$ boundary vertices**: Subsection 2.3 and Theorem 3 state that $V^n(x^{(0)}, y^{(0)}, z^{(0)}) \to s_2$ for $(x^{(0)}, y^{(0)}, z^{(0)}) \in \hat M_1$ with $z^{(0)} > 0$ (and $\to s_3$ on $\hat M_2$ with $y^{(0)} > 0$). At $(0, 0, 1) \in \hat M_1$ ($z^{(0)} = 1 > 0$) and $(0, 1, 0) \in \hat M_2$ ($y^{(0)} = 1 > 0$), $V_3$ maps both points to $s_1 = (1, 0, 0)$ in one step. (On $\hat M_3(a)$ with $y^{(0)} > 0$, no upper guard is needed because $(3 - a)/a > 0$ forces $y^{(0)} \le a/3 < 1$.)
  2. **$\hat M_4 \cup \hat M_5$ edge orbits in Theorem 3 and the Conjecture**: Lines 714–729 define $P_n = z^{(n)} / y^{(n)}$ and conclude that all limit points on $M_4 \cup M_5$ lie in $M_3$ (Theorem 3 Case $i = 4, 5$), and the Conjecture (lines 752–754) states that every point in $\hat M_4(a) \cup \hat M_5(a)$ converges to $s_4(a)$. However, $\hat M_4(a)$ contains the invariant boundary edge $\{(1 - y, y, 0) \mid y \in (0, 1)\} \subseteq \hat M_2$ (e.g. $(1/2, 1/2, 0)$), whose orbits converge to $s_3 = (1/3, 2/3, 0) \notin \hat M_3(a)$, and $\hat M_5(a)$ contains $\{(1 - z, 0, z) \mid z \in (0, 1)\} \subseteq \hat M_1$ (e.g. $(1/2, 0, 1/2)$), whose orbits converge to $s_2 = (1/3, 0, 2/3) \notin \hat M_3(a)$. Thus both the unguarded ratio/$\omega$-limit claim on $y^{(0)} = 0$ or $z^{(0)} = 0$ and the literal Conjecture fail for every $a \in (0, 3)$.
- **Lean counterexamples**: `Papers.arxiv_2106_15958.counterexample_theorem3_simplexM1`, `Papers.arxiv_2106_15958.counterexample_theorem3_simplexM2`, `Papers.arxiv_2106_15958.counterexample_simplexM4_edge_tendsto_fixedPtS3`, `Papers.arxiv_2106_15958.counterexample_simplexM5_edge_tendsto_fixedPtS2`, and `Papers.arxiv_2106_15958.not_section42Conjecture` (`TwoDimNonChaotic.lean`).
- **Amended statements**:
  - `Papers.arxiv_2106_15958.tendsto_iterate_quadOp_simplexM1_of_two_mem_Ioo` ($z^{(0)} \in (0, 1)$) and `Papers.arxiv_2106_15958.tendsto_iterate_quadOp_simplexM2_of_one_mem_Ioo` ($y^{(0)} \in (0, 1)$), with `Papers.arxiv_2106_15958.tendsto_iterate_quadOp_simplexM1_boundary` and `Papers.arxiv_2106_15958.tendsto_iterate_quadOp_simplexM2_boundary` for $\{0, 1\}$.
  - `Papers.arxiv_2106_15958.discreteOmegaLimit_nonChaoticCubic_subset_simplexM3` (establishing $\omega(x) \subseteq \hat M_3(a)$ whenever $0 < x_1$ and $0 < x_2$) and the restricted interior conjecture `Papers.arxiv_2106_15958.section42InteriorConjecture` (`TwoDimNonChaotic.lean`).

## Source & Attribution

- **Title**: *Quadratic non-stochastic operators: Examples of splitted chaos*
- **Author(s)**: U. A. Rozikov, S. S. Xudayarov
- **Copyright**: Copyright © 2021 U. A. Rozikov and S. S. Xudayarov (retained under the source license)
- **Source**: <https://arxiv.org/abs/2106.15958> (`arXiv:2106.15958v1`, 2021-06-30; compiled LaTeX source `RX-nsQSO.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0), <https://creativecommons.org/licenses/by/4.0/> (legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: The source work is provided as-is without warranties (see Section 5 of CC BY 4.0 at <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: These Lean 4 modules, and `README.md` are an AI-generated adapted formalization translating and formalizing the mathematical definitions, statements, and proofs from the preprint into Lean 4 (including verified repairs documented in `## Formalization Notes`). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Verification Scope

All theorems in [`Papers/arxiv_2106_15958.lean`](Papers/arxiv_2106_15958/) and its submodules are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s or custom axioms. The formalization covers the entire compiled source `RX-nsQSO.tex` (Sections 1–4.2) with the following explicit boundaries:

1. **Logistic-map bifurcation summary (Section 3, Remark 2)**: Exact algebraic and dynamical results are proved under standard Lean axioms for fixed points, explicit period-$2$ points and minimal period $2$ for $\mu > 3$, global convergence to $1 - 1/\mu$ on $(0, 1)$ (and to $0$ on $\{0, 1\}$) for $\mu \in (2, 3]$, Devaney and Li–Yorke chaos at $\mu = 4$ ($b = -1$), and the period-$3$ window at $\mu = 479/125$ (showing Li–Yorke chaos alongside failure of topological transitivity and Devaney chaos). The paper's informal numerical bifurcation thresholds ($1 + \sqrt{6} \approx 3.44949$, $3.54409$, $3.56995$) and heuristic "most values of $\mu > 3.56995$" remark are informal background rather than formalized metric-measure theorems.
2. **Splitted Devaney chaos vs. periodic windows (Section 3 Remark 3, Section 4.1 Remark 4)**: Splitted Devaney chaos across every invariant leaf $M_0$, $M_1$, and $M_\omega$ ($\omega > 0$) alongside global non-transitivity on $S^2$ is proved unconditionally at $a = 2$ ($\mu = 4$). The formal counterexample at $a = 229/125 \in (1.56995, 2]$ ($\mu = 479/125$) demonstrates that Devaney chaos does not hold uniformly for every parameter in $(1.56995, 2]$.
3. **Section 4.2 Conjecture (`section42InteriorConjecture`)**: The literal Conjecture on $\hat M_4(a) \cup \hat M_5(a)$ is refuted on the boundary edges $\hat M_1, \hat M_2$. For the open interior (`0 < x 1` and `0 < x 2`), convergence of the ratio $P_n = z^{(n)}/y^{(n)} \to (3-a)/a$ and the $\omega$-limit inclusion $\omega(x) \subseteq \hat M_3(a)$ are proved unconditionally, together with convergence to $s_4(a)$ on the $x_0 = 0$ boundary; full global interior convergence to $s_4(a)$ (`Papers.arxiv_2106_15958.section42InteriorConjecture`) remains an open conjecture formalized as a `Prop` predicate.

## Section-to-Module Mapping

| Paper section / content | Lean module | Key declarations |
|:--- |:--- |:--- |
| Sections 1–2: Time evolution, Markov processes, `quadOp`, Theorem 1, Remark 1, QnSO & Volterra Theorem 2 | [`Papers/arxiv_2106_15958/SimplexOperators.lean`](Papers/arxiv_2106_15958/SimplexOperators.lean) | `simplexSet`, `IsTimeEvolutionOp`, `IsSquareMarkovProcess`, `IsCubicMarkovProcessOfType`, `quadOp`, `mapsTo_quadOp_simplexSet_of_sufficient`, `necessary_of_mapsTo_quadOp_simplexSet`, `remarkOneCubic`, `IsQuadNonStochasticOp`, `IsVolterraQnSO`, `not_isVolterraQnSO` |
| Section 1 chaos bridge & Section 3: 1D QnSO (Eqs. (3.1), (3.4)), logistic conjugacy, Remark 2, Remark 3 & period-3 window | [`Papers/arxiv_2106_15958/OneDimQnSO.lean`](Papers/arxiv_2106_15958/OneDimQnSO.lean) | `not_isDevaneyChaotic_quadOp_of_sum_eq_one`, `oneDimCubic`, `isTopologicalConjugacy_oneDimCubic_one_one_logistic`, `tendsto_logisticMap_iterate_of_mem_Ioc`, `isDevaneyChaoticOn_quadOp_oneDimCubic_neg_one`, `oneDimCubic_remark3_coord_counterexample`, `not_isDevaneyChaoticOn_quadOp_oneDimCubic_neg_229_250` |
| Section 4.1: 2D splitted chaos (Eq. (4.1)), fixed points, leaves $M_0, M_1, M_\omega$, semiconjugacy, splitted Devaney chaos at $a = 2$ & Remark 4 | [`Papers/arxiv_2106_15958/OneDimSplittedChaos.lean`](Papers/arxiv_2106_15958/OneDimSplittedChaos.lean) | `splittedChaosCubic`, `splittedFixedPtZero`, `splittedFixedPt`, `splittedSetM0`, `splittedSetM1`, `splittedSetMOmega`, `simplexSet_three_eq_union_splittedSets`, `not_isDevaneyChaoticOn_splittedChaosCubic_simplexSet`, `splittedChaosCubic_two_splittedDevaneyChaos`, `splittedChaosCubic_229_125_remark4_counterexample` |
| Section 4.2 (part 1): Operator $V_3$ (Eq. (4.5)), reduced map $W$ (Eq. (4.7)), fixed points $s_1$–$s_4$, Fréchet Jacobian & Proposition 1, Remark 5 ($a = 0, 3$) | [`Papers/arxiv_2106_15958/TwoDimReducedModel.lean`](Papers/arxiv_2106_15958/TwoDimReducedModel.lean) | `nonChaoticCubic`, `twoDimTriangle`, `simplexThreeHomeomorphTriangle`, `reducedPlanarOp`, `fixedPtS1`–`fixedPtS4`, `hasFDerivAt_reducedPlanarVecOp`, `isRepellingJacobian_triS1`, `isSemiRepellingJacobian_triS2`, `isSemiRepellingJacobian_triS3`, `isSemiAttractingJacobian_triS4`, `tendsto_iterate_quadOp_nonChaoticCubic_zero_of_two_mem_Ioo` |
| Section 4.2 (part 2): Regions $M_1$–$M_5$, Lemma 1, Subsection 2.3 & Theorem 3, ratio $P_n$, $\omega$-limit inclusion, Conjecture & non-chaoticity | [`Papers/arxiv_2106_15958/TwoDimNonChaotic.lean`](Papers/arxiv_2106_15958/TwoDimNonChaotic.lean) | `triM1`–`triM5`, `simplexM1`–`simplexM5`, `mapsTo_reducedPlanarOp_triM3_union_triM4`, `not_mapsTo_reducedPlanarOp_triM4`, `tendsto_iterate_quadOp_simplexM1_of_two_mem_Ioo`, `tendsto_iterate_quadOp_simplexM3_of_one_pos`, `tendsto_ratioP_triM4`, `discreteOmegaLimit_nonChaoticCubic_subset_simplexM3`, `not_section42Conjecture`, `section42InteriorConjecture`, `not_isDevaneyChaoticOn_quadOp_nonChaoticCubic_simplexSet` |
