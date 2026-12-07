# Geodesic Bicombings on Some Hyperspaces

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Logan S. Fox, *"Geodesic bicombings on some hyperspaces"* (`arXiv:2106.12681v2`, March 23, 2022).

## Formalization Notes

The notes below record two statement discrepancies encountered while formalizing Logan S. Fox, *"Geodesic bicombings on some hyperspaces"* (`arXiv:2106.12681v2`, March 23, 2022, `BicombingHyperspace.tex`), together with the corresponding compiling Lean 4 counterexamples and sharp repaired characterizations.

---

### 1. Proposition 4.5 — Consistency and Convexity of the Hyperspace Bicombing on Branching $\mathbb{R}$-Trees

- **Source location**: Section 4, Proposition 4.5 (`BicombingHyperspace.tex`, lines 448–460, `arXiv:2106.12681v2`).
- **Source statement**: *"If $T$ is an $\mathbb{R}$-tree, then the bicombing $\Sigma$ given in Theorem 3.4 is a reversible consistent convex bicombing on $CB(T)$."*
- **Discussion**:
  Every step of the proof up to line 458 holds for an arbitrary $\mathbb{R}$-tree $T$:
  1. $T$ is a $\mathrm{CAT}(0)$ space and therefore admits a unique geodesic bicombing $\sigma$ (`Papers.arxiv_2106_12681.realTreeBicombing`, `Papers.arxiv_2106_12681.realTreeBicombing_eq`), which is reversible, consistent, conical, and convex.
  2. A subset of $T$ is $\sigma$-convex if and only if it is preconnected (`Papers.arxiv_2106_12681.isConvexSet_realTreeBicombing_iff_isPreconnected`), and for $A, B \in CB(T)$ the pairwise geodesic join $\bigcup_{a \in A,\, b \in B} \{\sigma(a, b, t)\}$ is connected (`Papers.arxiv_2106_12681.isConnected_bicombingJoin_realTreeBicombing`), so the closed convex hull simplifies to the closure $\Sigma(A, B, t) = \overline{\bigcup_{a \in A,\, b \in B} \{\sigma(a, b, t)\}}$ (`Papers.arxiv_2106_12681.coe_hyperspaceBicombing_realTree`).
  3. By Theorem 3.4 and Corollary 4.2, $\Sigma$ is unconditionally a reversible conical bicombing on $CB(T)$ (`Papers.arxiv_2106_12681.isConical_realTreeHyperspaceBicombing`, `Papers.arxiv_2106_12681.isReversible_realTreeHyperspaceBicombing`).

  In the final step (lines 459–460), however, $\Sigma(\Sigma(A, B, r), \Sigma(A, B, s), t)$ forms all pairwise geodesic interpolations $\sigma(x, y, t)$ with $x = \sigma(a_1, b_1, r)$ and $y = \sigma(a_2, b_2, s)$ across *distinct* pairs $(a_1, b_1), (a_2, b_2) \in A \times B$, whereas consistency of $\sigma$ only identifies $\sigma(\sigma(a, b, r), \sigma(a, b, s), t) = \sigma(a, b, (1 - t)r + ts)$ along a single pair $(a, b)$. Whenever $T$ contains a non-degenerate tripod (branch point of valence $\ge 3$), cross-term interpolations can enter a third branch that is not reached at time $(1 - t)r + ts$, violating both consistency and convexity of $\Sigma$.

- **Lean counterexamples** ([`RealTree.lean`](Papers/arxiv_2106_12681/RealTree.lean)):
  On the unit 3-spoke metric tripod $T = \mathrm{StarTree}(\mathrm{Fin}\ 3)$, which satisfies Definition 4.4 (`Papers.arxiv_2106_12681.isFoxRealTree_starTree_fin_three`):
  - **Failure of consistency** (`Papers.arxiv_2106_12681.not_isConsistent_realTreeHyperspaceBicombing_starTree`): taking $A = [o, \mathrm{spoke}_1(1/3)] \cup [o, \mathrm{spoke}_2(1)]$ (`starCounterexampleA`), $B = \{\mathrm{spoke}_0(1)\}$ (`starCounterexampleB`), $r = 0 < s = 1/2$, and $t = 1/2$, we have $\mathrm{spoke}_1(1/3) \in \Sigma(A, B, 0)$ and $o = \sigma(\mathrm{spoke}_2(1), \mathrm{spoke}_0(1), 1/2) \in \Sigma(A, B, 1/2)$, so $\mathrm{spoke}_1(1/6) = \sigma(\mathrm{spoke}_1(1/3), o, 1/2) \in \Sigma(\Sigma(A, B, 0), \Sigma(A, B, 1/2), 1/2)$, whereas every point of $\Sigma(A, B, 1/4)$ lies in $[o, \mathrm{spoke}_0(1)] \cup [o, \mathrm{spoke}_2(1)]$.
  - **Failure of convexity** (`Papers.arxiv_2106_12681.not_isConvexBicombing_realTreeHyperspaceBicombing_starTree`): taking $A_0 = \{\mathrm{spoke}_0(1/3)\}$, $C_0 = \{\mathrm{spoke}_1(1/3)\}$, and $B_0 = D_0 = A$, we have $d_H(\Sigma(A_0, B_0, 1/4), \Sigma(C_0, B_0, 1/4)) \le 1/3$, $d_H(\Sigma(A_0, B_0, 3/4), \Sigma(C_0, B_0, 3/4)) \le 1/6$, and $d_H(\Sigma(A_0, B_0, 1/2), \Sigma(C_0, B_0, 1/2)) \ge 1/3 > \frac{1}{2}(1/3 + 1/6) = 1/4$.

- **Repaired characterization** ([`RealTree.lean`](Papers/arxiv_2106_12681/RealTree.lean)):
  Defining `Papers.arxiv_2106_12681.IsLinearRealTree T` as an $\mathbb{R}$-tree in which every triple of points is collinear (equivalently, isometric to a convex subset of $\mathbb{R}$), both properties are characterized sharply for any $\mathbb{R}$-tree $T$:
  - `Papers.arxiv_2106_12681.isConsistent_realTreeHyperspaceBicombing_iff`: `(realTreeHyperspaceBicombing T).IsConsistent ↔ IsLinearRealTree T`.
  - `Papers.arxiv_2106_12681.isConvexBicombing_realTreeHyperspaceBicombing_iff`: `(realTreeHyperspaceBicombing T).IsConvexBicombing ↔ IsLinearRealTree T`.

---

### 2. Theorem 5.1 — Completeness in the Converse Direction of Sosov's Intrinsic-Metric Equivalence

- **Source location**: Section 5, Theorem 5.1 and Footnote 2 (`BicombingHyperspace.tex`, lines 498–502, `arXiv:2106.12681v2`).
- **Source statement**: *"The metric space $(B(X), d_H)$ has an intrinsic metric if and only if $(X, d)$ has an intrinsic metric."*
- **Discussion**:
  In E. N. Sosov, *"On Hausdorff intrinsic metric"*, Lobachevskii J. Math. **8** (2001), 185–189, an "intrinsic metric" on a metric space is defined via discrete $\varepsilon$-chains (equivalently, existence of approximate midpoints) without requiring continuous paths in $X$. In `arXiv:2106.12681v2`, Footnote 2 invokes the generalized Hopf–Rinow theorem in its standard metric-geometry form (`TauCeti.IsLengthSpace`, where $d(x, y)$ equals the infimum of lengths of continuous curves in $X$ joining $x$ to $y$). Under this continuous path-length notion of an intrinsic metric:
  - The forward implication $(X, d) \implies (B(X), d_H)$ holds unconditionally for every metric space $X$ (`Papers.arxiv_2106_12681.isLengthSpace_closedBoundeds_of_isLengthSpace`).
  - The converse implication $(B(X), d_H) \implies (X, d)$ requires completeness of $X$. When $X$ is incomplete and disconnected across a missing limit point, $(B(X), d_H)$ can still admit continuous paths of arbitrarily small excess length by inserting a companion point on the opposite side of the gap, growing and translating two-point closed bounded sets continuously in Hausdorff distance, and absorbing the original component.
  - Note that Corollary 5.2 (`BicombingHyperspace.tex`, lines 504–506) assumes $(X, d)$ is a *proper* metric space (hence complete), so Corollary 5.2 holds unconditionally as stated (`Papers.arxiv_2106_12681.isGeodesicSpace_nonemptyCompacts_iff`).

- **Lean counterexample** ([`CompactBicombing.lean`](Papers/arxiv_2106_12681/CompactBicombing.lean)):
  On the punctured real line $X = \{x : \mathbb{R} \mid x \ne 0\}$ (`Papers.arxiv_2106_12681.PuncturedReal`):
  - `Papers.arxiv_2106_12681.isLengthSpace_closedBoundeds_puncturedReal`: `TauCeti.IsLengthSpace (Metric.ClosedBoundeds PuncturedReal)` holds.
  - `Papers.arxiv_2106_12681.not_isLengthSpace_puncturedReal`: `¬ TauCeti.IsLengthSpace PuncturedReal` holds, since $-1$ and $1$ lie in distinct connected components of $\mathbb{R} \setminus \{0\}$ and admit no continuous connecting curve.

- **Repaired characterizations** ([`CompactBicombing.lean`](Papers/arxiv_2106_12681/CompactBicombing.lean)):
  - `Papers.arxiv_2106_12681.isLengthSpace_closedBoundeds_iff`: for any complete metric space `[CompleteSpace X]`, `TauCeti.IsLengthSpace (Metric.ClosedBoundeds X) ↔ TauCeti.IsLengthSpace X`.
  - `Papers.arxiv_2106_12681.isLengthSpace_closedBoundeds_iff_exists_isApproxMidpoint`: for an arbitrary (not necessarily complete) metric space $X$, `TauCeti.IsLengthSpace (Metric.ClosedBoundeds X)` holds if and only if every pair of points in $X$ admits $\varepsilon$-approximate midpoints for all $\varepsilon > 0$.

## Source & Attribution

- **Title**: *Geodesic bicombings on some hyperspaces*
- **Author(s)**: Logan S. Fox
- **Copyright**: Copyright © 2021–2022 Logan S. Fox (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.12681 (`arXiv:2106.12681v2`, March 23, 2022); arXiv `math.MG` (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, constructions, theorems, propositions, lemmas, corollaries, and concrete examples across Sections 1–5 of `arXiv:2106.12681v2` (`BicombingHyperspace.tex`) are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms or external pillar assumptions, inside `namespace Papers.arxiv_2106_12681`.

Two statement discrepancies identified during formalization are documented with explicit compiling counterexamples and sharp repaired characterizations in `## Formalization Notes`:

1. **Proposition 4.5 ($\mathbb{R}$-trees)**: For every $\mathbb{R}$-tree $T$, the base bicombing $\sigma$ is unique, reversible, consistent, and convex, $\sigma$-convexity coincides with preconnectedness, $\Sigma(A, B, t) = \overline{\bigcup_{a \in A,\, b \in B} \{\sigma(a, b, t)\}}$ without taking a convex hull, and $\Sigma$ is a reversible conical bicombing on $CB(T)$. However, consistency and convexity of $\Sigma$ fail whenever $T$ has a branch point of valence $\ge 3$ (disproved on the 3-spoke tripod `Metric.StarTree (Fin 3)`), and hold if and only if $T$ is a linear $\mathbb{R}$-tree (`IsLinearRealTree T`, i.e. isometric to a convex subset of $\mathbb{R}$).
2. **Theorem 5.1 (Sosov's theorem under path-length intrinsic metrics)**: Under the continuous path-length definition of an intrinsic metric (`TauCeti.IsLengthSpace`), $(X, d) \implies (B(X), d_H)$ holds unconditionally for all metric spaces $X$, whereas the converse $(B(X), d_H) \implies (X, d)$ requires `[CompleteSpace X]` (disproved on the incomplete punctured line $X = \mathbb{R} \setminus \{0\}$; on arbitrary metric spaces, $(B(X), d_H)$ is a length space if and only if $(X, d)$ has approximate midpoints). Because Corollary 5.2 restricts to proper (hence complete) metric spaces, Corollary 5.2 holds unconditionally as stated.

## Module Guide & Source Correspondence

| Module | Source Section (`arXiv:2106.12681v2`) | Principal Contents |
|:--- |:--- |:--- |
| [`Hyperspace.lean`](Papers/arxiv_2106_12681/Hyperspace.lean) | Sections 1 & 2 (`BicombingHyperspace.tex`, lines 116–231) | Definition 1.1 (`GeodesicBicombing`, `IsConical`, `IsConvexBicombing`, `IsConsistent`), Definition 4.1 (`IsReversible`), linear normed/convex-subset bicombings (`normedBicombing`, `convexSubsetBicombing`), Definition 2.1 (`IsConvexSet`, `convexHull`, `closedConvexHull`), Hausdorff hyperspaces `ConvexClosedBoundeds` ($CB(X)$) and `ConvexNonemptyCompacts` ($CK(X)$), Lemma 2.2 (`isConvexSet_cthickening`, `hausdorffDist_closedConvexHull_le`), 1-Lipschitz `closedConvexHullMap`, and Lemma 2.3 (`hausdorffEDist_eq_iInf_cthickening`, `sInf_cthickening_eq_max_sSup_infDist`). |
| [`ConicalBicombing.lean`](Papers/arxiv_2106_12681/ConicalBicombing.lean) | Section 3 (`BicombingHyperspace.tex`, lines 241–381) | Support functional `supportFun`, Theorem 3.1 (`hormanderMap`, `hormanderConvexCone`, `isometry_hormanderMap`), Corollary 3.2 (`normedHyperspaceBicombing`), Lemma 3.3 (`bicombingJoin`, `hyperspaceBicombing`, `isGeodesicSegment_hyperspaceBicombing`), Theorem 3.4 (`isConical_hyperspaceBicombing`, `normedHyperspaceBicombing_eq_hyperspaceBicombing`), and Corollary 3.5 (`hyperspaceDeformationRetraction`, `contractibleSpace_convexClosedBoundeds`). |
| [`NormedCases.lean`](Papers/arxiv_2106_12681/NormedCases.lean) | Section 4, Part 1 (`BicombingHyperspace.tex`, lines 396–433, 468–476) | Corollary 4.2 (`isReversible_hyperspaceBicombing`), isometric transport (`GeodesicBicombing.mapIsometryEquiv`, `ConvexClosedBoundeds.equivOfIsometrySemiconj`), Proposition 4.3 on convex subsets of real and complex normed spaces (`coe_hyperspaceBicombing_convexSubset`, `isConsistent_hyperspaceBicombing_convexSubset`, `isConvexBicombing_hyperspaceBicombing_convexSubset`, `complexConvexSubsetBicombing`), and Example 4.6 refuting geodesic uniqueness, Busemann, and $\mathrm{CAT}(0)$ properties on $CK(\mathbb{R})$, $CB(\mathbb{R})$, $CK(\mathbb{R}^{n+1})$, and $CB(\mathbb{R}^{n+1})$. |
| [`RealTree.lean`](Papers/arxiv_2106_12681/RealTree.lean) | Section 4, Part 2 (`BicombingHyperspace.tex`, lines 441–460) | Definition 4.4 (`IsFoxRealTree`, `isFoxRealTree_iff_unitSpeed`, `isFoxRealTree_iff_isRealTree`), Proposition 4.5 valid core (`realTreeBicombing`, `isConvexSet_realTreeBicombing_iff_isPreconnected`, `coe_hyperspaceBicombing_realTree`, `realTreeHyperspaceBicombing`, `isConical_realTreeHyperspaceBicombing`, `isReversible_realTreeHyperspaceBicombing`), `Metric.StarTree (Fin 3)` counterexamples (`not_isConsistent_realTreeHyperspaceBicombing_starTree`, `not_isConvexBicombing_realTreeHyperspaceBicombing_starTree`), and sharp `IsLinearRealTree` characterizations (`isConsistent_realTreeHyperspaceBicombing_iff`, `isConvexBicombing_realTreeHyperspaceBicombing_iff`). |
| [`CompactBicombing.lean`](Papers/arxiv_2106_12681/CompactBicombing.lean) | Section 5 (`BicombingHyperspace.tex`, lines 491–605) | Theorem 5.1 (`isLengthSpace_closedBoundeds_of_isLengthSpace`, `isLengthSpace_closedBoundeds_iff_exists_isApproxMidpoint`, `isLengthSpace_closedBoundeds_iff`, `PuncturedReal` counterexample), Corollary 5.2 (`isGeodesicSpace_nonemptyCompacts_iff`), Example 5.3 (`not_isMetricMidpoint_exampleMidJoinCompact`, `not_isMetricMidpoint_exampleMidJoinHullCompact`), Proposition 5.4 (`metricProj`, `geodesicSlice`, `compactHyperspaceBicombing`, `isReversible_compactHyperspaceBicombing`), and Example 5.5 (`not_isConical_compactHyperspaceBicombing_unitInterval`). |
