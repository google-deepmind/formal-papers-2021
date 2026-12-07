# Metrically Round and Sleek Metric Spaces

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:

- **Authors**: Jitender Singh and T. D. Narang
- **Title**: *Metrically Round and Sleek Metric Spaces*
- **Publication**: *The Journal of Analysis* (2022), DOI `10.1007/s41478-022-00459-1`
- **arXiv version**: `arXiv:2108.11203v1` (`article2021.tex`)

## Formalization Notes

**Paper**: Jitender Singh and T. D. Narang, *Metrically Round and Sleek Metric Spaces*, *The Journal of Analysis* (2022), DOI `10.1007/s41478-022-00459-1` (`arXiv:2108.11203v1`, compiled TeX `article2021.tex`).

Section 1 (`article2021.tex`, line 97) adopts the standing convention that every ambient metrizable space $X$ has at least two points (`[Nontrivial X]`). Results that depend on this standing convention include `[Nontrivial X]` (or `[∀ k, Nontrivial (X k)]` for indexed families) explicitly in their Lean signatures. Beyond routine formalization conventions, four compiled statements in `arXiv:2108.11203v1` require mathematical qualification under the paper's own standing assumptions.

---

### 1. Non-isolatedness or Continuity in Section 2, Theorem 8

- **Source location**: `article2021.tex`, lines 275–280 (`arXiv:2108.11203v1`, Section 2, Theorem 8).
- **Note**: Theorem 8 states that if $(X, d_1)$ and $(Y, d_2)$ are metric spaces and $f : X \to Y$ is a surjection satisfying $d_1(x, z) > d_1(x, y) \implies d_2(f(x), f(z)) > d_2(f(x), f(y))$ for all $x, y, z \in X$, then sleekness of $d_1$ for $X$ implies sleekness of $d_2$ for $Y$. The proof (line 278) cites Nathanson [3, p. 739] to assert that $f$ is a homeomorphism of $X$ onto $Y$. In Nathanson's corresponding theorem (stated in Section 1 as Theorem B, lines 129–131), both $(X, d_1)$ and $(Y, d_2)$ are explicitly assumed to have no isolated points. While sleekness of $d_1$ on a space $X$ with at least two points excludes isolated points in $X$, the stated hypotheses do not exclude isolated points in $(Y, d_2)$, and without that condition $f$ need not be continuous.
- **Counterexample (`Papers/arxiv_2108_11203/MetricMaps.lean`)**: Take $X = \mathbb{R}$ with the standard Euclidean metric $d_1(x, y) = \lvert x - y \rvert$, let $Y = \mathbb{R}$ (`Metric.ShiftedReal`) carry the metric $d_2(u, v) = 0$ if $u = v$ and $d_2(u, v) = 1 + \lvert u - v \rvert$ if $u \neq v$, and let $f : X \to Y$ be the identity bijection. Both $X$ and $Y$ have at least two points, $d_1$ is sleek for $X$, and $d_1(x, z) > d_1(x, y)$ forces $x \neq z$ and hence $d_2(f(x), f(z)) = 1 + \lvert x - z \rvert > d_2(f(x), f(y))$; however, every singleton in $(Y, d_2)$ is open, so $(Y, d_2)$ is not sleek (`Metric.not_isSleek_shiftedReal`, `Metric.not_forall_isSleek_of_surjective_dist_gt_imp`).
- **Amended statements (`Papers/arxiv_2108_11203/MetricMaps.lean`)**:
  - `Metric.isSleek_of_surjective_dist_gt_imp`: restores Nathanson's hypothesis from Theorem B that $(Y, d_2)$ has no isolated points (`∀ y : Y, AccPt y ⊤`), from which continuity of $f$ (`Metric.continuous_of_surjective_dist_lt_imp`) and sleekness of $d_2$ follow.
  - `Metric.isSleek_of_continuous_surjective_dist_gt_imp`: assumes `Continuous f` directly, which suffices for all three parts of Corollary 9 (lines 282–297) without requiring cardinality or non-isolatedness hypotheses.

---

### 2. Topological Equivalence / Right-Continuity at Zero in Section 2, Examples Item 2

- **Source location**: `article2021.tex`, lines 421–424 (`arXiv:2108.11203v1`, Section 2, `Examples` item 2).
- **Note**: Item 2 states that if $(X, d)$ is a metric space and $\phi : [0, \infty) \to [0, \infty)$ is a strictly increasing function such that $\phi \circ d$ is a metric on $X$, then sleekness of $d$ implies sleekness of $\phi \circ d$ in view of Corollary 9(a). Corollary 9(a) requires the second metric on $X$ to be topologically equivalent to $d$, which holds for $\phi \circ d$ when $\phi$ is continuous at $0$ (as for the explicit function $\phi(t) = \log(1 + t)$ on line 423), whereas a strictly increasing gauge $\phi$ with a jump discontinuity at $0^+$ produces a discrete metric $\phi \circ d$.
- **Counterexample (`Papers/arxiv_2108_11203/MetricMaps.lean`)**: On $X = \mathbb{R}$ with the Euclidean metric $d_1(x, y) = \lvert x - y \rvert$, the function $\phi(t) = 0$ for $t \le 0$ and $\phi(t) = 1 + t$ for $t > 0$ maps $[0, \infty)$ into $[0, \infty)$, is strictly increasing on $[0, \infty)$, and makes $d_2 = \phi \circ d_1$ a metric on $\mathbb{R}$, yet $(\mathbb{R}, d_2)$ is isometric to `Metric.ShiftedReal` and is not sleek (`Metric.not_forall_isSleek_of_strictMonoOn_comp`).
- **Amended statements (`Papers/arxiv_2108_11203/MetricMaps.lean`)**:
  - `Metric.isSleek_of_continuousWithinAt_zero_strictMonoOn_comp` (and `Metric.isRound_of_continuousWithinAt_zero_strictMonoOn_comp`): proves that right-continuity `ContinuousWithinAt φ (Set.Ici 0) 0` automatically implies topological equivalence of $\phi \circ d$ and $d$ (`Metric.toTopologicalSpace_eq_of_continuousWithinAt_zero_strictMonoOn_comp`) and preserves sleekness (and roundness), covering $\phi(t) = \log(1 + t)$ (`Metric.isSleek_logOneAddMetricSpace`).
  - `Metric.isSleek_of_equiv_strictMonoOn_comp` (and `Metric.isRound_of_equiv_strictMonoOn_comp`): states the Corollary 9(a) form under explicit topological equivalence of $\phi \circ d$ and $d$.

---

### 3. Vacuity of Product-Ball Strict Convexity in Section 3, Remark 3

- **Source location**: `article2021.tex`, lines 458–461 (`arXiv:2108.11203v1`, Section 3, `Remarks` item 3).
- **Note**: For a countable family $\{(X_k, d_k)\}_{k=1}^\infty$ of linear metric spaces with $\mathrm{diam}(X_k) < \infty$ for all but finitely many $k$ and Nathanson's product metric $D$ on $X = \prod_{k=1}^\infty X_k$ (Theorem D), Remark 3 assumes that both $(X, D)$ and each $(X_k, d_k)$ have strict ball convexity, and concludes that $(X, D)$ is strictly convex if and only if $(X_k, d_k)$ is strictly convex for all $k$. Under the standing assumption that each metric space $X_k$ has at least two points, $(X, D)$ never satisfies strict ball convexity: for small $r > 0$ and a boundary point $w$ supported in the first coordinate with $D(w, 0) = r$, choosing a bounded coordinate $N \ge 2$ with $2^{-N} < r$ places an entire nonzero coordinate line $\mathbb{R} e_N$ inside $B_D[0, r]$, which under convexity and strict convexity of $B_D[0, r]$ would force $w \in B_D^\circ[0, r]$, contradicting perturbations in bounded coordinates $M > N$.
- **Disproof of product-ball hypothesis (`Papers/arxiv_2108_11203/ProductStrictConvexity.lean`)**: `Metric.not_forall_strictConvex_closedBall_nathansonProdMetricSpace` proves that for every countable family of nontrivial real linear metric spaces with cofinite boundedness, Nathanson's product metric space $(X, D)$ fails strict ball convexity.
- **Amended statement (`Papers/arxiv_2108_11203/ProductStrictConvexity.lean`)**: Dropping the unsatisfiable product-ball hypothesis while retaining strict ball convexity on each factor $(X_k, d_k)$ captures the non-vacuous content of the proof on lines 460–461 (combining Theorem D and Theorem F): $D$ is round on $\prod_{k=1}^\infty X_k$ if and only if $(X_k, d_k)$ is strictly convex for every $k$ (`Metric.isRound_nathansonProdMetricSpace_iff_forall_isStrictlyConvexLinearMetric`, with non-degenerate joint inhabitation verified in `Metric.inhabit_nathansonProd_strictConvex_factors`).

---

### 4. Infinite Countable Products in Section 3, Remark 4

- **Source location**: `article2021.tex`, line 462 (`arXiv:2108.11203v1`, Section 3, `Remarks` item 4).
- **Note**: Remark 4 states (without proof) that for any countable collection $\{(X_k, d_k)\}_{k=1}^\infty$ of strictly convex linear metric spaces, there exists a bounded translation-invariant compatible metric on $X = \prod_{k=1}^\infty X_k$ under which $X$ becomes a strictly convex linear metric space. In the Tychonoff product topology on an infinite countable product $\prod_{k=1}^\infty X_k$ of nontrivial real topological vector spaces, every open ball $B(0, r)$ around the origin depends on only finitely many coordinates and therefore contains a nonzero coordinate line $\mathbb{R} e_N$. If a compatible metric $m$ made $\prod_{k=1}^\infty X_k$ strictly convex in the sense of line 431, midpoint convexity and closedness of $B_m[0, r]$ around a point $w$ with $m(w, 0) = r > 0$ would yield $w \pm e_N \in B_m[0, r]$ with $w + e_N \neq w - e_N$, forcing $m(w, 0) = m(((w + e_N) + (w - e_N))/2, 0) < r$, a contradiction.
- **Counterexample (`Papers/arxiv_2108_11203/ProductStrictConvexity.lean`)**: `Metric.not_exists_compatible_strictlyConvexLinearMetric_pi_nat` proves that no countable product of nontrivial real topological vector spaces admits any compatible strictly convex metric; `Metric.not_exists_compatible_bounded_isIsometricVAdd_strictlyConvex_pi_real` specializes this to $X_k = \mathbb{R}$ with its standard strictly convex Euclidean norm.
- **Amended statements (`Papers/arxiv_2108_11203/ProductStrictConvexity.lean`)**:
  - `Metric.exists_compatible_bounded_isIsometricVAdd_isRound_and_isSleek_pi_nat`: for any countable collection of nontrivial strictly convex real linear metric spaces, shrinking each factor via $d_k / (1 + d_k)$ and applying Nathanson's product metric $D$ yields a compatible bounded translation-invariant linear metric on $\prod_{k=1}^\infty X_k$ that is both round and sleek.
  - `Metric.exists_compatible_bounded_isIsometricVAdd_isStrictlyConvexLinearMetric_pi_fin`: for any finite collection $\{(X_i, \lVert \cdot \rVert_i)\}_{i=1}^n$ of strictly convex real normed spaces, shrinking the $\ell^2$ product norm via $d / (1 + d)$ yields a compatible bounded translation-invariant metric making $\prod_{i=1}^n X_i$ a strictly convex linear metric space.

## Source & Attribution

- **Title**: *Metrically Round and Sleek Metric Spaces*
- **Author(s)**: Jitender Singh, T. D. Narang
- **Copyright**: Copyright © 2021 Jitender Singh, T. D. Narang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.11203 (`arXiv:2108.11203`); DOI: https://doi.org/10.1007/s41478-022-00459-1; The Journal of Analysis 2022
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every formalizable definition, background theorem (`Theorem A`–`Theorem F`), main theorem, corollary, remark, and concrete example in Sections 1–3 of `arXiv:2108.11203v1` is formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external `megatheorem` axioms, and zero open-conjecture assumptions. Karl Menger's 1928 geodesic segment theorem for complete metrically convex spaces (cited in Section 2 to deduce roundness and sleekness criteria) is proved in full in `PaperLib.Topology.MetricSpace.MengerConvex`.

Four statements in `arXiv:2108.11203v1`—Section 2 Theorem 8 (requiring $(Y, d_2)$ to have no isolated points or continuity of $f$, matching Nathanson's Theorem B), Section 2 Examples item 2 (requiring topological equivalence of $\phi \circ d$ with $d$, or right-continuity of $\phi$ at $0$, to apply Corollary 9(a)), and Section 3 Remarks 3–4 (concerning strict ball convexity and compatible strictly convex linear metrics on infinite countable products $\prod_{k=1}^\infty X_k$)—require mathematical qualification under the paper's standing assumption that every ambient metric space has at least two points. Each is accompanied by a compiling counterexample on nontrivial carriers together with its sharp amended theorem; see `## Formalization Notes`.

## Mathematical Overview

A metric $d$ on a space $X$ is **round** (Property A) if $\overline{B_d(x, r)} = B_d[x, r]$ for every $x \in X$ and $r > 0$, and **sleek** (Property B) if $B_d^\circ[x, r] = B_d(x, r)$ for every $x \in X$ and $r > 0$. While every real normed space satisfies both properties, general metric spaces, Euclidean subspaces, and translation-invariant linear metric spaces separate them sharply:

1. **Variational and boundary characterizations**: Non-roundness is characterized by the existence of an open set $U \subseteq X$ and an exterior point $x \in X \setminus U$ for which $d(x, \cdot)$ attains a minimum on $U$ (Theorem 1), whereas non-sleekness on spaces with at least two points is characterized by the existence of $x \in X$ and an open neighborhood $U \ni x$ on which $d(x, \cdot)$ attains a maximum (Theorem 4), equivalently failure of sphere points to be accumulation points of the exterior of the closed ball (Theorem E).
2. **Convexity, subspace operations, and mappings**: Metric segments, geodesic spaces, complete Menger-convex spaces, and $\lambda$-convex spaces are round (Theorem 3; Section 1 Remark 1), while complete Menger-convex externally convex spaces and strongly externally convex spaces are sleek (Section 1 Remarks 2–3). Sleekness of subspaces of $\mathbb{R}$ implies roundness (Theorem 6), whereas in Euclidean $(\mathbb{R}^n, \rho_n)$ for $n \ge 2$ parallel-line subspaces are sleek without being round. Sleekness passes from pairwise unions $A_\alpha \cup A_\beta$ to arbitrary unions $\bigcup_{\alpha \in J} A_\alpha$ (Theorem 7).
3. **Countable products**: Under Nathanson's product metric $D(x, y) = \sum_{k=1}^\infty d_k(x_k, y_k)/(\lambda_k 2^k)$, roundness holds on $\prod_{k=1}^\infty X_k$ if and only if every factor $d_k$ is round (Theorem D), whereas sleekness of $D$ holds as soon as **at least one** factor $d_k$ is sleek (Theorem 11; Theorem 13), witnessed on $\{0, 1\} \times \prod_{n \ge 2} \mathbb{R}$.
4. **Strictly convex linear metric spaces**: In any real topological vector space equipped with a compatible translation-invariant metric, midpoint strict convexity is equivalent both to strict ball convexity paired with roundness and to strict ball convexity paired with sleekness (Theorem F).

## Module Mapping

| Paper section & items | Lean module | Principal declarations |
|:--- |:--- |:--- |
| Sec. 1 (Prop. A, Prop. B, Thm. A, Thm. C) & Sec. 2 (Thm. 1, Cor. 2, Thm. E, Thm. 4, Cor. 5, Thm. 7, Thm. 10) | `Papers/arxiv_2108_11203/Defs.lean` | `Metric.IsRound`, `Metric.IsSleek`, `TopologicalSpace.IsMetricallyRound`, `TopologicalSpace.IsMetricallySleek`, `IsOpen.isRound`, `Dense.isRound`, `IsOpen.isSleek`, `Dense.isSleek`, `Metric.not_isRound_iff_exists_isOpen_isMinOn`, `Metric.isSleek_iff_accPt_compl_closedBall`, `Metric.not_isSleek_iff_exists_isOpen_isMaxOn`, `Metric.isSleek_iUnion_of_pairwise_union`, `Metric.boundedShrinkMetricSpace`, `Metric.truncMetricSpace` |
| Sec. 2 (Menger convexity, metric segments, external convexity) | `PaperLib/Topology/MetricSpace/MengerConvex.lean` | `Metric.IsMetricSegmentBetween`, `Metric.IsMengerConvex`, `Metric.IsLambdaConvexWith`, `Metric.IsExternallyConvex`, `Metric.IsStronglyExternallyConvex`, `Metric.menger_isGeodesicSpace`, `Metric.exists_isMetricSegmentBetween_of_complete_isMengerConvex` |
| Sec. 1 (Thm. B, Remarks 1–3) & Sec. 2 (Thm. 3, Thm. 8, Cor. 9, Ex. 2) | `Papers/arxiv_2108_11203/MetricMaps.lean` | `Metric.isRound_of_forall_exists_isMetricSegmentBetween`, `Metric.isRound_of_complete_isMengerConvex`, `Metric.IsLambdaConvexWith.isRound`, `Metric.isSleek_of_complete_isMengerConvex_isExternallyConvex`, `Metric.isSleek_of_isStronglyExternallyConvex`, `Metric.isRound_of_surjective_dist_lt_imp`, `Metric.isSleek_of_surjective_dist_gt_imp`, `Metric.not_forall_isSleek_of_surjective_dist_gt_imp`, `Metric.not_forall_isSleek_of_strictMonoOn_comp`, `Metric.isSleek_of_continuousWithinAt_zero_strictMonoOn_comp`, `Metric.logOneAddMetricSpace` |
| Sec. 1 (Thm. D, eq. (1)) & Sec. 2 (Thm. 11, Cor. 12, Thm. 13, Cor. 14) | `Papers/arxiv_2108_11203/CountableProducts.lean` | `Metric.nathansonScale`, `Metric.nathansonProdMetricSpace`, `Metric.isRound_nathansonProdMetricSpace_iff`, `Metric.isSleek_nathansonProdMetricSpace_of_exists`, `Metric.isSleek_nathansonProdMetricSpace_of_forall`, `Metric.not_forall_isSleek_of_isSleek_nathansonProdMetricSpace`, `TopologicalSpace.isMetricallyRound_pi`, `TopologicalSpace.isMetricallySleek_pi_of_forall`, `TopologicalSpace.isMetricallySleek_pi_of_exists` |
| Sec. 1 (Exs. 2–4, Sleek Exs. 1–2, `X'`) & Sec. 2 (Thm. 6, line 266, Ex. 1, Ex. 3) | `Papers/arxiv_2108_11203/EuclideanExamples.lean` | `Metric.isRound_of_isSleek_real_subspace`, `Metric.isRound_planarUnitCircle`, `Metric.not_isSleek_planarRightArc_union_leftArc`, `Metric.not_isSleek_planarLower_inter_rightHalfPlane`, `Metric.isSleek_planarTwoLines`, `Metric.not_isRound_planarTwoLines`, `Metric.exists_subspace_euclideanSpace_isSleek_and_not_isRound`, `Metric.instIsSleekDiscreteRealProd` |
| Sec. 3 (Remark line 433, Thm. F, Remarks 1–2) | `Papers/arxiv_2108_11203/StrictlyConvexLinear.lean` | `Metric.IsStrictlyConvexLinearMetric`, `Metric.isStrictlyConvexLinearMetric_iff_strictConvexSpace`, `Metric.isStrictlyConvexLinearMetric_tfae`, `Metric.isStrictlyConvexLinearMetric_boundedShrinkMetricSpace`, `Metric.exists_equiv_bounded_isIsometricVAdd_not_isStrictlyConvexLinearMetric`, `Metric.exists_strictlyConvexLinearMetric_factors_not_piLp_two` |
| Sec. 3 (Remarks 3–4) | `Papers/arxiv_2108_11203/ProductStrictConvexity.lean` | `Metric.isRound_nathansonProdMetricSpace_iff_forall_isStrictlyConvexLinearMetric`, `Metric.not_forall_strictConvex_closedBall_nathansonProdMetricSpace`, `Metric.not_exists_compatible_strictlyConvexLinearMetric_pi_nat`, `Metric.exists_compatible_bounded_isIsometricVAdd_isRound_and_isSleek_pi_nat`, `Metric.exists_compatible_bounded_isIsometricVAdd_isStrictlyConvexLinearMetric_pi_fin` |
