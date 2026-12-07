# Formalization of `arXiv:2105.07278`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record minor mathematical statement adjustments between the compiled source of
Gennaro Auricchio, *On the Pythagorean Structure of the Optimal Transport for Separable Cost
Functions* (`arXiv:2105.07278v1`, submitted 2021-05-15; journal version published 2024, DOI
`10.4171/rlm/1026`), and the Lean 4 formalization under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

### 1. Affine-Line Rigid-Motion and Non-Uniqueness Hypotheses in Corollary 4 (`corpe.tex`, lines 681–687)

- **Compiled source statement (Corollary 4, `corpe.tex`, lines 681–687)**:
  > Let $\mu,\nu\in\mathcal{P}(\mathbb{R}^2)$, and $c(\mathbf{x},\mathbf{y}):=(|x_1-y_1|)^2+(|x_2-y_2|)^2$.
  > If there exist a triple $a,b,q\in\mathbb{R}$ such that $\mu(\{ax_1+bx_2=q\})=1$, then the
  > optimal transportation plan between $\mu$ and $\nu$ is $\pi_O:=(O,O)_\#\pi$, where
  > $O:\mathbb{R}^2\to\mathbb{R}^2$ is a rotation that sends the set $\{x_2=0\}$ in
  > $\{ax_1+bx_2=q\}$ and $\pi$ is the optimal transportation plan between $(O^{(-1)})_\#\mu$ and
  > $(O^{(-1)})_\#\nu$.

- **Note**:
  1. **Non-degeneracy of the normal vector $(a, b) \neq (0, 0)$**: When $a = b = 0$ and $q = 0$, the
     set $\{a x_1 + b x_2 = q\} = \mathbb{R}^2$ is the entire plane rather than a straight line, so
     the condition $\mu(\{0 \cdot x_1 + 0 \cdot x_2 = 0\}) = 1$ holds trivially for every
     probability measure $\mu \in \mathcal{P}(\mathbb{R}^2)$, and no rigid motion or linear map maps
     $\{x_2 = 0\}$ onto $\mathbb{R}^2$.
  2. **Affine translation for $q \neq 0$**: Even when $(a, b) \neq (0, 0)$, if $q \neq 0$ then the
     line $L_{a,b,q} = \{(x_1, x_2) \in \mathbb{R}^2 \mid a x_1 + b x_2 = q\}$ does not contain the
     origin $(0, 0)$. Any linear map (and in particular any linear rotation $O \in \mathrm{SO}(2)$)
     satisfies $O(0, 0) = (0, 0) \in O(\{x_2 = 0\})$, so no linear rotation can map $\{x_2 = 0\}$
     onto $L_{a,b,q}$ when $q \neq 0$; instead, $O$ must be an orientation-preserving Euclidean
     isometry (rigid motion: a rotation composed with a translation) mapping $\{x_2 = 0\}$ onto
     $L_{a,b,q}$.
  3. **Non-uniqueness of the optimal transportation plan**: Corollary 4 refers to "the optimal
     transportation plan" $\pi$ and $\pi_O$. However, as illustrated in **Example 1** (`corpe.tex`,
     lines 346–418), even for the squared Euclidean cost and a measure $\mu$ supported on a
     straight line, the optimal transportation plan between $\mu$ and $\nu$ need not be unique (for
     example, when $\mu$ is supported on $\{x_2 = 0\}$ and $\nu$ is supported on $\{y_1 = 0\}$,
     every coupling of $\mu$ and $\nu$ is optimal). Accordingly, the formalized corollary states
     that $(O, O)_\# \pi$ is *an* optimal transport plan between $\mu$ and $\nu$ whenever $\pi$ is
     *an* optimal transport plan between $(O^{-1})_\# \mu$ and $(O^{-1})_\# \nu$.

- **Counterexamples (`Papers.arxiv_2105_07278.no_linearMap_image_axis_eq_shiftedLine` and `Papers.arxiv_2105_07278.no_isometry_image_axis_eq_univ`)**:
  Take $a = 0$, $b = 1$, and $q = 1$, so $L_{0,1,1} = \{(x_1, x_2) \in \mathbb{R}^2 \mid x_2 = 1\}$.
  For any linear map $T : \mathbb{R} \times \mathbb{R} \to_{\mathbb{R}} \mathbb{R} \times \mathbb{R}$,
  $(0, 0) \in \{x_2 = 0\}$ implies $T(0, 0) = (0, 0) \notin L_{0,1,1}$, so
  $T(\{x_2 = 0\}) \neq L_{0,1,1}$. Likewise, for $a = b = q = 0$, every
  $\mu \in \mathcal{P}(\mathbb{R}^2)$ satisfies $\mu(\{0 \cdot x_1 + 0 \cdot x_2 = 0\}) = 1$ while
  $O(\{x_2 = 0\}) \neq \mathbb{R}^2$ for every Euclidean isometry $O$.

- **Adjusted formulation (`Papers.arxiv_2105_07278.exists_isometryEquiv_image_axis_eq_line` and `Papers.arxiv_2105_07278.isOptimalCoupling_map_isometryEquiv_of_supported_on_line`)**:
  Assuming $(a, b) \neq (0, 0)$, let $r = \sqrt{a^2 + b^2} > 0$. The orientation-preserving
  Euclidean isometry
  \[
    O(u_1, u_2) = \left(\frac{q a / r - b u_1 - a u_2}{r},\; \frac{q b / r + a u_1 - b u_2}{r}\right)
  \]
  maps $\{u_2 = 0\}$ bijectively onto $\{a x_1 + b x_2 = q\}$. Because the squared Euclidean cost
  $c(\mathbf{x}, \mathbf{y}) = |x_1 - y_1|^2 + |x_2 - y_2|^2 = d_{\mathbb{R}^2}(\mathbf{x}, \mathbf{y})^2$
  is invariant under every Euclidean isometry $O$, $(O^{-1})_\# \mu$ is concentrated on
  $\{u_2 = 0\}$, the one-axis theorem (`Papers.arxiv_2105_07278.isOptimalCardinalFlow_of_snd_eq_dirac` /
  `Papers.arxiv_2105_07278.knotheRosenblattPlan_isOptimalCoupling`) yields an explicit optimal
  transport plan $\pi$ between $(O^{-1})_\# \mu$ and $(O^{-1})_\# \nu$, and $(O, O)_\# \pi$ is an
  optimal transport plan between $\mu$ and $\nu$.

### 2. Uniqueness Hypotheses in Theorem 9 (`corpe.tex`, lines 629–645)

- **Compiled source statement (Theorem 9, `corpe.tex`, lines 629–645)**:
  > Let $\mu,\nu\in\mathcal{P}(\mathbb{R}^2)$, and let $c=c_1+c_2$ be a separable cost function
  > with $c_i(x_i,y_i)=h(|x_i-y_i|)$ for a convex function $h:\mathbb{R}\to[0,\infty)$ satisfying
  > $h(0)=0$. If $\mu(\{x_2=0\})=1$, then the optimal cardinal flow $(f^{(1)},f^{(2)})$ between
  > $\mu$ and $\nu$ is defined as
  > \[
  >   f^{(1)} := (F^{[-1]}_{\mu_1},F^{[-1]}_{\nu_1})_\#\mathcal{L}_{|[0,1]}\otimes \delta_0
  >   \quad\text{and}\quad
  >   f^{(2)} := (\delta_0 \otimes (F^{[-1]}_{\nu_{|y_1}})_\#\mathcal{L}_{|[0,1]})\otimes \nu_1.
  > \]
  > In particular,
  > \[
  >   W_c(\mu,\nu)=W_{c_1}(\mu_1,\nu_1)+\int_{\mathbb{R}} W_{c_2}(\delta_0,\nu_{|y_1})\,d\nu_1.
  > \]

- **Note**:
  Theorem 9 refers to "the optimal cardinal flow $(f^{(1)}, f^{(2)})$" under the standing
  hypothesis of Section 3.3.2 that $h \ge 0$ is merely convex with $h(0) = 0$. While optimality of
  the explicit flow `(axisOptimalFlow₁, axisOptimalFlow₂)` and the exact cost evaluation formula
  hold for every merely convex $h \ge 0$ with $h(0) = 0$, uniqueness of the optimal cardinal flow
  depends on the one-dimensional uniqueness result (**Theorem 1**, `ot_theory.tex`, lines 182–189),
  which requires both **strict convexity** of $h$ and **finite transport cost**. When $h$ is only
  convex (for instance $h(t) = t$, where multiple one-dimensional couplings between $\mu_1$ and
  $\nu_1$ can attain the same $W_1$ cost) or when the optimal transport cost is $+\infty$, other
  cardinal flows can achieve the same optimal cost.

- **Adjusted formulation**:
  - Optimality and exact cost evaluation are formalized under mere convexity of $h \ge 0$ with
    $h(0) = 0$ in `Papers.arxiv_2105_07278.isOptimalCardinalFlow_axisOptimalFlow`,
    `Papers.arxiv_2105_07278.isOptimalCardinalFlow_of_snd_eq_dirac`,
    `Papers.arxiv_2105_07278.transportCost_eq_of_snd_eq_dirac_zero`, and
    `Papers.arxiv_2105_07278.integral_transportCost_eq_of_snd_eq_dirac_zero`.
  - Uniqueness of `(axisOptimalFlow₁, axisOptimalFlow₂)` is formalized separately in
    `Papers.arxiv_2105_07278.unique_axisOptimalCardinalFlow_of_strictConvex` under the explicit
    hypotheses of strict convexity of $h$ on $[0, \infty)$ and finite transport cost.

## Source & Attribution

- **Title**: *On the Pythagorean Structure of the Optimal Transport for Separable Cost Functions*
- **Author(s)**: Gennaro Auricchio
- **Copyright**: Copyright © 2021–2024 Gennaro Auricchio (arXiv preprint submitted 2021-05-15 as `arXiv:2105.07278v1`; journal version published 2024 in *Rendiconti Lincei – Matematica e Applicazioni*; retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.07278v1 (`arXiv:2105.07278v1`, submitted 2021-05-15); journal version: *Rendiconti Lincei – Matematica e Applicazioni* (2024), DOI: https://doi.org/10.4171/rlm/1026
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Map

This formalization covers all definitions, constructions, lemmas, propositions, theorems,
corollaries, examples, and remarks of Gennaro Auricchio, *On the Pythagorean Structure of the
Optimal Transport for Separable Cost Functions* (`arXiv:2105.07278v1`), inside
`namespace Papers.arxiv_2105_07278`, proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

- [`Papers/arxiv_2105_07278/CardinalFlow.lean`](Papers/arxiv_2105_07278/CardinalFlow.lean) —
  Section 2.1 (measure-theoretic preliminaries: push-forwards and Lemma 1 `pushforward_chain_rule`,
  marginals, Lemma 2 `exists_gluing_plan`, regular conditional laws along coordinates `condLawFst`
  and `condLawSnd`, and disintegration `disintegration_fst` / `disintegration_snd`) and Section
  3.1a (*The Cardinal Flow and the Pivot Measure Formulation*, `corpe.tex`, lines 1–115): separable
  cost functions (`IsSeparableCost`, `IsSeparableRealCost`, `separableCostOfReal`), admissible
  cardinal flows (`IsCardinalFlow`), cardinal flow projection `toCardinalFlow`, cardinal flow costs
  (`cardinalFlowCost₁`, `cardinalFlowCost₂`, `cardinalFlowCost`), optimal cardinal flows
  (`IsOptimalCardinalFlow`), equivalence between the Kantorovich optimal transport problem and the
  cardinal flow problem (Theorem 3: `optimalCardinalFlowCost`,
  `transportCost_eq_iInf_cardinalFlowCost`,
  `isOptimalCoupling_iff_isOptimalCardinalFlow_toCardinalFlow`,
  `isOptimalCardinalFlow_iff_exists_isOptimalCoupling`), inheritance of uniqueness (Corollary 2:
  `unique_optimalCardinalFlow_of_unique_optimalCoupling`), and non-injectivity of `L` (Remark 4:
  `toCardinalFlow_not_injective`, `optimalCardinalFlow_not_unique_optimalCoupling`).
- [`Papers/arxiv_2105_07278/PivotDecomposition.lean`](Papers/arxiv_2105_07278/PivotDecomposition.lean) —
  Section 3.1b (*The Cardinal Flow and the Pivot Measure Formulation*, `corpe.tex`, lines 116–341):
  intermediate measures (`IsIntermediateMeasure`), gluing condition (`CardinalFlowGluesOn`),
  pivot measures (`IsPivotMeasure`), the pivoting functional (`pivotingFunctional`), existence of
  pivot measures (`exists_isPivotMeasure_of_lowerSemicontinuous`), the Pythagorean decomposition
  theorem (Theorem 4: `transportCost_eq_pivotingFunctional_of_isPivotMeasure`,
  `integral_transportCost_eq_of_isPivotMeasure`), cardinal-flow gluing on intermediate measures
  (Lemma 4: `exists_cardinalFlowGluesOn_of_isIntermediateMeasure`), and the variational infimum
  representation over intermediate measures (Theorem 5: `transportCost_eq_iInf_pivotingFunctional`,
  `transportCost_eq_iInf_pivotingFunctional_real_prod`).
- [`Papers/arxiv_2105_07278/ConditionalIndependence.lean`](Papers/arxiv_2105_07278/ConditionalIndependence.lean) —
  Section 3.2 (*Independence of the Optimal Coupling*, `corpe.tex`, lines 342–501): the discrete
  switching non-uniqueness example (Example 1: `switchingMu`, `switchingNu`, `switchingPlanConvex`),
  conditional laws of cardinal flows (`flowFstCondLaw`, `flowSndCondLaw`), conditionally
  independent gluing (`indepCondKernel`, `indepCondPlan`), recovery of optimal couplings from an
  optimal cardinal flow (Lemma 5: `isOptimalCoupling_glueCondKernel`,
  `isOptimalCoupling_indepCondPlan`), conditional independence of `(X₁, Y₂)` given `(Y₁, X₂)` and
  of `(X₂, Y₁)` given `(X₁, Y₂)` assuming only that a unique optimal coupling exists for any
  measurable separable cost (Theorem 6: `condIndep_fst_snd_of_unique_optimalCoupling`,
  `condIndep_snd_fst_of_unique_optimalCoupling`), and degenerate-marginal pivot characterizations
  (Corollary 3: `intermediateMeasure_eq_prod_dirac_of_snd_eq_dirac`,
  `intermediateMeasure_eq_dirac_prod_of_fst_eq_dirac`,
  `isOptimalCoupling_of_snd_and_fst_eq_dirac`).
- [`Papers/arxiv_2105_07278/SeparableDistances.lean`](Papers/arxiv_2105_07278/SeparableDistances.lean) —
  Section 2.2.2 (*Wasserstein Distance*, `ot_theory.tex`, lines 231–234, Theorem 2: completeness,
  second countability, Polishness, and the homeomorphism
  `WassersteinSpace p X ≃ₜ ProbabilityMeasure X` for bounded Polish spaces) and Section 3.3.1
  (*Separable Distances*, `corpe.tex`, lines 502–604: Pythagorean decomposition of the
  `1`-Wasserstein distance on `WithLp 1 (X₁ × X₂)` along any pivot measure in Theorem 7,
  `wassersteinEDist_one_withLp_eq_add_of_isPivotMeasure` and
  `wassersteinDist_one_withLp_eq_add_of_isPivotMeasure`, together with the Remark 6 counterexample
  `sepConverseZeta_isPivotMeasure_and_unique` / `sepConverseNu_minimizes_triangle_not_pivot`
  showing that minimizing the sum of joint `1`-Wasserstein distances
  $W_d(\mu, \lambda) + W_d(\lambda, \nu)$ over intermediate measures $\lambda$ does not
  characterize pivot measures).
- [`Papers/arxiv_2105_07278/EuclideanPlanarTransport.lean`](Papers/arxiv_2105_07278/EuclideanPlanarTransport.lean) —
  Section 3.3.2 (*Cardinal Flow in the Euclidean Space*, `corpe.tex`, lines 605–699): quantile and
  `L¹` CDF decompositions on `ℝ × ℝ` (Theorem 8: `transportCost_eq_quantile_of_isPivotMeasure`,
  `wassersteinEDist_one_real_prod_eq_cdf_of_isPivotMeasure`), explicit optimal cardinal flow
  `(axisOptimalFlow₁, axisOptimalFlow₂)` and cost evaluation when `μ` is supported on `{x₂ = 0}`
  (Theorem 9: `isOptimalCardinalFlow_axisOptimalFlow`, `isOptimalCardinalFlow_of_snd_eq_dirac`,
  `transportCost_eq_of_snd_eq_dirac_zero`, `integral_transportCost_eq_of_snd_eq_dirac_zero`, and
  uniqueness under strict convexity and finite cost in
  `unique_axisOptimalCardinalFlow_of_strictConvex`), Knothe–Rosenblatt optimality (Remark 7:
  `knotheRosenblattPlan`, `knotheRosenblattPlan_isOptimalCoupling`), and the planar quadratic-cost
  affine-line reduction via Euclidean rigid motions (Corollary 4:
  `exists_isometryEquiv_image_axis_eq_line`,
  `isOptimalCoupling_map_isometryEquiv_of_supported_on_line`) together with obstruction proofs
  documented in `## Formalization Notes`.

### Reusable `PaperLib` Prerequisites

- [`PaperLib/MeasureTheory/OptimalTransport/ConvexMonotonePlan.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/MeasureTheory/OptimalTransport/ConvexMonotonePlan.lean) —
  co-monotone quantile coupling optimality, strict convexity uniqueness (Theorem 1), and
  `1`-Wasserstein `L¹` CDF identity on `ℝ` (Corollary 1).
- [`PaperLib/MeasureTheory/OptimalTransport/MeasurablePlanSelection.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/MeasureTheory/OptimalTransport/MeasurablePlanSelection.lean) —
  measurable selection of optimal transport kernels `MeasureTheory.optimalCouplingKernel` (Lemma 3)
  via Kuratowski–Ryll–Nardzewski measurable selection.

## Scope

- Every definition, lemma, proposition, theorem, corollary, example, and remark across the compiled
  source (`intro.tex`, `ot_theory.tex`, and `corpe.tex`, lines 1–699) is formalized in
  `Papers.arxiv_2105_07278` and its `PaperLib` prerequisites unconditionally under standard Lean
  axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.
