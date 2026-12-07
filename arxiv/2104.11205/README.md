# Lipschitz Bernoulli Utility Functions (`arXiv:2104.11205v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of every compiled definition, lemma, proposition,
theorem, and corollary in Efe A. Ok and Nik Weaver, *Lipschitz Bernoulli
utility functions* (`arXiv:2104.11205v1`, `main.tex`,
lines `1–1906`), proved inside `namespace Papers.arxiv_2104_11205` under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero
`sorry`s.

Three statements in the source preprint require qualification under their
literal hypotheses: the portfolio optimality first-order condition in
Section 3.5 (which requires an interior maximizer), Lemma 4.12 (single-point
derivative approximation), and Proposition 5.1 (which requires convexity of the
choice set $P$). Each is formalized with an explicit standard-Lean-axiom
counterexample and a sharp repair in
[Formalization Notes](#formalization-notes), and every downstream theorem is
proved in full using those repairs.

## Source & Attribution

- **Title**: *Lipschitz Bernoulli utility functions*
- **Author(s)**: Efe A. Ok, Nik Weaver
- **Copyright**: Copyright © 2021, 2023 Efe A. Ok, Nik Weaver (2021 arXiv preprint; published 2023 in *Mathematics of Operations Research*; retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.11205 (`arXiv:2104.11205v1`); DOI: https://doi.org/10.1287/moor.2022.1270; Mathematics of Operations Research
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the accompanying [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Canonical Shared Carriers

- **$\Delta_1(X)$ and $W_1$**: `TauCeti.WassersteinSpace 1 X`,
  `TauCeti.wassersteinEDist 1`, `w1Dist`, and the non-instance metric
  `w1MetricSpace` for separable Borel metric spaces.
- **Lipschitz dual spaces**: `OptimalTransport.LipZero X e`,
  `OptimalTransport.ArensEellsSpace X`,
  `OptimalTransport.ZeroMassSignedMeasure X`, and
  `OptimalTransport.arensEellsDualEquiv`.
- **Radon & Clarke analysis**: `MeasureTheory.RadonSignedMeasure`,
  `MeasureTheory.signedRieszMarkovEquiv`,
  `PaperLib.Optimization.VariationalAnalysis.ClarkeCalculus`, and
  `TauCeti.Analysis.Calculus.Rademacher`.

## Module & Claim Inventory

| Module | Paper Section(s) | Key Formalized Results |
| :--- | :--- | :--- |
| [WassersteinDefs.lean](Papers/arxiv_2104_11205/WassersteinDefs.lean) | §2.1 (Part I) | `deltaOneMeasure`, `w1Dist`, Proposition 2.1 (`altdelta1`: `prop2_1_prod_iff_dist`, `prop2_1_equiv`, `integrable_dist_iff_forall_lipschitz_integrable`), `forall_hasFiniteMoment_iff_boundedSpace` ($\Delta_1(X) = \Delta(X) \iff X$ bounded), `mix` and mixture identities |
| [WassersteinDuality.lean](Papers/arxiv_2104_11205/WassersteinDuality.lean) | §2.1 (Part II) | Separable non-Polish Kantorovich–Rubinstein duality (`krthm`: `wassersteinEDist_one_eq_iSup_separable`, `w1Dist_eq_iSup_abs`, `w1Dist_eq_iSup_lipZero`), `w1MetricSpace`, `w1Dist_mix_le`, `w1Dist_mix_left`, `tendsto_w1Dist_iff_weak_and_uniformlyIntegrable` |
| [KantorovichRubinstein.lean](Papers/arxiv_2104_11205/KantorovichRubinstein.lean) | §2.2 | `KRSpace X`, `krIntegral`, `krNorm`, `NormedAddCommGroup` / `NormedSpace ℝ`, Proposition 2.2 (`krprop`: `pDiffKR`, `krNorm_pDiffKR_eq_w1Dist`, `mem_krSpace_iff_eq_zero_or_exists_nonneg_smul_pDiffKR`, `zeroMassToKR`, `dense_finSupp_krSpace`), `separableSpace_arensEellsSpace`, `krToArensEells`, Theorem 2.3 (`duality`: `krDualEquiv`), weak* vs pointwise/uniform convergence, unit-ball compactness & separability |
| [Preorders.lean](Papers/arxiv_2104_11205/Preorders.lean) | §3.1–3.4 (Defs) | `StrictPart`, `EquivPart`, `IsPreorderOn`, `IsTotalOn`, `probMix`, `IsWeaklyAffine`, `IsAffinePreorder`, `IsTVSWeaklyAffineOn`, Lemma 3.1 (`basiclemma`), convex-graph characterizations, `minSupp` counterexample (`minSuppDeltaOnePreorder_isWeaklyAffine`, `minSuppDeltaOnePreorder_not_isAffine`, `strictPart_minSuppDeltaOnePreorder_not_isWeaklyAffine`), `IsWeaklyContinuous`, `IsW1ContinuousPreorder`, Bernoulli utility & multi-utility definitions |
| [PortfolioOpt.lean](Papers/arxiv_2104_11205/PortfolioOpt.lean) | §3.5 | Rademacher a.e. differentiability (`rademacher_ae_differentiableAt`, `rademacher_ae_differentiableAt_on`), `portfolioUtility` and its Lipschitz bound, interior optimality `0 ∈ ∂F(α*)` (`zero_mem_clarkeSubdiff_portfolio_of_interior_max`, `zero_mem_clarkeSubdiff_portfolio_of_lt_budget`), boundary counterexamples (`portfolio_boundary_max_zero_notMem_clarkeSubdiff`, `not_portfolio_literal`), Clarke's limiting-gradient formula (`clarkeSubdiff_eq_convexHull_limitingGrads`), and Carathéodory `(n+1)`-sequence optimality (`portfolio_caratheodory_optimality`) |
| [ClassicalExpectedUtility.lean](Papers/arxiv_2104_11205/ClassicalExpectedUtility.lean) | §3.3–3.4 | Grandmont's expected utility theorem (`grandmont_expected_utility`), `compactSpace_probabilityMeasure`, and Dubra–Maccheroni–Ok expected multi-utility theorem (`dmo_expected_multi_utility`) |
| [LipschitzUtilities.lean](Papers/arxiv_2104_11205/LipschitzUtilities.lean) | §4.1–4.3 | Definition 4.1 (`IsLipschitzPreorder`), Proposition 4.2 (`liputilities`), §4.2 stochastic orders (`univariateStochDom`, `rampUtility`, `groupStochDom`, `lowerDistUtility`, affinity & Lipschitzness of both), Lemma 4.5 (`mainlemma`: `coneOfPreorder` convexity, order characterization, closedness), Theorem 4.6 (`mainthm`: `expected_lipschitz_multi_utility_iff`, `expected_lipschitz_multi_utility_lipZero_iff`), `isW1ContinuousPreorder_of_isLipschitz_affine`, Corollary 4.7 (`maincor`: `expected_lipschitz_utility_iff`, `expected_lipschitz_utility_lipZero_iff`) |
| [LevinDifferentiation.lean](Papers/arxiv_2104_11205/LevinDifferentiation.lean) | §4.7 (Part I) | `IsLevinLipschitz`, `isClosed_of_isLevinLipschitz`, `isLevinLipschitz_iff_exists_single_lipschitz_of_isTotal`, `isLevinLipschitz_of_isLipschitzMultiUtility`, Lemma 4.12 counterexamples (`levin1_false_witness`, `not_levin1_literal_real`), sharp repair (`levin1_repaired`), and Lemma 4.13 (`levin2`: `levin2_of_convex_interior`, `levin2_affineMap_of_convex_interior`) |
| [AffineCore.lean](Papers/arxiv_2104_11205/AffineCore.lean) | §4.6 & §6.1 | Schmeidler's theorem (`schmeidler_total_of_connected_sections`, `schmeidler_total_of_connected`), connectedness of `Δ₁(X)` (`connectedSpace_deltaOne`), Lemma 6.1 (`walemma`: `isAffinePreorder_of_isWeaklyAffine_of_isW1Continuous`), and Proposition 6.2 (`affprop`: `IsAffineCore`, `affineCore`, `affineCore_isAffineCore`) |
| [Maximization.lean](Papers/arxiv_2104_11205/Maximization.lean) | §5 | `IsWeakStarCompactLipZero`, `IsStrictlyIncreasingLipZero`, `maxSet`, `argMaxSet`, Phelps Proposition 1.1 barycenter theorem (`existsUnique_barycenter_lipZero`, `barycenter_integral_eq`), `argmax` (`biUnion_argMaxSet_eq_biUnion_probMeasure`), Proposition 5.1 counterexamples (`maximization_nonconvex_counterexample`, `not_maximization_literal`, `maximization_empty_utility_counterexample`), and repaired Proposition 5.1 (`maximization_repaired`) |
| [Representations.lean](Papers/arxiv_2104_11205/Representations.lean) | §4.4–4.6 | Positive affine & sphere invariance, `maximalLipZeroCone`, Corollary 4.8 (`convexmulti`: `exists_weakStarClosed_convex_unitBall_multiUtility_iff`, `exists_weakStarCompact_convex_unitBall_multiUtility_iff`), `KRWeakStar`, `krWeakStarClosedConvexCone`, Theorem 4.9 (`same_preorder_iff_eq_krWeakStarClosedConvexCone`), `IsProperLipZeroMultiUtility`, Theorem 4.10 (`proper`: `exists_convex_proper_lipZeroMultiUtility_iff`), Proposition 4.11 (`nogo`: `total_of_strictlyIncreasing_weakStarCompact`) |
| [LevinAndAffineCore.lean](Papers/arxiv_2104_11205/LevinAndAffineCore.lean) | §4.7 (Part II) & §6.2 | `finsetConvexMix`, Theorem 4.14 (`levinthm`: `isLipschitzPreorder_iff_isLevinLipschitz`), and Theorem 6.3 (`affineCore_isLevinLipschitz`, `affineCore_isLipschitzPreorder`, `affineCore_expected_lipschitz_multi_utility`, `affineCore_expected_lipschitz_multi_utility_lipZero`) |
| [AnscombeAumann.lean](Papers/arxiv_2104_11205/AnscombeAumann.lean) | §2.2 (Direct Sum) & §7.1 | Finite direct sum duality (`krPiDualEquiv`, `exists_lipZero_family_of_strongDual_piLp`), `Act`, `actW1Dist`, `actMix`, `actDiffKR`, `actConeOfPreorder`, Theorem 7.1 (`spthm`, `speqn`: `act_expected_lipschitz_multi_utility_iff`) |
| [ProbabilisticSophistication.lean](Papers/arxiv_2104_11205/ProbabilisticSophistication.lean) | §7.2 | `mixPMF`, `actReduce`, `IsProbSophisticated`, `IsLocallyProbSophisticated`, `IsNontrivialPreorder`, `IsSinglePriorMultiUtility`, `isProbSophisticated_of_isSinglePriorMultiUtility`, Theorem 7.2 (`finalthm`: `single_prior_expected_multi_utility_iff`) |

## Formalization Notes

- **Typographical note on Theorem 6.3 (`main.tex:1586`)**: The informal prose
  at `main.tex:1586` prints "Lipschitz functions on $\Delta_1(X)$", whereas the
  displayed expected-utility integral $\int_X u\,{\rm d}p \geq \int_X u\,{\rm d}q$
  (`main.tex:1589–1590`) and proof (`main.tex:1605–1607`, via Theorems 4.14 and
  4.6) refer to Lipschitz Bernoulli utilities $u : X \to \mathbb{R}$, as
  formalized in `affineCore_expected_lipschitz_multi_utility` and
  `affineCore_expected_lipschitz_multi_utility_lipZero`.

Source: Efe A. Ok and Nik Weaver, *Lipschitz Bernoulli utility functions*,
`arXiv:2104.11205v1` (`main.tex`, April 2021; published in
*Mathematics of Operations Research*, 2023,
`https://doi.org/10.1287/moor.2022.1270`).

The three items below document places where a literal statement in the source
preprint admits a counterexample under its stated hypotheses, together with the
repaired formulation proved in Lean 4 under which all downstream results hold.

---

### 1. Section 3.5 Portfolio Optimization (`main.tex:721`)

- **Compiled claim**: For a bounded-support return distribution $\mu$ on
  $\mathbb{R}^n$, a Lipschitz Bernoulli utility $u : \mathbb{R} \to \mathbb{R}$,
  price vector $\pi \in \mathbb{R}^n$, and wealth $W > 0$, Section 3.5 states
  that if $\alpha^*$ maximizes $F(\alpha) = \int u(\alpha \cdot a)\,\mu({\rm d}a)$
  over the budget set $B(\pi, W) = \{\alpha \in \mathbb{R}^n : \pi \cdot \alpha \leq W\}$,
  then $\mathbf{0} \in \partial F(\alpha^*)$.
- **Discrepancy**: At a boundary maximizer where $\pi \cdot \alpha^* = W$, the
  Clarke generalized gradient $\partial F(\alpha^*)$ need not contain $\mathbf{0}$
  (in general, constrained optimality places $\mathbf{0}$ in
  $\partial F(\alpha^*) + N_{B(\pi, W)}(\alpha^*)$ rather than $\partial F(\alpha^*)$).
- **Counterexamples (`Papers/arxiv_2104_11205/PortfolioOpt.lean`)**:
  `Papers.arxiv_2104_11205.portfolio_boundary_max_zero_notMem_clarkeSubdiff` and
  `Papers.arxiv_2104_11205.not_portfolio_literal`
  (proved under standard Lean axioms) take $n = 1$, $\pi = 1$, $W = 1$,
  $\mu = \delta_1$, and $u = \mathrm{id}$; then $\alpha^* = 1$ maximizes
  $F(\alpha) = \alpha$ on $\{\alpha : \alpha \leq 1\}$ with $\pi \cdot \alpha^* = W$,
  yet $\mathbf{0} \notin \partial F(1) = \{1\}$.
- **Sharp repair (`Papers/arxiv_2104_11205/PortfolioOpt.lean`)**:
  `Papers.arxiv_2104_11205.zero_mem_clarkeSubdiff_portfolio_of_interior_max`
  (along with `zero_mem_clarkeSubdiff_portfolio_of_lt_budget` and
  `portfolio_caratheodory_optimality`) establishes $\mathbf{0} \in \partial F(\alpha^*)$
  and the Carathéodory $(n+1)$-sequence optimality condition under the
  interior-maximizer hypothesis $\alpha^* \in \operatorname{int} B(\pi, W)$
  (equivalently $\pi \cdot \alpha^* < W$ when $\pi \neq 0$).

---

### 2. Lemma 4.12 (`main.tex:1339–1357`)

- **Compiled claim**: Let $S$ be a closed convex $m$-dimensional subset of
  $\mathbb{R}^m$ equipped with an affine preorder $\succsim$, let
  $f : S \to \mathbb{R}$ be $1$-Lipschitz and $\succsim$-increasing, and let
  $x, y \in S$ and $\epsilon > 0$. The lemma claims that there is a single
  point $z \in S$ at which $f$ is differentiable with derivative $g$ such that
  $|g(x) - g(y) - (f(x) - f(y))| < \epsilon$ and $g|_S$ is
  $\succsim$-increasing.
- **Discrepancy**: Even in dimension $m = 1$, a single derivative $g = D f(z)$
  need not approximate the increment $f(x) - f(y)$: Rademacher's theorem and
  the Fundamental Theorem of Calculus along a slightly perturbed segment yield an
  integral average of derivatives, not a single differentiability point where the
  directional derivative hits the chord slope. Moreover, the proof's scaling
  argument ($\frac{1}{n} x' \succsim \frac{1}{n} y'$ after translating $z$ to
  $0$) requires $z \in \operatorname{int} S$ unless $\succsim$ extends to a
  neighborhood of $z$.
- **Counterexamples (`Papers/arxiv_2104_11205/LevinDifferentiation.lean`)**:
  `Papers.arxiv_2104_11205.levin1_false_witness` and
  `Papers.arxiv_2104_11205.not_levin1_literal_real` (proved under standard
  Lean axioms) instantiate $S = [-1, 1] \subseteq \mathbb{R}$ (closed, convex,
  with nonempty interior), the affine preorder $r = (\cdot = \cdot)$,
  $f(t) = |t|$ ($1$-Lipschitz and $r$-increasing), $x = 1$, $y = -1$, and
  $\epsilon = 1/2$. At every point $z \in [-1, 1]$, $f$ has a derivative $g$
  within $S$ only for $z \neq 0$, where $g(1) = \pm 1$ and
  $|g(1) - g(-1) - (f(1) - f(-1))| = |2 g(1) - 0| = 2 \ge \epsilon$.
- **Sharp repair (`Papers/arxiv_2104_11205/LevinDifferentiation.lean`)**:
  `Papers.arxiv_2104_11205.levin1_repaired` proves (in any
  finite-dimensional real normed space $E$, for convex $S$ with
  `(interior S).Nonempty` and weakly affine preorder $r$ on $S$) that there
  exist two interior differentiability points $z_1, z_2 \in \operatorname{int} S$
  and $\theta \in [0, 1]$ such that the convex combination
  $g = (1 - \theta) D f(z_1) + \theta D f(z_2)$ satisfies $\|g\| \le 1$, is
  $r$-increasing on $S$, and satisfies $|g(x) - g(y) - (f(x) - f(y))| < \epsilon$.
  All downstream consequences — Lemma 4.13 (`levin2_of_convex_interior`,
  `levin2_affineMap_of_convex_interior`), Theorem 4.14
  (`isLipschitzPreorder_iff_isLevinLipschitz`), and Theorem 6.3
  (`affineCore_expected_lipschitz_multi_utility`) — hold in full using this
  repair.

---

### 3. Proposition in Section 5 (`main.tex:1422–1434`, proof `1436–1478`)

- **Compiled claim**: For a pointed separable metric space $X$, a preorder
  $\succsim$ on $\Delta_1(X)$, and convex multi-utilities
  $\mathcal{U}, \mathcal{V} \subseteq \mathrm{Lip}_0(X)$ with $\mathcal{U}$
  weak*-compact and $\mathcal{V}$ strictly $\succsim$-increasing, the
  proposition states the double inclusion
  $$\bigcup_{v \in \mathcal{V}} \arg\max_{p \in P} \int_X v\,{\rm d}p
    \;\subseteq\; \mathrm{MAX}(P, \succsim)
    \;\subseteq\; \bigcup_{u \in \mathcal{U}} \arg\max_{p \in P} \int_X u\,{\rm d}p$$
  "for any $P \subseteq \Delta_1(X)$".
- **Discrepancy**: The proof (`main.tex:1464`) asserts that
  $\{\zeta_p : p \in P\} \subseteq C(\mathcal{U})$ is convex, which requires
  $P$ to be convex (`IsDeltaOneConvex P`), and the separating-hyperplane /
  barycenter step also uses nonemptiness of $\mathcal{U}$ (`𝒰.Nonempty`, since
  otherwise $\succsim$ is total indifference and $\mathrm{MAX}(P, \succsim) = P$
  cannot lie in the empty union when $P \neq \emptyset$).
  Without convexity of $P$, the second inclusion fails even when $\succsim$ is
  affine, $P$ is nonempty, and both $\mathcal{U}$ and $\mathcal{V}$ are nonempty.
- **Counterexamples (`Papers/arxiv_2104_11205/Maximization.lean`)**:
  `Papers.arxiv_2104_11205.maximization_nonconvex_counterexample` and
  `Papers.arxiv_2104_11205.not_maximization_literal` (proved under standard
  Lean axioms) take $X = \mathrm{Fin}\,3$ with the discrete metric and
  basepoint $0$, $u_k(x) = \mathbf{1}_{x = k}$ ($k = 1, 2$),
  $\mathcal{U} = \operatorname{conv}\{u_1, u_2\}$,
  $\mathcal{V} = \{(1 - t)u_1 + t u_2 : t \in (0, 1)\}$, the induced affine
  preorder $r$, and the three-point non-convex set $P = \{\delta_1, \delta_2, p^*\}$
  where $p^* = \frac{1}{3}(\delta_0 + \delta_1 + \delta_2)$. Here $p^* \in
  \mathrm{MAX}(P, r)$, yet every $u = (1 - t)u_1 + t u_2 \in \mathcal{U}$ gives
  $\int u\,{\rm d}p^* = \frac{1}{3} < \max(1 - t, t) \le
  \max_{p \in P} \int u\,{\rm d}p$. Additionally,
  `Papers.arxiv_2104_11205.maximization_empty_utility_counterexample` verifies that
  `𝒰.Nonempty` is necessary even when $P$ is convex and nonempty.
- **Sharp repair (`Papers/arxiv_2104_11205/Maximization.lean`)**:
  `Papers.arxiv_2104_11205.biUnion_argMaxSet_subset_maxSet` establishes the
  first inclusion for arbitrary $P \subseteq \Delta_1(X)$, and
  `Papers.arxiv_2104_11205.maxSet_subset_biUnion_argMaxSet` together with
  `Papers.arxiv_2104_11205.maximization_repaired` establish both inclusions
  under the hypotheses `IsDeltaOneConvex P` and `𝒰.Nonempty`.

## Verification

All modules compile cleanly with zero `sorry`s under standard Lean axioms:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system
lake exe axioms --module Papers.arxiv_2104_11205.ProbabilisticSophistication
```
