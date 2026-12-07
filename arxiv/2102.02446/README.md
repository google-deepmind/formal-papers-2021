# The Analysis from Nonlinear Distance Metric to Kernel-based Drug Prescription Prediction System

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *The Analysis from Nonlinear Distance Metric to Kernel-based Drug Prescription Prediction System*
- **Author(s)**: Der-Chen Chang, Ophir Frieder, Chi-Feng Hung, Hao-Ren Yao
- **Copyright**: Copyright © 2021 Der-Chen Chang, Ophir Frieder, Chi-Feng Hung, Hao-Ren Yao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2102.02446 (`arXiv:2102.02446v2`); arXiv cs.LG (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the [Formalization Notes](#formalization-notes) below are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope

All mathematical definitions, constructions, lemmas, propositions, theorems, and end-to-end witnesses from
Sections 1–4 of `main.tex` (`arXiv:2102.02446v2`) are formalized in Lean 4
(`v4.36.0`, `module` system) inside `namespace Papers.arxiv_2102_02446` under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`).

- **Graph kernels and finite active supports (`GraphKernels.lean`)**: `wlInLabels` and `wlOutLabels`
  aggregate incoming and outgoing neighbor event labels as `Multiset`s (with `WLLabel Label (s + 1)`
  storing `(label, wlInLabels, wlOutLabels)`), preserving neighbor-label multiplicities on general branching
  DAGs (`PatientGraph n Label`) as in Shervashidze et al. (`wl_distinguishes_degree_partitions` verifies
  1-step separation of non-isomorphic degree-partition DAGs `pgDeg22` and `pgDeg31` whose vertex histograms
  agree). Since `main.tex:496,502` cites $K_{tp}$ without stating an explicit closed-form formula in the
  manuscript, `temporalTopologicalKernel` provides a positive-semidefinite realization combining vertex-label
  counts, directed edge-pair counts, and accumulated temporal weights `edgeWeight`. All three graph kernels
  (`vertexHistogramKernel`, `weisfeilerLehmanKernel`, `temporalTopologicalKernel`), their Gram matrices, and
  their RKHS carriers are evaluated over finite active supports requiring only `[DecidableEq Label]` (with
  `[Fintype Label]` used only for the optional full-alphabet inner-product equivalence
  `temporalTopologicalKernel_eq_inner`).
- **Temporal distance kernel on $\mathbb{R}^d$ and general inner-product spaces (`PatientGraph.lean`)**:
  `isPsdKernel_temporalDistance`, `posSemidef_scalarKernelMatrix_temporalDistance`, and
  `posSemidef_temporalDistanceMetricGramMatrix` establish positive semidefiniteness of
  $k_t(x, y) = C e^{-\alpha \|x - y\|}$ (`C ≥ 0`, `α ≥ 0`) on arbitrary real inner-product spaces `E`
  (covering `EuclideanSpace ℝ (Fin d)` for every `d : ℕ`, in addition to the 1D specialization
  `posSemidef_temporalDistanceGramMatrix`).
- **Curved-manifold vs. Euclidean coordinate coverage (`GeometricAnalysis.lean`)**:
  `laplaceBeltrami_green_ibp_manifold` (via `TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem`) and
  `chow_rashevsky_manifold` (via `PaperLib.Geometry.SubRiemannian.ChowRashevsky`) formalize Laplace–Beltrami
  Green integration by parts and Chow–Rashevskii horizontal connectivity on general boundaryless smooth
  (and Riemannian) manifolds `M`. The expository background illustrations in Sections 3.1 and 3.3
  (`sumOfSquaresOp_laplacian_and_ibp`, `heatKernelAsymptoticApprox`, `repaired_hamiltonJacobi_quadraticAction`,
  `subellipticHeatKernel_eq_scaledAction_integral`, `subellipticHeatKernel_elliptic_reduction`) are formalized
  in flat Euclidean coordinate models `EuclideanSpace ℝ (Fin n)`.
- **Totalized `t : ℝ` domain in elliptic reduction (`GeometricAnalysis.lean`)**:
  `subellipticHeatKernel_eq_scaledAction_integral` (change-of-variables `λ = t • τ` for `subellipticHeatKernel`)
  and `subellipticHeatKernel_stepTwo_model` carry explicit `0 < t` guards, and
  `subellipticScaledAction_euclidean_hamiltonJacobi` and `repaired_hamiltonJacobi_quadraticAction` carry `t ≠ 0`
  guards. Only `subellipticHeatKernel_elliptic_reduction` omits `0 < t`, because when `m = n` the zero-dimensional
  multiplier space carries Dirac measure at `0`, making both sides identically equal for all `t : ℝ` under
  Lean's totalized real `rpow` and division (strictly stronger than the `0 < t` regime of `main.tex:489–490`).
- **Discrepancies and repairs**: Four statement discrepancies in `arXiv:2102.02446v2` (Hamilton–Jacobi $1/t$
  scaling, spherical cosine double-`cos` and unit-sphere triangle inequality, Proposition 3.2 / Theorem 3.3
  involutivity, codimension, and regularity hypotheses, and cross-entropy eq. (4.3) sign/binary term) are
  documented in [Formalization Notes](#formalization-notes). Both compiling counterexamples to the literal
  expressions and proofs of the repaired statements are included.
- **Empirical evaluation sections**: Sections 5–7 of `main.tex` (`lines 578–903`: NHIRD electronic health
  record dataset setup, 10-fold cross-validation tables across 7 diseases, t-SNE visualization figures, and
  prose conclusion) consist solely of experimental descriptions, empirical tables, plots, and prose with no
  formal mathematical theorems, propositions, or lemmas.

---

## Module Architecture

### Paper Modules (`Papers/arxiv_2102_02446/`)

| Module | Source Coverage (`main.tex`) | Key Declarations |
| :--- | :--- | :--- |
| [PatientGraph.lean](Papers/arxiv_2102_02446/PatientGraph.lean) | Sec. 1 (L73), Sec. 2.2 Def. (L98–103) | `temporalDistanceKernel`, `isPsdKernel_temporalDistance`, `posSemidef_scalarKernelMatrix_temporalDistance`, `posSemidef_temporalDistanceMetricGramMatrix`, `posSemidef_scalarKernelMatrix_temporalDistance_real`, `temporalDistanceGramMatrix`, `realFeatureGramMatrix`, `cosineSimilarityKernel`, `PatientGraph`, `PatientGraph.ofEventTimes`, `PatientGraph.walkWeight_eq_sub`, `PatientGraph.acyclic_iff_not_liesOnCycle`, `PatientGraph.augmentDemographic` |
| [GraphKernels.lean](Papers/arxiv_2102_02446/GraphKernels.lean) | Sec. 2.3 (L105–107), Sec. 4 (L496) | `vertexHistogramKernel`, `weisfeilerLehmanKernel`, `temporalTopologicalKernel`, PSD Gram matrices (`posSemidef_*GramMatrix`), RKHS carriers (`*RKHS`, `*_kernel_apply`), `pos_graphKernels_augmented_ofEventTimes`, `wl_distinguishes_degree_partitions` |
| [UnifiedFramework.lean](Papers/arxiv_2102_02446/UnifiedFramework.lean) | Sec. 3.1 (L158–160), Sec. 4 eqs. (4.1)–(4.6) (L494–555) | `euclideanEmbeddingDistance`, `cosineDistance`, `literalSphereCosineFormula_self_pos_of_ne_zero`, `cosineDistance_not_triangle_on_unit_sphere`, `fusedKernelEmbedding`, `contrastiveLoss`, `paperRawCrossEntropyLoss_nonpos`, `binaryCrossEntropyLoss`, `unifiedObjective`, `sigmoidDecision`, `witnessUnitCohort_contrastiveLoss_eq_zero`, `witnessRadialChronic_cosine_zero_and_euclidean_pos` |
| [GeometricAnalysis.lean](Papers/arxiv_2102_02446/GeometricAnalysis.lean) | Sec. 3.1–3.3 (L122–492), Sec. 4 cohort integration | `sumOfSquaresOp_laplacian_and_ibp`, `laplaceBeltrami_green_ibp_manifold`, `gaussianHeatKernelRKHS`, `gaussianHeatKernel_solves_heat_eq`, `heatKernelAsymptoticApprox`, `repaired_hamiltonJacobi_quadraticAction`, `literalHamiltonJacobiLHS_counterexample`, `chow_rashevsky_manifold`, `chow_connectivity_and_cc_dist`, `grushin_mstep_brackets_and_connectivity`, `prop31_submanifold_horizontalConnected`, `prop32_foliatedStep_coordinateMap`, `prop32_ambient_noninvolutive_counterexample`, `thm33_codimOne_local_connectivity`, `thm33_bracketGenerating_local_connectivity`, `thm33_sharpness_witnesses`, `subellipticHeatKernel_eq_scaledAction_integral`, `subellipticScaledAction_euclidean_hamiltonJacobi`, `subellipticHeatKernel_elliptic_reduction`, `cohort_fused_embedding_end_to_end` |

### Reusable Sub-Riemannian Library Modules (`PaperLib/Geometry/SubRiemannian/`)

Paper-independent differential-geometric and PDE prerequisites formalized on canonical `Mathlib` and `TauCeti`
carriers:

- `PaperLib.Geometry.SubRiemannian.ChowRashevsky`: global Chow–Rashevskii horizontal connectivity on connected
  boundaryless smooth manifolds.
- `PaperLib.Geometry.SubRiemannian.HorizontalConnectivity.PiecewiseCurves`: piecewise-$C^1$ horizontal
  curves, joining equivalence relation, and coordinate conservation along horizontal paths.
- `PaperLib.Geometry.SubRiemannian.HorizontalConnectivity.ParametricFlow`: autonomous ODE flows with smooth
  initial-point and control parameter dependence, scaling identity, and Jacobian full-rank at small times.
- `PaperLib.Geometry.SubRiemannian.HorizontalConnectivity.Submanifold`: Proposition 3.1 local
  horizontally connected $m$-dimensional $C^{n+1}$ submanifolds and finite Carnot–Carathéodory distance.
- `PaperLib.Geometry.SubRiemannian.HorizontalConnectivity.GrushinOperator`: generalized $m$-step Grushin
  vector fields/brackets, sum-of-squares elliptic/subelliptic operators, formal adjoints, and integration by
  parts.
- `PaperLib.Geometry.SubRiemannian.HorizontalConnectivity.SubellipticHeatKernel`: Euclidean Gaussian heat
  kernel mass conservation and heat PDE, quadratic Hamilton–Jacobi PDE, and subelliptic-to-elliptic heat
  kernel reduction.
- `PaperLib.Geometry.SubRiemannian.HorizontalConnectivity.HormanderFiltration`: nowhere-involutive
  distributions, Hörmander bracket closure, bracket generation, and immersion leaf-tangency invariance.
- `PaperLib.Geometry.SubRiemannian.HorizontalConnectivity.FoliatedStep`: foliated horizontal charts,
  dimension-raising steps under non-involutivity (`stepSucc_of_not_isInvolutive`,
  `stepSucc_of_coordinateMap`) and bracket generation (`stepSucc_of_isBracketGenerating`), leaf sliding, and
  full-rank local connectivity.
- `PaperLib.Geometry.SubRiemannian.HorizontalConnectivity.TelemanConnectivity`: Teleman's local
  connectivity theorem (codimension-1 nowhere-involutive and general bracket-generating regimes),
  Chow–Rashevskii global connectivity and finite Carnot–Carathéodory distance, Heisenberg and Grushin
  applications, and $\mathbb{R}^3$/$\mathbb{R}^4$ sharpness witnesses.

---

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2102_02446.PatientGraph' 'Papers.arxiv_2102_02446.GraphKernels' 'Papers.arxiv_2102_02446.UnifiedFramework' 'Papers.arxiv_2102_02446.GeometricAnalysis'
lake exe axioms --module 'Papers.arxiv_2102_02446.GeometricAnalysis'
```

## Formalization Notes

This document records four statement discrepancies observed during the Lean 4 formalization of
Der-Chen Chang, Ophir Frieder, Chi-Feng Hung, and Hao-Ren Yao, *"The Analysis from Nonlinear Distance
Metric to Kernel-based Drug Prescription Prediction System"* (`main.tex`,
`arXiv:2102.02446v2`). Each item below is accompanied by a compiling counterexample theorem in
`Papers.arxiv_2102_02446` proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), together with the corresponding repaired statement formalized in the module.

---

### 1. Missing $1/t$ Factor in the Hamilton–Jacobi Spatial Sum (`main.tex:151–153`)

- **Source location**: `main.tex:151–153` (`arXiv:2102.02446v2`, Section 3.1).
- **Discrepancy**: On line 151, the left-hand side of the Hamilton–Jacobi equation is written as
  $$\frac{\partial}{\partial t}\!\left(\frac{d^2(x,x_0)}{2t}\right) + \frac{1}{2}\sum_{j=1}^n \left(X_j \frac{d^2(x,x_0)}{2}\right)^2 = 0,$$
  omitting the $1/t$ factor inside $X_j(d^2(x,x_0)/2)$ (whereas the right-hand side on line 152 writes
  $H(X_1(d^2/(2t)), \dots, X_n(d^2/(2t)))$, and line 476 omits the outer $\frac{1}{2}$ before $H$ under
  the $\frac{1}{2}\sum_j p_j^2$ Hamiltonian convention).
- **Formalized counterexample**: `Papers.arxiv_2102_02446.literalHamiltonJacobiLHS_eq` and
  `Papers.arxiv_2102_02446.literalHamiltonJacobiLHS_counterexample` (in
  `Papers/arxiv_2102_02446/GeometricAnalysis.lean`) prove that for `t ≠ 0` on
  `EuclideanSpace ℝ (Fin n)`, the literal expression evaluates to `(1 - t⁻¹ ^ 2) * ‖x - x₀‖ ^ 2 / 2`,
  which equals `3 / 8 ≠ 0` at `t = 2`, `x = EuclideanSpace.single 0 1`, `x₀ = 0` in `ℝ²`.
- **Repaired formulation**: `Papers.arxiv_2102_02446.repaired_hamiltonJacobi_quadraticAction` (via
  `Manifold.hamiltonJacobi_quadraticAction`) establishes
  $\partial_t h(t, x) + H(x, D_x h(t, x)) = 0$ for `h(t, x) = ‖x - x₀‖^2 / (2t)` and
  `H(x, p) = (1/2) * ∑ j, (p (X_j x))^2` for all `t ≠ 0`.

---

### 2. Double Cosine in the Spherical Cosine Metric Formula (`main.tex:159`)

- **Source location**: `main.tex:159` (`arXiv:2102.02446v2`, Section 3.1;
  compare eq. (4.4) at `main.tex:529–533`).
- **Discrepancy**: Line 159 writes the spherical cosine distance as
  $$d(x_1, x_2) = 1 - \cos\!\left(\frac{\langle x_1, x_2 \rangle}{\|x_1\| \cdot \|x_2\|}\right),$$
  applying `cos` to the cosine similarity $\langle x_1, x_2\rangle / (\|x_1\| \cdot \|x_2\|)$ instead
  of either $1 - \cos \theta$ (where $\cos \theta = \langle x_1, x_2 \rangle / (\|x_1\|\cdot\|x_2\|)$)
  or eq. (4.4)'s $1 - \frac{\langle x_1, x_2\rangle}{\|x_1\|\cdot\|x_2\|}$.
- **Formalized counterexamples**:
  - `Papers.arxiv_2102_02446.literalSphereCosineFormula_self_of_ne_zero` and
    `Papers.arxiv_2102_02446.literalSphereCosineFormula_self_pos_of_ne_zero` (in
    `Papers/arxiv_2102_02446/UnifiedFramework.lean`) show that for every nonzero vector `x` (including
    every point of `Metric.sphere 0 1`), the literal formula evaluates to `1 - Real.cos 1 > 0`, failing
    identity of indiscernibles ($d(x, x) = 0$).
  - Even after removing the extra `cos` as in eq. (4.4), `Papers.arxiv_2102_02446.cosineDistance` is a
    nonnegative symmetric semimetric on $\mathbb{S}^{n-1}$ satisfying $\frac{1}{2}\|x_1 - x_2\|^2 =
    d_{\mathrm{cosine}}(x_1, x_2)$, not a metric: `Papers.arxiv_2102_02446.cosineDistance_not_triangle_on_unit_sphere`
    shows that the three unit-circle points `(1, 0)`, `(3/5, 4/5)`, and `(0, 1)` on
    `Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1` satisfy `cosineDistance x y + cosineDistance y z = 3/5 < 1 = cosineDistance x z`.
- **Repaired formulation**: `Papers.arxiv_2102_02446.cosineDistance` (`1 - ⟪x, y⟫ / (‖x‖ * ‖y‖)`),
  `Papers.arxiv_2102_02446.sphere_angle_eq_arccos_inner`, and
  `Papers.arxiv_2102_02446.sphere_chordal_cosine_and_erratum_bridge`.

---

### 3. Non-Involutivity vs. Nowhere Non-Involutivity, Regularity ($C^1$ vs. $C^{r+1}$), and Codimension $\ge 2$ in Proposition 3.2 and Theorem 3.3 (`main.tex:281–300, 441–444`)

- **Source locations**:
  - Proposition 3.2: `main.tex:281–300` (`arXiv:2102.02446v2`, Section 3.2).
  - Theorem 3.3: `main.tex:441–444` (`arXiv:2102.02446v2`, Section 3.2).
- **Discrepancies**:
  - **(3a) Ambient vs. target-domain non-involutivity in Proposition 3.2**: Assuming only that $\mathcal{D}$ is
    non-integrable (non-involutive) on an ambient open set $U$ does not imply non-involutivity on the open chart
    image $\mathcal{R} = f(\mathcal{R}^*) \subset U$, nor does it yield a $(m+1)$-dimensional horizontally
    connected manifold inside $\mathcal{R}$.
  - **(3b) Ambient non-involutivity and arbitrary rank in Theorem 3.3**:
    1. If a rank-$m$ distribution $\mathcal{D}$ is non-involutive globally on $U$ but involutive on an open
       subdomain $U_1 \subset U$, no nonempty open $U_2 \subset U_1$ can be horizontally connected.
    2. When the codimension $n - m \ge 2$, even *nowhere non-involutivity* on $U$ (i.e., failing involutivity
       on every nonempty open subset) does not guarantee local horizontal connectivity, because an integrable
       1-form combination can persist and confine horizontal trajectories to codimension-1 hyperplanes. (This
       matches Teleman's 1957 condition forbidding integrable combinations, which coincides with nowhere
       non-involutivity in codimension $n - m = 1$.)
  - **(3c) Regularity ($C^1$ vs. $C^{r+1}$ with $r \ge 1$ / $C^\infty$)**: `main.tex:289, 442` states $C^1$ /
    differentiable distributions, whereas taking Lie brackets $[X, Y]$ of local frame vector fields requires
    at least $C^1$ frame fields (hence $C^{r+1}$ charts and distributions with $1 \le r$, i.e., at least
    $C^2$), and arbitrary-depth Hörmander bracket generation (`IsBracketGeneratingOn`) uses $C^\infty$.
- **Formalized counterexamples**:
  - `Papers.arxiv_2102_02446.prop32_ambient_noninvolutive_counterexample` (in
    `Papers/arxiv_2102_02446/GeometricAnalysis.lean`) exhibits the smooth rank-2 distribution
    $\mathrm{span}\{\partial_0, \partial_1 + x_0 \psi(x_0)\partial_2\}$ on $\mathbb{R}^3$ (with
    $\psi = \mathrm{Real.smoothTransition}$), which is non-involutive on $\mathbb{R}^3$ yet involutive on
    $\mathcal{R} = \{p \in \mathbb{R}^3 \mid p_0 < 0\}$, admits a smooth global foliated coordinate chart
    $\mathbb{R}^1 \times \mathbb{R}^2_{<0} \to \mathcal{R}$ with horizontal slices, has no horizontally connected
    nonempty open subset $R_1 \subset \mathcal{R}$, and admits no rank-3 `FoliatedHorizontalChart` on $\mathcal{R}$.
  - `Papers.arxiv_2102_02446.thm33_sharpness_witnesses` (in `Papers/arxiv_2102_02446/GeometricAnalysis.lean`,
    via `Manifold.not_teleman_codimOne_globalNotLocal_witness`,
    `Manifold.not_teleman_codimTwo_everywhereNonInvolutive_witness`, and
    `Manifold.prop_stepSucc_degeneracyLocus_witness`) proves:
    1. The global-vs.-local involutivity counterexample on $\mathbb{R}^3$;
    2. The nowhere-involutive rank-2 distribution $\mathrm{span}\{\partial_{x_0}, \partial_{x_1} + x_0 \partial_{x_2}\}$
       on $\mathbb{R}^4$ (codimension $2$), along which every horizontal curve preserves $x_3$ so no nonempty
       open subset is horizontally connected;
    3. The nowhere-involutive rank-2 distribution $\mathrm{span}\{\partial_x, \partial_y + xz\partial_z\}$ on
       $\mathbb{R}^3$, which collapses to $\mathrm{span}\{\partial_x, \partial_y\}$ on $\{z = 0\}$ and fails
       bracket generation at the origin.
- **Repaired formulations**:
  - `Papers.arxiv_2102_02446.prop32_foliatedStep_coordinateMap`: assuming $C^{r+1}$ ($1 \le r$) and
    non-involutivity of $\mathcal{D}$ directly on $f(\mathrm{paramOpen} \times \mathrm{leafOpen})$ yields a
    $(k+1)$-dimensional foliated horizontal chart inside $f(\mathrm{paramOpen} \times \mathrm{leafOpen})$.
  - `Papers.arxiv_2102_02446.thm33_codimOne_local_connectivity`: local horizontal connectivity in codimension
    $1$ ($m = \dim E - 1$, $\dim E \ge 2$) under `IsNowhereInvolutiveOn U D` and $C^{r+1}$ ($1 \le r$).
  - `Papers.arxiv_2102_02446.thm33_bracketGenerating_local_connectivity`: local horizontal connectivity for
    arbitrary rank under `IsBracketGeneratingOn U D` ($C^\infty$).

---

### 4. Sign and Missing Negative-Class Term in Cross-Entropy Eq. (4.3) (`main.tex:519–523`)

- **Source location**: `main.tex:519–523`, eq. (4.3) (`arXiv:2102.02446v2`, Section 4).
- **Discrepancy**: Equation (4.3) writes
  $$\mathcal{L}_{\mathrm{crossentropy}} = \frac{1}{|N|}\sum_{i=1}^N y_i \log\!\left(F_{\mathrm{sigmoid}, w}\!\left(F_{\mathrm{emb}, \theta}({K_{wl}}_i, {K_{tp}}_i, {K_{vh}}_i)\right)\right),$$
  omitting both the leading minus sign and the $(1 - y_i)\log(1 - \hat{y}_i)$ negative-class term.
- **Formalized counterexample**: `Papers.arxiv_2102_02446.paperRawCrossEntropyLoss_nonpos` and
  `Papers.arxiv_2102_02446.paperRawCrossEntropyLoss_witness_neg` (in
  `Papers/arxiv_2102_02446/UnifiedFramework.lean`) prove that for any predictions $0 < \hat{y}_i < 1$, the
  literal expression is $\le 0$, and on the 2-patient cohort $y = [1, 0], \hat{y} = [1/2, 1/2]$ it is strictly
  negative (so minimizing it in eq. (4.1) would drive positive-class probabilities toward $0$).
- **Repaired formulation**: `Papers.arxiv_2102_02446.binaryCrossEntropyLoss` includes the leading minus sign and
  $(1 - y_i)\log(1 - \hat{y}_i)$ term; `binaryCrossEntropyLoss_nonneg` and `binaryCrossEntropyLoss_pos` prove
  nonnegativity and strict positivity on $(0, 1)$, feeding into `unifiedObjective`.
