# The Projection onto the Cross (`arXiv:2108.04382v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Heinz H. Bauschke, Manish Krishan Lal, and Xianfu Wang,
*The projection onto the cross* (`arXiv:2108.04382v2`, dated January 27, 2022), proved in Lean with
standard axioms (`propext`, `Classical.choice`, `Quot.sound`) inside
`namespace Papers.arxiv_2108_04382`.

## Formalization Notes

The notes below record two minor statement discrepancies in the auxiliary spherical-coordinate fact
in Section 2 of Heinz H. Bauschke, Manish Krishan Lal, and Xianfu Wang, *The projection onto the
cross*, `arXiv:2108.04382v2` (dated January 27, 2022). Neither item affects the main results in
Sections 1, 3, or 4 (Propositions 4.1–4.3, Theorem 4.4, Remark 4.5, and Example 4.6 all hold as
stated).

---

### 1. Section 2, Fact 2.3 (``, `main.tex` lines 873–895): Radius Parameter $\rho$ vs. Unit Sphere $\mathbb{S}$

- **Compiled source statement (`arXiv:2108.04382v2`, Section 2, Fact 2.3)**:
  Let $X = \mathbb{R}^n$ with $n \ge 2$ and let $\rho > 0$. Fact 2.3 states that every point
  $x = (x_1, \dots, x_n) \in \mathbb{S} \subseteq \mathbb{R}^n$ (where
  $\mathbb{S} := \{ x \in X \mid \|x\| = 1 \}$ is defined on line 867 as the unit sphere) is
  described via

  $$x_i = \begin{cases} \rho \cos(\theta_i) \prod_{j=1}^{i-1} \sin(\theta_j), & i \le n - 2, \\ \rho \cos(\theta_{n-1}) \prod_{j=1}^{n-2} \sin(\theta_j), & i = n - 1, \\ \rho \sin(\theta_{n-1}) \prod_{j=1}^{n-2} \sin(\theta_j), & i = n. \end{cases}$$

- **Mathematical note**:
  By the Pythagorean trigonometric identity, any vector $x$ given by the displayed formula has
  Euclidean norm $\|x\| = \rho$ rather than $1$. Thus, for $\rho > 0$ with $\rho \neq 1$, the
  displayed coordinates parametrize the sphere of radius $\rho$ (`Metric.sphere 0 ρ`), whereas
  setting $\rho = 1$ parametrizes the unit sphere $\mathbb{S} = \text{`Metric.sphere 0 1`}$ (cf.
  L. E. Blumenson, *A derivation of $n$-dimensional spherical coordinates*, Amer. Math. Monthly
  67(1) (1960), 63–66, where $\rho = \|x\|$ denotes the radial coordinate).
- **Lean witness & amended statements (`Papers/arxiv_2108_04382/Introduction.lean`)**:
  - Counterexample for $\rho \neq 1$:
    `Papers.arxiv_2108_04382.sphericalCoords_not_mem_unitSphere_of_ne_one` proves that for every
    $n \ge 2$, $\rho \ge 0$ with $\rho \neq 1$, and $\theta : \mathrm{Fin}(n - 1) \to \mathbb{R}$,
    `sphericalCoords n ρ θ ∉ Metric.sphere 0 1`.
  - Repaired surjectivity onto the radius-$\rho$ sphere (including $\rho = 1$ for $\mathbb{S}$):
    `Papers.arxiv_2108_04382.norm_sphericalCoords`,
    `Papers.arxiv_2108_04382.sphericalCoords_mem_sphere`, and
    `Papers.arxiv_2108_04382.surjective_sphericalCoords_sphere`.

---

### 2. Section 2, Fact 2.3 (``, `main.tex` lines 873–895): Polar Non-Uniqueness of Spherical Angles for $n \ge 3$

- **Compiled source statement (`arXiv:2108.04382v2`, Section 2, Fact 2.3)**:
  Fact 2.3 states that for $n \ge 2$, every point on the sphere is *uniquely* described by
  $\theta_1, \dots, \theta_{n-2} \in [0, \pi]$ and $\theta_{n-1} \in [0, 2\pi)$.
- **Mathematical note**:
  When $n = 2$, uniqueness holds on the entire circle (`existsUnique_sphericalCoords_two`). When
  $n \ge 3$, however, whenever $\theta_k \in \{0, \pi\}$ for some $1 \le k \le n - 2$ (equivalently,
  when the last two coordinates vanish, $(x_{n-1}, x_n) = (0, 0)$), the factor $\sin(\theta_k) = 0$
  annihilates all subsequent coordinates $x_{k+1} = \dots = x_n = 0$, so the remaining angles
  $\theta_{k+1}, \dots, \theta_{n-1}$ can vary arbitrarily within $[0, \pi]^{n-2-k} \times [0, 2\pi)$
  without changing $x$ (for instance, at the north pole $(1, 0, 0) \in \mathbb{S} \subseteq \mathbb{R}^3$
  with $\theta_1 = 0$ and any $\theta_2 \in [0, 2\pi)$). Uniqueness holds everywhere off the polar
  locus $(x_{n-1}, x_n) = (0, 0)$ (equivalently, on $(0, \pi)^{n-2} \times [0, 2\pi)$).
- **Lean witness & amended statements (`Papers/arxiv_2108_04382/Introduction.lean`)**:
  - Counterexample at $(1, 0, 0) \in \mathbb{S} \subseteq \mathbb{R}^3$ ($\rho = 1$, $n = 3$):
    `Papers.arxiv_2108_04382.sphericalCoords_three_north_pole_not_unique` exhibits two distinct
    valid angle tuples $\theta^{(1)} = (0, 0)$ and $\theta^{(2)} = (0, \pi)$ in
    $[0, \pi] \times [0, 2\pi)$ with
    `sphericalCoords 3 1 θ₁ = sphericalCoords 3 1 θ₂ ∈ Metric.sphere 0 1`.
  - Repaired uniqueness theorems:
    `Papers.arxiv_2108_04382.existsUnique_sphericalCoords_two` (unconditional uniqueness for
    $n = 2$) and `Papers.arxiv_2108_04382.existsUnique_sphericalCoords_of_tail_ne_zero`
    (uniqueness for all $n \ge 2$ at every point $x \in \mathrm{sphere}(0, \rho)$ with
    $(x_{n-1}, x_n) \neq (0, 0)$).

## Source & Attribution

- **Title**: *The projection onto the cross*
- **Author(s)**: Heinz H. Bauschke, Manish Krishan Lal, Xianfu Wang
- **Copyright**: Copyright © 2021–2022 Heinz H. Bauschke, Manish Krishan Lal, Xianfu Wang
  (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.04382 (`arXiv:2108.04382v2`, dated January 27, 2022);
  arXiv math.OC (2021–2022).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Let $X$ be a real Hilbert space and endow the product $X \times X$ (`WithLp 2 (X × X)`) with the
Hilbert inner product $\langle (x, y), (u, v) \rangle = \langle x, u \rangle + \langle y, v \rangle$.
The *cross* in $X \times X$ is the closed nonconvex cone

$$C = \{ (x, y) \in X \times X \mid \langle x, y \rangle = 0 \}$$

of pairs of orthogonal vectors (`Papers.arxiv_2108_04382.cross`). When $\dim X = \infty$, $C$ is
not weakly sequentially closed—its weak sequential closure is all of $X \times X$—so existence of
metric projections onto $C$ does not follow from standard weak compactness arguments.

This formalization covers all definitions, lemmas, propositions, theorems, remarks, and examples in
Sections 1–4 of `arXiv:2108.04382v2` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with no external axiomatized pillars or unproven hypotheses:

1. **Geometry and weak closure of the cross (Section 1)**:
   - Definition of `cross`, general bilinear constraint sets `bilinearConstraintSet`, dual cones
     `dualCone`, conic complementarity sets `conicComplementaritySet`, and proximinality
     `IsProximinal`.
   - Convex hull $\mathrm{conv}(C) = X \times X$ (`convexHull_cross`) and nonconvexity of $C$ for
     nontrivial $X$ (`not_convex_cross`).
   - Norm closedness (`isClosed_cross`), finite-dimensional proximinality via properness
     (`isProximinal_cross_of_finiteDimensional`), and density of the weak sequential closure
     $\overline{C}^{\mathrm{seq}, w} = X \times X$ whenever $X$ is infinite-dimensional
     (`seqClosure_toWeakSpace_cross`, `closure_toWeakSpace_cross`,
     `not_isSeqClosed_toWeakSpace_cross`, `not_isClosed_toWeakSpace_cross`).
2. **Known analytical and linear-algebraic tools (Section 2)**:
   - Existence and uniqueness of a scalar Lagrange multiplier at regular local minimizers of a
     $C^1$ functional under a single scalar $C^1$ equality constraint on any real Hilbert space
     (`existsUnique_lagrange_multiplier_of_isLocalMinOn`, proved via orthogonal decomposition onto
     $\mathbb{R}\nabla h(x^*)$ and its orthogonal complement).
   - Explicit inverse of the $2 \times 2$ operator block matrix
     $\begin{pmatrix} \mathrm{Id} & \lambda\,\mathrm{Id} \\ \lambda\,\mathrm{Id} & \mathrm{Id} \end{pmatrix}$
     for $\lambda \notin \{-1, 1\}$ (`blockOp`, `blockOpEquiv`).
   - $n$-dimensional spherical coordinates (`sphericalCoords`, `IsValidSphericalAngles`,
     `surjective_sphericalCoords_sphere`, `existsUnique_sphericalCoords_two`,
     `existsUnique_sphericalCoords_of_tail_ne_zero`), together with formalization notes in
     `## Formalization Notes` on the radius parameter $\rho$ and polar uniqueness when $n \ge 3$.
3. **Subspace decompositions, optimality system, and multiplier quadratic (Section 3)**:
   - Orthogonal subspace union representations
     $C = \bigcup_{U \text{ closed}} U \times U^\perp = \bigcup_{\dim U \le 1} U \times U^\perp$
     (`cross_eq_iUnion_closedSubmodule`, `cross_eq_biUnion_rank_le_one`), reduction
     $P_C(x_0, y_0) \subseteq \bigcup_{U \text{ closed}} \{(P_U x_0, P_{U^\perp} y_0)\}$
     (`nearestPts_cross_subset_iUnion_starProjection`), and strictness at $(1, 0) \in \mathbb{R}^2$
     (`nearestPts_cross_real_one_zero_strict_ssubset`).
   - Equivalence between metric projection (`VariationalAnalysis.nearestPts`) and constrained
     minimization of $f(x, y) = \tfrac{1}{2}\|x - x_0\|^2 + \tfrac{1}{2}\|y - y_0\|^2$ subject to
     $h(x, y) = \langle x, y \rangle = 0$ (`mem_nearestPts_cross_iff_isMinOn`), origin exclusion
     $P_C^{-1}(0, 0) = \{(0, 0)\}$ (`preimage_zero_nearestPts_cross`), nonvanishing constraint
     gradient (`gradient_crossConstraint_ne_zero_of_mem_nearestPts`), unique Lagrange multiplier
     system $x + \lambda y = x_0$, $y + \lambda x = y_0$ (`existsUnique_multiplier_of_mem_nearestPts_cross`),
     parametric candidate family `crossCand`, and analysis of the quadratic roots $\lambda_\pm$
     (`crossLambdaPlus`, `crossLambdaMinus`, `quad_eq_zero_iff_eq_crossLambda`,
     `crossLambdaPlus_mul_crossLambdaMinus`,
     `crossLambdaMinus_mul_inner_lt_crossLambdaPlus_mul_inner_iff`,
     `crossLambdaMinus_mul_inner_pos`).
4. **Main projection theorem, remarks, planar example, and $\ell^2(\mathbb{N})$ benchmarks (Section 4)**:
   - **Orthogonal regime** $\langle x_0, y_0 \rangle = 0$: $P_C(x_0, y_0) = \{(x_0, y_0)\}$ and
     $\tfrac{1}{2} d_C^2(x_0, y_0) = 0$ (`nearestPts_cross_of_inner_eq_zero`,
     `half_infDist_sq_cross_of_inner_eq_zero`).
   - **Generic singleton regime** $\langle x_0, y_0 \rangle \neq 0$, $x_0 \neq \pm y_0$:
     reflection Cauchy–Schwarz lower bound (`quarter_norm_sq_sub_le_crossObj_starProjection`),
     singleton formula
     $P_C(x_0, y_0) = \left\{\tfrac{1}{1 - \lambda^2}(x_0 - \lambda y_0, y_0 - \lambda x_0)\right\}$
     with $\lambda = (\|x_0\|^2 + \|y_0\|^2 - \|x_0 + y_0\|\|x_0 - y_0\|) / (2\langle x_0, y_0\rangle) \neq \pm 1$
     (`nearestPts_cross_of_inner_ne_zero_of_ne`), and squared distance formula
     (`half_infDist_sq_cross_of_inner_ne_zero_of_ne`).
   - **Diagonal/anti-diagonal multi-valued regime** $x_0 = \pm y_0$: subspace-union and unit-sphere
     formulas (`nearestPts_cross_eq_iUnion_starProjection_of_eq_or_eq_neg`,
     `nearestPts_cross_eq_sphere_union_of_eq_or_eq_neg`) and constant objective value
     $\tfrac{1}{4}(\|x_0\|^2 + \|y_0\|^2)$ (`half_infDist_sq_cross_of_eq_or_eq_neg`).
   - **Main theorem**: unconditional proximinality `isProximinal_cross` on every real Hilbert space
     and complete mutually exclusive three-branch characterization `cross_projection_trichotomy`.
   - **Remarks and planar case**: canonical selections $(0, y_0)$ and $(x_0, 0)$, explicit
     $\mathbb{R}^n$ spherical-coordinate parametrization for $n \ge 2$
     (`nearestPts_cross_euclideanSpace_eq_sphericalCoords_union`), $\lambda = 0$ unification
     (`crossCand_zero`), injective open-hemisphere parametrization
     (`injOn_crossSphereParam_posHemisphere`, `nearestPts_cross_eq_disjoint_posHemisphere`),
     cardinality identity $\# P_C(x_0, y_0) = \# \mathbb{S}$
     (`cardinal_mk_nearestPts_cross_eq_sphere`), planar regions for $X = \mathbb{R}$ matching
     Example 4.6 and Figure 1 (`cross_real_trichotomy`), and concrete infinite-dimensional
     benchmarks in $\ell^2(\mathbb{N}, \mathbb{R})$ (`not_finiteDimensional_l2_nat`,
     `isProximinal_cross_l2_nat`, `l2_nat_cross_branch_one`, `l2_nat_cross_branch_two`,
     `l2_nat_cross_branch_three`).

## Module Structure

| Module | Paper Sections | Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2108_04382/Introduction.lean` | Sections 1–2 | Cross, bilinear & conic complementarity sets, convex hull, norm & weak sequential closure, Hilbert-space Lagrange multipliers, $2 \times 2$ block operator inverse, $n$-dimensional spherical coordinates |
| `Papers/arxiv_2108_04382/Auxiliary.lean` | Section 3 | Subspace union decompositions, projection subset reduction & strictness example, objective & constraint $C^1$ gradients, origin exclusion, multiplier system, candidate family, quadratic root properties |
| `Papers/arxiv_2108_04382/MainResult.lean` | Section 4 | Propositions 4.1–4.3, Main Theorem 4.4 (`isProximinal_cross`, `cross_projection_trichotomy`), Remark 4.5 (selections, injective hemisphere parametrization, cardinality), Example 4.6 & Figure 1 ($X = \mathbb{R}$), $\ell^2(\mathbb{N}, \mathbb{R})$ benchmarks |
| `Papers/arxiv_2108_04382.lean` | All | Umbrella re-export module |
| `## Formalization Notes` | Section 2 (`f:para`) | Statement notes and compiling counterexamples for the auxiliary spherical-coordinate fact |
