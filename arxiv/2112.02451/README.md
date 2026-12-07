# Stabilization of Affine Systems with Polytopic Control Value Sets

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`; zero
external megatheorems and zero open-conjecture hypotheses) of `arXiv:2112.02451v2`
(`arXiv:2112.02451`), covering all five compiled sections of the paper (`main.tex` lines 1–650):
gauge and polytopic control value set (CVS) geometry, proper $C^1$ Lyapunov global asymptotic
stabilization (GAS) for continuous control-affine ordinary differential equations, Leyva's
decentralized smooth-switching asymmetric-hyperbox stabilizer, radial gauge normalization onto
compact convex and polytopic CVSs (`Proposition 1`, `Remark 2`, and the high-gain boundary limit),
and the full planar triangle-constrained nonlinear stabilization benchmark of Section 4.

## Formalization Notes

The notes below record three statement and notational discrepancies identified in the compiled LaTeX
source of Horacio Leyva, Baltazar Aguirre-Hernández, and Jesús F. Espinoza, *Stabilization of
affine systems with polytopic control value sets*, `arXiv:2112.02451v2` (`arXiv:2112.02451`,
`main.tex`, lines 1–650), together with compiling counterexamples
and amended statements in `namespace Papers.arxiv_2112_02451`. None of these items affect the
main stabilization mechanism of Section 3 (`Proposition 1` and `Remark 2`).

---

### 1. Ellipsoidal Homogeneity Degree, Polyhedral Positive-Spanning Hypothesis, and Cross-Polytope Vertex Count

- **Source location**: `arXiv:2112.02451v2`, Section 2.1 (*Types of CVS $U_\phi$*), `main.tex`
  lines 129–149 (in conjunction with the standing positive-homogeneity assumption $\phi(r u) =
  r \phi(u)$ for $r \ge 0$ in Section 1 lines 81–84 and Section 3 lines 250–253, 291–293).
- **Note**:
  1. Line 132 lists $\phi_2(u) = u^T Q u$ (for $Q \in \mathbb{R}^{m \times m}$ positive definite)
     as an example of the positively homogeneous gauge $\phi$. While $\{u \mid u^T Q u \le 1\}$ is
     a compact convex ellipsoid with $0$ in its interior, $u^T Q u$ is homogeneous of degree $2$
     ($\phi_2(r u) = r^2 \phi_2(u)$) rather than degree $1$, so the radial normalization formula
     $\frac{1}{\phi(u)} u$ of Section 3 (Equation (7), lines 273–277, 291–293)
     gives $\phi_2(\phi_2(u)^{-1} u) = \phi_2(u)^{-1} < 1$ rather than $1$ whenever
     $\phi_2(u) > 1$.
  2. Lines 133 and 141–145 define $\phi_3(u) = \max_{i=1,\dots,k} \{v_i^T u\}$ for nonzero vectors
     $v_1, \dots, v_k \in \mathbb{R}^m$ and state that under $0 \in \mathrm{int}\, U_{\phi_3}$ one
     has $\phi_3(u) = 0 \implies u = 0$ and compactness of $U_{\phi_3} = \{u \mid \phi_3(u) \le
     1\}$. In fact, $0 \in \mathrm{int}\, U_{\phi_3}$ holds automatically for every finite family of
     vectors (since $\phi_3$ is continuous with $\phi_3(0) = 0 < 1$); nonnegativity of $\phi_3$,
     implication $\phi_3(u) = 0 \implies u = 0$, and compactness of $U_{\phi_3}$ require that
     $\{v_1, \dots, v_k\}$ positively span $\mathbb{R}^m$ ($\forall u \neq 0,\ \exists i,\ v_i^T u >
     0$).
  3. Section 2.1 states that the weighted $\ell^1$ cross-polytope
     $U_{\phi_1} = \{u \in \mathbb{R}^m \mid \sum_{i=1}^m l_i |u_i| \le 1\}$ is a polytope with
     $2^m$ vertices. In fact, an $m$-dimensional cross-polytope is the convex hull of the $2m$
     signed scaled coordinate-axis vertices $\pm l_i^{-1} e_i$ ($i = 1, \dots, m$), which differs
     from $2^m$ for all $m \ge 3$ ($2^m$ is the number of facets, or the vertex count of the dual
     hypercube).
- **Lean counterexamples**:
  - `Papers.arxiv_2112_02451.not_isPositivelyHomogeneous_quadEllipsoidFun_one`
    (`ControlValueSets.lean`): for $m = 1$ and $Q = 1$, $Q$ is positive definite and
    $0 \in \mathrm{int}\, U_{\phi_2}$, yet `quadEllipsoidFun Q` is not positively homogeneous of
    degree $1$ and `(quadEllipsoidFun Q u)⁻¹ • u ∉ frontier (cvsSublevel (quadEllipsoidFun Q))` for
    $u = (2)$.
  - `Papers.arxiv_2112_02451.erratum_polyhedralMaxFun_noncompact_counterexample` and
    `Papers.arxiv_2112_02451.erratum_polyhedralMaxFun_neg_counterexample`
    (`ControlValueSets.lean`): in $\mathbb{R}^2$ with $v_1 = e_1, v_2 = -e_1$ (both nonzero),
    $\phi_3(u) = |u_1| \ge 0$ and $0 \in \mathrm{int}\, U_{\phi_3}$, yet $\phi_3(e_2) = 0$ for
    $e_2 \neq 0$ and $U_{\phi_3} = [-1, 1] \times \mathbb{R}$ is noncompact; in $\mathbb{R}^1$ with
    $k = 1, v_1 = e_1 \neq 0$, $0 \in \mathrm{int}\, U_{\phi_3}$ while $\phi_3(-e_1) = -1 < 0$.
- **Amended statements**:
  - `Papers.arxiv_2112_02451.cvsSublevel_ellipsoidGauge_eq`,
    `Papers.arxiv_2112_02451.isGauge_ellipsoidGauge`, and
    `Papers.arxiv_2112_02451.isCompact_cvsSublevel_ellipsoidGauge`: the square-root gauge
    $\sqrt{u^T Q u}$ (`ellipsoidGauge Q`) defines the exact same unit sublevel ellipsoid as
    $u^T Q u$ and is a compact-sublevel convex positively homogeneous gauge.
  - `Papers.arxiv_2112_02451.isCompact_cvsSublevel_polyhedralMaxFun_iff`,
    `Papers.arxiv_2112_02451.isGauge_polyhedralMaxFun`,
    `Papers.arxiv_2112_02451.polyhedralMaxFun_eq_zero_iff`, and
    `Papers.arxiv_2112_02451.exists_ne_zero_polyhedralMaxFun_of_isPolytope`: $U_{\phi_3}$ is
    compact if and only if $\forall u \neq 0,\ \exists i,\ \langle v_i, u \rangle > 0$, under which
    $\phi_3$ is a nonnegative gauge satisfying $\phi_3(u) = 0 \iff u = 0$; conversely, every convex
    polytope $P \subset \mathbb{R}^m$ with $0 \in \mathrm{int}\, P$ admits such a representation.
  - `Papers.arxiv_2112_02451.cvsSublevel_weightedL1Gauge_eq_convexHull_signedAxes`,
    `Papers.arxiv_2112_02451.extremePoints_cvsSublevel_weightedL1Gauge_eq`,
    `Papers.arxiv_2112_02451.card_signedAxes_eq_two_mul`,
    `Papers.arxiv_2112_02451.erratum_weightedL1_vertex_count_counterexample`, and
    `Papers.arxiv_2112_02451.isPolytope_cvsSublevel_weightedL1Gauge` (`ControlValueSets.lean`):
    prove that $U_{\phi_1}$ is the convex hull of the $2m$ signed scaled coordinate-axis vertices
    $\pm l_i^{-1} e_i$, which are precisely its extreme points (`2m = 6 ≠ 2^3 = 8` for `m = 3`).

---

### 2. Support-Maximization vs. Lyapunov-Minimization Sign and Asymmetric Radius Convention

- **Source location**: `arXiv:2112.02451v2`, Section 4 (*Example*), `main.tex` lines 382–399,
  427–440, 458–463, 519–526, and 548–566 (cf. Section 2.2 lines 200–208 and Section 2.3 line 227).
- **Note**:
  1. On the triangle $T = \mathrm{conv}\{v_0 = (0, -2), v_1 = (\sqrt{3}, 1), v_2 = (-\sqrt{3}, 1)\}$,
     lines 385–396 assign $\omega(b) = v_1$ on $C_1$, $v_2$ on $C_2$, and $(0, -2)$ on $C_3$ (with
     the minor typographical subscript $v_3 = (0, -2)$ on line 389 for $v_0 = (0, -2)$). Because
     $C_1, C_2, C_3$ are the outward normal cones of $v_1, v_2, v_0$, this rule evaluates
     $\arg\max_{u \in T} \langle b, u \rangle$ rather than $\arg\min_{u \in T} (a(x) + \langle b,
     u \rangle)$; the Lyapunov minimizer evaluates the cone rule at $-b$.
  2. On the asymmetric hyperbox $H = [-\sqrt{3}, \sqrt{3}] \times [-2, 1]$ ($r_1^- = r_1^+ =
     \sqrt{3}$, $r_2^- = 2$, $r_2^+ = 1$), lines 433–440 and 557–564 assign $\overline{\omega}(b) =
     v_1 = (\sqrt{3}, 1)$ on $\mathrm{cl}(\mathbb{R}^2_{++})$ (maximizing rather than minimizing
     $\langle b, u \rangle$), and lines 458–462 and 520–524 reuse the Minkowski-gauge semi-radius
     $r_2(x_2) = 1$ ($x_2 \ge 0$), $2$ ($x_2 \le 0$) inside $\beta(x) = \sqrt{3}|x_1| + r_2 |x_2|$.
     When $b_i > 0$, minimizing $b_i u_i$ over $u_i \in [-r_i^-, r_i^+]$ selects $u_i = -r_i^-$, so
     $\min_{u \in H} (a + \langle b, u \rangle) = a - \sum_{i=1}^m (\max(0, b_i) r_i^- +
     \max(0, -b_i) r_i^+)$. With the unswapped $r_2(x_2) = 1$ for $x_2 \ge 0$, the claimed
     inequality $a(x) - (\sqrt{3}|x_1| + r_2(x_2)|x_2|) < 0$ (line 566) fails on $\mathbb{R}^2_{++}$.
- **Lean counterexamples**:
  - `Papers.arxiv_2112_02451.erratum_triangleCone_support_vs_min_counterexample`
    (`PlanarTriangleExample.lean`): at $b = (\sqrt{3}, 1) \in \mathrm{int}\, C_1$ (strictly outside
    $C_2$ and $C_3$), $v_1$ gives $\langle b, v_1 \rangle = 4$ whereas $v_0 \in T$ achieves
    $\langle b, v_0 \rangle = -2 < 4$.
  - `Papers.arxiv_2112_02451.erratum_hyperbox_orthant_assignment_counterexample`
    (`PlanarTriangleExample.lean`): at $b = (1, 1) \in \mathbb{R}^2_{++}$, $v_1 = (\sqrt{3}, 1)$
    gives $\langle b, v_1 \rangle = \sqrt{3} + 1$ whereas $v_3 = (-\sqrt{3}, -2) \in H$ achieves
    $\langle b, v_3 \rangle = -\sqrt{3} - 2 < \sqrt{3} + 1$.
  - `Papers.arxiv_2112_02451.erratum_unswapped_r2_fails_clf_inequality`
    (`PlanarTriangleExample.lean`): at $x = (1/10, 10) \neq 0$, using $r_2(10) = 1$ makes
    $a(x) - (\sqrt{3}|x_1| + r_2(x_2)|x_2|) > 0$.
- **Amended statements**:
  - `Papers.arxiv_2112_02451.sInf_triangleCVS_eq_inner_triangleOptimalVertex` and
    `Papers.arxiv_2112_02451.not_continuousAt_triangleOptimalVertex_zero`
    (`PlanarTriangleExample.lean`): `triangleOptimalVertex b = triangleSupportVertex (-b)` attains
    $\min_{u \in T} (a + \langle b, u \rangle)$ at the vertices of $T$, is constant on each open
    negated cone, and is discontinuous at $0$.
  - `Papers.arxiv_2112_02451.sInf_box_eq_sub_leyvaBetaR` (`HyperboxFeedback.lean`) and
    `Papers.arxiv_2112_02451.driftLieDeriv_exampleDrift_sub_leyvaBetaR_neg`
    (`PlanarTriangleExample.lean`): `leyvaOptimalVertex` and `leyvaBetaR` evaluate the exact
    asymmetric hyperbox minimum, and $a(x) - \text{`leyvaBetaR`}(x) < 0$ holds for every
    $x \in \mathbb{R}^2 \setminus \{0\}$.

---

### 3. Numerator Typographical Discrepancy in the Planar Example Drift Vector Field

- **Source location**: `arXiv:2112.02451v2`, Section 4 (*Example*), `main.tex` line 494 vs. lines
  513, 515, and 541.
- **Note**: Line 494 displays the second component of $f(x_1, x_2)$ as
  $\frac{x_1}{1 + x_1^2} + \frac{x_1^2}{1 + x_2^2}$, whereas the immediately following $\dot{V}$,
  $a(x)$, and SCP limit formulas on lines 513, 515, and 541 consistently expand the second
  component as $\frac{x_1}{1 + x_1^2} + \frac{x_2^2}{1 + x_2^2}$. With $\frac{x_1^2}{1 + x_2^2}$
  in $f_2$, the unbounded growth in $x_1$ for fixed $x_2 = 1$ overwhelms the bounded control term
  $x_1 u_1 + x_2 u_2$ on $H = [-\sqrt{3}, \sqrt{3}] \times [-2, 1]$, violating the CLF condition on
  both $H$ and $T$.
- **Lean counterexample**:
  - `Papers.arxiv_2112_02451.erratum_exampleDriftTypo_not_isCLF` (`PlanarTriangleExample.lean`):
    at $x = (10, 1) \neq 0$, $L_{f_{\mathrm{typo}}} V(x) + \langle L_G V(x), u \rangle > 0$ for all
    $u \in H$, giving a counterexample to `IsCLF` for $V(x) = \frac{1}{2}(x_1^2 + x_2^2)$ on both `exampleHyperbox`
    and `triangleCVS`.
- **Amended statements**:
  - `Papers.arxiv_2112_02451.isCLF_exampleDrift_exampleHyperbox`,
    `Papers.arxiv_2112_02451.tendsto_exampleDrift_div_leyvaBetaR_zero`,
    `Papers.arxiv_2112_02451.hasSCP_exampleDrift_exampleHyperbox`,
    `Papers.arxiv_2112_02451.exampleHyperbox_globalAsymptoticallyStable`, and
    `Papers.arxiv_2112_02451.planarTriangle_globalAsymptoticallyStable`
    (`PlanarTriangleExample.lean`): using $f_2(x_1, x_2) = \frac{x_1}{1 + x_1^2} +
    \frac{x_2^2}{1 + x_2^2}$ (`exampleDrift`), both the global CLF inequality and the SCP limit
    hold on $\mathbb{R}^2 \setminus \{0\}$, yielding global asymptotic stabilization on $H$ and (at
    drift scale $1/M = 2/5$, as well as all $1/k$ with $k \ge 5/2$) on the triangle $T$.

## Source & Attribution

- **Title**: *Stabilization of affine systems with polytopic control value sets*
- **Author(s)**: Horacio Leyva, Baltazar Aguirre-Hernández, Jesús F. Espinoza
- **Copyright**: Copyright © 2021 Horacio Leyva, Baltazar Aguirre-Hernández, Jesús F. Espinoza (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.02451 (`arXiv:2112.02451v2`, `arXiv:2112.02451`); arXiv math.OC (2021, revised June 2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Let $\dot{x} = f(x) + \sum_{i=1}^m u_i g_i(x)$ be a continuous-time multiple-input control-affine
system on $\mathbb{R}^n$ (`EuclideanSpace ℝ (Fin n)`) with continuous vector fields $f, g_i$ and
$f(0) = 0$, and let $U_\varphi = \{u \in \mathbb{R}^m \mid \varphi(u) \le 1\}$ be a compact convex
control value set containing $0$ in its interior, represented by a convex positively homogeneous
gauge $\varphi : \mathbb{R}^m \to \mathbb{R}_{\ge 0}$ (`Convex.IsGauge φ`).

Choosing an enclosing asymmetric hyperbox
$H = \prod_{i=1}^m [-r_i^-, r_i^+] \supseteq U_\varphi$ (`r_i^-, r_i^+ > 0`) and setting
$M := \max_{u \in H} \varphi(u) \ge 1$, the paper constructs an explicit continuous feedback
stabilizer $w_\varphi^\varepsilon : \mathbb{R}^n \to U_\varphi$ ($\varepsilon > 0$) by composing
Leyva–Solís-Daun–Suárez's decentralized hyperbox feedback law $u^\varepsilon : \mathbb{R}^n \to H$
with the radial projection

$$
w_\varphi^\varepsilon(x) =
\begin{cases}
u^\varepsilon(x), & \text{if } \varphi(u^\varepsilon(x)) \le 1, \\
\dfrac{1}{\varphi(u^\varepsilon(x))}\, u^\varepsilon(x), & \text{if } \varphi(u^\varepsilon(x)) \ge 1.
\end{cases}
$$

Whenever a proper $C^1$ candidate Lyapunov function $V : \mathbb{R}^n \to \mathbb{R}_{\ge 0}$
satisfies the Control Lyapunov Function (CLF) condition and Small Control Property (SCP) on $H$
(in particular whenever $V$ satisfies CLF and SCP on $U_\varphi \subseteq H$), the normalized
feedback $w_\varphi^\varepsilon$ is globally continuous on $\mathbb{R}^n$, takes values in
$U_\varphi$, vanishes at $0$, and renders the origin globally asymptotically stable (with global
forward Cauchy–Peano trajectory existence on $[0, \infty)$ from every $x_0 \in \mathbb{R}^n$) for
the drift-scaled system $\dot{x} = \frac{1}{k} f(x) + \sum_{i=1}^m w_{\varphi,i}^\varepsilon(x)
g_i(x)$ for $k = M$ (`Proposition 1`) and every $k \ge M$ (`Remark 2`).

All proofs are carried out under standard Lean axioms; closed-loop ODE solutions and global
asymptotic stability are proved directly on `ODE.IsGlobalForwardODESol` and
`ODE.IsGloballyAsymptoticallyStableIn` without smoothness assumptions on the continuous feedback
beyond continuity (`Continuous`), so piecewise-linear polytopic gauges are handled natively without
boundary smoothing.

## Module Mapping (`namespace Papers.arxiv_2112_02451`)

| Module | Paper Section(s) | Mathematical Content |
|:--- |:--- |:--- |
| `Papers/arxiv_2112_02451/ControlValueSets.lean` | Sections 1, 2.1, 2.2, 3 | Gauge sublevel sets `cvsSublevel`, `admissibleControls`, interior/frontier/compactness characterizations, `gaugeNormalize`, weighted $\ell^1$ cross-polytopes (`weightedL1Gauge`), ellipsoids (`ellipsoidGauge`, `quadEllipsoidFun`), polyhedral maxima (`polyhedralMaxFun`), polar-duality representation of every polytope with $0 \in \mathrm{int}\,P$ (`exists_ne_zero_polyhedralMaxFun_of_isPolytope`), `hyperbox`, `hyperboxGauge`, and `hyperboxMaxGauge`. |
| `Papers/arxiv_2112_02451/LyapunovStabilization.lean` | Sections 1, 2.2 | `affineSystemField`, `scaledAffineSystemField`, `driftLieDeriv`, `inputLieDeriv`, `IsProperLyapunov`, `quadraticLyapunov`, global forward Cauchy–Peano existence and Barbashin–Krasovskii GAS (`globalAsymptoticallyStable_of_properLyapunov`), `IsCLF`, and `HasSCP`. |
| `Papers/arxiv_2112_02451/HyperboxFeedback.lean` | Sections 2.3, 3 | Asymmetric hyperbox minimization (`leyvaCoordTerm`, `leyvaBetaR`, `leyvaOptimalVertex`, `sInf_box_eq_sub_leyvaBetaR`, `isCLF_box_iff`), `HasHyperboxSmallControl`, decentralized controller `leyvaHyperboxControl` (`leyvaLambda`, `leyvaTau`, `leyvaRho`), strict Lyapunov decrease (`lieDeriv_leyvaHyperboxControl_neg`), drift-scaling inequality (`scaled_drift_inner_neg_of_neg`), and global continuity on $\mathbb{R}^n$ (`continuous_leyvaHyperboxControl`). |
| `Papers/arxiv_2112_02451/HyperboxStabilization.lean` | Sections 2.3, 3 | Closed-loop hyperbox GAS (`leyvaHyperbox_globalAsymptoticallyStable`), high-gain limit $\lim_{\varepsilon \to \infty} u^\varepsilon(x) = \overline{\omega}(\beta(x))$ (`tendsto_leyvaHyperboxControl_atTop`, `tendsto_leyvaHyperboxControl_atTop_and_vertex`), and planar asymmetric-hyperbox witness (`planarAsymmetric_stabilization_witness`). |
| `Papers/arxiv_2112_02451/NormalizedFeedback.lean` | Sections 2.2, 3, 5 | Inclusion transfer (`sInf_hyperbox_le_sInf_cvsSublevel`, `isCLF_hyperbox_of_cvsSublevel_subset`, `hasSCP_hyperboxGauge_of_cvsSublevel_subset`), `normalizedFeedback`, **Proposition 1** (`proposition_1_admissible_and_gas`, `proposition_1_of_cvs_clf_scp`), **Remark 2** (`remark_2_scaled_instability_tradeoff`), boundary inheritance (`normalizedFeedback_mem_frontier_of_mem_frontier`), high-gain frontier convergence (`tendsto_normalizedFeedback_atTop_mem_frontier`), and cross-polytope witness (`weightedL1_diamond_stabilization_witness`). |
| `Papers/arxiv_2112_02451/PlanarTriangleExample.lean` | Sections 4, 5 | Triangle $T = \mathrm{conv}\{(0, -2), (\sqrt{3}, 1), (-\sqrt{3}, 1)\}$ (`triangleCVS`, `triangleGauge`), normal cones $C_1, C_2, C_3$ (`triangleCone_union_eq_univ`), discontinuous vertex minimizer (`triangleOptimalVertex`, `not_continuousAt_triangleOptimalVertex_zero`), enclosing hyperbox $H = [-\sqrt{3}, \sqrt{3}] \times [-2, 1]$ with $M = 5/2$ (`hyperboxMaxGauge_triangleGauge_eq`), planar nonlinear drift `exampleDrift` global CLF and SCP proofs, end-to-end triangle GAS (`planarTriangle_globalAsymptoticallyStable`), and formal counterexamples for `## Formalization Notes`. |
