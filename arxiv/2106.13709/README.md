# A Constructive Theory of Shape (`arXiv:2106.13709v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Author**: Vladimir García-Morales
- **Title**: *A constructive theory of shape*
- **Preprint / Publication**: `arXiv:2106.13709v2`; published in *Chaos, Solitons & Fractals* 152 (2021), 111426 (`DOI: 10.1016/j.chaos.2021.111426`)
- **Umbrella module**: `Papers/arxiv-2106.13709.lean` (`Papers.arxiv_2106_13709`)

## Formalization Notes

The notes below record three mathematical statement and display discrepancies identified while formalizing Vladimir García-Morales, *A constructive theory of shape* (`arXiv:2106.13709v2`, `shapetheory.tex`), together with their Lean counterexamples on canonical Euclidean and dynamical carriers and their sharp amended formulations.

Routine formalization conventions—such as requiring at least one landmark (`[NeZero N]`) when normalizing landmark weights or dividing by $N$, taking right-hand limits $\kappa \to 0^+$ (`nhdsWithin 0 (Set.Ioi 0)`) since $\kappa \in (0, \infty)$, and restricting the unsmoothed step ratio $\mathbf{r}(t)$ to $[-1/2, N - 1/2]$ (containing $[0, N - 1]$) where its denominator is strictly positive—are standard domain guards rather than source discrepancies.

---

### 1. Period $N$ versus Orbit Period $T$ for Closed $\kappa$-Shapes on Periodic Orbits

- **Source location**: Theorem IV.2 (Section IV, `shapetheory.tex`, lines 303–305, `arXiv:2106.13709v2`).
- **Printed statement**: Given a closed periodic orbit $\mathbf{y}(t) = \mathbf{y}(t + T)$ of a dynamical system with period $T$ and $N$ points $\mathbf{r}_0, \dots, \mathbf{r}_{N-1}$ taken on the orbit, $\mathbf{r}_\kappa(t)$ given by Eq. (15) is stated to be a closed curve with period $T$ contained in $\mathrm{conv}_{\mathbf{r}}$ for all $\kappa > 0$ and $t > 0$.
- **Note**: Eq. (15) (`shapetheory.tex`, line 174) defines $\mathbf{r}_\kappa(t)$ using the kernel $\Pi_\kappa(t - j, 1/2; N)$ and does not depend on the dynamical period $T$. As shown in Section II (`shapetheory.tex`, line 182), $\mathbf{r}_\kappa(t)$ advances by one landmark per unit parameter increment and has parameter period $N$ ($\mathbf{r}_\kappa(t + kN) = \mathbf{r}_\kappa(t)$ for all $k \in \mathbb{Z}$), rather than period $T$, unless $T$ is an integer multiple of $N$ or the curve is reparametrized in time as $t \mapsto \mathbf{r}_\kappa(N t / T)$.
- **Counterexample (`Papers/arxiv_2106_13709/DynamicalViability.lean`)**:
  Consider the smooth autonomous planar system $\dot{\mathbf{y}} = \mathbf{F}(\mathbf{y})$ on $\mathbb{R}^2$ (`EuclideanSpace ℝ (Fin 2)`) with $\mathbf{F}(x, y) = (-2\pi y, 2\pi x)$ (`Papers.arxiv_2106_13709.harmonicField`) and its closed periodic orbit $\mathbf{y}(t) = (\cos(2\pi t), \sin(2\pi t))$ (`Papers.arxiv_2106_13709.unitCircleOrbit`), which has fundamental period $T = 1 > 0$ (`Papers.arxiv_2106_13709.periodic_unitCircleOrbit`, `Papers.arxiv_2106_13709.not_periodic_unitCircleOrbit_of_mem_Ioo`). Sampling $N = 3$ distinct non-collinear landmarks $\mathbf{r}_0 = \mathbf{y}(0) = (1, 0)$, $\mathbf{r}_1 = \mathbf{y}(1/4) = (0, 1)$, and $\mathbf{r}_2 = \mathbf{y}(1/2) = (-1, 0)$ (`Papers.arxiv_2106_13709.unitCircleThreeLandmarks`), for every $\kappa > 0$ we have $\mathbf{r}_\kappa(0 + 1) \neq \mathbf{r}_\kappa(0)$, so $\mathbf{r}_\kappa$ is not periodic with period $T = 1$:
  - `Papers.arxiv_2106_13709.closedShape_unitCircleThreeLandmarks_ne_at_one`
  - `Papers.arxiv_2106_13709.not_periodic_closedShape_unitCircleThreeLandmarks`
  - `Papers.arxiv_2106_13709.exists_periodic_ode_orbit_not_periodic_closedShape`
- **Amended theorems (`Papers/arxiv_2106_13709/DynamicalViability.lean`)**:
  1. Direct evaluation of Eq. (15) yields a smooth closed curve of period $N$ contained in $\mathrm{conv}_{\mathbf{r}}$ (and in $\mathrm{conv}(\mathbf{y}([0, T]))$) for all $\kappa > 0$ and all $t \in \mathbb{R}$:
     `Papers.arxiv_2106_13709.closedShape_periodic_nat_and_mem_convexHull_of_periodic_orbit` and `Papers.arxiv_2106_13709.closedShape_periodic_nat_and_mem_convexHull_of_periodicTrajectory`.
  2. Time-rescaling Eq. (15) to $\tilde{\mathbf{r}}_\kappa(t) := \mathbf{r}_\kappa(N t / T)$ (`Papers.arxiv_2106_13709.rescaledClosedShape`) yields a smooth closed curve of period $T$ contained in $\mathrm{conv}_{\mathbf{r}}$ for all $\kappa > 0$ and all $t \in \mathbb{R}$:
     `Papers.arxiv_2106_13709.rescaledClosedShape_periodic_and_mem_convexHull_of_periodic_orbit` and `Papers.arxiv_2106_13709.rescaledClosedShape_periodic_and_mem_convexHull_of_periodicTrajectory`.

---

### 2. Scale Transformation Identity for the Smoothing Kernel $\mathcal{B}_\kappa$

- **Source location**: Section V.C, Eq. (67) (`shapetheory.tex`, line 615, `arXiv:2106.13709v2`).
- **Printed statement**: $\mathcal{B}_{a\kappa}(x, y) = \mathcal{B}_\kappa(ax, ay)$.
- **Note**: By Eq. (8) (`shapetheory.tex`, line 141), $\mathcal{B}_\kappa(x, y) = \frac{1}{2}\bigl[\tanh\bigl(\frac{x + y}{\kappa}\bigr) - \tanh\bigl(\frac{x - y}{\kappa}\bigr)\bigr]$. Multiplying the smoothing scale $\kappa$ by $a \neq 0$ divides the arguments of $\tanh$ by $a$ rather than multiplying them by $a$, so the factor $a$ on the right-hand side belongs in the denominator of $(x, y)$ (or simultaneously in all three arguments).
- **Counterexample (`Papers/arxiv_2106_13709/BoxcarKernel.lean`)**:
  At the Section V.C Hilbert-curve scale factor $a = 4 > 0$, smoothing parameter $\kappa = 1 \in (0, \infty)$, $x = 0$, and landmark half-width $y = 1/2$, $\mathcal{B}_{4 \cdot 1}(0, 1/2) = \tanh(1/8) \neq \tanh(2) = \mathcal{B}_1(4 \cdot 0, 4 \cdot (1/2))$, and more generally $\mathcal{B}_{a\kappa}(0, y) \neq \mathcal{B}_\kappa(a \cdot 0, ay)$ for all $\kappa > 0$, $y > 0$, and $a \in (0, \infty) \setminus \{1\}$:
  - `Papers.arxiv_2106_13709.bKappa_mul_kappa_zero_ne`
  - `Papers.arxiv_2106_13709.bKappa_scale_printed_counterexample`
- **Amended theorems (`Papers/arxiv_2106_13709/BoxcarKernel.lean`)**:
  For every $a \neq 0$ and $\kappa, x, y \in \mathbb{R}$, $\mathcal{B}_{a\kappa}(ax, ay) = \mathcal{B}_\kappa(x, y)$ and $\mathcal{B}_{a\kappa}(x, y) = \mathcal{B}_\kappa(x/a, y/a)$:
  - `Papers.arxiv_2106_13709.bKappa_scale_all`
  - `Papers.arxiv_2106_13709.bKappa_mul_kappa_eq_div`

---

### 3. Denominator Variable in the Type-II Scene Formula

- **Source location**: Section II, Eq. (21) (`shapetheory.tex`, line 211, `arXiv:2106.13709v2`).
- **Printed statement**:
  $$\mathbf{S}_\eta(t, q) = \frac{\sum_{j=0}^{M-1} \mathbf{r}_{\kappa_j}(t, j)\,\Pi_\eta\bigl(q - j, \frac{1}{2}; M\bigr)}{\sum_{j=0}^{M-1} \Pi_\eta\bigl(t - j, \frac{1}{2}; M\bigr)}, \qquad t, q \in [0, \infty).$$
- **Note**: Unlike the type-I scene display Eq. (20) (`shapetheory.tex`, line 207), which evaluates both numerator and denominator at the scene index $q$, the printed denominator of Eq. (21) writes $t - j$ in place of $q - j$. Although the asymptotic limits as $\eta \to \infty$ and (for $M \ge 2$) as $\eta \to 0^+$ at integer $q = n$ remain unaffected because $\sum_{j=0}^{M-1} \lim_{\eta \to 0^+} \Pi_\eta(t - j, 1/2; M) = 1$ (`Papers.arxiv_2106_13709.tendsto_closedScenePrinted_atTop`, `Papers.arxiv_2106_13709.tendsto_closedScenePrinted_natCast_nhdsGT_zero`), for finite $\eta > 0$ off the diagonal $q = t$ the unnormalized weights do not sum to $1$ and need not remain in the convex hull of the constituent shapes.
- **Counterexample (`Papers/arxiv_2106_13709/ShapeAsymptotics.lean`)**:
  Consider $M = 2$ disjoint non-constant planar open $\kappa$-shapes $\mathbf{s}_0(t) = \mathrm{openShape}_2\bigl(((2, 0), (3, 0)), 1, t\bigr)$ and $\mathbf{s}_1(t) = \mathrm{openShape}_2\bigl(((2, 1), (3, 1)), 1, t\bigr)$ in $\mathbb{R}^2$ (`Papers.arxiv_2106_13709.disjoint_range_openShape_two_horizontal`). At $\eta = 1/10 > 0$, $t = 1/2$, and $q = 0$, the literal printed ratio (`Papers.arxiv_2106_13709.closedScenePrinted`) escapes $\mathrm{conv}\{\mathbf{s}_0(1/2), \mathbf{s}_1(1/2)\}$:
  - `Papers.arxiv_2106_13709.closedScenePrinted_two_notMem_convexHull`
- **Amended definition and theorems (`Papers/arxiv_2106_13709/ShapeEmbedding.lean`, `Papers/arxiv_2106_13709/ShapeAsymptotics.lean`)**:
  Normalizing the denominator by $\sum_{j=0}^{M-1} \Pi_\eta(q - j, 1/2; M)$ (`Papers.arxiv_2106_13709.closedScene`) yields a $C^\infty$, $M$-periodic scene family in $q$ that remains in $\mathrm{conv}\{\mathbf{r}_{\kappa_j}(t, j)\}_{j=0}^{M-1}$ for all $\eta > 0$, collapses to the average shape as $\eta \to \infty$, and recovers each constituent shape at $q = n$ as $\eta \to 0^+$:
  - `Papers.arxiv_2106_13709.closedScene_periodic_right`
  - `Papers.arxiv_2106_13709.closedScene_mem_convexHull`
  - `Papers.arxiv_2106_13709.tendsto_closedScene_atTop`
  - `Papers.arxiv_2106_13709.tendsto_closedScene_natCast_nhdsGT_zero`

## Source & Attribution

- **Title**: *A constructive theory of shape*
- **Author(s)**: Vladimir García-Morales
- **Copyright**: Copyright © 2021 Vladimir García-Morales (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.13709 (`arXiv:2106.13709`); DOI: https://doi.org/10.1016/j.chaos.2021.111426; Chaos Sol. Fract 152 (2021) 111426
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory formalizes the mathematical definitions, analytical kernel properties, smoothness and asymptotic limit theorems, convex-hull confinement and transformation laws, dynamical viability and periodic-orbit theorems, and canonical shape families of `arXiv:2106.13709v2` in **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` placeholders, zero external pillar axioms, and zero unproven conjecture hypotheses.

Given an ordered tuple of $N \ge 1$ landmarks $\mathbf{r}_0, \dots, \mathbf{r}_{N-1}$ in Euclidean space $\mathbb{R}^D$ (`EuclideanSpace ℝ (Fin D)`) or a general real vector space, the paper constructs one-parameter families of $C^\infty$ open curves $\mathbf{r}_\kappa(t)$ (`Papers.arxiv_2106_13709.openShape`) and $N$-periodic closed curves $\mathbf{r}_\kappa(t)$ (`Papers.arxiv_2106_13709.closedShape`) controlled by a smoothing scale $\kappa \in (0, \infty)$ via the hyperbolic-tangent boxcar kernel $\mathcal{B}_\kappa$ (`Papers.arxiv_2106_13709.bKappa`) and its trigonometric counterpart $\Pi_\kappa$ (`Papers.arxiv_2106_13709.piKappa`). As $\kappa \to 0^+$, both embeddings recover the landmarks $\mathbf{r}_n$ at integer nodes $t = n$; as $\kappa \to \infty$, both collapse to the landmark centroid $\mathbf{r}^* = \frac{1}{N}\sum_{j=0}^{N-1}\mathbf{r}_j$ (`Papers.arxiv_2106_13709.landmarkCentroid`); and for every finite $\kappa > 0$, all curve points lie inside the convex hull $\mathrm{conv}\{\mathbf{r}_0, \dots, \mathbf{r}_{N-1}\}$.

Qualitative visual commentary accompanying the plots in Section V (such as visual appearance comparisons across Figures 1–10 and the empirical numerical estimate $\kappa \approx 0.55$ for the trefoil unknotting transition in Figure 9) is descriptive plotting prose rather than a formal mathematical claim in the source; all parametric formulas, geometric symmetries, origin-crossing and origin-avoidance properties, centroid shifts, and convex-set bounds in Section V are formalized in full. Three statement and display discrepancies in `arXiv:2106.13709v2` (in the periodic-orbit period claim of Theorem IV.2, the $\mathcal{B}_\kappa$ scaling formula Eq. (67) of Section V.C, and the denominator variable of Eq. (21) in Section II) are documented with compiling counterexamples and sharp amended statements in `## Formalization Notes`.

## Section-to-Module Mapping

| Paper Section | Lean Module | Main Formalized Content |
|:--- |:--- |:--- |
| Section II, Section V.C (scaling) | `Papers/arxiv_2106_13709/BoxcarKernel.lean` | Kronecker delta convolution (`kroneckerDelta`), boxcar function $\mathcal{B}$ (`bFunction`), smoothed kernel $\mathcal{B}_\kappa$ (`bKappa`), periodic kernel $\Pi_\kappa$ (`piKappa`), telescoping sums, positivity, unimodality, $C^\infty$ smoothness, $\kappa \to 0^+$ and $\kappa \to \infty$ kernel limits, and $\mathcal{B}_\kappa$ scaling laws (`bKappa_scale_all`, `bKappa_mul_kappa_eq_div`, `bKappa_scale_printed_counterexample`). |
| Sections II, IV, V | `Papers/arxiv_2106_13709/LandmarkModels.lean` | Landmark centroid (`landmarkCentroid`), forward-Euler (`eulerStep`, `eulerLandmarks`) and discrete-map (`discreteMapLandmarks`) landmark generators, planar harmonic oscillator periodic orbit and positively invariant closed disk (`harmonicField`, `unitCircleOrbit`), and concrete logistic, waveform, triangle, polygon, star, hexagon-graph, lemniscate, Hilbert substitution, trefoil knot, and Lorenz landmark families. |
| Sections II, III, VI | `Papers/arxiv_2106_13709/ShapeEmbedding.lean` | Step contour (`stepShape`), open and closed $\kappa$-shapes (`openShape`, `closedShape`), hierarchical $\eta$-scenes (`openScene`, `closedScene`, `closedScenePrinted`), convex-hull confinement (`openShape_mem_convexHull`, `closedShape_mem_convexHull`), linear/affine/isometry equivariance and congruence, cyclic-shift and reversal symmetries, and Procrustes centering and rescaling. |
| Sections I, II, V.A | `Papers/arxiv_2106_13709/ShapeAsymptotics.lean` | $C^\infty$ regularity in $t$ and jointly on $(0, \infty) \times \mathbb{R}$, $\kappa \to 0^+$ step-contour convergence (`tendsto_openShape_nhdsGT_zero`), integer-node landmark and scene recovery (`tendsto_openShape_natCast_nhdsGT_zero`, `tendsto_closedShape_natCast_nhdsGT_zero`), $\kappa \to \infty$ and $\eta \to \infty$ centroid and average-shape collapse, two-landmark strict monotonicity (`strictMono_openShape_two_of_lt`), and two-shape convex-hull counterexample for `closedScenePrinted`. |
| Section IV | `Papers/arxiv_2106_13709/DynamicalViability.lean` | Positive invariance and viability of $\kappa$-shapes for viable trajectories, autonomous ODEs (`ODE.IsPositivelyInvariant`), continuous flows (`Flow`), discrete maps, and Euler discretizations; periodic-orbit counterexample (`not_periodic_closedShape_unitCircleThreeLandmarks`) and repaired $N$-periodic and time-rescaled $T$-periodic theorems (`rescaledClosedShape`); joint non-vacuity witness (`unitCircle_joint_viability_witness`). |
| Section V | `Papers/arxiv_2106_13709/CanonicalExamples.lean` | 150-step logistic-map shape expansion (`openShape_logisticLandmarks_150`) and $[0, 1]$ confinement, five-landmark waveform, planar triangle and weighted-triangle equations, regular $P$-gon and $P$-star equations and dihedral $D_P$ contour invariance, four-landmark origin-crossing vs six-landmark global origin-avoidance for Bernoulli lemniscate models (`closedShape_lemniscateSplit_ne_zero`), Hilbert space-filling curve $\kappa$-families in $[-1, 1]^2$, 3D trefoil knot $\kappa$-families in $[0, 1]^3$, and Lorenz forward-Euler $\kappa$-families. |
