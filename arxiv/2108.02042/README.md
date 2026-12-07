# A Generalization of the Root Function (`arXiv:2108.02042v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record the discrepancies and clarifications between the literal statements printed in Tamás Dózsa and Ferenc Schipp, *"A generalization of the root function"* (`arXiv:2108.02042v1`, `cikk_SD_formazott.tex`), and the statements formalized in `Papers/arxiv_2108_02042/`.

### 1. Extra `- z_0` Term in the Newton Iteration Formula (Section 3, Theorem 3, Eq. (12))

- **Source location**: `cikk_SD_formazott.tex`, lines 392–395 (Eq. (12), inside Theorem 3).
- **Source statement**: Defines the Newton iteration map $g_w$ for solving $\mathrm{B}(z) = w$ near $z_0$ as
  $$g_w(z) = (z - z_0) - \frac{\mathrm{B}(z) - w}{\mathrm{B}'(z)}.$$
- **Note**: Because of the leading $(z - z_0)$ in place of $z$, a fixed point $g_w(z) = z$ satisfies $\mathrm{B}(z) - w = -z_0 \mathrm{B}'(z)$ rather than $\mathrm{B}(z) = w$ whenever $z_0 \ne 0$ and $\mathrm{B}'(z) \ne 0$.
- **Formalization & Counterexample**:
  - `blaschkeNewtonStepPaperTypo` encodes the literal source expression, and `blaschkeNewtonStepPaperTypo_counterexample` (`Papers/arxiv_2108_02042/NewtonAlgorithm.lean`) exhibits an explicit Blaschke product ($\epsilon = 1$, $A = \{0\}$), initial point $z_0 = 1/2$, and target $w = 1/2$ where $g_w(1/2) = 0 \ne 1/2$ even though $\mathrm{B}(1/2) = 1/2 = w$.
  - `blaschkeNewtonStep` uses the standard Newton step $g_w(z) = z - (\mathrm{B}(z) - w)/\mathrm{B}'(z)$, which satisfies `blaschkeNewtonStep_eq_self_iff` ($g_w(z) = z \iff \mathrm{B}(z) = w$ when $\mathrm{B}'(z) \ne 0$) and powers `theorem_three_newton_continuation`.

### 2. Omitted Unimodular Factor $\epsilon$ in the Preimage Polynomial $P(z)$ (Section 3)

- **Source location**: `cikk_SD_formazott.tex`, line 493 (unnumbered display for $P(z)$ immediately after Eq. (17)).
- **Source statement**: For a Blaschke product $\mathrm{B}(z) = \epsilon \prod_{i=1}^n \frac{z - a_i}{1 - \overline{a_i} z}$ with $\epsilon \in \mathbb{T}$, states that the solutions $z_{0i}$ of $\mathrm{B}(z) = w_0$ are the roots of
  $$P(z) = \prod_{i=1}^n (z - a_i) - w_0 \prod_{i=1}^n (1 - \overline{a_i} z).$$
- **Note**: Omitting the unimodular prefactor $\epsilon$ from the numerator term yields $P(z) = 0 \iff \mathrm{B}(z) = \epsilon w_0$, which disagrees with $\mathrm{B}(z) = w_0$ whenever $\epsilon \ne 1$ and $w_0 \ne 0$.
- **Formalization & Counterexample**:
  - `preimagePolyPaperTypo` encodes the literal expression without $\epsilon$, and `preimagePolyPaperTypo_counterexample` (`Papers/arxiv_2108_02042/NewtonAlgorithm.lean`) exhibits $\epsilon = -1$, $A = \{0\}$, $w_0 = -1/2$, and $z = 1/2$, where $\mathrm{B}(1/2) = -1/2 = w_0$ but $P(1/2) = 1 \ne 0$.
  - `preimagePoly` (`Complex.blaschkePreimagePoly`) includes the factor $\epsilon$, giving the exact equivalence `blaschkeProd_eq_iff_eval_preimagePoly_eq_zero` ($\mathrm{B}(z) = w_0 \iff P(z) = 0$ on $\mathbb{D}_R$).

### 3. Closed-Disc Union of Radial Inverse Branches (Section 1, Theorem 1)

- **Source location**: `cikk_SD_formazott.tex`, lines 212–222 (Theorem 1, Eq. (7)).
- **Source statement**: States that for every non-critical angle $t \in \mathbb{T}, t \notin T_0$ (intending $t \in \mathbb{I} \setminus T_0$ with $\mathbb{I} := [-\pi, \pi)$), the $n$ continuous radial inverse branches $\varphi_k(r, t)$ ($0 \le r \le 1$, $k = 0, \dots, n - 1$) are disjoint for $r > 0$ and "their union provides the closed disk".
- **Note**: For a single fixed angle $t \notin T_0$, the union $\bigcup_{k=0}^{n-1} \{\varphi_k(r, t) : r \in [0, 1]\}$ is the $1$-dimensional closed-disc preimage $\{z \in \overline{\mathbb{D}} \mid \mathrm{B}(z) \in S_t\}$ of the radial segment $S_t$, not the entire closed unit disc $\overline{\mathbb{D}}$. Taking the union over all non-critical angles $t \in \mathbb{I} \setminus T_0$ covers $\overline{\mathbb{D}} \setminus \mathrm{B}^{-1}(\bigcup_{s \in T_0} S_s)$ together with the zero set $A$ whenever $0 \notin K$, which equals $\overline{\mathbb{D}}$ when $T_0 = \emptyset$ (whereas for degree $n \ge 2$, $T_0 \ne \emptyset$, and when $0 \in K$—e.g., $\mathrm{B}(z) = z^n$—$T_0 = \mathbb{R}$ makes the non-critical union empty).
- **Formalization**: Both statements are proved in `Papers/arxiv_2108_02042/RadialBranches.lean`: `iUnion_range_radialInverseBranch_eq_preimage_radialSegment` gives the exact single-angle fiber characterization, and `theorem_one_radial_branch_family` establishes the exact non-critical ray union identity and its specialization to $\overline{\mathbb{D}}$ when $T_0 = \emptyset$.

### 4. Implicit Hypotheses and Proof Adjustments in Theorem 3 (Section 3)

- **Source location**: `cikk_SD_formazott.tex`, lines 379–482 (Eq. (11), Theorem 3, and its proof, Eqs. (13)–(16)).
- **Note**:
  - The statement of Theorem 3 omits the hypotheses that $\Gamma$ is compact, $\Gamma \subseteq \overline{\mathbb{D}}$ (used at line 476 of the proof to deduce $|z| \le 1$ from $w \in \Gamma \subseteq \overline{\mathbb{D}}$), and $w_0 \in \Gamma$ (needed for the uniform separation $d = \min_{\kappa \in K, w \in \Gamma} |\kappa - w| > 0$). In `theorem_three_newton_continuation` (`Papers/arxiv_2108_02042/NewtonAlgorithm.lean`), these hypotheses (`IsCompact Γ`, `Γ ⊆ closedBall 0 1`, and `w₀ ∈ Γ`) are made explicit, while relaxing the "simple smooth curve" assumption to an arbitrary compact subset $\Gamma \subseteq \overline{\mathbb{D}} \setminus K$ (and continuous curves $\gamma : [0, 1] \to \Gamma$ in `exists_finite_newton_chain_along_curve`), and using closed balls $\overline{K}_{r_0}(z_0)$ matching the complete metric space $Z = \overline{K}_r(z_0)$ in the contraction argument.
  - Two minor proof typos in the source are also avoided: in Eq. (13) (line 420), the proof writes $\kappa \in K$ (critical values) with $\mathrm{B}'(\kappa) = 0$ where critical points $b \in A'$ (with $\mathrm{B}'(b) = 0$ and $\mathrm{B}(b) \in K$) are intended; and in Eq. (16) (line 467), the bound $r_1 := \min\{mr/2, m/(2M)\}$ omits the factor $m/2$ compared to the earlier requirement $|w - w_0| \le m^2/(4M)$ from line 445 needed for Eq. (14). The Lean proof tracks critical points $b \in A'$ directly and bounds $|w - w_0|$ using $m^2/(4M)$.

### 5. Critical-Point Count, Simple-Zero Endpoint $r_1 = 0$, and ODE / Critical-Ray Domain Intervals (Section 2)

- **Source location**: `cikk_SD_formazott.tex`, lines 252, 268, and 296–315 (Section 2, Eqs. (8)–(9)).
- **Note**:
  - At line 252, the text states that $\mathrm{B}$ has "$2n - 2$ critical points which fall in the hyperbolic convex hull of the zeros" and that all other critical points lie outside $\mathbb{D}$ as reflections across $\mathbb{T}$. In fact, a degree-$n$ Blaschke product has at most $2n - 2$ critical points in total in $\mathbb{C}$ (at most $n - 1$ inside $\mathbb{D}$—falling in the hyperbolic convex hull of the zeros—together with their reflections outside $\overline{\mathbb{D}}$, with strict inequality possible when $0$ is a multiple zero or critical points coincide). `Papers/arxiv_2108_02042/RadialBranches.lean` formalizes the sharp upper bound $\#A' \le 2\#A - 2$ (`ncard_criticalPoints_le`), open-disc containment inside $\mathbb{D}_R$ (`criticalPoints_inter_poleFreeDisc_subset_ball`), and reflection symmetry (`inv_conj_mem_criticalPoints_iff`).
  - At line 296, local smooth ODE trajectory existence (`exists_ode_trajectory_through_mem_regularDomain`), maximal-to-boundary ODE extensions (`exists_maximal_ode_trajectory_on`), trajectory dichotomy (`maximal_ode_trajectory_disjoint_or_eq`), and full coverage $\bigcup_{z_0 \in \Omega} \mathrm{range}(\chi_{z_0}) = \Omega$ (`iUnion_maximal_ode_trajectory_eq_regularDomain`) are formalized unconditionally across all of $\Omega = \mathbb{D}_R \setminus (A \cup A')$ (`RadialTrajectories.lean`, `ODETrajectories.lean`).
  - At lines 268 and 312, the text remarks that if all zeros of $\mathrm{B}$ are simple, then $r_1 = 0$ is admissible in Eq. (8) and the maximal solutions of Eq. (9) have domain $[0, R)$. Because the right-hand side $f(\chi(r))/r$ of Eq. (9) has a $1/r$ singularity at $r = 0$ (and $\chi(0) \in A \notin \Omega$), the ODE equivalence is formalized on open subintervals $(r_1, r_2) \subseteq (0, \infty)$ (`implicit_eq_iff_ode_Ioo`, `ode_trajectory_eqOn_of_isOpen_convex`), while the continuous extension to $r = 0$ and agreement on $(0, 1)$ are proved for the implicit radial branches $\varphi_k(\cdot, t)$ on $[0, 1]$ (`RadialBranches.lean`, `RadialTrajectories.lean`).
  - At lines 298–315, when partitioning $S_t \setminus K$ (where $S_t := \{r e^{it} : 0 \le r \le 1\}$), line 302 writes $\rho_{m_t + 1} := R$ (conflating the $w$-plane segment endpoint $1$ with the $z$-plane pole radius $R = \min \{1/|a| : a \in A\}$). In general, radial lifts $\mathrm{B}(\varphi(r)) = r e^{it}$ do not remain in $\mathbb{D}_R$ (or even exist in $\mathbb{C}$) on $(0, R)$: `radialLift_on_Ioo_R_counterexample` (`ODETrajectories.lean`) shows that for $u = 1$, $A = \{1/2\}$ ($R = 2$, $K = \emptyset$), and $t = \pi$, the unique preimage of $r e^{i\pi}$ at $r = 5/4 \in (0, 2)$ is $z = -2 \notin \mathbb{D}_2$ (and at $r = 2$ there is no solution in $\mathbb{C}$). Accordingly, `IsNoncriticalRadialIoo` and `exists_smooth_radialLift_on_Ioo` formalize critical-ray subintervals $\widehat{J} = (a, b) \subseteq (0, 1)$.

### 6. Pole-Free Disc Domain Guard for Riesz Factorization (Section 1, Eq. (5))

- **Source location**: `cikk_SD_formazott.tex`, lines 173–183 (Eq. (5)).
- **Note**: For $f \in \mathcal{A}_R$ analytic on $\mathbb{D}_R = B(0, R)$ ($R > 1$) with zeros $A \subset \mathbb{D}$, the factorization $f(z) = \mathrm{B}(z) S(z)$ in Eq. (5) requires $\mathrm{B}(z)$ to be pole-free ($1 - \overline{a_k} z \ne 0$ for all $a_k \in A$), which holds on `poleFreeDisc A` $= \{z \in \mathbb{C} \mid \forall a \in A, |a| \cdot |z| < 1\}$ but may fail on $B(0, R)$ when $R > \min_{a \in A} 1/|a|$. Accordingly, `finite_riesz_blaschke_on_poleFreeDisc` (`Papers/arxiv_2108_02042/RadialBranches.lean`) states the factorization on $B(0, R) \cap \mathrm{poleFreeDisc}(A)$.

## Source & Attribution

- **Title**: *A generalization of the root function*
- **Author(s)**: Tamás Dózsa, Ferenc Schipp
- **Copyright**: Copyright © 2021 Tamás Dózsa and Ferenc Schipp (retained under CC BY 4.0)
- **Source**: <https://arxiv.org/abs/2108.02042> (`arXiv:2108.02042v1`, `math.NA`, 2021-08-04)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0), <https://creativecommons.org/licenses/by/4.0/> (legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: Provided on an "AS-IS" basis without warranties or conditions of any kind, either express or implied (see Section 5 of the CC BY 4.0 license).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2108_02042/*.lean` and `README.md`) is an AI-generated adaptation translating and proving the mathematical definitions, lemmas, and theorems of the preprint in Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory formalizes the mathematical contents of Tamás Dózsa and Ferenc Schipp, *"A generalization of the root function"* (`arXiv:2108.02042v1`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All declarations are isolated inside `namespace Papers.arxiv_2108_02042` and built on canonical complex-analysis and Blaschke-product carriers in `Mathlib` and `PaperLib`:

- `PaperLib.Dynamics.Complex.BlaschkeProduct`: finite Blaschke factors, Blaschke products, analyticity on $\overline{\mathbb{D}}$, and mapping properties on $\mathbb{D}$, $\mathbb{T}$, and $\mathbb{C} \setminus \overline{\mathbb{D}}$.
- `PaperLib.Analysis.Complex.BlaschkeCritical`: critical points $A'$, critical values $K = \mathrm{B}(A')$, preimage polynomials, logarithmic derivative sums, finiteness and upper bound $\#A' \le 2\#A - 2$, non-vanishing of $\mathrm{B}'$ on $\mathbb{T}$, and reflection symmetry $b \in A' \iff 1 / \overline{b} \in A'$.
- `PaperLib.Analysis.Complex.BlaschkeBranch`: finite Riesz-type factorization on discs $\mathbb{D}_R$, boundary phase lift $\beta : \mathbb{R} \to \mathbb{R}$, and $n$-fold boundary inverse branches $t \mapsto e^{i\tau_k(t)}$ on $\mathbb{T}$.

## Formalized Results

| Source Reference (`cikk_SD_formazott.tex`) | Lean 4 Declaration(s) | Summary |
|:--- |:--- |:--- |
| Section 1, Eq. (1) | `nthRootBranch`, `posNthRootBranch`, `posNthRootBranch_pow_eq` | Complex $n$-th root branches $\varphi_k(r, t) = r^{1/n} e^{i(t/n + 2\pi k/n)}$ on $\mathbb{I} = [-\pi, \pi)$ |
| Section 1, Eq. (2) | `nthRootNewtonStep`, `nthRootNewtonStep_eq_self_of_pow_eq` | Classical Newton iteration for $v^n = w$ |
| Section 1, Eqs. (3)–(4) | `blaschkeFn`, `blaschkeProd`, `blaschkeProd_one_replicate_zero` | Blaschke factors $B_a(z)$, $n$-factor Blaschke products $\mathrm{B}(z)$, and reduction to $z^n$ when $u = 1, A = \{0,\dots,0\}$ |
| Section 1, Critical Locus ($A', K, S_t, T_0$) | `criticalPoints`, `criticalValues`, `radialSegment`, `criticalParams` | Critical points $A'$, critical values $K = \mathrm{B}(A')$, radial segments $S_t$, and critical angles $T_0$ |
| Section 1, Eq. (5) | `finite_riesz_blaschke_on_poleFreeDisc` | Riesz-type factorization $f(z) = \mathrm{B}(z) S(z)$ on $B(0, R) \cap \mathrm{poleFreeDisc}(A)$ for analytic functions with zeros $A \subset \mathbb{D}$ |
| Section 1, Eq. (6) | `boundaryPhase`, `boundaryAngle`, `boundaryBranch`, `blaschkeProd_boundaryBranch`, `bijOn_boundaryBranch` | Torus phase lift $\beta$, boundary angles $\tau_k(t) = \beta^{-1}((t + 2\pi k)/n)$, and boundary inverse branches $\varphi_k(1, t) = e^{i\tau_k(t)}$ |
| Section 1, Theorem 1, Eq. (7) | `radialInverseBranch`, `theorem_one_radial_branch_family`, `iUnion_range_radialInverseBranch_eq_preimage_radialSegment`, `theorem_one_sampleBlaschkeZeros_witness` | Existence, uniqueness, smoothness, pairwise disjointness on $(0, 1]$, fiber/zero exhaustion, and non-critical ray union covering for radial branches $\varphi_k(\cdot, t)$ ($t \notin T_0$) |
| Section 2, Critical Locus & Reflection | `finite_criticalPoints`, `ncard_criticalPoints_le`, `criticalPoints_inter_poleFreeDisc_subset_ball`, `inv_conj_mem_criticalPoints_iff` | Finiteness of $A'$, bound $\#A' \le 2\#A - 2$, open-disc containment in $\mathbb{D}_R$, and unit-circle reflection symmetry |
| Section 2, Eqs. (8)–(9) | `poleFreeDisc`, `regularDomain`, `blaschkeRatio`, `implicit_eq_iff_ode_Ioo`, `ode_trajectory_eqOn_of_isOpen_convex`, `exists_ode_trajectory_through_mem_regularDomain`, `exists_maximal_ode_trajectory_on`, `maximal_ode_trajectory_disjoint_or_eq`, `iUnion_maximal_ode_trajectory_eq_regularDomain` | Equivalence of $\mathrm{B}(\chi(r)) = r e^{it_0}$ and $\chi'(r) = f(\chi(r))/r$ on $\Omega$, trajectory uniqueness/dichotomy, unrestricted local and maximal-to-boundary ODE solutions on $\Omega$, and union coverage $\bigcup \mathrm{range}(\chi) = \Omega$ |
| Section 2, Critical-Ray Partitioning ($\mathcal{J}_t$) | `criticalRadiusSet`, `finite_criticalRadiusSet`, `IsNoncriticalRadialIoo`, `exists_smooth_radialLift_on_Ioo`, `uniqueOn_radialLift_on_Ioo`, `radialInverseBranch_eqOn_maximal_lift_on_Ioo`, `radialLift_on_Ioo_R_counterexample` | Finite partitioning of $S_t \setminus K$ into open radial subintervals $\widehat{J} = (a, b) \subseteq (0, 1)$, maximal smooth lifts on each component, agreement with $\varphi_k(\cdot, t)$ on $(0, 1)$ for $t \notin T_0$, and counterexample on $(0, R)$ |
| Section 2, Theorem 2, Eq. (10) | `nestedCircle`, `existsUnique_circleInverseBranch`, `circleInverseBranch_ode`, `theorem_two_circle_branch_family`, `sampleCircleBranch_witness` | Existence, uniqueness, smoothness, angular differential equation, open-disc/unit-circle localization, and fiber surjectivity of inverse branches along nested circles $C_r$ ($0 < r \le 1$) disjoint from $K$ |
| Section 3, Unnumbered Display (iii) & Eq. (17) | `exp_intervalIntegral_logDeriv_eq_div`, `deriv_blaschkeProd_eq_mul_sum` | Logarithmic integral identity and logarithmic derivative formula for $\mathrm{B}'(z)$ |
| Section 3, Eq. (11), Theorem 3, Eq. (12) | `blaschkeNewtonStep`, `theorem_three_newton_continuation`, `exists_finite_newton_chain_along_curve`, `theorem_three_sampleBlaschkeZeros_witness` | Uniform local contraction and quadratic convergence of Newton's method on $\overline{\mathbb{D}}$ away from $K$, plus finite continuation along curves $\Gamma \subset \overline{\mathbb{D}} \setminus K$ |
