# Formalization of arXiv:2107.09631v1 — *A Semismooth Newton-Type Method for the Nearest Doubly Stochastic Matrix Problem*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Mathematical statement discrepancies and source-precision clarifications identified in
`NewtonNearestDSmatrix_submission.tex` (`arXiv:2107.09631v1`, *A
Semismooth Newton-Type Method for the Nearest Doubly Stochastic Matrix Problem*, Hao Hu, Haesol Im,
Xinxin Li, and Henry Wolkowicz) are documented below in four parts: (1) exact compiled source
location, (2) mathematical explanation of the counterexample, (3) compiling Lean 4 counterexample
satisfying all remaining original hypotheses, and (4) sharp amended theorem(s). All paper-specific
Lean declarations live in `namespace Papers.arxiv_2107_09631`.

---

### 1. Local Error Bound Condition Holds on Every Bounded Neighborhood — Discrepancy in Theorem 4.3 (``)

1. **Source location**:
   - `NewtonNearestDSmatrix_submission.tex` (`arXiv:2107.09631v1`),
     Definition 4.2 (``, ``, lines 2653–2664) and
     Theorem 4.3 (``, ``, lines 2668–2700).
2. **Counterexample explanation**:
   Definition 4.2 defines the local error bound condition on a neighborhood $N$ meeting the dual
   solution set $[y^*] = \{y \in \mathbb{R}^{2n-1} \mid F(y) = 0\}$ by the existence of $c > 0$
   such that $c \cdot \mathrm{dist}(y, [y^*]) \le \|F(y)\|$ for all $y \in N$. Theorem 4.3 states
   that under strict complementarity ($x^* + z^* > 0$), $F(y) = A(\hat{x} + A^T y)_+ - b$ fails to
   satisfy the local error bound condition.

   As stated, this conclusion does not hold on bounded neighborhoods (in particular, it fails on
   every open ball around any optimal $y^* \in [y^*]$):
   - **Piecewise-polyhedral error bound**: $F(y)$ is continuous and piecewise affine over the
     $2^{n^2}$ closed convex polyhedra determined by the coordinate sign patterns of
     $\hat{x} + A^T y$. By Robinson's polyhedral multifunction theorem / Hoffman's error bound,
     every continuous piecewise-affine map over finitely many convex polyhedra satisfies a linear
     error bound $c \cdot \mathrm{dist}(y, F^{-1}(0)) \le \|F(y)\|$ on every bounded subset $N$.
   - **Two gaps in the source proof**:
     1. Line 2691 invokes disconnectedness of $X^*$ without assuming it in Theorem 4.3; for
        $\hat{X} = \frac{1}{2} e e^T$ ($n = 2$) and $y^* = 0$, strict complementarity holds, $X^*$
        is connected, and the local error bound holds on every ball around $y^*$.
     2. Even when $X^*$ is disconnected and strict complementarity holds at an interior point
        $y^* \in [y^*]$ — e.g., $n = 2$,
        $\hat{X} = \begin{pmatrix} 2 & -2 \\ -2 & 2 \end{pmatrix}$, $y^* = (-1, -1; 0)$, where
        $X^* = I_2$ is disconnected and $X^* + Z^* = \begin{pmatrix} 1 & 3 \\ 3 & 1 \end{pmatrix} > 0$ —
        any nonzero $v \in \ker(A \mathrm{Diag}(s^*) A^T)$ is a tangent direction *along* the
        solution segment $[y^*] = \{(-1 - r_1, -1; r_1) \mid r_1 \in [-3, 3]\}$, orthogonal to the
        normal cone $N_{[y^*]}(y^*)$. Realizing $d^i = y^i - P_{[y^*]}(y^i)$ with $d^i \to v$ via
        completeness of the normal fan (lines 2695–2698) forces the projections $P_{[y^*]}(y^i)$ to
        jump to the extreme points $(-4, -1; 3)$ or $(2, -1; -3)$ of $[y^*]$ where strict
        complementarity fails and a new coordinate becomes active, breaking the expansion
        $\|F(y^i)\| = \|A \mathrm{Diag}(s^*) A^T d^i\|$.
3. **Compiling Lean counterexamples** (`Papers/arxiv_2107_09631/ErrorBound.lean`):
   - `Papers.arxiv_2107_09631.erratum_leb_connected_counterexample_finTwo` ($n = 2$,
     $\hat{X} = \frac{1}{2} e e^T$, $y^* = 0$: $F(y^*) = 0$, strict complementarity holds, $X^*$
     connected, and `HasLocalErrorBoundOn XHat (Metric.ball yStar r)` holds for every $r > 0$).
   - `Papers.arxiv_2107_09631.erratum_leb_disconnected_counterexample_finTwo` ($n = 2$,
     $\hat{X} = \begin{pmatrix} 2 & -2 \\ -2 & 2 \end{pmatrix}$, $y^* = (-1, -1; 0)$: $F(y^*) = 0$,
     $X^* = I_2$ is disconnected, strict complementarity holds at $y^*$, yet
     `HasLocalErrorBoundOn XHat (Metric.ball yStar r)` holds for every $r > 0$ and
     `HasLocalErrorBound XHat` holds).
4. **Sharp amended theorems** (`Papers/arxiv_2107_09631/ErrorBound.lean` &
   `PaperLib/Optimization/SemismoothRoot/Basic.lean`):
   - **Positive resolution on bounded neighborhoods**:
     `Optimization.exists_piecewiseAffine_polyhedral_error_bound`,
     `Papers.arxiv_2107_09631.hasLocalErrorBoundOn_of_isBounded`,
     `Papers.arxiv_2107_09631.hasLocalErrorBoundOn_ball`, and
     `Papers.arxiv_2107_09631.hasLocalErrorBound_always`.
   - **Single-point local error bound at $y^*$ iff $X^*$ is connected**:
     `Papers.arxiv_2107_09631.not_exists_pointwise_error_bound_of_disconnected` (when $n \ge 1$,
     $F(y^*) = 0$, strict complementarity holds at $y^*$, and $X^*$ is disconnected, $F$ vanishes
     identically on a nontrivial segment $y^* + t d$ around $y^*$ so $c \|y - y^*\| \le \|F(y)\|$
     fails on every neighborhood of $y^*$) and
     `Papers.arxiv_2107_09631.exists_pointwise_error_bound_iff_connected`.
   - **Failure of the global error bound on unbounded `Set.univ`**:
     `Papers.arxiv_2107_09631.not_hasLocalErrorBoundOn_univ` (for $n \ge 1$, driving all column
     multipliers to $-\infty$ makes $(\hat{x} + A^T y)_+ = 0$, keeping $\|F(y)\| = \|b\|$ constant
     while $\mathrm{dist}(y, [y^*]) \to \infty$).

---

### 2. Clarke Generalized Jacobian vs Chain-Rule Surrogate Generalized Jacobian in Equation (2.7) and Proposition 2.2 (``, ``)

1. **Source location**:
   - `NewtonNearestDSmatrix_submission.tex` (`arXiv:2107.09631v1`),
     Section 1.1.2 line 1088 (Clarke generalized Jacobian definition), Equation (2.7)
     (``, line 1326), and Proposition 2.2 (``, ``,
     lines 1349–1354).
2. **Counterexample explanation**:
   Section 1.1.2 (line 1088) defines $\partial F(y) := \mathrm{conv}\{\lim_{y_i \to y, y_i \in D_F} F'(y_i)\}$
   as Clarke's generalized Jacobian. Equation (2.7) and Proposition 2.2 then state equality
   $\partial F(y) = \hat{\partial} F(y) := \{A \mathrm{Diag}(\mathrm{vec}(M)) A^T \mid M \in \mathcal{M}(y)\}$.
   While Clarke's chain rule guarantees $\partial_{\mathrm{Clarke}} F(y) \subseteq \hat{\partial} F(y)$,
   equality fails in general for $n \ge 2$ because $A^T : \mathbb{R}^{2n-1} \to \mathbb{R}^{n^2}$
   is not surjective ($\dim \mathrm{range}(A^T) = 2n - 1 < n^2$). Explicitly, for $n = 2$,
   $\hat{X} = 0$, and $y = 0$, every $z \in D_F$ satisfies
   $Y_{00}(z) + Y_{11}(z) = r_0 + c_0 + c_1 = Y_{01}(z) + Y_{10}(z)$, so the sign pattern
   $I_2 = \begin{pmatrix} 1 & 0 \\ 0 & 1 \end{pmatrix}$ cannot occur at any differentiable point.
   The linear functional $\Psi(\mathcal{V}(M)) = M_{00} + M_{11} - M_{01} - M_{10}$ satisfies
   $\Psi(V) \le 1$ for all $V \in \partial_{\mathrm{Clarke}} F(0)$, whereas $I_2 \in \mathcal{M}(0)$
   gives $\Psi(\mathcal{V}(I_2)) = 2 > 1$, so $\mathcal{V}(I_2) \in \hat{\partial} F(0) \setminus \partial_{\mathrm{Clarke}} F(0)$.
3. **Compiling Lean counterexample** (`Papers/arxiv_2107_09631/ConnectedNewton.lean`):
   - `Papers.arxiv_2107_09631.erratum_clarkeJacobian_ne_dualJacobianSet_finTwo` ($n = 2$,
     $\hat{X} = 0$, $y = 0$: `(1 : Matrix (Fin 2) (Fin 2) ℝ) ∈ dualWeightSet 0 0`,
     `jacobianOp 1 ∈ dualJacobianSet 0 0`,
     `jacobianOp 1 ∉ VariationalAnalysis.clarkeJacobian (dualResidual 0) 0`, and
     `VariationalAnalysis.clarkeJacobian (dualResidual 0) 0 ≠ dualJacobianSet 0 0`).
4. **Sharp amended theorems** (`Papers/arxiv_2107_09631/ConnectedNewton.lean`):
   - Unconditional inclusion:
     `Papers.arxiv_2107_09631.clarkeJacobian_dualResidual_subset_dualJacobianSet`.
   - Unconditional Clarke membership of both extreme operators (minimal and maximal weights, which
     are the operators used in Theorem 2.4 and Algorithm 3.1):
     `Papers.arxiv_2107_09631.jacobianOp_minimalWeight_mem_clarkeJacobian` and
     `Papers.arxiv_2107_09631.jacobianOp_maximalWeight_mem_clarkeJacobian`.
   - Strong semismoothness with respect to *both* multifunctions everywhere:
     `Papers.arxiv_2107_09631.isStronglySemismoothWrtAt_dualResidual` and
     `Papers.arxiv_2107_09631.isStronglySemismoothWrtAt_clarkeJacobian_dualResidual`.
   - Exact equality under strict complementarity:
     `Papers.arxiv_2107_09631.clarkeJacobian_dualResidual_eq_dualJacobianSet_of_strict_complementarity`.
   - Full-strength validity of Theorem 2.4, Corollary 2.5, and Corollary 3.11 for *both*
     `VariationalAnalysis.clarkeJacobian (dualResidual XHat)` and `dualJacobianSet XHat`.

---

### 3. Flipped-Sign Right-Hand Side $(\hat{x} - \tilde{x})$ in Lemma 3.2 Item 2 (``)

1. **Source location**:
   - `NewtonNearestDSmatrix_submission.tex` (`arXiv:2107.09631v1`),
     Lemma 3.2 (``), item 2, lines 1727–1733.
2. **Counterexample explanation**:
   Item 3 of Lemma 3.2 correctly characterizes $y \in [\tilde{y}]$ (where
   $\tilde{x} = (\hat{x} + A^T \tilde{y})_+$) by $\tilde{x} - \hat{x} - A^T y \in (\mathbb{R}_+^{n^2} - \tilde{x})^+$,
   meaning $\tilde{x}_i - \hat{x}_i - (A^T y)_i = 0$ for $\tilde{x}_i > 0$ and
   $0 - \hat{x}_j - (A^T y)_j \ge 0$ for $\tilde{x}_j = 0$ (lines 1751–1752). Solving for $A^T y$
   gives $(A^T y)_i = (\tilde{x} - \hat{x})_i$ and $(A^T y)_j \le (\tilde{x} - \hat{x})_j$,
   whereas lines 1728–1732 print $(\hat{x} - \tilde{x})$ on both right-hand sides. For $n = 2$,
   $\hat{X} = \begin{pmatrix} 2 & -1 \\ -1 & 2 \end{pmatrix}$, and $\tilde{y} = y = (-1, 0; 0) \in [\tilde{y}]$:
   at $(0, 0)$, $\tilde{x}_{(0,0)} = 1 > 0$ and $(A^T y)_{(0,0)} = -1 \ne +1 = (\hat{x} - \tilde{x})_{(0,0)}$;
   at $(0, 1)$, $\tilde{x}_{(0,1)} = 0$ and $(A^T y)_{(0,1)} = 0 \not\le -1 = (\hat{x} - \tilde{x})_{(0,1)}$.
3. **Compiling Lean counterexample** (`Papers/arxiv_2107_09631/EquivalenceClass.lean`):
   - `Papers.arxiv_2107_09631.erratum_y_poly_item2_counterexample_finTwo` (counterexample to both the
     equality and inequality in item 2 as printed on a single `Fin 2` instance with
     $y = \tilde{y} \in [\tilde{y}]$).
4. **Sharp amended theorems** (`Papers/arxiv_2107_09631/EquivalenceClass.lean`):
   - `Papers.arxiv_2107_09631.mem_dualEquivClass_iff_linear_constraints`,
     `Papers.arxiv_2107_09631.mem_dualEquivClass_iff_dualMatrix`,
     `Papers.arxiv_2107_09631.mem_dualEquivClass_iff_nonnegPolarCone`,
     `Papers.arxiv_2107_09631.mem_dualEquivClass_iff_norm_le`, and the four-way equivalence
     `Papers.arxiv_2107_09631.mem_dualEquivClass_tfae`.

---

### 4. Source Precision Clarifications & Minor Prose Notes (Non-Counterexample)

1. **Dimension guard $n \ge 1$ (`[NeZero n]`)**:
   Line 1233 sets $N = \{1, \dots, n\}$ and works on $\mathbb{R}^{2n-1}$, implicitly assuming
   $n \ge 1$. On `Fin 0`, `SimpleGraph.Connected` is false by Mathlib's `Nonempty` convention while
   `DualSpace 0` is `Subsingleton`. Declarations invoking reduced-row indexing $n - 1$ or bipartite
   support-graph connectedness carry `[NeZero n]`; dimension-independent results (`Formulation`,
   `dualEquivClass` polyhedrality, `findEquivVertex_mem_extremePoints`, compactness of
   `dualSolutionSet`) hold for all $n : \mathbb{N}$.
2. **Prose wording in Theorem 3.15 (``, line 2207) and Lemma 3.16 (``, line 2419)**:
   - Line 2207 writes that the number of nonzero elements in $\tilde{M}$ is "strictly less" than in
     $M$, whereas creating a new zero entry in $Y^{R,\bar{C}} + t J$ or $Y^{\bar{R},C} - t J$ while
     preserving diagonal blocks *strictly increases* the support of the maximal matrix $M$ and
     *strictly decreases* the number of unreachable vertices from the last row
     (`Papers.arxiv_2107_09631.shift_unreachable_pos_rule`,
     `Papers.arxiv_2107_09631.shift_unreachable_neg_rule`).
   - Line 2419 writes "As $\lambda_1^* < 0$, we have $|\lambda_1^*| < \epsilon_1$ in both cases",
     whereas in subcase 2 ($\lambda_1^* = -\max (Y^*)^{R,\bar{C}}$) one has $\lambda_1^* > 0$,
     while $|\lambda_1^*| < \epsilon_1$ holds in both subcases
     (`Papers.arxiv_2107_09631.exists_pos_infDist_dualEquivClass_and_extremePoints_le`).
3. **Set-distance vs single-point convergence in Theorem 3.17 (``, lines 2465–2509)**:
   The proof of Theorem 3.17 establishes Q-quadratic contraction of $\mathrm{dist}(y^k, [y^*])$ for
   arbitrary per-step vertex selections $\tilde{y}^k \in \mathrm{ext}[y^k]$
   (`Papers.arxiv_2107_09631.exists_modifiedNewton_infDist_qQuadratic`). Because $(\cdot)_+$ is
   positively homogeneous at $0$, `ModifiedNewton.lean` additionally proves exact local
   linearization with respect to `maximalWeight`
   (`Papers.arxiv_2107_09631.exists_ball_dualResidual_sub_jacobianOp_maximalWeight_eq_zero`),
   yielding one-step exact termination and pointwise Q-quadratic convergence to an optimal vertex
   $y^* \in \mathrm{ext}[y^*]$ whenever the vertex selector fixes optimal vertices — which holds
   unconditionally for the constructive Theorem 3.15 selector `findEquivVertex`
   (`Papers.arxiv_2107_09631.exists_modifiedNewtonIter_qQuadratic_to_point`,
   `Papers.arxiv_2107_09631.exists_modifiedNewtonIter_findEquivVertex_qQuadratic`).

## Source & Attribution

- **Title**: *A Semismooth Newton-Type Method for the Nearest Doubly Stochastic Matrix Problem*
- **Author(s)**: Hao Hu, Haesol Im, Xinxin Li, Henry Wolkowicz
- **Copyright**: Copyright © 2021 Hao Hu, Haesol Im, Xinxin Li, Henry Wolkowicz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.09631 (`arXiv:2107.09631v1`); *Mathematics of Operations Research*, DOI: https://doi.org/10.1287/moor.2023.1382
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

- **Source file**: `NewtonNearestDSmatrix_submission.tex` (`arXiv:2107.09631v1`)
- **Top-level module**: `Papers/arxiv_2107_09631.lean` (`namespace Papers.arxiv_2107_09631`)
- **Supporting `PaperLib` module**: `PaperLib.Optimization.SemismoothRoot.Basic` (`PaperLib/Optimization/SemismoothRoot/Basic.lean`)
- **Scope & Axioms**: All mathematical definitions, lemmas, propositions, theorems, corollaries, and algorithms in Sections 1–4 are formalized with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`); Section 5 consists solely of numerical benchmark experiments (Figure 1) and contains no theoretical statements.

## Highlights & Architectural Design

1. **Semismooth Newton Root-Finding & Piecewise-Polyhedral Error Bounds (`PaperLib/Optimization/SemismoothRoot/Basic.lean`)**:
   - Ratio-free Q-quadratic convergence (`Optimization.ConvergesQQuadraticallyTo`) with guarded `Filter.limsup` / `IsBoundedUnder` equivalences, Qi–Sun Banach operator perturbation and local Q-superlinear / Q-quadratic convergence (`Optimization.exists_ball_semismoothNewton_qSuperlinear`, `Optimization.exists_ball_semismoothNewton_qQuadratic`, plus finite-dimensional Clarke corollaries), and Robinson–Hoffman local linear error bounds for continuous piecewise-affine maps over finite polyhedral covers (`Optimization.exists_piecewiseAffine_polyhedral_error_bound`).
2. **Vectorized Formulation, KKT Optimality & Bipartite Support Graphs (`Formulation.lean`)**:
   - Built directly on Mathlib's `doublyStochastic ℝ (Fin n)` and `TauCeti.Data.Matrix.SupportGraph` (`Matrix.supportGraph`), proving reduced-constraint equivalence (`mem_doublyStochastic_iff_constraintOp`), full row rank (`constraintOp_surjective`), unique existence (`existsUnique_nearestDoublyStochastic`), KKT and nonsmooth dual equation characterizations (Theorem 1.1), and block-partition / permutation-matrix characterizations of bipartite connectedness (Lemma 2.1).
3. **Generalized Jacobians, Connectedness Nonsingularity & Clarke Chain-Rule Analysis (`ConnectedNewton.lean`)**:
   - Formalized $\mathcal{M}(y)$ (`dualWeightSet`), minimal/maximal weights, $\mathcal{V}(M)$ and its $(n + (n - 1)) \times (n + (n - 1))$ block matrix (`jacobianBlockMatrix`), nonsingularity iff bipartite connectedness (Lemma 2.3), 5-way differentiability / singleton / strict complementarity TFAE (Proposition 2.2 & Theorem 2.4), and connected Q-quadratic Newton convergence (Corollary 2.5) for both `VariationalAnalysis.clarkeJacobian` and `dualJacobianSet`, alongside a compiling `Fin 2` counterexample refuting equality between the two multifunctions at $\hat{X} = 0, y = 0$.
4. **Dual Equivalence Classes, Connected-Component Polyhedra & Modified Two-Step Newton (`EquivalenceClass.lean`, `ModifiedNewton.lean`)**:
   - Formalized $[y]$ directly on `SimpleGraph.ConnectedComponent`: repaired polar-cone / linear-constraint polyhedral TFAE (Lemma 3.2 + `Fin 2` sign-discrepancy counterexample), connected uniqueness (Theorem 3.4 & Corollary 3.5), block-shift span and polyhedral representation (Lemma 3.7, Corollary 3.8, Theorem 3.9), compactness of $[y^*]$ (Remark 3.13), extreme-point connectedness characterization (Theorem 3.10 & Corollary 3.11), constructive $O(n)$-step combinatorial vertex finder `findEquivVertex` proving unconditional vertex existence (Lemma 3.12 & Theorem 3.15), Hoffman-based local equivalence-class and vertex proximity (Lemma 3.16), and Q-quadratic set-distance and single-point convergence of Algorithm 3.1 with no-cycling and disconnected $I_2$ witnesses (Theorem 3.17).
5. **Active-Set Sign Persistence & Local Error Bound Resolution (`ErrorBound.lean`)**:
   - Proved active-set sign persistence and exact support-graph stability under strict complementarity (Lemma 4.1), proved that `HasLocalErrorBoundOn` holds on *every* bounded neighborhood meeting $[y^*]$ via Robinson–Hoffman (`hasLocalErrorBoundOn_of_isBounded`), refuted Theorem 4.3 as stated with connected and disconnected `Fin 2` counterexamples under strict complementarity, and established the two sharp amended theorems: single-point error bound $c \|y - y^*\| \le \|F(y)\|$ iff $X^*$ is connected (`exists_pointwise_error_bound_iff_connected`) and unconditional failure on `Set.univ` (`not_hasLocalErrorBoundOn_univ`).

## Source-to-Lean Correspondence

All paper-specific declarations below reside in `namespace Papers.arxiv_2107_09631`.

| Paper Item (`arXiv:2107.09631v1`) | Primary Lean Module(s) | Key Declarations |
|:--- |:--- |:--- |
| Sec. 1.1.1 (``–``) | `Formulation.lean` | `IsNearestDoublyStochastic`, `fullConstraintOp`, `constraintOp`, `mem_doublyStochastic_iff_constraintOp`, `constraintOp_surjective` |
| Sec. 1.1.1 Theorem 1.1 (``) | `Formulation.lean` | `existsUnique_nearestDoublyStochastic`, `nearestDoublyStochastic`, `isNearestDoublyStochastic_iff_kkt`, `isNearestDoublyStochastic_iff_exists_dualResidual_eq_zero` |
| Sec. 1.1.2 Theorem 1.3 (``, ``) | `SemismoothRoot/Basic.lean` | `Optimization.ConvergesQQuadraticallyTo`, `Optimization.semismoothNewtonIter`, `Optimization.exists_ball_semismoothNewton_qQuadratic`, `Optimization.exists_ball_clarkeSemismoothNewton_qQuadratic` |
| Sec. 2.1 Lemma 2.1 (``–``) | `Formulation.lean` | `reducedAdjMatrix`, `supportGraph_adjMatrix_eq_fromBlocks`, `supportGraph_connected_iff_no_block_partition`, `supportGraph_connected_iff_no_permMatrix_blockDiag` |
| Sec. 2.2 Prop. 2.2 & Lemma 2.3 (``–``) | `ConnectedNewton.lean` | `dualWeightSet`, `minimalWeight`, `maximalWeight`, `jacobianOp`, `jacobianBlockMatrix`, `erratum_clarkeJacobian_ne_dualJacobianSet_finTwo`, `isUnit_jacobianOp_iff_connected` |
| Sec. 2.2 Thm. 2.4 & Cor. 2.5 (``, ``) | `ConnectedNewton.lean` | `forall_mem_clarkeJacobian_isUnit_iff_connected`, `forall_mem_dualJacobianSet_isUnit_iff_connected`, `differentiableAt_dualResidual_tfae`, `exists_ball_connected_clarkeSemismoothNewton_qQuadratic` |
| Sec. 3.1.1–3.1.2 (``–``) | `EquivalenceClass.lean` | `dualEquiv`, `dualEquivClass`, `erratum_y_poly_item2_counterexample_finTwo`, `mem_dualEquivClass_tfae`, `dualEquivClass_eq_singleton_of_connected`, `existsUnique_dualResidual_eq_zero_of_connected` |
| Sec. 3.1.3 (``–``, ``, ``) | `EquivalenceClass.lean` | `blockShiftVec`, `compShiftOp`, `sub_mem_span_blockShiftVec_of_dualEquiv`, `dualEquivClass_eq_compShiftOp_polyhedron`, `isCompact_dualSolutionSet`, `dualEquiv_add_smul_blockShiftVec_iff_sup'` |
| Sec. 3.1.4 (``–``) | `ModifiedNewton.lean` | `mem_extremePoints_dualEquivClass_iff`, `isUnit_jacobianOp_maximalWeight_of_mem_extremePoints`, `findEquivVertex`, `findEquivVertex_mem_extremePoints`, `nonempty_extremePoints_dualEquivClass` |
| Sec. 3.2 Alg. 3.1, Lemma 3.16 & Thm. 3.17 (``–``) | `ModifiedNewton.lean` | `exists_pos_infDist_dualEquivClass_and_extremePoints_le`, `modifiedNewtonIter`, `exists_modifiedNewton_infDist_qQuadratic`, `exists_modifiedNewtonIter_qQuadratic_to_point`, `exists_modifiedNewtonIter_findEquivVertex_qQuadratic` |
| Sec. 4 Lemma 4.1, Def. 4.2 & Thm. 4.3 (``–``) | `ErrorBound.lean` | `exists_ball_pos_nearestDoublyStochastic_iff_of_dualResidual_eq_zero`, `HasLocalErrorBoundOn`, `hasLocalErrorBoundOn_of_isBounded`, `erratum_leb_disconnected_counterexample_finTwo`, `exists_pointwise_error_bound_iff_connected`, `not_hasLocalErrorBoundOn_univ` |

## Module Breakdown

| Module | Lines |
|:--- | ---: |
| `PaperLib/Optimization/SemismoothRoot/Basic.lean` | 995 |
| `Papers/arxiv_2107_09631.lean` | 131 |
| `Papers/arxiv_2107_09631/Formulation.lean` | 1,009 |
| `Papers/arxiv_2107_09631/ConnectedNewton.lean` | 1,011 |
| `Papers/arxiv_2107_09631/EquivalenceClass.lean` | 954 |
| `Papers/arxiv_2107_09631/ModifiedNewton.lean` | 1,167 |
| `Papers/arxiv_2107_09631/ErrorBound.lean` | 868 |
| **Total** | **6,135** |
