# A General Descent Aggregation Framework for Gradient-based Bi-level Optimization

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory of **Bi-level Descent Aggregation (BDA)** from
`arXiv:2102.07976v3`.

## Formalization Notes

The notes below record two minor statement discrepancies encountered while formalizing
Risheng Liu, Pan Mu, Xiaoming Yuan, Shangzhi Zeng, and Jin Zhang,
*"A General Descent Aggregation Framework for Gradient-based Bi-level Optimization"*
(`arXiv:2102.07976v3`, `bda_final.tex`), together with the
corresponding repairs and compiling counterexamples under standard Lean axioms.

### 1. Theorem 2 (``, `bda_final.tex` lines 323–332): Vanishing Tolerance $\varepsilon_K \to 0$

- **Compiled statement vs. proof**: In Theorem 1 (``, line 264), the statement
  explicitly assumes $\varepsilon_K \to 0$. In Theorem 2 (``, lines 323–332), the
  hypothesis $\varepsilon_K \to 0$ is omitted from the theorem statement, whereas line 366 of the
  proof explicitly invokes $\varepsilon_m \to 0$ when passing to the limit in
  $\varphi_m(\mathbf{x}_m) + \epsilon \le \varphi_m(\mathbf{x}) + \epsilon + \varepsilon_m$.
- **Counterexample without $\varepsilon_K \to 0$**:
  `Papers.arxiv_2102_07976.thm_local_counterexample_without_eps_tendsto_zero`
  (`Papers/arxiv_2102_07976/ConvergenceRecipe.lean`) constructs a one-dimensional instance on
  $\mathcal{X} = \mathcal{Y} = [-1, 1]$ with $F(x, y) = \tfrac{1}{2}\|x\|^2$,
  $f(x, y) = \tfrac{1}{2}\|y\|^2$, $\mathbf{y}_K(x) = 0$, $\delta = 1$, constant $\varepsilon_K = 1$,
  and $\mathbf{x}_K = 1 \in \mathcal{X}$. All standing assumptions (`Assumption1`, compactness and
  convexity of $\mathcal{X}$ and $\mathcal{Y}$, `ULObjConvergence`, `LLObjConvergence`, and uniform
  local $\varepsilon_K$-optimality on $B_\delta(\mathbf{x}_K) \cap \mathcal{X}$) hold, yet the
  limit $\bar{\mathbf{x}} = 1$ is not a local minimizer of $\varphi(x) = \tfrac{1}{2}\|x\|^2$ on
  $\mathcal{X}$.
- **Formalized statement**: `Papers.arxiv_2102_07976.thm_local`,
  `Papers.arxiv_2102_07976.thm_local_closedBall`, and
  `Papers.arxiv_2102_07976.thm_local_exists_radius` include the intended hypothesis
  `Tendsto εSeq atTop (𝓝 0)` used at line 366 of `bda_final.tex`.

### 2. Section 6 (``, lines 1045–1055, and Stationarity Theorem, lines 1149–1160): Boundary vs. Open-Neighborhood Strong Convexity

- **Compiled statement vs. Implicit Function Theorem**: Assumption 2 (``, lines
  1007–1009) requires $F$ and $f$ to be $C^2$ and $f(\mathbf{x}, \cdot)$ to be $\sigma$-strongly
  convex only for $\mathbf{x} \in \mathcal{X}$. At lines 1037–1043, the Implicit Function Theorem
  is applied to $\nabla_{\mathbf{y}} f(\mathbf{x}, \mathbf{y}^*(\mathbf{x})) = 0$ to conclude that
  $\mathbf{y}^*(\mathbf{x})$ and $\varphi(\mathbf{x}) = F(\mathbf{x}, \mathbf{y}^*(\mathbf{x}))$ are
  differentiable on $\mathcal{X}$, and Proposition 1 (``) and the Stationarity
  Theorem state uniform convergence and stationarity in terms of $\nabla \varphi(\mathbf{x})$ on
  compact $\mathcal{X}$. If $\mathbf{x}_0 \in \partial \mathcal{X}$ lies on the boundary of
  $\mathcal{X}$ and $f(\mathbf{x}, \cdot)$ loses global convexity immediately outside $\mathcal{X}$,
  global minimizers $\mathbf{y} \in \mathcal{S}(\mathbf{x}) = \arg\min_{\mathbf{y}} f(\mathbf{x}, \mathbf{y})$
  can jump away to infinity as $\mathbf{x} \to \mathbf{x}_0$ from outside $\mathcal{X}$ even when
  $\mathcal{S}(\mathbf{x})$ and $\hat{\mathcal{S}}(\mathbf{x})$ remain nonempty for every
  $\mathbf{x} \in \mathbb{R}^n$, so $\varphi(\mathbf{x}) \to +\infty$ and $\varphi$ fails to be
  continuous or ambiently Fréchet differentiable at $\mathbf{x}_0$.
- **Counterexample for the ambient gradient at $\partial \mathcal{X}$**:
  `Papers.arxiv_2102_07976.prop1_ambient_gradient_counterexample_at_boundary`
  (`Papers/arxiv_2102_07976/Stationarity.lean`) sets $\mathcal{X} = [0, 1] \subset \mathbb{R}$,
  $F(x, y) = \tfrac{1}{2}(x + 1)^2 + \tfrac{1}{2}y^2$, and
  $f(x, y) = \tfrac{1}{2}y^2 + (\min(x, 0))^3 y^4 + \tfrac{1}{4}(\min(x, 0))^6 y^6 \in C^2(\mathbb{R}^2)$.
  Every standing hypothesis of Proposition 1 holds on $\mathcal{X}$ (`Assumption1`, `Assumption2`,
  uniform level-boundedness of $f$ on $\mathcal{X}$, and `UniqueDiffOn ℝ X`), and both
  $\mathcal{S}(x)$ and $\hat{\mathcal{S}}(x)$ are nonempty for **all** $x \in \mathbb{R}$. For every
  $x < 0$, the coercivity term $\tfrac{1}{4} x^6 y^6$ forces the global minimizers of $f(x, \cdot)$
  to satisfy $y^2 > \tfrac{1}{2(-x)^3}$, so $\varphi(x) \ge \tfrac{1}{4(-x)^3} \to +\infty$ as
  $x \to 0^-$. Hence $\varphi$ is discontinuous and not ambiently differentiable at
  $0 \in \partial \mathcal{X}$, while $\nabla \varphi_K(0) = 1$ for all $K$.
- **Formalized statements**: `Papers/arxiv_2102_07976/Stationarity.lean` provides both natural
  formulations:
  1. `prop1_within` and `thm_stationary_within`, which establish uniform convergence and
     stationarity for the relative gradient `gradientWithin` on $\mathcal{X}$ under standing
     `Assumption1`, `Assumption2` on $\mathcal{X}$ alone, and `UniqueDiffOn ℝ X` (together with
     ambient stationarity `0 = gradient (optimisticVal Set.univ F f) xBar` whenever
     `xBar ∈ interior X`); and
  2. `prop1` and `thm_stationary`, which establish uniform convergence and stationarity for the
     ambient gradient `gradient` across all of $\mathcal{X}$ when $f(\mathbf{x}, \cdot)$ is
     $\sigma$-strongly convex on an open neighborhood $U \supseteq \mathcal{X}$.

## Source & Attribution

- **Title**: *A General Descent Aggregation Framework for Gradient-based Bi-level Optimization*
- **Author(s)**: Risheng Liu, Pan Mu, Xiaoming Yuan, Shangzhi Zeng, Jin Zhang
- **Copyright**: Copyright © 2021 Risheng Liu, Pan Mu, Xiaoming Yuan, Shangzhi Zeng, Jin Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2102.07976 (`arXiv:2102.07976v3`); arXiv cs.LG (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical coverage**: Covers Sections 1–7 of `bda_final.tex` (`arXiv:2102.07976v3`) inside
  `namespace Papers.arxiv_2102_07976` on canonical Euclidean spaces
  `EuclideanSpace ℝ (Fin n)` and `EuclideanSpace ℝ (Fin m)`:
  - Optimistic bi-level optimization formulation, lower-level and inner simple bi-level solution
    mappings, upper semi-continuity of the optimal lower-level value function $f^*(\mathbf{x})$,
    uniform level-boundedness, and standing smoothness/convexity assumptions (`Assumption1`,
    `Assumption2`).
  - Bi-level Descent Aggregation (BDA) inner and outer updates, One-Stage BDA, conference-paper
    specialization, Baillon–Haddad co-coercivity, forward-gradient nonexpansiveness, strongly
    convex forward-gradient contraction, and firm nonexpansiveness of `Optimization.metricProj`.
  - General convergence recipe toward global minima (Theorem 1: cluster-point global optimality
    and value-infimum convergence) and local minima (Theorem 2).
  - BDA inner-loop convergence without Lower-Level Singleton or upper-level strong convexity:
    single-step Lyapunov inequality (Lemma 1), monotone summable sequence lemma (Lemma 2),
    nonexpansiveness and boundedness of auxiliary iterates (Lemma 3), Cabot-type two-regime proof
    of upper-level objective and distance convergence (Theorem 3), iterate difference
    quasi-monotonicity (Lemma 4), and explicit $O(\sqrt{(1 + \ln k) / k^{1/4}})$ lower-level
    complexity bounds (Theorem 4).
  - Verification of the upper- and lower-level objective convergence properties on compact
    $\mathcal{Y}$ (Theorem 5) and on $\mathcal{Y} = \mathbb{R}^m$ under uniform level-boundedness
    (Theorem 6), end-to-end BDA global/local convergence corollaries, and concrete two-dimensional
    joint non-vacuity witnesses (`bda_non_lls_joint_nonvacuity` and
    `bda_stationarity_joint_nonvacuity`).
  - Stationarity analysis under $\sigma$-strong convexity of $f(\mathbf{x}, \cdot)$: contractive
    sequence convergence (Lemma 5), Implicit Function Theorem differentiability of the unique
    lower-level best response $\mathbf{y}^*(\mathbf{x})$ and exact hypergradient formula, uniform
    convergence of approximate hypergradients (Proposition 1), and stationarity of cluster points
    of approximate stationary iterates (Stationarity Theorem).
  - Non-singleton lower-level counterexamples in Section 7.1 (Example 1 in arbitrary dimension
    $n \ge 1$, Remark 3 with strongly convex upper-level objective, and Remark 4 with vanishing
    Tikhonov regularization) and Section 7.3 One-Stage BDA exact gradient and central
    finite-difference limit.
- **Empirical boundary & statement notes**: Section 8 (`Experimental Results`) consists of
  numerical experiments and empirical accuracy tables on MNIST, Fashion-MNIST, Omniglot, and
  MiniImageNet and contains no mathematical theorems. Two minor statement clarifications (Theorem 2
  tolerance $\varepsilon_K \to 0$ and Section 6 boundary vs. open-neighborhood differentiability)
  are documented with compiling counterexamples in `## Formalization Notes`.

## Module Map

| Module | Contents (`bda_final.tex`, `arXiv:2102.07976v3`) |
|:--- |:--- |
| `Papers/arxiv_2102_07976/Defs.lean` | Problem formulation (`lowerSolSet`, `lowerOptVal`, `simpleBilevelSolSet`, `optimisticVal`, `approxVal`), USC of $f^*$, `ULObjConvergence`, `LLObjConvergence`, `IsUniformlyLevelBounded`, `Assumption1`, `Assumption2` |
| `Papers/arxiv_2102_07976/Operators.lean` | `bdaStep`, `bdaIter`, `bdaZUpper`, `bdaZLower`, `bdaOuterStep`, `bdaOneStage`, Baillon–Haddad co-coercivity, nonexpansiveness, strong-convexity contraction, firm nonexpansiveness |
| `Papers/arxiv_2102_07976/ConvergenceRecipe.lean` | Section 4: Theorem 1 (`thm_general_clusterPt`, `thm_general_inf`, `thm_general`), Theorem 2 (`thm_local`, `thm_local_closedBall`, `thm_local_exists_radius`), and `thm_local_counterexample_without_eps_tendsto_zero` |
| `Papers/arxiv_2102_07976/UpperLevelConvergence.lean` | Section 5.1: Lemma 1 (`simple_bilevel_lem`), Lemma 2 (`nonneg_seq_tendsto_and_summable`), Lemma 3 (`norm_bdaZLower_sub_le`, `isBounded_bda_sequences`), Theorem 3 (`simple_bilevel_convergence`) |
| `Papers/arxiv_2102_07976/LowerLevelComplexity.lean` | Section 5.2: constants `bdaC0`–`bdaC3`, Lemma 4 (`lem_monotone`), Theorem 4 (`simple_bilevel_complexity`, `simple_bilevel_complexity_diam`) |
| `Papers/arxiv_2102_07976/BestResponseIft.lean` | Sections 2 & 6: `lowerSolPt`, `exists_compact_ball_bdaIter_univ`, Implicit Function Theorem BR Jacobian (`fderiv_lowerSolPt_eq`, `fderivWithin_lowerSolPt_eq`) and hypergradient (`gradient_optimisticVal_univ_eq`, `gradientWithin_optimisticVal_univ_eq`) |
| `Papers/arxiv_2102_07976/Stationarity.lean` | Section 6: Lemma 5 (`contractive_seq_tendsto_zero`), Proposition 1 (`prop1`, `prop1_within`), Stationarity Theorem (`thm_stationary`, `thm_stationary_within`), and `prop1_ambient_gradient_counterexample_at_boundary` |
| `Papers/arxiv_2102_07976/ApproximationQuality.lean` | Section 5.3: Theorem 5 (`thm_convergence`), Theorem 6 (`thm6`), end-to-end BDA global/local corollaries, and 2D non-vacuity witnesses (`bda_non_lls_joint_nonvacuity`, `bda_stationarity_joint_nonvacuity`) |
| `Papers/arxiv_2102_07976/Counterexamples.lean` | Sections 3, 7.1 & 7.3: conference scheme equivalence, `llGradIter`, Example 1 (`cex_no_subseq_tendsto_true_opt`), Remark 3 (`rem3_no_tendsto_true_opt`), Remark 4 (`rem4_vanishing_reg_limit_ne_true_opt`), One-Stage BDA finite-difference limit |
| `Papers/arxiv_2102_07976.lean` | Umbrella export module |
