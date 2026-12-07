# Formalization of `arXiv:2104.06675v2`: *FrankWolfe.jl: A high-performance and flexible toolbox for Frank-Wolfe algorithms and Conditional Gradients*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical definitions, Linear Minimization Oracles
(LMOs), algorithmic invariants, convergence guarantees, exact rational-arithmetic optimization
properties, and constrained convex application models from `arXiv:2104.06675v2`.

## Formalization Notes

The notes below record statement discrepancies identified while formalizing the compiled LaTeX
source of Mathieu Besançon, Alejandro Carderera, and Sebastian Pokutta, *"FrankWolfe.jl: A
high-performance and flexible toolbox for Frank-Wolfe algorithms and Conditional Gradients"*,
`arXiv:2104.06675v2` (2021-04-14, `main.tex`). Note that later arXiv
revisions (`v2`+) exist upstream; all line references below refer specifically to the formalized
`arXiv:2104.06675v2` source.

Every counterexample below is mechanized on genuine canonical carriers satisfying all standing
assumptions of the paper (compact convex feasible set $\mathcal{C}$ in a real Hilbert space and a
convex continuously differentiable — in fact $L$-smooth quadratic — objective $f$) in
[`Papers/arxiv_2104_06675/WitnessesAndErrata.lean`](Papers/arxiv_2104_06675/WitnessesAndErrata.lean).

---

### 1. Missing Upper Bound $\gamma_t \le 1$ in Algorithm 2.1

- **Source location (`arXiv:2104.06675v2`)**: Section 2, Algorithm 2.1 (`main.tex` lines
  130–143), together with the accompanying prose on lines 125–126 ("The new iterate is then
  computed as a convex combination of the current iterate and the linear minimizer $\mathbf{v}_t$
  ... the new iterate is feasible by the convexity of $\mathcal{C}$").
- **Note**: Line 136 of `main.tex` inside Algorithm 2.1 specifies only $\gamma_t > 0$ under
  `REQUIRE` while claiming `ENSURE` $\mathbf{x}_1, \dotsc \in \mathcal{C}$ under the update
  $\mathbf{x}_{t+1} \leftarrow \mathbf{x}_t + \gamma_t (\mathbf{v}_t - \mathbf{x}_t)$. For
  $\gamma_t > 1$, $\mathbf{x}_t + \gamma_t (\mathbf{v}_t - \mathbf{x}_t) = (1 - \gamma_t)\mathbf{x}_t + \gamma_t \mathbf{v}_t$
  is an affine combination with negative weight $1 - \gamma_t < 0$ rather than a convex combination,
  and can leave the compact convex feasible set $\mathcal{C}$ after one iteration.
- **Lean counterexample**: `Papers.arxiv_2104_06675.erratum1_unbounded_stepsize_leaves_feasible_set` in
  `WitnessesAndErrata.lean` ($\mathcal{C} = [0, 1] \subseteq \mathbb{R}$, $f(x) = (x + 1)^2$,
  $x_0 = 1 \in \mathcal{C}$, unique LMO atom $v_0 = 0 \in \mathcal{C}$, and $\gamma_t = 2 > 0$,
  giving $x_1 = -1 \notin [0, 1]$).
- **Formalized statement**: `Papers.arxiv_2104_06675.IsVanillaFWSeq.mem_of_mem_Icc` and
  `Papers.arxiv_2104_06675.IsVanillaFWSeq.mem_convexHull_init_insert_image` in `Basic.lean` impose
  the sharp convex-combination bound $\gamma_t \in [0, 1]$.

---

### 2. Subscript Omission $f(\mathbf{x})$ vs. $f(\mathbf{x}_t)$ in the Dual Gap Display

- **Source location (`arXiv:2104.06675v2`)**: Section 2, unnumbered display on `main.tex` lines
  166–168:
  $$f(\mathbf{x}) - f(\mathbf{x}^*) \le \langle \nabla f(\mathbf{x}_t), \mathbf{x}_t - \mathbf{x}^* \rangle \le \max_{\mathbf{v} \in \mathcal{C}} \langle \nabla f(\mathbf{x}_t), \mathbf{x}_t - \mathbf{v} \rangle = \langle \nabla f(\mathbf{x}_t), \mathbf{x}_t - \mathbf{v}_t \rangle.$$
- **Note**: The left-hand side writes $f(\mathbf{x}) - f(\mathbf{x}^*)$ with an
  unindexed point $\mathbf{x} \in \mathcal{C}$, whereas the supporting-hyperplane inequality for
  convex $f$ at $\mathbf{x}_t$ bounds $f(\mathbf{x}_t) - f(\mathbf{x}^*)$, not $f(\mathbf{x}) - f(\mathbf{x}^*)$
  for arbitrary $\mathbf{x} \in \mathcal{C}$.
- **Lean counterexample**: `Papers.arxiv_2104_06675.erratum2_dualGap_arbitrary_point_counterexample` in
  `WitnessesAndErrata.lean` ($\mathcal{C} = [0, 1] \subseteq \mathbb{R}$, $f(x) = x^2$,
  $x^* = x_t = v_t = 0$, and $x = 1 \in \mathcal{C}$, where $f(x) - f(x^*) = 1 > 0 = \langle \nabla f(x_t), x_t - v_t \rangle$).
- **Formalized statement**: `Papers.arxiv_2104_06675.sub_le_dualGap` and
  `Papers.arxiv_2104_06675.sub_le_dualGap_of_hasGradientAt` in `Basic.lean` prove the sharp chain
  $f(\mathbf{x}_t) - f(\mathbf{x}^*) \le \langle \nabla f(\mathbf{x}_t), \mathbf{x}_t - \mathbf{x}^* \rangle \le \langle \nabla f(\mathbf{x}_t), \mathbf{x}_t - \mathbf{v}_t \rangle$.

---

### 3. Unclamped Step and Denominator Factor of $2$ in `rationalshortstep`

- **Source location (`arXiv:2104.06675v2`)**: Section 4.3 (*Exact optimization with rational
  arithmetic*), `main.tex` lines 489–492:
  > "Another possible step-size rule is `rationalshortstep` which computes the step size by
  > minimizing the smoothness inequality as
  > $\gamma_t = \frac{\langle \nabla f(\mathbf{x}_t), \mathbf{x}_t - \mathbf{v}_t \rangle}{2 L \|\mathbf{x}_t - \mathbf{v}_t\|^2}$."
- **Note**: Two related issues occur in this formula for an $L$-smooth objective
  satisfying $f(\mathbf{y}) \le f(\mathbf{x}) + \langle \nabla f(\mathbf{x}), \mathbf{y} - \mathbf{x} \rangle + \frac{L}{2}\|\mathbf{y} - \mathbf{x}\|^2$:
  1. **Missing clamping to $[0, 1]$**: Without $\min(1, \cdot)$, the ratio can exceed $1$ even when
     $L$ is an exact (or valid upper-bound) gradient Lipschitz constant, causing the iterate
     $\mathbf{x}_t + \gamma_t (\mathbf{v}_t - \mathbf{x}_t)$ to leave $\mathcal{C}$.
  2. **Extra factor of $2$ in the denominator**: Along $\mathbf{x}_t + \gamma (\mathbf{v}_t - \mathbf{x}_t)$,
     the $L$-smoothness quadratic upper bound is
     $Q(\gamma) = f(\mathbf{x}_t) - \gamma \langle \nabla f(\mathbf{x}_t), \mathbf{x}_t - \mathbf{v}_t \rangle + \frac{L}{2}\gamma^2 \|\mathbf{x}_t - \mathbf{v}_t\|^2$,
     whose unconstrained minimizer is $\frac{\langle \nabla f(\mathbf{x}_t), \mathbf{x}_t - \mathbf{v}_t \rangle}{L \|\mathbf{x}_t - \mathbf{v}_t\|^2}$
     (and constrained minimizer on $[0, 1]$ is $\min\!\left(1, \frac{\langle \nabla f(\mathbf{x}_t), \mathbf{x}_t - \mathbf{v}_t \rangle}{L \|\mathbf{x}_t - \mathbf{v}_t\|^2}\right)$),
     without the factor of $2$ in $2 L \|\mathbf{x}_t - \mathbf{v}_t\|^2$.
- **Lean counterexamples**:
  - `Papers.arxiv_2104_06675.erratum3a_rationalShortstepRaw_leaves_feasible_set` in `WitnessesAndErrata.lean`:
    on $\mathcal{C} = [3/4, 1] \subseteq \mathbb{R}$ with $f(x) = \frac{1}{2}x^2$ ($g(x) = x$,
    sharp $L = 1$), $x_0 = 1$, and LMO atom $v_0 = 3/4$, the formula gives $\gamma_0 = 2$ and
    $x_1 = 1/2 \notin \mathcal{C}$.
  - `Papers.arxiv_2104_06675.erratum3b_rationalShortstepRaw_not_min_smooth_quad` in `WitnessesAndErrata.lean`:
    on $\mathcal{C} = [0, 1] \subseteq \mathbb{R}$ with $f(x) = \frac{1}{2}x^2$ ($g(x) = x$,
    sharp $L = 1$), $x_0 = 1/2$, and LMO atom $v_0 = 0$, the formula gives $\gamma_{\mathrm{raw}} = 1/2 \in [0, 1]$,
    which fails to minimize $Q$ on $[0, 1]$ since $Q(1) = 0 < 1/32 = Q(1/2)$.
- **Amended statements**: `RationalArithmetic.lean` formalizes both the clamped paper formula
  `Papers.arxiv_2104_06675.rationalShortstepHalfClamped` ($\min(1, \frac{\langle g, x - v \rangle}{2 L \|x - v\|^2})$)
  and the exact smoothness-minimizing short-step `Papers.arxiv_2104_06675.rationalShortstepSharp`
  ($\min(1, \frac{\langle g, x - v \rangle}{L \|x - v\|^2})$), proving rational-arithmetic
  compatibility (`rationalShortstepHalfClamped_cast_eq`, `rationalShortstepSharp_cast_eq`),
  exact quadratic minimization (`isMinOn_smooth_quad_rationalShortstepSharp`), and one-step primal
  descent (`apply_le_of_rationalShortstepSharp`, `apply_le_of_rationalShortstepHalfClamped`).

---

### 4. Implicit Non-Degeneracy Preconditions and $\ell_p$ Duality Pairing

- **Source location (`arXiv:2104.06675v2`)**: Section 3.1 (`main.tex` lines 296–308), Section 4.1
  (`main.tex` line 381), and Section 4.2 (`main.tex` lines 418–421).
- **Note**: To avoid degenerate zero-dimensional or zero-radius edge cases in Lean 4,
  extreme-point, $1$-sparse, and rank-$1$ LMO characterizations (`PolytopeLMO.lean`,
  `NuclearNormLMO.lean`) take the standard non-degeneracy preconditions implicit in the text:
  nonempty finite dimensions (`[NeZero d]`, `[NeZero m]`, `[NeZero n]`) and strictly positive
  radii (`0 < r`, `0 < τ`, matching $\tau > 0$ on `main.tex` line 421). Additionally, because
  $\ell_p$ spaces (`PiLp p (fun _ : Fin d ↦ ℝ)`) for $p \ne 2$ are normed spaces without an inner
  product structure, linear minimization over `lpBall` (`1 < p < \infty` and $p = \infty$ in
  `lpBallLMO_isMin`, `linfBallLMO_isMin`) uses the canonical coordinate-sum dual pairing
  $\sum_{i=1}^d c_i x_i$.

## Source & Attribution

- **Title**: *FrankWolfe.jl: A high-performance and flexible toolbox for Frank-Wolfe algorithms and
  Conditional Gradients*
- **Authors**: Mathieu Besançon (Zuse Institute Berlin), Alejandro Carderera (Georgia Institute of
  Technology & Zuse Institute Berlin), and Sebastian Pokutta (Technische Universität Berlin & Zuse
  Institute Berlin)
- **Copyright**: Copyright © 2021 Mathieu Besançon, Alejandro Carderera, and Sebastian Pokutta
  (retained under the Creative Commons Attribution 4.0 International license)
- **Source**: https://arxiv.org/abs/2104.06675 — formalized version: `arXiv:2104.06675v2`
  (submitted 2021-04-14; note that later revisions `v2`+ exist on arXiv, while the formalized
  source in `main.tex` corresponds to `v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  https://creativecommons.org/licenses/by/4.0/ (full legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original work is licensed "as-is" without warranties or
  conditions of any kind, as set forth in Section 5 (*Disclaimer of Warranties and Limitation of
  Liability*) of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_2104_06675/`,
  `README.md` (including `## Formalization Notes`), and `formalization.yaml` constitute an
  AI-generated mathematical formalization adapted from the `arXiv:2104.06675v2` preprint.
  Mathematical definitions, oracle specifications, invariants, and application formulations have
  been translated into Lean 4 and accompanied by machine-checked proofs and statement-discrepancy
  analyses. No endorsement by, or affiliation with, the original authors or copyright holders is
  implied.

---

## Scope

Every declaration under `Papers/arxiv_2104_06675/` is proved in **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms and no open conjecture
hypotheses. All declarations reside in `namespace Papers.arxiv_2104_06675`.

### Formalized Mathematical Content

- **Sections 1 & 2 — Constrained Convex Optimization, LMO, Vanilla Frank–Wolfe, and Dual Gap
  ([`Basic.lean`](Papers/arxiv_2104_06675/Basic.lean))**:
  - Hilbert-space constrained convex minimization $\min_{\mathbf{x} \in \mathcal{C}} f(\mathbf{x})$
    over compact convex $\mathcal{C} \subseteq \mathcal{X}$, global minimum attainment, and
    vanishing dual gap (`exists_isMinOn_and_dualGap_zero_of_isCompact`).
  - Linear Minimization Oracle (`IsLinearMin`, Equation (1)), equivalence with
    maximizing alignment against $-\nabla f(\mathbf{x}_t)$ (`isLinearMin_iff_isMaxOn_neg_inner`),
    exposed-face structure (`isExposed_setOf_isLinearMin`), and Krein–Milman existence of
    extreme-point LMO minimizers (`exists_mem_extremePoints_isLinearMin_of_isCompact`).
  - Standard Frank–Wolfe trajectory (`IsVanillaFWSeq`, Algorithm 2.1), feasibility
    invariance for $\gamma_t \in [0, 1]$ (`IsVanillaFWSeq.mem_of_mem_Icc`), convex-hull atom
    sparsity (`IsVanillaFWSeq.mem_convexHull_init_insert_image`), and existence of extreme-point
    trajectories (`exists_isVanillaFWSeq_of_isCompact`).
  - Frank–Wolfe / dual gap $\langle g(\mathbf{x}_t), \mathbf{x}_t - \mathbf{v}_t \rangle$
    (`dualGap`), bridge to `TauCeti.frankWolfeGap` (`dualGap_eq_frankWolfeGap`), primal-gap upper
    bound (`sub_le_dualGap`, `sub_le_dualGap_of_hasGradientAt`), zero-gap optimality equivalence
    (`dualGap_eq_zero_iff_isMinOn`), and $\mathcal{O}(1/t)$ primal / $\mathcal{O}(1/K)$ minimum
    dual-gap convergence bounds (`sub_le_of_isVanillaFWSeq_agnostic`,
    `exists_dualGap_le_of_isVanillaFWSeq_agnostic`).
- **Sections 3.1, 4.1, 4.3, 4.4, and 4.5 — Polytope and Norm-Ball LMOs
  ([`PolytopeLMO.lean`](Papers/arxiv_2104_06675/PolytopeLMO.lean))**:
  - Closed-form Hölder-dual LMOs for finite-dimensional $\ell_p$-norm balls (`1 < p < \infty`,
    `lpBallLMO_isMin`) and the $\ell_\infty$-ball (`linfBallLMO_isMin`).
  - Exact extreme points of the $\ell_1$-norm ball (`extremePoints_l1Ball_eq`) and closed-form
    $1$-sparse LMO (`l1BallLMO`, `isLinearMin_l1BallLMO`, `card_support_l1BallLMO_eq_one`).
  - Scaled probability simplex (`scaledSimplex`, bridged to `Optimization.stdSimplex`), vertex
    characterization (`extremePoints_scaledSimplex_eq`), and closed-form LMO (`simplexLMO`,
    `isLinearMin_simplexLMO`).
  - $K$-sparse polytope (`kSparsePolytope`), convex-hull characterization via $K$-sparse
    $\{\pm\tau, 0\}$ vectors (`kSparsePolytope_eq_convexHull`), and closed-form top-$K$ LMO
    (`kSparseLMO`, `isLinearMin_kSparseLMO`, `card_support_kSparseLMO_le`).
  - Birkhoff polytope (`doublyStochastic ℝ (Fin n)`), compactness under the Frobenius norm, exact
    $n$-nonzero-entry sparsity of permutation matrices (`card_support_permMatrix`), and equivalence
    of the Birkhoff LMO with minimum-weight permutation assignment
    (`isLinearMin_doublyStochastic_permMatrix_iff`, `exists_perm_isLinearMin_doublyStochastic`).
- **Sections 2, 3.1, and 4.2 — Matrix Nuclear-Norm Ball and Top-Singular-Vector LMO
  ([`NuclearNormLMO.lean`](Papers/arxiv_2104_06675/NuclearNormLMO.lean))**:
  - Convexity and compactness of `nuclearNormBall m n τ`, and exact extreme-point characterization
    as scaled unit rank-one outer products $\tau \mathbf{u} \mathbf{v}^\top$
    (`extremePoints_nuclearNormBall_eq`).
  - Closed-form top singular vector LMO `nuclearNormLMO` built from `Matrix.canonicalThinSVD`,
    attaining $-\tau \|D\|_2$ (`frobenius_inner_nuclearNormLMO`, `isLinearMin_nuclearNormLMO`,
    `rank_nuclearNormLMO_eq_one`, `nuclearNormLMO_mem_extremePoints`).
  - Low-rank iterate sparsity `(x t).rank ≤ (x 0).rank + t` and `(x t).rank ≤ t` from `0`
    (`rank_iterate_le_of_step_rank_le_one`, `IsVanillaFWSeq.rank_le_of_nuclearNormBall`).
- **Section 4.3 — Exact Optimization with Rational Arithmetic
  ([`RationalArithmetic.lean`](Papers/arxiv_2104_06675/RationalArithmetic.lean))**:
  - Canonical embedding `ratToEuclidean : (Fin n → ℚ) →ₗ[ℚ] EuclideanSpace ℝ (Fin n)` preserving
    inner products and squared Euclidean norms over $\mathbb{Q}$.
  - Rational probability simplex (`ratSimplex`), uniform initializer `uniformRatSimplex` (including
    $n = 100$), and exact rational LMO `ratSimplexLMO` for arbitrary real gradient directions.
  - Agnostic stepsize `ratAgnosticStepSize t = 2 / (t + 2)`: rationality preservation across all
    iterates even under irrational gradients (`isVanillaFWSeq_ratAgnostic`,
    `sub_le_ratAgnostic_scaledSimplex`).
  - Clamped `rationalshortstep` rules (`rationalShortstepHalfClamped` and
    `rationalShortstepSharp`), exact rational computability (`rationalShortstepHalfClamped_cast_eq`,
    `rationalShortstepSharp_cast_eq`), minimization of the $L$-smoothness quadratic model on
    $[0, 1]$ (`isMinOn_smooth_quad_rationalShortstepSharp`), and one-step descent bounds.
- **Sections 4.1 & 4.2 — Polynomial Regression and Matrix Completion
  ([`Applications.lean`](Papers/arxiv_2104_06675/Applications.lean))**:
  - Multivariate monomial exponent set (`monomialExponents n d`) with exact cardinality
    $\binom{n+d}{d}$ (`card_monomialExponents_eq`, and $\binom{15+4}{4} = 3876$ in
    `card_monomialExponents_fifteen_four`), polynomial feature matrix `polyDesignMatrix`,
    $\ell_1$-constrained least-squares objective (`polyRegObj`, Equation (2)), exact gradient,
    $2\|A\|_2^2$-smoothness, minimum attainment, and sparse FW convergence
    (`sub_le_and_card_support_le_polyRegIterates`).
  - Observed-entry least-squares matrix completion (`matrixCompObj`, Equation (3)), Frobenius
    gradient, $2$-smoothness, minimum attainment on `nuclearNormBall m n τ`, and rank-bounded FW
    convergence (`sub_le_and_rank_le_matrixCompIterates`).
- **Intended-Domain Witnesses and Statement Discrepancies
  ([`WitnessesAndErrata.lean`](Papers/arxiv_2104_06675/WitnessesAndErrata.lean), `## Formalization Notes`)**:
  - Concrete non-degenerate witnesses (`polyReg_fin3_intended_witness`,
    `matrixComp_fin2_intended_witness`, `birkhoff_fin2_swap_witness`,
    `ratAgnostic_dim100_irrational_grad_witness`) and compiling counterexamples for the three
    statement discrepancies documented in `## Formalization Notes`.

### Outside Formalization Scope

- **Qualitative variant survey (Section 2.1 and Table 1)**: Away-Step FW,
  Lazified FW, Blended Conditional Gradients, and Stochastic FW are discussed qualitatively by
  citing external papers without mathematical definitions, pseudocode, or theorem statements in
  `main.tex`.
- **Software architecture, empirical benchmarks, and external Julia scripts (Sections 3, 3.2,
  4.1–4.5, Appendix A)**: Julia multiple dispatch, in-place buffer allocation timings, `JuMP.jl` /
  `MathOptInterface.jl` / `GLPK` / `ARPACK` bindings, Movielens and synthetic wall-clock runtime
  plots, and external `examples/*.jl` scripts referenced via `\jlinputlisting` (which are not
  included in the `arXiv:2104.06675v2` TeX archive).

---

## Section-to-Module Mapping

| Paper Section (`arXiv:2104.06675v2`) | Module | Key Declarations |
|:--- |:--- |:--- |
| Sec. 1 (Problem setup) | [`Basic.lean`](Papers/arxiv_2104_06675/Basic.lean) | `exists_isMinOn_and_dualGap_zero_of_isCompact` |
| Sec. 2 (Equation (1), Algorithm 2.1, dual gap) | [`Basic.lean`](Papers/arxiv_2104_06675/Basic.lean) | `IsLinearMin`, `exists_mem_extremePoints_isLinearMin_of_isCompact`, `IsVanillaFWSeq`, `dualGap`, `sub_le_dualGap`, `dualGap_eq_zero_iff_isMinOn`, `sub_le_of_isVanillaFWSeq_agnostic` |
| Sec. 3.1 ($\ell_p$, $\ell_1$, $K$-sparse, Birkhoff LMOs) | [`PolytopeLMO.lean`](Papers/arxiv_2104_06675/PolytopeLMO.lean) | `lpBallLMO_isMin`, `linfBallLMO_isMin`, `extremePoints_l1Ball_eq`, `isLinearMin_l1BallLMO`, `isLinearMin_kSparseLMO`, `kSparsePolytope_eq_convexHull`, `isLinearMin_doublyStochastic_permMatrix_iff` |
| Sec. 3.1 & Sec. 4.2 (Nuclear-norm ball & top-SVD LMO) | [`NuclearNormLMO.lean`](Papers/arxiv_2104_06675/NuclearNormLMO.lean) | `extremePoints_nuclearNormBall_eq`, `nuclearNormLMO`, `isLinearMin_nuclearNormLMO`, `IsVanillaFWSeq.rank_le_of_nuclearNormBall` |
| Sec. 4.1 (Equation (2)) | [`Applications.lean`](Papers/arxiv_2104_06675/Applications.lean) | `card_monomialExponents_eq`, `card_monomialExponents_fifteen_four`, `polyRegObj`, `hasLipschitzGrad_polyRegObj`, `sub_le_and_card_support_le_polyRegIterates` |
| Sec. 4.2 (Equation (3)) | [`Applications.lean`](Papers/arxiv_2104_06675/Applications.lean) | `matrixCompObj`, `hasLipschitzGrad_matrixCompObj`, `sub_le_and_rank_le_matrixCompIterates` |
| Sec. 4.3 (`agnostic`, `rationalshortstep`) | [`RationalArithmetic.lean`](Papers/arxiv_2104_06675/RationalArithmetic.lean) | `ratToEuclidean`, `uniformRatSimplex_mem`, `isVanillaFWSeq_ratAgnostic`, `sub_le_ratAgnostic_scaledSimplex`, `rationalShortstepHalfClamped_cast_eq`, `rationalShortstepSharp_cast_eq`, `isMinOn_smooth_quad_rationalShortstepSharp` |
| Sec. 4.4–4.5 (Scaled simplex & Birkhoff LMO) | [`PolytopeLMO.lean`](Papers/arxiv_2104_06675/PolytopeLMO.lean) | `scaledSimplex`, `extremePoints_scaledSimplex_eq`, `isLinearMin_simplexLMO`, `card_support_permMatrix`, `exists_perm_isLinearMin_doublyStochastic` |
| Witnesses & Discrepancies | [`WitnessesAndErrata.lean`](Papers/arxiv_2104_06675/WitnessesAndErrata.lean) | `polyReg_fin3_intended_witness`, `matrixComp_fin2_intended_witness`, `ratAgnostic_dim100_irrational_grad_witness`, `erratum1_*`, `erratum2_*`, `erratum3a_*`, `erratum3b_*` |
