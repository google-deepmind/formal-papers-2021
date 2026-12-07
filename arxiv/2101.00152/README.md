# Energy Stable Runge–Kutta Discontinuous Galerkin Schemes for Fourth Order Gradient Flows

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the continuous theory, spatial discontinuous Galerkin discretization,
invariant energy quadratization (IEQ) reformulations, $s$-stage LEQRK-DG schemes,
predictor-corrector LEQRK-DG-PC algorithms, and exact Swift–Hohenberg benchmark verifications from
Hailiang Liu and Peimeng Yin (`arXiv:2101.00152v1`).

## Source & Attribution

- **Title**: *Energy stable Runge-Kutta discontinuous Galerkin schemes for fourth order gradient flows*
- **Author(s)**: Hailiang Liu, Peimeng Yin
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2101.00152 (`arXiv:2101.00152v1`); arXiv math.NA (submitted 2020-12-31, announced 2021)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

- **Source version**: `arXiv:2101.00152v1` (submitted `2020-12-31`), compiled source file
  `LEQRK-DG-PC.tex` up to `\end{document}` at line 1417.
  Commented-out drafts, `\iffalse...\fi` blocks, and post-`\end{document}` lines are excluded.
- **Axiom profile**: Verified `sorry`-free under **standard Lean axioms**
  (`propext`, `Classical.choice`, `Quot.sound`).
- **Mathematical coverage**: Formalizes every compiled theorem, scheme, definition, remark,
  concrete Runge–Kutta tableau, and exact-solution benchmark verification across Sections 1–4,
  together with sharp statement repairs and intended-domain counterexamples recorded in
  `## Formalization Notes` below (notably, the unique-solvability clause of Theorem 3.1,
  Eq. `(3.10)`, is false for algebraically stable tableaus with a zero weight $b_i = 0$
  and is refuted unconditionally in
  `Papers.arxiv_2101_00152.not_forall_existsUnique_isLEQRKDGStep_of_isAlgebraicallyStable`,
  while both energy stability and the repaired unique solvability under $b_i > 0$ and all
  downstream Scheme 3.2 and benchmark results are proved in full).
- **Non-formalized empirical items and heuristic remarks**:
  - *Remark 3.1 projection scaling* (Eq. `(3.13)`): Remark 3.1 cites the standard $P^1$
    piecewise $L^2$-projection error estimate $\|U_0 - \Pi U_0\| \le C h |U_0|_{H^1(\Omega)}$
    (printed with an equality sign on line `604` / `610`; see `## Formalization Notes`) as
    numerical motivation for choosing $C_0$. Our formalization proves both the full
    $L^2$-projection error theory—via the convex Poincaré–Wirtinger inequality
    (`setIntegral_sub_average_sq_le_of_convex`), the piecewise $L^2$-projection upper bound
    $\|f - \Pi f\|_{L^2(\Omega)} \le 2^{d/2} h |f|_{H^1(\Omega)}$
    (`norm_sub_dgProj_le_diam_mul_h1Seminorm`, `norm_sub_dgProj_p1_le_diam_mul_h1Seminorm`,
    `norm_sub_dgProj_ieqInitAux_le`), and the counterexample
    `dgProj_sub_norm_ne_const_mul_h1Seminorm` refuting literal equality in Eq. `(3.13)`—and
    the exact pointwise gradient norm formula
    $\|\nabla U_0(x)\|^2 = \frac{1}{4} (H(u_0(x)))^2 \|\nabla u_0(x)\|^2$, the conforming-mesh
    $H^1$-seminorm identity (`setIntegral_norm_sq_gradient_ieqInitAux_eq_sum_mesh`), an
    intended-domain counterexample (`ieqInitAux_h1Seminorm_sq_ne_unscaled_mesh_sum`) showing that
    the display in `LEQRK-DG-PC.tex` line 608 omits the chain-rule factor `1/4` (see
    `## Formalization Notes`), and strict monotonicity of both pointwise $\|\nabla U_0(x)\|^2$ and
    $\int_\Omega \|\nabla U_0\|^2\,\mathrm{d}x$ in the shift constant $C_0$.
  - *Empirical tables and simulation figures* (Section 4, Tables 1–2 and Figures 1–3): Floating-point
    error measurements on $N \times N$ grids (Table 1, Table 2) and long-time
    roll/hexagon pattern simulations (Figure 1, Figure 2, Figure 3;
    note that the referenced `figure/*.eps` figure assets are not present in the staged source
    directory) are empirical computations and are not executed as floating-point runs in Lean.
    Instead, all mathematical statements in Section 4 are formalized and verified: the
    Swift–Hohenberg potential well analysis and sharp lower bound `-b`, parameter bounds showing
    $b < 1 < 10^3$, EOC rate definitions and recovery lemmas, exact $C^\infty$ periodic forced PDE
    solutions for Examples 4.1 and 4.2, and a nontrivial infinite-horizon multi-step discrete energy
    decay witness on a conforming 2D triangulation (`uniformTriMesh 2`) across all three benchmark
    Runge–Kutta tableaus (2-stage 4th-order Gauss–Legendre, 2-stage 2nd-order Qin–Zhang DIRK, and
    2-stage 3rd-order Crouzeix DIRK).

## Formalization Notes

The items below document statement discrepancies encountered between the compiled LaTeX source
`LEQRK-DG-PC.tex` (`arXiv:2101.00152v1`, dated `2020-12-31`,
lines `1–1417`) and the verified Lean 4 formalization, together with zero-`sorry` standard-Lean-axioms
counterexamples and sharp repairs.

1. **Theorem 3.1 unique solvability requires $b_i > 0$, not only $b_i \ge 0$ (Eq. `(3.10)`, `LEQRK-DG-PC.tex:451–456, 561–569`, `arXiv:2101.00152v1`):**
   - *Context*: Theorem 3.1 asserts that algebraic stability (Definition 3.1, Eqs. `(3.8)`–`(3.9)`, lines `441–449`: $\forall i, 0 \le b_i$ and $M_{ij} = b_i a_{ij} + b_j a_{ji} - b_i b_j$ positive semidefinite) yields both unconditional energy stability and unique solvability of Scheme 3.1 (Eqs. `(3.5)`–`(3.7)`) for every $\tau > 0$. Setting $u_h^n = U_h^n = 0$ in the dissipation bound produces $\sum_{i=1}^s b_i \|\xi_{ih}\|^2 = 0$, hence $b_i \xi_{ih} = 0$, which leaves $\xi_{ih}$ unconstrained whenever $b_i = 0$.
   - *Lean disproofs & witnesses*: `Papers.arxiv_2101_00152.zeroWeightAlgebraicallyStableTableau` ($A = \begin{bmatrix} 1/2 & 0 \\ 1 & -1 \end{bmatrix}$, $b = (1, 0)$, $c = (1/2, 0)$) is node-consistent (`zeroWeightAlgebraicallyStableTableau_isNodeConsistent`), second-order (`zeroWeightAlgebraicallyStableTableau_isOrderTwo`), symplectic ($M = 0$), and algebraically stable (`zeroWeightAlgebraicallyStableTableau_isAlgebraicallyStable`). On `uniformTriMesh 2` ($k = 1$, $a = 1$ Neumann, $\tau = 1$):
     - `Papers.arxiv_2101_00152.zeroWeightAlgebraicallyStableTableau_nonunique_homogeneous_step`: for $H_\star = 0$ and $(u_h^n, U_h^n) = (0, 0)$, Scheme 3.1 admits at least two distinct solutions.
     - `Papers.arxiv_2101_00152.zeroWeightAlgebraicallyStableTableau_no_step_at_wellPlus`: for Swift–Hohenberg ($\varepsilon = 0.025, g = 0, C_0 = 1000$) at $u_h^n = u_+$, $U_h^n = \sqrt{\Phi(u_+) + C_0}$, Scheme 3.1 admits no solution.
     - `Papers.arxiv_2101_00152.not_forall_existsUnique_isLEQRKDGStep_of_isAlgebraicallyStable`: universal refutation of Theorem 3.1's un-strengthened unique-solvability claim across consistent algebraically stable tableaus.
   - *Sharp repair*: Unconditional energy stability (`discreteEnergy_le_of_isLEQRKDGStep`, `discreteEnergy_le_of_isLEQRKDGStep_dgSubmodule`) holds under algebraic stability ($b_i \ge 0$, $M \succeq 0$) alone, while unique solvability (`existsUnique_isLEQRKDGStep`, `existsUnique_isLEQRKDGStep_dgSubmodule`) holds under the sharp additional condition `∀ i, 0 < T.weights i` (satisfied by all benchmark tableaus `qinZhangTableau`, `crouzeixTableau`, `gaussLegendreTwoTableau`, `backwardEulerTableau`, `implicitMidpointTableau`, so all downstream Scheme 3.2 and benchmark results are formalized in full with no omitted dependents).

2. **Remark 3.2 closed stage system carries cross-stage product $H(u_{ih}^{n,*}) H(u_{jh}^{n,*})$ (`LEQRK-DG-PC.tex:613–622`, line `617`, `arXiv:2101.00152v1`):**
   - *Context*: Substituting `(3.7b)` ($\tilde{U}_i = U_h^n + \tau \sum_{j=1}^s a_{ij} l_j$) and `(3.6c)` ($l_j = \frac{1}{2} H(u_{jh}^{n,*}) \xi_{jh}$) into `(3.6a)` produces $H(u_{ih}^{n,*}) H(u_{jh}^{n,*})\,\xi_{jh}$ inside $\sum_{j=1}^s a_{ij}$, whereas line `617` prints $H(u_{ih}^{n,*})^2\,\xi_{jh}$.
   - *Lean verification & counterexample*: `Papers.arxiv_2101_00152.isLEQRKDGStage_iff_closedLinearSystem` proves exact equivalence with the cross-stage formula (and `existsUnique_closedLinearSystem` proves unique solvability when $b_i > 0$); `closedLinearSystem_diag_of_stage_indep` proves equivalence with the printed diagonal-squared formula whenever $u_{ih}^{n,*}$ is stage-independent ($n = 0$ or $s = 1$); and `Papers.arxiv_2101_00152.gaussLegendreTwo_leqrkDGStep_not_diag_closedSystem` refutes the printed diagonal-squared equation for `gaussLegendreTwoTableau` ($a_{01} \ne 0$) on `uniformTriMesh 2` with `u_star = ![1, 0]`, `u_n = 1`, `U_nh = 0`.

3. **Section 4 IEQ shift threshold requires strict inequality $C_0 > b$ (`LEQRK-DG-PC.tex:916`, `arXiv:2101.00152v1`):**
   - *Context*: After proving $\Phi(u) \ge \min_{v=u_\pm} \Phi(v) = -b$ (`swiftHohenbergLowerBound_le`), line `916` writes `C_0 \ge b`, whereas `(3.1)` (line `322`) and Remark 3.1 (line `598`) require $\Phi(w) + C_0 > 0$ so the denominator in $H(w) = \Phi'(w)/\sqrt{\Phi(w)+C_0}$ is nonzero.
   - *Lean verification & repair*: `Papers.arxiv_2101_00152.swiftHohenberg_critical_shift_vanishes` shows $\Phi(u_+) + C_0 = 0$ at $C_0 = b$; `swiftHohenbergPotential_add_pos` proves $\Phi(w) + C_0 > 0$ for $C_0 > b$, and `swiftHohenberg_benchmark_params_bound` verifies $b < 1 < 10^3 = C_0$ across all benchmark tests.

4. **Remark 3.1 auxiliary $H^1$-seminorm display carries chain-rule factor $1/4$ (`LEQRK-DG-PC.tex:607–609`, line `608`, `arXiv:2101.00152v1`):**
   - *Context*: Differentiating $U_0 = \sqrt{\Phi(u_0) + C_0}$ yields $\nabla U_0 = \frac{1}{2} H(u_0) \nabla u_0$, so $\|\nabla U_0\|^2 = \frac{1}{4} H(u_0)^2 \|\nabla u_0\|^2$; line `608` omits the prefactor $\frac{1}{4}$.
   - *Lean verification & counterexample*: `norm_sq_gradient_ieqInitAux` and `setIntegral_norm_sq_gradient_ieqInitAux_eq_sum_mesh` prove the exact identities with factor $1/4$; `Papers.arxiv_2101_00152.ieqInitAux_h1Seminorm_sq_ne_unscaled_mesh_sum` refutes the unscaled equality on `uniformTriMesh 2` with $u_0(x, y) = x$. Shift monotonicity (`norm_sq_gradient_ieqInitAux_lt_of_lt`, `setIntegral_norm_sq_gradient_ieqInitAux_lt_of_lt`) is unaffected.

5. **Remark 3.1 piecewise $L^2$-projection error formula is an upper bound ($\le$), not an equality ($=$) (Eq. `(3.13)`, `LEQRK-DG-PC.tex:603–605`, `arXiv:2101.00152v1`):**
   - *Context*: Line `604` prints $\|U_0 - \Pi U_0\| = C h |U_0|_{H^1(\Omega)}$. Any affine function $f$ on $\Omega$ lies in $V_h$ for $k \ge 1$, giving $\|f - \Pi f\|_{L^2(\Omega)} = 0$ even with $|f|_{H^1(\Omega)} > 0$.
   - *Lean verification & counterexample*: `setIntegral_sub_average_sq_le_of_convex`, `norm_sub_dgProj_le_diam_mul_h1Seminorm`, `norm_sub_dgProj_p1_le_diam_mul_h1Seminorm`, and `norm_sub_dgProj_ieqInitAux_le` establish the repaired bound $\|f - \Pi f\|_{L^2(\Omega)} \le 2^{d/2} h |f|_{H^1(\Omega)}$; `Papers.arxiv_2101_00152.dgProj_sub_norm_ne_const_mul_h1Seminorm` refutes universal equality on `uniformTriMesh 2` ($k = 1$).

6. **Additional source notes:**
   - *Examples 4.1–4.2 forced quadrature nodes (`LEQRK-DG-PC.tex:934, 1014`)*: Both displays write $(f(\cdot, t^n + b_i \tau), \phi)$ using weights $b_i$ rather than stage abscissae $t^n + c_i \tau$; `Papers.arxiv_2101_00152.gaussLegendreTwo_weightNode_quadrature_order_two_only` proves that evaluating at $b_i$ violates third-order quadrature ($\sum_i b_i^3 = \frac{1}{4} \ne \frac{1}{3}$) despite `HasQuadratureOrder 4` at $c_i$.
   - *1D periodic pairing witness*: `Papers.arxiv_2101_00152.exists_isPeriodicBoundaryPairing_singleton_1d` constructs a concrete witness of `IsPeriodicBoundaryPairing` on `{refSimplex 1}`.

## Module Structure & Source Correspondence

| Module | Source sections & labels | Key formalizations |
| :--- | :--- | :--- |
| [ContinuousFlow.lean](Papers/arxiv_2101_00152/ContinuousFlow.lean) | §1 `(1.1)`–`(1.4)`, §2 `(2.1)`, §4 `(4.1)`–`(4.5)`, Examples 4.1–4.2 | `IsFourthOrderGradFlowSol`, `IsMixedGradFlowSol`, `hasDerivAt_continuousFreeEnergy_periodic`, `hasDerivAt_continuousFreeEnergy_neumann`, `swiftHohenbergLowerBound_le`, `swiftHohenberg_benchmark_params_bound`, `example41ExactSol_pde`, `example42ExactSol_pde` |
| [Tableaus.lean](Papers/arxiv_2101_00152/Tableaus.lean) | §3 Definition 3.1 (`(3.8)`–`(3.9)`), Remark 3.3 (`(3.14)`–`(3.16)`), Remark 3.4, §3.1–3.2 extrapolation | `isAlgebraicallyStable_iff_burrageButcher`, `qinZhangTableau`, `crouzeixTableau`, `gaussLegendreTwoTableau_isOrderFour`, `oneStage_ieq_tableaus_summary`, `prepareStageExtrapSucc`, `norm_sub_prepareStageExtrapSucc_le_pow` |
| [DGSpace.lean](Papers/arxiv_2101_00152/DGSpace.lean) | §2 broken polynomial space $V_h$ and projection $\Pi$ | `dgSubmodule`, `dgCellPolyEquiv`, `finrank_dgSubmodule`, `dgPolyEmbed`, `scalarFEToDG`, `dgProj` |
| [SpatialDG.lean](Papers/arxiv_2101_00152/SpatialDG.lean) | §2 interface operators and `(2.3)` | `dgBilinearForm`, `dgBilinearFormNeumann`, `dgBilinearForm_symm`, `dgInteriorForm_eq_sum_transversal`, `dgBilinearFormNeumann_eq_setIntegral_of_smooth`, `dgBilinearForm_periodic_eq_setIntegral_of_smooth` |
| [SemiDiscreteIEQ.lean](Papers/arxiv_2101_00152/SemiDiscreteIEQ.lean) | §2 `(2.2)`, `(2.4)`; §3 `(3.1)`–`(3.4)` | `dgDiscreteOp`, `hasDerivAt_semiDiscreteEnergy_dgSubmodule`, `ieqAuxFactor`, `modifiedEnergy`, `lpSmulTop`, `hasDerivAt_modifiedEnergy_of_linearizedSemiDiscrete`, `hasDerivAt_modifiedEnergy_of_ieqSemiDiscrete`, `exists_nonstationary_ieqSemiDiscreteSol_dgSubmodule` |
| [LEQRKScheme.lean](Papers/arxiv_2101_00152/LEQRKScheme.lean) | §3.1 Scheme 3.1 (`(3.5)`–`(3.7)`), Theorem 3.1 (`(3.10)`) | `LEQRKDGStageStep`, `IsLEQRKDGStep`, `modifiedEnergy_preProj_sub_discreteEnergy`, `discreteEnergy_le_of_isLEQRKDGStep_dgSubmodule`, `existsUnique_isLEQRKDGStep_dgSubmodule`, `leqrkDGStep` |
| [LEQRKSchemeRemarks.lean](Papers/arxiv_2101_00152/LEQRKSchemeRemarks.lean) | §3.1 Remarks 3.1, 3.2, 3.4, Source Notes 1–4 | `norm_sq_gradient_ieqInitAux`, `setIntegral_norm_sq_gradient_ieqInitAux_eq_sum_mesh`, `ieqInitAux_h1Seminorm_sq_ne_unscaled_mesh_sum`, `setIntegral_norm_sq_gradient_ieqInitAux_lt_of_lt`, `isLEQRKDGStage_iff_closedLinearSystem`, `isLEQRKDGStep_backwardEuler_iff`, `isLEQRKDGStep_implicitMidpoint_iff`, `zeroWeightAlgebraicallyStableTableau_nonunique_homogeneous_step`, `zeroWeightAlgebraicallyStableTableau_no_step_at_wellPlus`, `gaussLegendreTwo_leqrkDGStep_not_diag_closedSystem`, `swiftHohenberg_critical_shift_vanishes` |
| [PredictorCorrector.lean](Papers/arxiv_2101_00152/PredictorCorrector.lean) | §3.2 Scheme 3.2 (`(3.17)`–`(3.18)`), Remark 3.5 | `stageLInfDiffENorm`, `LEQRKDGPCPredictIter`, `IsLEQRKDGPCPredictSweep`, `existsUnique_isLEQRKDGPCPredictSweep`, `leqrkDGPCPredictLoop`, `IsLEQRKDGPCPredictResult`, `LEQRKDGPCStepIterate`, `IsLEQRKDGPCStep`, `existsUnique_isLEQRKDGPCStep`, `discreteEnergy_le_of_isLEQRKDGPCStep`, `isLEQRKDGPCStep_zero_iff`, `LEQRKDGPCHistory`, `leqrkDGPCEvolve`, `discreteEnergy_leqrkDGPCEvolve_antitone` |
| [ProjectionError.lean](Papers/arxiv_2101_00152/ProjectionError.lean) | §3.1 Remark 3.1 (`(3.13)`), Theorem 3.1, Remark 3.2, Examples 4.1–4.2, §2 periodic pairing | `setIntegral_sub_average_sq_le_of_convex`, `norm_sub_dgProj_le_diam_mul_h1Seminorm`, `norm_sub_dgProj_p1_le_diam_mul_h1Seminorm`, `norm_sub_dgProj_ieqInitAux_le`, `dgProj_sub_norm_ne_const_mul_h1Seminorm`, `not_forall_existsUnique_isLEQRKDGStep_of_isAlgebraicallyStable`, `existsUnique_closedLinearSystem`, `gaussLegendreTwo_weightNode_quadrature_order_two_only`, `exists_isPeriodicBoundaryPairing_singleton_1d` |
| [BenchmarkEvolution.lean](Papers/arxiv_2101_00152/BenchmarkEvolution.lean) | §1 `(1.1)`–`(1.4)`, §3.2 Scheme 3.2, §4 `(4.1)`–`(4.2)`, Example 4.3 | `continuousFlow_periodic_nonvacuity`, `continuousFlow_neumann_nonvacuity`, `continuousFlow_periodic_nonconst_nonvacuity`, `continuousFlow_neumann_nonconst_nonvacuity`, `swiftHohenberg_multiStep_nonvacuity_dgSubmodule` |

Top-level umbrella module: [Papers/arxiv_2101_00152.lean](Papers/arxiv_2101_00152/).

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2101_00152'
```
