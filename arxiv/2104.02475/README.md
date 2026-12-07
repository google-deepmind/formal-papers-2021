# Solving Large Scale Quadratic Constrained Basis Pursuit (`arXiv:2104.02475v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Solving Large Scale Quadratic Constrained Basis Pursuit*
- **Author(s)**: Jirong Yi
- **Copyright**: Copyright © 2021 Jirong Yi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.02475 (`arXiv:2104.02475`, version `arXiv:2104.02475v1`); arXiv `math.OC` (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and accompanying [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers the mathematical definitions, convex-duality derivations, optimality conditions, graph-projection elimination formulas, Cholesky linear-system reductions, and scaled-dual ADMM algorithm in Sections 1 and 2 of `arXiv:2104.02475v1`:

$$\min_{x \in \mathbb{R}^d} \|x\|_1 \quad \text{subject to} \quad \|y - A x\|_2 \le \eta,$$

where $A \in \mathbb{R}^{m \times d}$, $y \in \mathbb{R}^m$, and $\eta \ge 0$. All declarations live inside `namespace Papers.arxiv_2104_02475` and are proved with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Section 3 of `arXiv:2104.02475v1` presents empirical MATLAB/CVX numerical timing benchmarks on synthetic instances and contains no formal mathematical theorems; those empirical timing plots are outside the scope of this formalization. Four minor typographical and sign discrepancies identified in the source LaTeX during formalization are documented with explicit Lean counterexamples and repaired statements in [Formalization Notes](#formalization-notes).

## Module Map

- **[`Papers/arxiv_2104_02475.lean`](Papers/arxiv_2104_02475/)**: Root umbrella module re-exporting all six submodules.
- **[`Papers/arxiv_2104_02475/Duality.lean`](Papers/arxiv_2104_02475/Duality.lean)**: Primal QCBP problem (`qcbpFeasible`, `qcbpL1Obj`, `qcbpBallIndicator`, `IsQCBPOptimal`, `qcbpPrimalVal`), graph-splitting equivalence (`isQCBPOptimal_iff_isMinOn_graph`), Fenchel conjugates and subdifferentials (`fenchelConjugate_qcbpL1Obj`, `mem_subdifferential_qcbpL1Obj_iff`, `fenchelConjugate_qcbpBallIndicator`, `mem_subdifferential_qcbpBallIndicator_iff`), Lagrangian dual (`iInf_lagrangian_eq_qcbpLagrangianDual`), and Fenchel–Rockafellar dual equivalence (`qcbpDualVal_eq_fenchelDualVal`).
- **[`Papers/arxiv_2104_02475/Optimality.lean`](Papers/arxiv_2104_02475/Optimality.lean)**: Slater constraint qualification (`HasSlaterCondition`), strong duality (`qcbpPrimalVal_eq_qcbpDualVal_of_slater`), primal and dual solution existence (`exists_isQCBPOptimal_of_nonempty`, `exists_qcbpDualOptimal_of_slater`, `exists_qcbpPrimalDualOptimal_of_slater`), primal/dual residuals and duality gap (`qcbpPrimalResidual`, `qcbpDualResidual`, `qcbpDualityGap`), and KKT stopping-criterion equivalence (`kkt_stopping_criterion_iff`, `isQCBPOptimal_dualOptimal_iff_stopping_of_slater`, `exists_kkt_stopping_witness_fin`).
- **[`Papers/arxiv_2104_02475/GraphProjection.lean`](Papers/arxiv_2104_02475/GraphProjection.lean)**: Orthogonal projection onto the graph subspace $\{(x, z) \in \mathbb{R}^d \times \mathbb{R}^m : A x = z\}$ (`qcbpGraphSubmodule`, `qcbpGraphProj`), variational characterization (`qcbpGraphProj_eq_iff_isMinOn`), KKT linear system (`IsGraphProjKKT`, `toLp_eq_qcbpGraphProj_iff_kktEqs`), and block-matrix nonsingularity (`qcbpBlockMatrix_mulVec_bijective`).
- **[`Papers/arxiv_2104_02475/CholeskySolve.lean`](Papers/arxiv_2104_02475/CholeskySolve.lean)**: Positive definiteness of $I + A A^\top$ and $I + A^\top A$ (`gramMatRow_posDef`, `gramMatCol_posDef`), exact equivalence of the underdetermined ($m < d$, `elimForm1`) and overdetermined ($m \ge d$, `elimForm2`) elimination formulas with `qcbpGraphProj` (`toLp_elimForm1_eq_qcbpGraphProj`, `toLp_elimForm2_eq_qcbpGraphProj`, `elimForm2_eq_elimForm1`), Cholesky factorization $I + A A^\top = L L^\top$ (`gramRowCholesky`, `gramRowCholesky_mul_transpose`, `gramRowCholesky_backward_solve`), and strict storage/operation count bounds for $m < d$ (`elimForm1_space_lt`, `elimForm1_cost_lt`).
- **[`Papers/arxiv_2104_02475/ADMM.lean`](Papers/arxiv_2104_02475/ADMM.lean)**: Variable-splitting QCBP (`isQCBPOptimal_iff_isMinOn_admmSplit`), augmented Lagrangian (`qcbpAugLagrangian`, `qcbpAugLagrangian_eq_admmAugLagrangian`), scaled dual variables (`qcbpScaledDual`, `scaledDualUpdate_eq_inv_smul_admmDualUpdate`), closed-form soft-thresholding and Euclidean-ball proximal operators (`isMinOn_l1_prox_iff_eq_softThreshold`, `qcbpBallProj`, `isMinOn_ballIndicator_prox_iff_eq_qcbpBallProj`), and ADMM subproblem optimality (`isAdmmXMin_qcbp_iff`, `isAdmmZMin_qcbp_iff_eq_elimForm1`).
- **[`Papers/arxiv_2104_02475/Algorithm.lean`](Papers/arxiv_2104_02475/Algorithm.lean)**: Scaled-dual ADMM state (`QCBPAdmmState`), single-step iteration (`qcbpAdmmStep`), residual/duality-gap stopping test (`qcbpAdmmStopCheck`, `runQCBPAdmm`), fixed-point and zero-tolerance KKT optimality (`isQCBPOptimal_dualOptimal_of_qcbpAdmmStep_eq`, `isQCBPOptimal_dualOptimal_of_runQCBPAdmm_eq_some`), and finite-dimensional fixed-point convergence witness (`exists_runQCBPAdmm_converges_fin`).

## Formalization Notes

This section records mathematical and notational discrepancies identified in the source preprint (`arXiv:2104.02475v1`) during formalization, together with verified Lean 4 counterexamples and repaired formulations.

### 1. Fenchel Conjugate of the Ball Indicator (Equation (1.5), Section 1)

- **Source statement**: For $f(z) = I_{\{u \in \mathbb{R}^m : \|u - y\|_2 \le \eta\}}(z)$, Equation (1.5) states
  $$f^*(v) = y + \frac{\eta}{\|v\|_2} v,$$
  which is a vector in $\mathbb{R}^m$ rather than a real scalar, and divides by $\|v\|_2$ without accounting for $v = 0$.
- **Mathematical repair**: By the Cauchy–Schwarz inequality, the Fenchel conjugate $f^*(v) = \sup_{\|z - y\|_2 \le \eta} \langle v, z \rangle$ is the scalar support function
  $$f^*(v) = \langle y, v \rangle + \eta \|v\|_2 \in \mathbb{R},$$
  which reduces to $0$ at $v = 0$.
- **Lean verification**: Formalized as `Papers.arxiv_2104_02475.fenchelConjugate_qcbpBallIndicator` in [`Papers/arxiv_2104_02475/Duality.lean`](Papers/arxiv_2104_02475/Duality.lean), with the vector-versus-scalar counterexample proved in `Papers.arxiv_2104_02475.erratum_fzConjugate_counterexample`.

### 2. Proximal Operator of the Ball Indicator (Equation (2.12), Section 2)

- **Source statement**: For $f(z) = I_{\{u \in \mathbb{R}^m : \|u - y\|_2 \le \eta\}}(z)$ and $\rho > 0$, Equation (2.12) writes unconditionally
  $$\mathrm{prox}_{\frac{1}{\rho} f}(v) = y + \frac{\eta}{\|v - y\|_2}(v - y).$$
  When $\|v - y\|_2 < \eta$ (or $\|v - y\|_2 = 0 < \eta$), $v$ already lies in the closed ball $\{u : \|u - y\|_2 \le \eta\}$, so the true nearest-point projection is $v$ itself; the printed formula instead projects strictly onto the boundary sphere (or divides by zero when $v = y$).
- **Mathematical repair**: The Euclidean projection onto $\overline{B}(y, \eta)$ is piecewise:
  $$\mathrm{prox}_{\frac{1}{\rho} f}(v) = \begin{cases} v, & \|v - y\|_2 \le \eta, \\ y + \frac{\eta}{\|v - y\|_2}(v - y), & \|v - y\|_2 > \eta. \end{cases}$$
- **Lean verification**: Formalized via `Papers.arxiv_2104_02475.qcbpBallProj` and `Papers.arxiv_2104_02475.isMinOn_ballIndicator_prox_iff_eq_qcbpBallProj` in [`Papers/arxiv_2104_02475/ADMM.lean`](Papers/arxiv_2104_02475/ADMM.lean), with an explicit interior counterexample ($m = 1$, $y = 0$, $\eta = 2$, $v = 1$) proved in `Papers.arxiv_2104_02475.erratum_proxBallIndicator_counterexample`.

### 3. Scaled-Dual ADMM Update Index and Scaling Factor (Equation (2.16); Algorithm 1, steps 6–7)

- **Source statement**: After introducing scaled dual variables $\tilde{x}^k := v_x^k / \rho$, $\tilde{z}^k := v_z^k / \rho$ (Equation (2.9)) and $\tilde{X} := V / \rho$ (Equation (2.15)), Equation (2.16) writes
  $$\tilde{X}^{k+1} = \tilde{X}^k + (X^{k+1} - {X'}^k),$$
  using the previous iterate ${X'}^k$ instead of the newly computed ${X'}^{k+1}$, while Algorithm 1 writes ${X'}^k = \Pi(\dots)$ on the left-hand side of step 6 and
  $$\tilde{X}^{k+1} = \tilde{X}^k + \frac{1}{\rho}(X^{k+1} - {X'}^k)$$
  in step 7, retaining both ${X'}^k$ and an extraneous $1/\rho$ factor on the already-scaled dual variable. (Minor typographical slips also appear in the argument list $L_\rho(x, y, x', y', v)$ in Equation (2.3), placeholder $(c, d)$ in Equation (2.17), and `MaxIte` vs. `MaxIter` in Algorithm 1.)
- **Mathematical repair**: Dividing the stacked unscaled dual update $V^{k+1} = V^k + \rho(X^{k+1} - {X'}^{k+1})$ (Equation (2.5)) by $\rho > 0$ yields the standard scaled-dual update using the current iterate ${X'}^{k+1}$ with unit step size:
  $$\tilde{X}^{k+1} = \tilde{X}^k + (X^{k+1} - {X'}^{k+1}),$$
  or in component form,
  $$\tilde{x}^{k+1} = \tilde{x}^k + (x^{k+1} - {x'}^{k+1}), \qquad \tilde{z}^{k+1} = \tilde{z}^k + (z^{k+1} - {z'}^{k+1}).$$
- **Lean verification**: Proved in `Papers.arxiv_2104_02475.scaledDualUpdate_eq_inv_smul_admmDualUpdate` in [`Papers/arxiv_2104_02475/ADMM.lean`](Papers/arxiv_2104_02475/ADMM.lean) and implemented in `Papers.arxiv_2104_02475.qcbpAdmmStep` in [`Papers/arxiv_2104_02475/Algorithm.lean`](Papers/arxiv_2104_02475/Algorithm.lean).

### 4. Dual Sign Convention in Algorithm 1 Duality-Gap Stopping Check (Algorithm 1, step 11)

- **Source statement**: With the augmented Lagrangian sign convention $L_\rho(X, X', V) = g(x) + f(z) + I_{\mathcal{G}}(x', z') + V^\top(X - X') + \frac{\rho}{2}\|X - X'\|_2^2$ (Equation (2.3)), the primal subproblem optimality conditions at a general iterate $k + 1$ are $0 \in \partial g(x^{k+1}) + v_x^{k+1} + \rho({x'}^{k+1} - {x'}^k)$ and $0 \in \partial f(z^{k+1}) + v_z^{k+1} + \rho({z'}^{k+1} - {z'}^k)$. At a fixed point ${X'}^{k+1} = {X'}^k$, these reduce to $0 \in \partial g(x^{k+1}) + v_x^{k+1}$ and $0 \in \partial f(z^{k+1}) + v_z^{k+1}$, implying $-v_x^{k+1} \in \partial g(x^{k+1})$ and $-v_z^{k+1} \in \partial f(z^{k+1})$, so the Fenchel–Rockafellar dual pair is $(-v_z^{k+1}, -v_x^{k+1})$ with dual feasibility $A^\top(-v_z^{k+1}) + (-v_x^{k+1}) = 0$. Step 11 of Algorithm 1 evaluates the duality gap at the unnegated variables:
  $$\delta_g^{k+1} = g(x^{k+1}) + f(z^{k+1}) + f^*(v_z^{k+1}) + g^*(v_x^{k+1}).$$
- **Mathematical repair**: Under Equation (2.3)'s Lagrangian sign convention, the duality gap must be evaluated at $(-v_z^{k+1}, -v_x^{k+1})$:
  $$\delta_g^{k+1} = g(x^{k+1}) + f(z^{k+1}) + f^*(-v_z^{k+1}) + g^*(-v_x^{k+1}),$$
  which equals zero at any KKT fixed point of Algorithm 1.
- **Lean verification**: Formalized via `Papers.arxiv_2104_02475.QCBPAdmmState.dualityGap` and `Papers.arxiv_2104_02475.isQCBPOptimal_dualOptimal_of_qcbpAdmmStep_eq` in [`Papers/arxiv_2104_02475/Algorithm.lean`](Papers/arxiv_2104_02475/Algorithm.lean), with an explicit fixed-point counterexample in dimensions $m = 1 < d = 2$ (where unnegated $(v_z, v_x)$ gives $\delta_g = 4 \ne 0$ while $(-v_z, -v_x)$ gives $\delta_g = 0$) proved in `Papers.arxiv_2104_02475.erratum_algDualityGapSign_counterexample`.
