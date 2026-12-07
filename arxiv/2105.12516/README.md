# On Robustness of Kernel-Based Regularized System Identification (`arXiv:2105.12516v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Mohammad Khosravi and Roy S. Smith,
*On Robustness of Kernel-Based Regularized System Identification* (`arXiv:2105.12516v1`), proved in
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero `sorry`s.

## Formalization Notes

This document records statement discrepancies identified during formalization of the compiled source
`main_OnRobustness.tex` (`arXiv:2105.12516v1`, submitted 2021-05-26)
of Mohammad Khosravi and Roy S. Smith, *On Robustness of Kernel-Based Regularized System
Identification*. Each entry cites the exact compiled location, summarizes the mathematical
discrepancy, exhibits a machine-checked counterexample satisfying all standing assumptions of the
paper, and points to the repaired formal statement.

---

### 1. Missing matrix inverse in closed-form regularized estimator (`sec_03_REgSysID.tex:132`)

- **Source location**: Section 3.3, Eq. (16) (`sec_03_REgSysID.tex`, lines 127–134).
- **Compiled text**:
  $$g^{\mathrm{Reg}} := \arg\min_{g \in \mathbb{R}^{n_g}} \|y - \Phi g\|^2 + \lambda g^\top K^{-1} g = (\Phi^\top \Phi + \lambda K^{-1})\Phi^\top y.$$
- **Note**: The right-hand side omits the matrix inverse exponent `${}^{-1}$` on
  $(\Phi^\top \Phi + \lambda K^{-1})$ (compare with the inverse written later in Section 4,
  `sec_04_RobustnessRegSysID.tex:171–173`, Eq. (27)).
- **Counterexample (`Papers.arxiv_2105_12516.erratum_eqnRegLS_missing_inv_counterexample` in
  `Papers/arxiv_2105_12516/SystemIdentification.lean`)**: Take $n_{\mathcal{D}} = 1$, $n_g = 1$,
  $\Phi = [1]$, $y = [1]$, $K = [1] \succ 0$, and $\lambda = 1 > 0$. The unique minimizer is
  $g^{\mathrm{Reg}} = [1/2]$, whereas $(\Phi^\top \Phi + \lambda K^{-1})\Phi^\top y = [2] \neq [1/2]$.
- **Formalized statement**: `Papers.arxiv_2105_12516.gReg`, `Papers.arxiv_2105_12516.normalEq_gReg`,
  and `Papers.arxiv_2105_12516.isMinOn_regObjective_iff_eq_gReg` prove that
  $g^{\mathrm{Reg}} = (\Phi^\top \Phi + \lambda K^{-1})^{-1}\Phi^\top y$ is the unique global
  minimizer for every $K \succ 0$ and $\lambda > 0$.

---

### 2. Dimension typo and missing $a \neq 0$ hypothesis in Lemma 2 (`appendixB.tex:1–3`)

- **Source location**: Appendix B, Lemma 2 (`appendixB.tex`, lines 1–3 and proof line 20).
- **Compiled text**: "Let $a \in \mathbb{R}^n$ and $D \in \mathbb{R}^{m \times n}$. Then, we have
  $\|D a\|^2 \le \|D\|_F^2 \|a\|^2$. The equality occurs iff there exists vector $c \in \mathbb{R}^n$
  such that $D = c a^\top$."
- **Note**:
  1. For $D \in \mathbb{R}^{m \times n}$ and $a \in \mathbb{R}^n$, the rank-one outer product
     $c a^\top$ has dimensions $m \times n$ only when $c \in \mathbb{R}^m$ (as the proof itself uses
     at `appendixB.tex:18` and `57`), not $c \in \mathbb{R}^n$ when $m \neq n$.
  2. Even when $m = n$, the "only if" direction fails when $a = 0$: if $a = 0$, then
     $\|D a\|^2 = 0 = \|D\|_F^2 \|a\|^2$ holds for every $D \in \mathbb{R}^{m \times n}$, whereas
     $c a^\top = 0 \neq D$ for any nonzero $D$.
- **Counterexample (`Papers.arxiv_2105_12516.erratum_lem_Cb_le_Cfb_counterexample` in
  `Papers/arxiv_2105_12516/MatrixMaximization.lean`)**: With $m = 1$, $n = 1$, $a = 0 \in \mathbb{R}^1$,
  and $D = [1] \in \mathbb{R}^{1 \times 1}$, equality $\|D a\|^2 = \|D\|_F^2 \|a\|^2$ holds ($0 = 0$),
  yet there exists no $c \in \mathbb{R}^1$ with $D = c a^\top$.
- **Formalized statement**:
  - Under $a \neq 0$:
    `Papers.arxiv_2105_12516.norm_mulVec_sq_eq_norm_sq_mul_norm_sq_iff_of_ne_zero` proves
    $\|D a\|^2 = \|D\|_F^2 \|a\|^2 \iff \exists c \in \mathbb{R}^m,\ D = c a^\top$.
  - Unconditionally:
    `Papers.arxiv_2105_12516.norm_mulVec_sq_eq_norm_sq_mul_norm_sq_iff` proves
    $\|D a\|^2 = \|D\|_F^2 \|a\|^2 \iff a = 0 \lor \exists c \in \mathbb{R}^m,\ D = c a^\top$.

---

### 3. Non-uniqueness and $\Phi^\top y = 0$ degeneracy in Theorem 1 and Remark 1 (`sec_04_RobustnessRegSysID.tex:19–27, 138–186`)

- **Source location**: Section 4 (`sec_04_RobustnessRegSysID.tex`, Theorem 1
  at lines 19–27, proof lines 138–176, and Remark 1 at lines 178–189).
- **Note**:
  1. Theorem 1 states that there exists $\rho > 0$ such that $g^{\mathrm{Reg}}$ is "the solution" of
     the robust least-squares problem $\min_g \max_{\|\Delta\|_K \le \rho} \|(\Phi + \Delta)g - y\|$,
     and the proof at lines 138–176 writes Cauchy–Schwarz equality as an unconditional equivalence
     requiring $z^* = (y - \Phi g^*)/\|y - \Phi g^*\|$ and $w^* = -R^{-1} g^* / \|R^{-1} g^*\|$ for
     any optimal $g^*$, concluding $g^* = g^{\mathrm{Reg}}$. However, the robust objective need not have
     a unique minimizer at the matching radius $\rho > 0$ (and minimizers can have $R^{-1} g^* = 0$ or
     $y - \Phi g^* = 0$).
  2. In Remark 1 (lines 181–186), the explicit formula
     $\rho := \lambda (g^{\mathrm{Reg}\,\top} K^{-1} g^{\mathrm{Reg}})^{1/2} / \|\Phi g^{\mathrm{Reg}} - y\|$
     evaluates to $0$ (rather than a positive $\rho > 0$) whenever $\Phi^\top y = 0$ and $y \neq 0$
     (where $g^{\mathrm{Reg}} = 0$ and $\|\Phi g^{\mathrm{Reg}} - y\| = \|y\| > 0$).
- **Counterexamples (`Papers/arxiv_2105_12516/Robustness.lean`)**:
  - `Papers.arxiv_2105_12516.erratum_thm1_nonunique_counterexample`: Take $n_{\mathcal{D}} = 1$,
    $n_g = 1$, $\Phi = [1]$, $y = [1]$, $K = [1] \succ 0$, and $\lambda = 1 > 0$. Then
    $g^{\mathrm{Reg}} = [1/2]$. For $\rho = 1$, the robust objective $|g - 1| + |g|$ achieves its
    minimum value $1$ at every $g \in [0, 1]$ (in particular at $0$, $1/2$, and $1$), whereas for
    every $\rho > 0$ with $\rho \neq 1$, $g^{\mathrm{Reg}} = [1/2]$ is not a minimizer at all. Thus
    no $\rho > 0$ makes $g^{\mathrm{Reg}}$ the unique minimizer.
  - `Papers.arxiv_2105_12516.erratum_remark1_zero_gReg`: Take $n_{\mathcal{D}} = 2$, $n_g = 1$,
    $\Phi = \begin{bmatrix} 1 \\ 0 \end{bmatrix}$, $y = \begin{bmatrix} 0 \\ 1 \end{bmatrix}$,
    $K = [1] \succ 0$, and $\lambda = 1 > 0$. Then $\Phi^\top y = [0]$, $g^{\mathrm{Reg}} = [0]$,
    the denominator $\|\Phi g^{\mathrm{Reg}} - y\| = 1 \neq 0$ is genuinely nonzero (no $0/0$), and
    Remark 1's formula gives $\rho_{\mathrm{Reg}} = 0$ rather than a positive radius, whereas every
    $\rho > 0$ makes $g^{\mathrm{Reg}} = [0]$ a global minimizer.
- **Formalized statement**: `Papers.arxiv_2105_12516.thm_RegLS_is_KRLS` proves existence of $\rho > 0$
  such that $g^{\mathrm{Reg}}$ is a global minimizer (`IsMinOn`) of `kernelRobustObjective Φ y K ρ`
  for all $n_{\mathcal{D}} > 0$, $K \succ 0$, $\lambda > 0$, $\Phi$, and $y$;
  `Papers.arxiv_2105_12516.isMinOn_kernelRobustObjective_rhoReg` verifies Remark 1's explicit
  positive radius $\rho_{\mathrm{Reg}} > 0$ whenever $\Phi^\top y \neq 0$, and
  `Papers.arxiv_2105_12516.isMinOn_kernelRobustObjective_of_eq_zero` covers the orthogonal regime
  $\Phi^\top y = 0$.

---

### 4. Missing dual strict feasibility hypothesis in Appendix A SOCP duality (`appendixA.tex:41`)

- **Source location**: Appendix A (`appendixA.tex`, line 41, following Eq. (P) and Eq. (D)).
- **Compiled text**: "Note that when the dual problem (D) is feasible and bounded, then the primal
  problem (P) is also feasible and bounded."
- **Note**: Because the linear image of a product of second-order cones need not be
  closed, dual feasibility and boundedness of `(D)` without dual strict feasibility (Slater's
  condition) do not guarantee feasibility of `(P)`.
- **Counterexample (`Papers.arxiv_2105_12516.erratum_appendixA_dual_bounded_primal_infeasible` in
  `Papers/arxiv_2105_12516/SOCPDuality.lean`)**: Take positive integers $n = 1$, $m = 2$, $k = 1$,
  $A = \begin{bmatrix} 1 \\ 0 \end{bmatrix}$, $d = \begin{bmatrix} 0 \\ 1 \end{bmatrix}$, $a = [1]$,
  $B = [0]$, $b = [0]$, and $c = [0]$.
  - Dual `(D)` requires $z_1 + s = 0$, $\sqrt{z_1^2 + z_2^2} \le s$, and $|w_1| \le t$. It is
    feasible (e.g. $(0, 0, 0, 0)$) and bounded: every dual feasible point satisfies
    $z_2^2 \le s^2 - z_1^2 = 0$, so the dual objective $d^\top z = z_2$ is identically $0$.
  - Primal `(P)` requires $\sqrt{x^2 + 1} \le x$, which has no solution $x \in \mathbb{R}$.
- **Formalized statement**:
  `Papers.arxiv_2105_12516.HasSocpDualSlater.exists_isSocpPrimalOptimal_of_bddAbove` proves that
  when `(D)` satisfies strict feasibility (`HasSocpDualSlater`: $A^\top z + B^\top w + s a + t b = c$
  with $\|z\| < s$ and $\|w\| < t$) and is bounded above, `(P)` is feasible, bounded below, attains
  its minimum, and satisfies strong duality `socpDualOptVal = socpPrimalOptVal`.

## Source & Attribution

- **Title**: *On Robustness of Kernel-Based Regularized System Identification*
- **Authors**: Mohammad Khosravi, Roy S. Smith
- **Copyright**: Copyright © 2021 Mohammad Khosravi and Roy S. Smith (retained by the authors under
  CC BY 4.0; no explicit copyright notice appears in the compiled LaTeX source)
- **Source**: <https://arxiv.org/abs/2105.12516v1> (`arXiv:2105.12516v1`, submitted 2021-05-26)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0),
  <https://creativecommons.org/licenses/by/4.0/> (legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: The source preprint is licensed "as-is" without representations or
  warranties of any kind (see Section 5 of CC BY 4.0 at
  <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2105_12516/`,
  together with this `README.md`, are an
  AI-generated formalization adapted by translating and formalizing the mathematical definitions,
  statements, and proofs of the source preprint into Lean 4. No endorsement by or affiliation with
  the original authors or copyright holders is implied.

## Scope

- **Formalized**: All mathematical definitions, lemmas, theorems, remarks, convex-program
  guarantees, and duality results across the compiled paper (`main_OnRobustness.tex`:
  Sections 2–6 and Appendices A–B), verified under standard Lean axioms (`propext`,
  `Classical.choice`, `Quot.sound`) and zero `sorry`s. All declarations live in
  `namespace Papers.arxiv_2105_12516`.
- **Outside deductive scope**: The empirical 1,000-run Monte Carlo numerical experiments and plotted
  simulation statistics (Figures 1–2 and Table 1 in Sections 5–6) are empirical simulations outside
  deductive formalization scope. The underlying benchmark 2nd-order filter denominator stability
  (`Papers.arxiv_2105_12516.butterworthDenom_root_norm_gt_one`) and evaluation metrics
  (`Papers.arxiv_2105_12516.normalizedRMSE`, `Papers.arxiv_2105_12516.rSquaredMetric`) are
  verified formally.
- **Formalization notes**: Four compiled-source statement discrepancies are documented with compiling
  counterexamples and amended theorems in [Formalization Notes](#formalization-notes).

## Source-to-Module Map

| Source section | Content | Lean module | Key declarations |
|:--- |:--- |:--- |:--- |
| Section 2 (`sec_02_preli.tex`) | Weighted vector & matrix norms, canonical `Matrix.Norms.Frobenius` bridges, `K = R * Rᵀ` factorizations (`CFC.sqrt`, Cholesky) | [`Notation.lean`](Papers/arxiv_2105_12516/Notation.lean) | `kernelVecInner`, `kernelVecNorm`, `frobeniusInner_eq_trace`, `frobeniusNorm_sq_eq_trace`, `frobeniusNorm_vecMulVec`, `kernelMatInner`, `kernelMatNorm`, `kernelMatNorm_eq_norm_mul`, `cfcSqrt_mul_transpose_eq`, `exists_isLowerTriangular_isUnit_mul_transpose_eq` |
| Section 3 (`sec_03_REgSysID.tex`) | Causal `ℓ₁` LTI systems, tail truncation, BIBO stability, FIR prediction, Toeplitz matrix, OLS (`gLS`), underdetermined non-invertibility, RegLS (`gReg`) | [`SystemIdentification.lean`](Papers/arxiv_2105_12516/SystemIdentification.lean) | `exists_tail_sum_abs_lt`, `ltiOutput_bounded`, `toeplitzDesign`, `firVec_eq_toeplitzDesign_mulVec_add`, `gLS`, `isMinOn_lsObjective_iff_eq_gLS`, `not_isUnit_transpose_mul_self_of_lt`, `posDef_gram_add_smul_inv`, `gReg`, `isMinOn_regObjective_iff_eq_gReg`, `strictConvexOn_regObjective`, `erratum_eqnRegLS_missing_inv_counterexample` |
| Section 4 (`sec_04_RobustnessRegSysID.tex`) | Equivalence of kernel-regularized LS and kernel-based robust LS (Theorem 1), explicit radius `rhoReg`, epigraph SOCP Slater duality & explicit primal-dual KKT optimality | [`Robustness.lean`](Papers/arxiv_2105_12516/Robustness.lean) | `kernelBall`, `kernelRobustObjective`, `kernelRobustObjective_eq`, `rhoReg`, `isMinOn_kernelRobustObjective_rhoReg`, `thm_RegLS_is_KRLS`, `thm_RegLS_is_KRLS_sq`, `hasSocpPrimalSlater_regSocp`, `exists_isSocpDualOptimal_regSocp`, `isSocpPrimalOptimal_regSocp_gReg`, `erratum_thm1_nonunique_counterexample`, `erratum_remark1_zero_gReg` |
| Sections 5–6 (`sec_05_KernelBasedUncertaintySet_and_EIV.tex`, `sec_06_Discussion.tex`) | Uncertainty sets `𝒰_ρ`, Frobenius ball, Toeplitz `𝒮_ρ`, EIV identity, all 8 formulations (`LS`..`KRRegLS`), inner evaluations & RegLS–KRLS correspondence | [`UncertaintySet.lean`](Papers/arxiv_2105_12516/UncertaintySet.lean) | `kernelUncertaintySet`, `frobeniusUncertaintySet`, `structuredUncertaintySet`, `eiv_output_identities`, `rlsObjective`, `srlsObjective`, `krlsObjective`, `rregObjective`, `srregObjective`, `krregObjective`, `krlsObjective_eq_sq`, `rlsObjective_eq_sq`, `exists_pos_isMinOn_krlsObjective_gReg` |
| Sections 5–6 (`sec_05_KernelBasedUncertaintySet_and_EIV.tex`, `sec_06_Discussion.tex`) | Remark 3 convexity, strict convexity, continuity & global minimizer attainment for all 8 formulations, evaluation metrics, benchmark filter stability & `Fin 2` witnesses | [`ConvexityAndMetrics.lean`](Papers/arxiv_2105_12516/ConvexityAndMetrics.lean) | `convexOn_setRobustObjective`, `convexOn_krlsObjective`, `strictConvexOn_krregObjective`, `exists_isMinOn_rlsObjective`, `exists_isMinOn_srlsObjective`, `exists_isMinOn_krlsObjective`, `normalizedRMSE`, `rSquaredMetric`, `butterworthDenom_root_norm_gt_one`, `uncertaintySet_separation_fin_two`, `all_eight_objectives_attained_fin_two` |
| Appendix A (`appendixA.tex`) | Second-order cone programming primal `(P)` and dual `(D)`, weak duality, Slater strong duality & attainment, KKT complementarity | [`SOCPDuality.lean`](Papers/arxiv_2105_12516/SOCPDuality.lean) | `socpCone`, `socpDualOp`, `socpPrimalFeasible`, `socpDualFeasible`, `socp_weak_duality_of_mem`, `HasSocpDualSlater.exists_isSocpPrimalOptimal_of_bddAbove`, `HasSocpPrimalSlater.exists_isSocpDualOptimal_of_bddBelow`, `socp_kkt_iff`, `erratum_appendixA_dual_bounded_primal_infeasible` |
| Appendix B (`appendixB.tex`) | Matrix Frobenius Cauchy–Schwarz bound with amended equality iff (Lemma 2) and adversarial norm maximization with uniqueness (Lemma 3) | [`MatrixMaximization.lean`](Papers/arxiv_2105_12516/MatrixMaximization.lean) | `norm_mulVec_sq_le_norm_sq_mul_norm_sq`, `norm_mulVec_sq_eq_norm_sq_mul_norm_sq_iff_of_ne_zero`, `erratum_lem_Cb_le_Cfb_counterexample`, `frobBall`, `eq_optMatrixPos_of_pertNorm_eq`, `isGreatest_pertNorm_image_frobBall`, `sSup_pertNorm_image_frobBall` |

## Build & Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2105_12516
```
