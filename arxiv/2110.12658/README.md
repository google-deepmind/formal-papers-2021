# Operator Shifting for Model-based Policy Evaluation (`arXiv:2110.12658v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Operator Shifting for Model-based Policy Evaluation*
- **Author(s)**: Xun Tang, Lexing Ying, Yuhua Zhu
- **Copyright**: Copyright © 2021 Xun Tang, Lexing Ying, Yuhua Zhu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.12658 (`arXiv:2110.12658v3`); arXiv cs.LG
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This package formalizes Xun Tang, Lexing Ying, and Yuhua Zhu, *"Operator Shifting for Model-based Policy Evaluation"* (`arXiv:2110.12658v3`, compiled from `doc_cms.tex`) inside `namespace Papers.arxiv_2110_12658`, reusing canonical MDP, matrix-resolvent, conic, concentration, and multinomial infrastructure from `Mathlib`, `TauCeti`, and `PaperLib`.

All mathematical results in Sections 2, 3.1, 4, and Appendix A, together with the analytical Markov decision process benchmark models of Section 3.2 (1D circle, weighted directed graphs, and 2D torus), are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero `megatheorem`s. Empirical Monte-Carlo simulation trajectories and plotted benchmark curves (Figures 1–5 in `doc_cms.tex`) are outside the analytical theorem scope.

## Formalization Notes

Three mathematical discrepancies present in the compiled source `doc_cms.tex` (`arXiv:2110.12658v3`) were identified and verified under standard Lean axioms:

1. **Sign typo in Eq. `(def of Z Y)` (`doc_cms.tex:546`, `arXiv:2110.12658v3`)**: Equation `(def of Z Y)` writes $\widehat{Z} = A - \widehat{A} = \gamma(P - \widehat{P})$. Since $A = I - \gamma P$ and $\widehat{A} = I - \gamma \widehat{P}$, the difference is $A - \widehat{A} = \gamma(\widehat{P} - P)$, which is required for $(I - \widehat{Y}) = \widehat{A} A^{-1}$ and Lemma 2.1 (`eq: vstar in Y`). The opposite-sign formula is refuted on a concrete 2-state example in `Papers.arxiv_2110_12658.counterexample_def_Z_Y_sign`, and `Zhat` in `Defs` uses the matching formula $\gamma(\widehat{P} - P)$.

2. **Missing non-cancellation hypothesis for positive error reduction in Corollary 2.1 (`doc_cms.tex:698`, `arXiv:2110.12658v3`)**: Corollary 2.1 (`corollary: structure of error reduction`) states unconditionally that for $n$ sufficiently large, the relative MSE reduction $\eta$ is positive and of order $O(n^{-1})$. While $\eta = O(n^{-1})$ holds unconditionally whenever $\mathrm{MSE}(1) \ge c n^{-1}$ (`etaFactor_isBigO_of_cov`, `etaFactor_isBigO_of_GMat_pos`), positivity $\eta > 0$ fails under all standing hypotheses when the $O(n^{-1})$ shifting coefficient vanishes ($b^\top (G_1 + \tfrac{1}{2} H_1) b + \operatorname{tr}(\Sigma_b M) = 0$). On `Fin (2^2 + 1)` with `P = ceP 2`, `b = ceB 2`, `γ = 1/3`, `M = 1`, and `bhat = b` (`covMatrixRV = 0`), we have $b^\top G_1 b = 1/6 > 0$ (so $\mathrm{MSE}(1) \ge c n^{-1} > 0$ eventually) and $b^\top H_1 b = -1/3$, giving `epsApprox = 1` and `etaFactor = 0` for all $n \ge 1$ (`Papers.arxiv_2110_12658.counterexample_corollary_error_reduction_pos`). Adding the non-cancellation condition $b^\top (G_1 + \tfrac{1}{2} H_1) b + \operatorname{tr}(\Sigma_b M) \neq 0$ (alongside $b^\top G_1 b + \operatorname{tr}(\Sigma_b M) > 0$) yields the sharp positivity theorem `Papers.arxiv_2110_12658.etaFactor_eventually_pos_of_cov` (with nondegenerate witness `exists_nontrivial_etaFactor_pos_witness`).

3. **Sign reversal in Algorithm 1 (`doc_cms.tex:878`, `arXiv:2110.12658v3`)**: Step 1 of Algorithm 1 (`alg:operator shifting with multinomial estimation MDP`) sets $\widehat{B}_i = \frac{1}{n}(\widehat{p}_i \widehat{p}_i^\top - \operatorname{diag}(\widehat{p}_i))$, which is the negation of the multinomial row covariance $\operatorname{Cov}(\widehat{p}_i) = \frac{1}{n}(\operatorname{diag}(p_i) - p_i p_i^\top)$. This sign reversal produces a negative semidefinite matrix $\widehat{G}$ and an incorrect shift parameter (`Papers.arxiv_2110_12658.counterexample_alg1_sign`, `Papers.arxiv_2110_12658.counterexample_alg1_Ghat_negSemidef`). The repaired plug-in estimator `algoPlugIn` uses `multinomialRowCov` and matches `epsApprox` (`algoPlugIn_eq_epsApprox`).

4. **Outer-product notation in Lemma 2.1 and Eq. `(eq: vstar)` (`doc_cms.tex:570, 596`, `arXiv:2110.12658v3`)**: In `eq: vstar in Y` and `eq: vstar`, the source writes $b^\top b$ inside the matrix trace $\operatorname{tr}((\operatorname{cov}[\hat{b}] + b^\top b) \cdots)$ where the outer product $b b^\top$ is intended. The formalization uses `Matrix.vecMulVec b b` (`SecondOrder.lean`: `epsOpt_eq_trace_Yhat_inv`, `epsSecondOrder_eq_trace`).

## Modules

* `Papers.arxiv_2110_12658` ([Papers/arxiv_2110_12658.lean](Papers/arxiv_2110_12658/)): Root umbrella exporting all seven formalization modules.
* `Papers.arxiv_2110_12658.Defs`: Bellman policy equation, Bellman resolvent `bellmanOp` and $\ell_\infty$/spectral-radius bounds, weighted residual norm `weightedResidualSq`, perturbation operators `Zhat` and `Yhat`, MSE objective `empMSE` and `epsOpt`, multinomial row covariance `multinomialRowCov`, closed-form approximation `epsApprox`, Algorithm 1 (`algoPlugInRaw` vs repaired `algoPlugIn`), row support `maxRowSupportSize`, and probabilistic estimator models (`IsUnbiasedRowIndepModel`, `IsMultinomialModel`).
* `Papers.arxiv_2110_12658.SecondOrder`: Lemma 2.1, Lemma 4.1, Theorem 2.1 (`thm: structure of Y'Y and Y^2`), Remark 2.1 (`rmk: diff_ns`), and product-measure multinomial witness `exists_isMultinomialModel_pi`.
* `Papers.arxiv_2110_12658.ResolventBounds`: Lemma 4.2, Lemma 4.3, Corollary 4.1 (`coro: ineq`), and Theorem 2.2 (`thm: upper bd`).
* `Papers.arxiv_2110_12658.ErrataCounterexamples`: Explicit counterexamples for eq. `(def of Z Y)`, Corollary 2.1 positivity, and Algorithm 1 sign reversal.
* `Papers.arxiv_2110_12658.MomentsAndRemainders`: Multinomial third-moment $O(n^{-3/2})$ bounds, cubic resolvent truncation identities, and entrywise remainder bounds.
* `Papers.arxiv_2110_12658.Asymptotics`: Non-asymptotic finite-$n$ error bounds, Lemma 2.2 (`lemma: structure of objective function`), and Corollary 2.1 (`corollary: structure of error reduction`).
* `Papers.arxiv_2110_12658.AlgorithmAndConcentration`: Repaired Algorithm 1 equivalence and Theorem 2.2 bounds, Appendix A Lemma A.1 and Remark A.1, Section 3.2 analytical MDP models, and joint nontrivial pipeline witness.

## Source-to-Lean Correspondence

| `doc_cms.tex` (`arXiv:2110.12658v3`) | Lean 4 Declaration(s) | Notes |
| --- | --- | --- |
| §1–2.1 Bellman eq. `(eq: origin)`, `(eq: def of V)`, `(def of A hatA)` | `mdpPolicyValue_eq_inv_mulVec`, `bellmanEq_mdpPolicyValue`, `bellmanOp` | Reuses `BellmanDuality` |
| §2.1 Objective & optimal $\varepsilon^\star$ `(eqn: objective function for operator shifting)`, `(eqn: eqn1 for operator shifting)` | `weightedResidualSq`, `empMSE`, `epsOpt`, `isMinOn_empMSE_epsOpt` | Exact quadratic minimizer |
| §2.2 Eq. `(def of Z Y)` (`doc_cms.tex:546`) | `Zhat`, `Yhat`, `counterexample_def_Z_Y_sign` | Sign typo noted & counterexample |
| §2.2 & §4.1 Lemma 2.1 (`lemma: vstar in Y`) | `epsOpt_eq_Yhat_inv`, `covMatrixRV_eq_diagonal_of_uncorrelated` | Exact formula in $\widehat{Y}$ |
| §4.2 Lemma 4.1 (`lemma: auxiliary lemma for YMY and Y^2`) | `integral_Yhat_transpose_mul_M_mul_Yhat`, `integral_Yhat_sq`, `integral_Yhat_transpose_sq` | Second-order expectations |
| §2.2 & §4.2 Theorem 2.1 (`thm: structure of Y'Y and Y^2`) | `epsSecondOrder_eq_epsApprox`, `GMat`, `HMat` | Closed-form $G_n, H_n$ formula |
| §2.2 & §4.2 Remark 2.1 (`rmk: diff_ns`) | `epsSecondOrder_eq_epsApproxWithCov_of_rowIndep`, `epsSecondOrder_eq_epsApproxWithCov_multinomial_diff_ns` | State-dependent $n_i$ |
| §2.2 & §4.3 Lemma 2.2 (`lemma: structure of objective function`) | `abs_empMSE_sub_approx_le`, `empMSE_sub_approx_isBigO`, `epsOpt_sub_epsApprox_isBigO` | $O(n^{-3/2})$ approximation |
| §2.2 & §4.3 Corollary 2.1 (`corollary: structure of error reduction`) | `etaFactor`, `etaFactor_isBigO_of_cov`, `etaFactor_eventually_pos_of_cov`, `counterexample_corollary_error_reduction_pos` | Non-cancellation condition added |
| §4.4 Lemma 4.2 (`lemma: bd for x`), Lemma 4.3 (`lemma: abs x`), Corollary 4.1 (`coro: ineq`) | `bellmanOp_inv_mulVec_bounds`, `abs_bellmanOp_inv_mulVec_le`, `coro_ineq_sol_l2` | Generalized nonnegative $Q$ |
| §2.3 & §4.4 Theorem 2.2 (`thm: upper bd`) | `epsApprox_pos_of_theorem_upper_bd`, `epsApprox_bounds_of_theorem_upper_bd`, `epsApprox_le_of_theorem_upper_bd_sharp` | Both $0 < \varepsilon^\star$ and upper bound |
| §3.1 Algorithm 1 (`doc_cms.tex:878`) | `algoPlugInRaw`, `algoPlugIn`, `algoPlugIn_eq_epsApprox`, `counterexample_alg1_sign` | Sign reversal repaired |
| §3.2 Analytical MDP examples (Figs. 1–5 plots outside scope) | `adjWeightTransition`, `circle1DTransition`, `circle1DReward`, `torus2DTransition` | Joint pipeline witness |
| Appendix A Lemma A.1 (`lemma: sample number`), Remark A.1 (`rmk: kappa`) | `prob_matrixSpectralRadius_Yhat_lt`, `prob_matrixSpectralRadius_Yhat_lt_one` | Concentration of $\rho(\widehat{Y})$ |
