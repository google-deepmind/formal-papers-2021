# Unifying Farkas Lemma and S-Lemma: New Theory and Applications in Nonquadratic Nonconvex Optimization

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Meijia Yang, Yong Xia, and Shu Wang, *Unifying Farkas lemma and S-lemma: new theory and applications in nonquadratic nonconvex optimization* (`arXiv:2109.03001v1`, `main.tex`). All definitions, theorems, and proofs are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record statement discrepancies identified between the compiled LaTeX source (`main.tex`, `arXiv:2109.03001v1`) and the formalization in `Papers/arxiv-2109.03001/`.

### 1. Omitted Feasibility Constraint $b^T A (A^T A - \lambda I)^{-1/+} A^T b < \|b\|^2$ in Section 4.2, Eq. (20)

- **Source location**: `main.tex` (`arXiv:2109.03001v1`), Section 4.2, Eq. (20) (lines 472–479) compared with the unnumbered display following Eq. (19) (line 468).
- **Source text**: Line 468 expresses the squared optimal value $v(\mathrm{BE})^2$ as the reciprocal of the infimum of
  $$\frac{\|A\|^2}{\lambda} + \frac{\|b\|^2}{\|b\|^2 - w}$$
  subject to $w < \|b\|^2$, $\lambda > 0$, and
  $$\begin{pmatrix} A^T A - \lambda I & -A^T b \\ -b^T A & w \end{pmatrix} \succeq 0.$$
  When substituting $w = b^T A (A^T A - \lambda I)^{-1} A^T b$ (or $(A^T A - \lambda I)^+ A^T b$) via the Schur complement in Eq. (20) (lines 472–479), the infimum is written over $0 < \lambda < \lambda_{\min}(A^T A)$ (when $A^T b \notin \mathrm{R}(A)$) and $0 < \lambda \le \lambda_{\min}(A^T A)$ (when $A^T b \in \mathrm{R}(A)$), omitting the feasibility guard
  $$q(\lambda) := b^T A (A^T A - \lambda I)^{-1/+} A^T b < \|b\|^2.$$
- **Note**: Under all standing assumptions of Section 4.2 ($\|A\| > 0$, $\|b\| > 0$, $v(\mathrm{BE}) > 0$), when $A^T b \notin \mathrm{R}(A) = \mathrm{Range}(A^T A - \lambda_{\min}(A^T A) I)$ the resolvent quadratic form $q(\lambda)$ diverges to $+\infty$ as $\lambda \to \lambda_{\min}(A^T A)^-$. Consequently, $q(\lambda)$ exceeds $\|b\|^2$ for $\lambda$ sufficiently close to $\lambda_{\min}(A^T A)$, where $\|b\|^2 - q(\lambda) < 0$ violates the domain restriction $w < \|b\|^2$ of line 468 and drives the unguarded objective $\|A\|^2/\lambda + \|b\|^2/(\|b\|^2 - q(\lambda))$ to $-\infty$ (so its infimum over $0 < \lambda < \lambda_{\min}(A^T A)$ is $-\infty$ rather than $1 / v(\mathrm{BE})^2 > 0$).
- **Formalized counterexample**: Theorem `Papers.arxiv_2109_03001.backwardError_eq16_domain_erratum_counterexample` in [`BackwardErrorRecovery.lean`](Papers/arxiv_2109_03001/BackwardErrorRecovery.lean) constructs
  $$A = \begin{pmatrix} 1 & 0 \\ 0 & 1 \\ 0 & 0 \end{pmatrix} \in \mathbb{R}^{3 \times 2}, \qquad b = \begin{pmatrix} 1 \\ 0 \\ 1 \end{pmatrix} \in \mathbb{R}^3,$$
  and proves that all standing assumptions of Section 4.2 hold simultaneously: $\|A\| = 1 > 0$, $\|b\| = \sqrt{2} > 0$, $v(\mathrm{BE})^2 = (2 - \sqrt{2})/4 > 0$, and $A^T b = (1, 0)^T \notin \mathrm{Range}(A^T A - \lambda_{\min}(A^T A) I_2) = \{0\}$ (since $\lambda_{\min}(A^T A) = 1$), while at $\lambda = 3/5 \in (0, \lambda_{\min}(A^T A))$ we have $q(3/5) = 5/2 > 2 = \|b\|^2$ and unguarded objective value $-7/3 < 0$.
- **Sharp formalization**: Definitions `backwardErrorDomEasy` and `backwardErrorDomHard` and theorems `backwardError_schur_easy_iff`, `backwardError_schur_hard_iff`, `backwardError_hidden_convexity_easy`, `backwardError_hidden_convexity_hard`, `backwardError_hidden_convexity`, `convexOn_backwardErrorDualEasy`, and `convexOn_backwardErrorDualHard` in [`BackwardError.lean`](Papers/arxiv_2109_03001/BackwardError.lean) enforce the exact feasibility guard $q(\lambda) < \|b\|^2$ inherited from line 468.

## Source & Attribution

- **Title**: *Unifying Farkas lemma and S-lemma: new theory and applications in nonquadratic nonconvex optimization*
- **Author(s)**: Meijia Yang, Yong Xia, Shu Wang
- **Copyright**: Copyright © 2021 Meijia Yang, Yong Xia, Shu Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.03001 (`arXiv:2109.03001`, formalized from `arXiv:2109.03001v1`); arXiv math.OC (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Provenance**: Every declaration in `Papers.arxiv_2109_03001` is proved from `Mathlib`, `TauCeti`, and `PaperLib` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero extra axioms and zero `sorry`s.
- **Coverage**: Formalizes all mathematical results in Sections 2, 3, and 4 of `arXiv:2109.03001v1`:
  - **Section 2 (Preliminaries)**: Farkas lemma (Theorem 2.1), extended nonlinear Farkas lemma (Theorem 2.2), classical S-lemma (Theorem 2.3), and Dines's joint-range convexity theorem (Theorem 2.4).
  - **Section 3 (Unified Alternative Lemma)**: Flores-Bazán–Opazo characterization of convexity of the joint range $M = \{(f(x), g(x)) : x \in \mathbb{R}^n\}$ (Theorem 3.1, conditions `(A1)`–`(A4)`), normal form of nonconvex quadratic joint ranges (Eqs. (3)–(4)), the unified alternative theorem (Theorem 3.2, U-lemma) for nonconvex nonquadratic systems, and its reductions to the S-lemma and extended Farkas lemma (Remark 3.1).
  - **Section 4.1 (Generalized $p$-Regularized Subproblem, $p > 2$)**: weight-scaling reduction, closed-form dual function $\Phi(\lambda)$ and its concavity (Eq. (14)), epigraph lifting (Eq. (9)), U-lemma dualization (Eq. (10)), homogenized block LMI (Eqs. (11), (13)), univariate Schur-complement reformulation and concavity in the easy and hard cases (Eq. (12)), and global minimizer recovery.
  - **Section 4.2 (Backward Error Criterion)**: consistent ($Ax = b$) and homogeneous ($b = 0$) boundary cases (Eq. (15)), epigraph lifting, U-lemma dualization (Eq. (16)), radial minimization over $z \ge 0$ (Eq. (17)), homogenized block LMI (Eq. (18)), fractional change of variables (Eq. (19)), univariate Schur-complement optimal-value reformulation and univariate convexity (Eq. (20), using the paper's notation $\mathrm{R}(A) = \mathrm{Range}(A^T A - \lambda_{\min}(A^T A) I)$ from line 485, which differs from $\mathrm{Range}(A^T)$ whenever $\lambda_{\min}(A^T A) > 0$), necessary-and-sufficient global minimizer characterization (`backwardError_recover_iff`), sphere trust-region subproblems (`backwardError_trustRegion_exists`, `backwardError_trustRegion_recover`), and 1D spherical bisection (`backwardError_sphere_bisection`).
- **Statement notes**: See `## Formalization Notes` for the omitted feasibility bound $b^T A (A^T A - \lambda I)^{-1/+} A^T b < \|b\|^2$ in Eq. (20) (lines 472–479) and the compiling counterexample `backwardError_eq16_domain_erratum_counterexample`.

## Module Map

| Module | Paper Section / Labels | Key Declarations (`Papers.arxiv_2109_03001.*`) |
|:--- |:--- |:--- |
| [`Preliminaries.lean`](Papers/arxiv_2109_03001/Preliminaries.lean) | Sec. 2 (Theorems 2.1–2.4) | `realSign`, `quadFun`, `jointRange`, `farkas_lemma`, `extended_farkas_lemma`, `s_lemma`, `dines_theorem`, `convex_range_homogPart` |
| [`BlockSchur.lean`](Papers/arxiv_2109_03001/BlockSchur.lean) | Sec. 2 & 4 (Eqs. (12)–(13), (20)) | `homogQuadMatrix_posSemidef_iff`, `homogQuadMatrix_posSemidef_iff_schur`, `homogQuadMatrix_posSemidef_iff_of_posDef`, `posSemidef_add_smul_one_iff`, `posSemidef_sub_smul_one_iff`, `dotProduct_add_smul_one_pinv_mulVec_of_mem_range`, `dotProduct_sub_smul_one_pinv_mulVec_of_mem_range` |
| [`HyperboloidZero.lean`](Papers/arxiv_2109_03001/HyperboloidZero.lean) | Sec. 3 (quadric connectivity & IVT helper) | `exists_zero_on_diag_hyperboloid_of_two_pos`, `exists_zero_on_diag_hyperboloid_of_one_pos`, `exists_eq_on_Icc_of_continuous` |
| [`QuadricZeroLocus.lean`](Papers/arxiv_2109_03001/QuadricZeroLocus.lean) | Sec. 3 (dimension-2 & general zero-locus geometry) | `exists_zero_on_diag_quad_zero_locus`, `exists_zero_on_quad_zero_locus` |
| [`JointRangeConvexity.lean`](Papers/arxiv_2109_03001/JointRangeConvexity.lean) | Sec. 3 (Theorem 3.1) | `jointRange_convex_iff`, `dines_of_jointRange_convex_iff` |
| [`NonconvexNormalForm.lean`](Papers/arxiv_2109_03001/NonconvexNormalForm.lean) | Sec. 3 (Eqs. (3)–(4), (8)) | `nonconvex_jointRange_normal_form`, `exists_quadFun_lt_of_normal_form_pos`, `not_convex_jointRange_dichotomy` |
| [`ULemma.lean`](Papers/arxiv_2109_03001/ULemma.lean) | Sec. 3 (Theorem 3.2, Remark 3.1) | `u_lemma`, `u_lemma_rn`, `u_lemma_one`, `s_lemma_of_u_lemma`, `extended_farkas_lemma_of_u_lemma` |
| [`PRegularizedSubproblem.lean`](Papers/arxiv_2109_03001/PRegularizedSubproblem.lean) | Sec. 4.1 (Eqs. (9)–(14)) | `pRegObj`, `pRegVal`, `pRegVal_scaling`, `pRegPhi`, `pRegPhi_concaveOn`, `pReg_uLemma_iff`, `pReg_blockLMI_iff`, `pReg_hidden_convexity`, `pReg_recover_easy`, `pReg_recover_hard` |
| [`BackwardError.lean`](Papers/arxiv_2109_03001/BackwardError.lean) | Sec. 4.2 (Eqs. (15)–(20)) | `backwardErrorObj`, `backwardErrorVal`, `backwardError_eq_zero_of_solvable`, `backwardError_of_b_eq_zero`, `backwardError_uLemma_iff`, `backwardError_min_z_iff`, `backwardError_blockLMI_iff`, `backwardError_changeOfVars_iff`, `backwardError_hidden_convexity`, `convexOn_backwardErrorDualEasy`, `convexOn_backwardErrorDualHard` |
| [`BackwardErrorRecovery.lean`](Papers/arxiv_2109_03001/BackwardErrorRecovery.lean) | Sec. 4.2 (recovery, bisection & Eq. (20) formalization note) | `backwardErrorZStar`, `backwardError_exists_dual_multiplier`, `backwardError_recover_iff`, `backwardError_exists_minimizer`, `backwardError_trustRegion_exists`, `backwardError_trustRegion_recover`, `backwardError_sphere_bisection`, `backwardError_eq16_domain_erratum_counterexample` |
