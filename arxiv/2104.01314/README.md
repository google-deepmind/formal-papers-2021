# Formalization of `arXiv:2104.01314` (*Unified Convergence Rate Analysis of ASGARD*)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Title**: *A Unified Convergence Rate Analysis of The Accelerated Smoothed Gap Reduction Algorithm*
- **Author**: Quoc Tran-Dinh (2021)
- **Source**: [https://arxiv.org/abs/2104.01314](https://arxiv.org/abs/2104.01314) (`arXiv:2104.01314v2`, `OptLetter2021_Revision_June.tex`)
- **Umbrella module**: `Papers.arxiv_2104_01314` ([`Papers/arxiv_2104_01314.lean`](Papers/arxiv_2104_01314/))

## Source & Attribution

- **Title**: *A Unified Convergence Rate Analysis of The Accelerated Smoothed Gap Reduction Algorithm*
- **Author(s)**: Quoc Tran-Dinh
- **Source**: [https://arxiv.org/abs/2104.01314](https://arxiv.org/abs/2104.01314) (formalized version: [`arXiv:2104.01314v2`](https://arxiv.org/abs/2104.01314v2), June 2021 revision; initial `v1` submission 2021-04-03)
- **Copyright**: Copyright © 2021 Quoc Tran-Dinh (retained by the original author under CC BY 4.0).
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original preprint is provided without warranties and subject to the disclaimer of warranties and limitation of liability in Section 5 of [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2104_01314.lean` and `Papers/arxiv_2104_01314/*.lean`) and accompanying `README.md` (`## Formalization Notes`) are a modified, adapted work generated autonomously by AI from the source preprint: informal definitions, lemmas, algorithms, and theorems were translated and formalized in Lean 4 (licensed under Apache-2.0) with machine-checked proofs, Hilbert-space generalizations, and statement-discrepancy repairs documented below in `## Formalization Notes`. Nothing in this formalization implies endorsement by, or affiliation with, the original author or copyright holders.

## Mathematical Scope & Overview

This directory provides a `sorry`-free Lean 4 formalization of `arXiv:2104.01314v2` proved entirely
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external
megatheorems or unproven conjecture hypotheses.

All core definitions, assumptions, technical lemmas, algorithmic recurrences, and convergence rate
theorems (Sections 1–3 and Appendices 1–2) are formulated coordinate-freely on real Hilbert spaces
`E` and `F` coupled by a continuous linear operator `K : E →L[ℝ] F` (recovering `ℝ^p` and `ℝ^n` on
`EuclideanSpace ℝ (Fin p)` and `EuclideanSpace ℝ (Fin n)`), covering all three convexity regimes in
a single single-prox primal-dual scheme (`Algorithm 1`, ASGARD+) across all three convergence
criteria (restricted gap function $\mathcal{G}_{\mathcal{X}\times\mathcal{Y}}(x^k, \tilde{y}^k)$,
last-iterate primal objective residual $F(x^k) - F^\star$, and averaged-iterate dual objective
residual $D(\tilde{y}^k) - D^\star$):

1. **Case 1 ($\mu_f = \mu_{g^\star} = 0$, Theorem 1)**: $O(1/k)$ sublinear convergence under the
   cubic step-size recurrence $\tau_{k+1}^3 + \tau_{k+1}^2 + \tau_k^2 \tau_{k+1} - \tau_k^2 = 0$.
2. **Case 2 ($\mu_f > 0, \mu_{g^\star} = 0$, Theorem 2)**: $O(1/k^2)$ accelerated sublinear
   convergence under $\tau_{k+1} = \frac{\tau_k}{2}(\sqrt{\tau_k^2 + 4} - \tau_k)$ and
   $\beta_0 \ge \frac{0.382 \Vert K \Vert^2}{\mu_f}$ (as well as the sharp golden-ratio threshold
   $\beta_0 \ge \frac{3 - \sqrt{5}}{2} \frac{\Vert K \Vert^2}{\mu_f}$).
3. **Case 3 ($\mu_f > 0, \mu_{g^\star} > 0$, Theorem 3)**: $(1 - \tau)^{k-1}$ linear convergence
   with $\tau = (1 + \kappa_F)^{-1/2}$ and condition number
   $\kappa_F = \frac{\Vert K \Vert^2}{\mu_f \mu_{g^\star}}$, together with the
   $(1 - \frac{1}{(1 + \sqrt{2})\sqrt{\kappa_F}})^m$ rate bound and
   $O(\sqrt{\kappa_F}\log(1/\varepsilon))$ iteration complexity for $\kappa_F \ge 1$ (Remark 2).

For Section 4, the representative square-root LASSO ($\rho = 0$) and elastic-net square-root
regression ($\rho > 0$) composite model
$F(x) = \Vert K x - b \Vert_2 + \lambda \Vert x \Vert_1 + \frac{\rho}{2} \Vert x \Vert_2^2$
(Eq. (28)) is formalized on `EuclideanSpace ℝ (Fin p)` and `EuclideanSpace ℝ (Fin n)` together with
Slater qualification, global saddle-point existence, and explicit $O(1/k)$ and $O(1/k^2)$
convergence guarantees; empirical MATLAB random-matrix simulations and runtime plots
(`Experiments 1–4`, Figures 1–2) are numerical illustrations outside formal theorem scope.

## Build & Verification

```bash
lake build
lake exe runLinter --no-build
```

## Module Layout

| File | Scope |
| :--- | :--- |
| [`Papers/arxiv_2104_01314.lean`](Papers/arxiv_2104_01314/) | Top-level paper umbrella re-exporting all seven submodules. |
| [`SequenceLemmas.lean`](Papers/arxiv_2104_01314/SequenceLemmas.lean) | Step-size products $\Theta_{l,k}, \Gamma_{l,k}$, smoothing recursion $\beta_k$, quadratic sequence `asgardQuadTau` and cubic sequence `asgardCubicTau` (Lemma 5), Hilbert norm identities (Lemma 6), and Nesterov momentum extrapolation bounds (Lemma 7). |
| [`SaddleSmoothing.lean`](Papers/arxiv_2104_01314/SaddleSmoothing.lean) | Saddle-point Lagrangian $\mathcal{L}$, primal/dual objectives $F, D$ and their epigraph convexity, strong duality, finite-dimensional Slater saddle-point existence, restricted gap function $\mathcal{G}_{\mathcal{X}\times\mathcal{Y}}$, Nesterov proximal smoothing $g_\beta, F_\beta$ (Lemma 4), and primal-dual smoothing bounds (Lemma 1). |
| [`Algorithm.lean`](Papers/arxiv_2104_01314/Algorithm.lean) | Unified ASGARD+ primal-dual step and full trajectory `asgardState` (Algorithm 1), one-step smoothed descent (Lemma 2), Lyapunov potential $\mathcal{V}_k(x)$, one-step contraction $\mathcal{V}_{k+1}(x) \le (1 - \tau_k)\mathcal{V}_k(x)$ (Lemma 3), and criterion conversion lemmas. |
| [`Models.lean`](Papers/arxiv_2104_01314/Models.lean) | Section 4 square-root LASSO and elastic-net square-root regression composite model (Eq. (28)), plus ball-constrained quadratic and Huber-conjugate models for multi-criterion non-vacuity. |
| [`SublinearRates.lean`](Papers/arxiv_2104_01314/SublinearRates.lean) | Case 1 $O(1/k)$ convergence (Theorem 1), Case 2 $O(1/k^2)$ convergence (Theorem 2), restricted-domain Lipschitz counterexamples, and square-root LASSO / elastic-net convergence corollaries. |
| [`LinearRates.lean`](Papers/arxiv_2104_01314/LinearRates.lean) | Case 3 linear convergence (Theorem 3), $\Vert K \Vert^2 / \mu_{g^\star}$-smoothness of $g \circ K$, condition-number contraction factor, and $O(\sqrt{\kappa_F}\log(1/\varepsilon))$ iteration complexity (Remark 2), plus iterate residual limits (Remark 3). |
| [`LinearRatesExamples.lean`](Papers/arxiv_2104_01314/LinearRatesExamples.lean) | Compiling Case 3 Theorem 3 counterexamples (`erratum_theorem3*`) and joint Huber-ball composite instantiation (`case3_joint_huber_convergence`). |

## Paper-to-Lean Correspondence

*(Note: under `svjour3.cls` in `OptLetter2021_Revision_June.tex`, the seven `lemma` environments are numbered globally as Lemmas 1–7.)*

| Paper Item (`arXiv:2104.01314v2`) | Lean Module & Key Declarations |
| :--- | :--- |
| Section 1, Eqs. `(1)`–`(3)` (Saddle-Point, Primal, and Dual Problems) | `SaddleSmoothing.lean`: `Papers.arxiv_2104_01314.saddleLagrangian`, `Papers.arxiv_2104_01314.primalObj`, `Papers.arxiv_2104_01314.primalOptVal`, `Papers.arxiv_2104_01314.dualObj`, `Papers.arxiv_2104_01314.dualOptVal`, `Papers.arxiv_2104_01314.convex_epigraph_primalObj`, `Papers.arxiv_2104_01314.convex_epigraph_dualObj`, `Papers.arxiv_2104_01314.neg_dualOptVal_le_primalOptVal` |
| Section 2.1, Assumption 1, Eq. `(4)`, Strong Duality | `SaddleSmoothing.lean`: `VariationalAnalysis.InGamma0`, `Papers.arxiv_2104_01314.IsSaddlePoint`, `Papers.arxiv_2104_01314.isSaddlePoint_iff_mem_subdifferential`, `Papers.arxiv_2104_01314.IsSaddlePoint.primalOptVal_eq_neg_dualOptVal`, `Papers.arxiv_2104_01314.exists_isSaddlePoint_of_slater` |
| Section 2.1, Eq. `(5)` (Restricted Gap Function) | `SaddleSmoothing.lean`: `Papers.arxiv_2104_01314.erealGapFunc`, `Papers.arxiv_2104_01314.gapFunc`, `Papers.arxiv_2104_01314.zero_le_gapFunc`, `Papers.arxiv_2104_01314.gapFunc_eq_zero_of_isSaddlePoint` |
| Section 2.2, Eqs. `(6)`–`(8)` & Lemma 1 | `SaddleSmoothing.lean`: `Papers.arxiv_2104_01314.smoothedFunc`, `Papers.arxiv_2104_01314.smoothedGrad`, `Papers.arxiv_2104_01314.smoothedPrimal`, `Papers.arxiv_2104_01314.saddleLagrangian_le_smoothedPrimal_add`, `Papers.arxiv_2104_01314.toReal_dualObj_sub_le_smoothedPrimal_sub` |
| Section 3.1, Eqs. `(9)`–`(10)` & Lemma 2 (Appendix 2) | `Algorithm.lean`: `Papers.arxiv_2104_01314.asgardDualStep`, `Papers.arxiv_2104_01314.asgardPrimalStep`, `Papers.arxiv_2104_01314.smoothedPrimal_asgardPrimalStep_le`, `Papers.arxiv_2104_01314.smoothedPrimal_asgardPrimalStep_le_div` |
| Section 3.1, Eqs. `(11)`–`(15)`, Lemma 3 (Appendix 2) & Algorithm 1 | `Algorithm.lean`: `Papers.arxiv_2104_01314.asgardL`, `Papers.arxiv_2104_01314.asgardMSucc`, `Papers.arxiv_2104_01314.asgardEtaSucc`, `Papers.arxiv_2104_01314.AsgardState`, `Papers.arxiv_2104_01314.asgardState`, `Papers.arxiv_2104_01314.asgardLyapunov`, `Papers.arxiv_2104_01314.asgardLyapunov_one_le`, `Papers.arxiv_2104_01314.asgardLyapunov_succ_le` |
| Section 3.2, Theorem 1, Eqs. `(16)`–`(18)` (Case 1 $O(1/k)$ Rates) | `SublinearRates.lean`: `Papers.arxiv_2104_01314.gapFunc_asgardCubicTau_le`, `Papers.arxiv_2104_01314.erealGapFunc_asgardCubicTau_le`, `Papers.arxiv_2104_01314.toReal_primalObj_sub_primalOptVal_asgardCubicTau_le`, `Papers.arxiv_2104_01314.toReal_dualObj_sub_dualOptVal_asgardCubicTau_le` |
| Section 3.3, Theorem 2, Eqs. `(20)`–`(22)` (Case 2 $O(1/k^2)$ Rates) | `SublinearRates.lean`: `Papers.arxiv_2104_01314.gapFunc_asgardQuadTau_le`, `Papers.arxiv_2104_01314.erealGapFunc_asgardQuadTau_le`, `Papers.arxiv_2104_01314.toReal_primalObj_sub_primalOptVal_asgardQuadTau_le`, `Papers.arxiv_2104_01314.toReal_dualObj_sub_dualOptVal_asgardQuadTau_le` |
| Section 3.4, Theorem 3, Eqs. `(24)`–`(26)` (Case 3 Linear Rates), Remark 2 & Remark 3 | `LinearRates.lean`: `Papers.arxiv_2104_01314.asgardConditionNumber`, `Papers.arxiv_2104_01314.hasLipschitzGrad_comp_of_isStronglyConvexWith_fenchelConjugate`, `Papers.arxiv_2104_01314.asgardLinearTau`, `Papers.arxiv_2104_01314.gapFunc_asgardLinearTau_le`, `Papers.arxiv_2104_01314.toReal_primalObj_sub_primalOptVal_asgardLinearTau_le`, `Papers.arxiv_2104_01314.toReal_dualObj_sub_dualOptVal_asgardLinearTau_le`, `Papers.arxiv_2104_01314.one_sub_asgardLinearTau_pow_le`, `Papers.arxiv_2104_01314.asgardLinear_eps_complexity`, `Papers.arxiv_2104_01314.tendsto_toReal_primalObj_asgardLinearTau`, `Papers.arxiv_2104_01314.tendsto_toReal_dualObj_asgardLinearTau`; `LinearRatesExamples.lean`: `Papers.arxiv_2104_01314.case3_joint_huber_convergence` |
| Section 4, Eq. `(28)` (Square-Root LASSO & Elastic-Net Regression) | `Models.lean`: `EuclideanSpace.l1Norm`, `Papers.arxiv_2104_01314.elasticNetReg`, `Papers.arxiv_2104_01314.shiftedNormLoss`, `Papers.arxiv_2104_01314.exists_isSaddlePoint_elasticNet_shiftedNormLoss`; `SublinearRates.lean`: `Papers.arxiv_2104_01314.sqrtLasso_primal_rate`, `Papers.arxiv_2104_01314.elasticNetSqrtLasso_primal_rate` |
| Appendix 1, Lemma 4, Eqs. `(29)`–`(33)` | `SaddleSmoothing.lean`: `Papers.arxiv_2104_01314.hasFDerivAt_smoothedFunc`, `Papers.arxiv_2104_01314.convexOn_smoothedFunc`, `Papers.arxiv_2104_01314.smoothedFunc_add_inner_add_le`, `Papers.arxiv_2104_01314.hasLipschitzGrad_smoothedFunc`, `Papers.arxiv_2104_01314.smoothedFunc_le_toReal`, `Papers.arxiv_2104_01314.toReal_le_smoothedFunc_add_sSup`, `Papers.arxiv_2104_01314.convexOn_smoothedFunc_beta`, `Papers.arxiv_2104_01314.smoothedFunc_le_smoothedFunc_add`, `Papers.arxiv_2104_01314.smoothedFunc_add_inner_eq_smoothedLinearModel_sub`, `Papers.arxiv_2104_01314.smoothedLinearModel_le_toReal_sub` |
| Appendix 1, Lemma 5, Lemma 6 & Lemma 7, Eqs. `(34)`–`(36)` | `SequenceLemmas.lean`: `Papers.arxiv_2104_01314.asgardQuadTau`, `Papers.arxiv_2104_01314.asgardCubicTau`, `Papers.arxiv_2104_01314.stepProdOneSub_asgardQuadTau_eq`, `Papers.arxiv_2104_01314.stepProdOneAdd_asgardQuadTau_le_div_sq`, `Papers.arxiv_2104_01314.asgardBeta_asgardQuadTau_one_pred_le`, `Papers.arxiv_2104_01314.stepProdOneSub_asgardCubicTau_le`, `Papers.arxiv_2104_01314.asgardBeta_asgardCubicTau_le`, `Papers.arxiv_2104_01314.mul_norm_sub_sq_add_mul_norm_sub_sq`, `Papers.arxiv_2104_01314.mul_one_sub_norm_sub_sq_add_eq`, `Papers.arxiv_2104_01314.momentum_norm_sq_sub_le_of_omega_mem`, `Papers.arxiv_2104_01314.momentum_norm_sq_sub_le_of_eta` |

## Formalization Notes

All notes below refer to the compiled LaTeX source `OptLetter2021_Revision_June.tex` of
`arXiv:2104.01314v2` (compiled with Springer `svjour3.cls`, under which the seven `lemma`
environments are numbered sequentially as Lemmas 1–7). Each note records a localized statement
discrepancy or explicit side condition under the standing hypotheses of the paper (together with
compiling counterexamples proved under standard Lean axioms where noted) and the sharp repaired
statement proved in full.

1. **Theorem 3 (Eqs. (24)–(26), `OptLetter2021_Revision_June.tex:639-688`, `arXiv:2104.01314v2`) — Exponents `k - 1` vs `k`, factor `β₀` in Eq. (24), and sign of `D(ỹ⁰)` in Eq. (26):**
   - Iterating the one-step Lyapunov contraction $\mathcal{V}_{j+1}(x) \le (1 - \tau)\mathcal{V}_j(x)$
     from $j = 1$ to $k - 1$ together with the initial bound $\mathcal{V}_1(x) \le \bar{\mathcal{R}}_p(x)$
     (which already carries the $k = 0$ factor $1 - \tau$) yields
     $\mathcal{V}_k(x) \le (1 - \tau)^{k-1}\bar{\mathcal{R}}_p(x)$ for $k \ge 1$ rather than
     $(1 - \tau)^k\bar{\mathcal{R}}_p(x)$ (`OptLetter2021_Revision_June.tex:677`); similarly,
     $\beta_j = \beta_{j-1}/(1 + \tau)$ gives $\beta_{k-1} = \beta_0/(1 + \tau)^{k-1}$ rather than
     $\beta_0/(1 + \tau)^k$ (`OptLetter2021_Revision_June.tex:681`).
   - In Eq. (24) (`OptLetter2021_Revision_June.tex:647`, proof line 683), the factor
     $\beta_0$ is omitted from the numerator of the second term
     $\frac{1}{2(1 + \tau)^k}\sup_{y \in \mathcal{Y}}\Vert \dot{y} - y\Vert^2$ (whereas
     Eqs. (25) and (26) retain $\beta_0$).
   - In Eq. (26) (`OptLetter2021_Revision_June.tex:664`, labeled `(d)`), the initial
     dual constant writes $\bar{\mathcal{R}}_d^\star := (1 - \tau)[F_{\beta_0}(x^0) - D(\tilde{y}^0)] + \dots$,
     whereas bounding $-\mathcal{L}(\tilde{x}^k, \tilde{y}^0)$ at
     $\tilde{x}^k \in \partial f^\star(-K^\top \tilde{y}^k)$ uses
     $-\mathcal{L}(\tilde{x}^k, \tilde{y}^0) = \langle -K^\top \tilde{y}^0, \tilde{x}^k\rangle - f(\tilde{x}^k) + g^\star(\tilde{y}^0) \le D(\tilde{y}^0)$,
     requiring $+ D(\tilde{y}^0)$ in place of $- D(\tilde{y}^0)$.
   - *Compiling counterexamples* (`LinearRatesExamples.lean`, all satisfying Assumption 1 including
     Slater qualification, $K \ne 0$, $\mu_f > 0$, $\mu_{g^\star} > 0$, $\beta_0 > 0$, and global
     Lipschitz continuity at $k = 1$):
     `Papers.arxiv_2104_01314.erratum_theorem3a_unadjusted_false`,
     `Papers.arxiv_2104_01314.erratum_theorem3a_missing_beta0_false`,
     `Papers.arxiv_2104_01314.erratum_theorem3b_unadjusted_false`, and
     `Papers.arxiv_2104_01314.erratum_theorem3c_unadjusted_false`.
   - *Repaired statements* (`LinearRates.lean`, for all $k \ge 1$):
     `Papers.arxiv_2104_01314.gapFunc_asgardLinearTau_le`,
     `Papers.arxiv_2104_01314.erealGapFunc_asgardLinearTau_le`,
     `Papers.arxiv_2104_01314.toReal_primalObj_sub_primalOptVal_asgardLinearTau_le`, and
     `Papers.arxiv_2104_01314.toReal_dualObj_sub_dualOptVal_asgardLinearTau_le` (with `+ D(ỹ⁰)` in
     `Papers.arxiv_2104_01314.asgardLinearDualInit`).

2. **Section 2 (`OptLetter2021_Revision_June.tex:261-262`), Theorem 1(b)–(c) (Eqs. (17)–(18), `OptLetter2021_Revision_June.tex:497-505`), and Theorem 2(b) (Eq. (21), `OptLetter2021_Revision_June.tex:584-587`, `arXiv:2104.01314v2`) — Full-domain vs effective-domain Lipschitz continuity:**
   - When $\mu_{g^\star} = 0$ and $\mathrm{dom}(g) \subsetneq \mathbb{R}^n$, a function $g$ can be
     $M_g$-Lipschitz on $\mathrm{dom}(g)$ (e.g., the indicator $g = \iota_{[0, 1]}$ with $M_g = 0$)
     while the proximal iterate $x^k$ satisfies $K x^k \notin \mathrm{dom}(g)$, giving $F(x^k) = +\infty$.
     Symmetrically, when $\mu_f = 0$ and $\mathrm{dom}(f^\star) \subsetneq \mathbb{R}^p$ (e.g., $f = 0$),
     $-K^\top \tilde{y}^k$ can leave $\mathrm{dom}(f^\star)$, giving $D(\tilde{y}^k) = +\infty$.
     (In Theorem 2(c) and Theorem 3(b)–(d), strong convexity forces $\mathrm{dom}(f^\star) = E$ or
     $\mathrm{dom}(g) = F$ automatically, so effective-domain `LipschitzOnWith` suffices without an
     extra finiteness hypothesis.)
   - *Compiling counterexamples* (`SublinearRates.lean`, satisfying all standing assumptions of
     Assumption 1 including Slater qualification and saddle-point existence):
     `Papers.arxiv_2104_01314.erratum_restricted_lipschitz_primal_infinite` and
     `Papers.arxiv_2104_01314.erratum_restricted_lipschitz_dual_infinite`.
   - *Repaired statements* (`SublinearRates.lean`):
     `Papers.arxiv_2104_01314.toReal_primalObj_sub_primalOptVal_asgardCubicTau_le`,
     `Papers.arxiv_2104_01314.toReal_dualObj_sub_dualOptVal_asgardCubicTau_le`, and
     `Papers.arxiv_2104_01314.toReal_primalObj_sub_primalOptVal_asgardQuadTau_le` require global
     finiteness (`∀ u, g u ≠ ⊤`, resp. `∀ z, f⋆ z ≠ ⊤`), matching Section 4's full-domain loss
     $g(y) = \Vert y - b\Vert_2$, whereas Theorem 2(c) and Theorem 3(b)–(d) keep effective-domain
     `LipschitzOnWith` directly.

3. **Lemma 4(b) (Eq. (31), `OptLetter2021_Revision_June.tex:851-858`, `arXiv:2104.01314v2`) — Nonemptiness of $\partial g(u)$ at boundary points of $\mathrm{dom}(g)$:**
   - Eq. (31) bounds $g(u) \le g_\beta(u, \dot{y}) + \frac{\beta}{2}[D_g(\dot{y})]^2$
     with $D_g(\dot{y}) := \sup_{y \in \partial g(u)} \Vert y - \dot{y}\Vert$ for all $u \in \mathrm{dom}(g)$.
     At a boundary point $u \in \mathrm{dom}(g)$ where $\partial g(u) = \emptyset$, the supremum is
     over the empty set while $g_\beta(u, \dot{y}) < g(u)$.
   - *Compiling counterexample* (`SaddleSmoothing.lean`):
     `Papers.arxiv_2104_01314.smoothedFunc_negSqrtRay_lt` (for `TauCeti.negSqrtRay`, $u \mapsto -\sqrt{u}$
     on $[0, \infty)$ and $+\infty$ on $(-\infty, 0)$, at $u = 0$ with $\beta = 1, \dot{y} = 0$).
   - *Repaired statements* (`SaddleSmoothing.lean`):
     `Papers.arxiv_2104_01314.toReal_le_smoothedFunc_add` (pointwise for every $y \in \partial g(u)$)
     and `Papers.arxiv_2104_01314.toReal_le_smoothedFunc_add_sSup` (under nonempty bounded $\partial g(u)$).

4. **Lemma 5(a) (`OptLetter2021_Revision_June.tex:895-898`, `arXiv:2104.01314v2`) — Reversed leftmost inequality in the $\beta_k$ display:**
   - The leftmost inequality on line 897 writes
     $\frac{4\beta_0\tau_0^2}{\tau_1^2[\tau_0(k + 1) + 2]^2} \le \frac{\beta_0\tau_{k+1}^2}{\tau_1^2}$,
     applying the strict upper bound $\tau_{k+1} < \frac{2\tau_0}{\tau_0(k + 1) + 2}$ (line 886)
     instead of the lower bound $\tau_{k+1} \ge \frac{\tau_0}{\tau_0(k + 1) + 1}$. The strict reverse
     inequality holds for all $\beta_0 > 0$, $\tau_0 \in (0, 1]$, and $k \in \mathbb{N}$ (downstream
     convergence proofs use only the valid upper-chain inequalities from line 897).
   - *Compiling counterexamples* (`SequenceLemmas.lean`):
     `Papers.arxiv_2104_01314.mul_asgardQuadTau_sq_lt_four_mul_div` and
     `Papers.arxiv_2104_01314.asgardQuadTau_erratum_lower_bound_false`.
   - *Repaired statement* (`SequenceLemmas.lean`):
     `Papers.arxiv_2104_01314.div_sq_add_one_le_mul_asgardQuadTau_sq` establishes the sharp lower
     bound $\frac{\beta_0\tau_0^2}{\tau_1^2[\tau_0(k + 1) + 1]^2} \le \frac{\beta_0\tau_{k+1}^2}{\tau_1^2}$
     alongside `Papers.arxiv_2104_01314.mul_asgardQuadTau_sq_le_asgardBeta`,
     `Papers.arxiv_2104_01314.asgardBeta_le_mul_asgardQuadTau_sq`, and
     `Papers.arxiv_2104_01314.mul_asgardQuadTau_sq_le_four_mul_div`.

5. **Remark 2 (`OptLetter2021_Revision_June.tex:691-698`, `arXiv:2104.01314v2`) — Explicit $1 \le \kappa_F$ condition for the $(1 - \frac{1}{(1 + \sqrt{2})\sqrt{\kappa_F}})$ contraction factor:**
   - Remark 2 summarizes the linear contraction factors $1 - \tau$ and $(1 + \tau)^{-1}$ with
     $\tau = (1 + \kappa_F)^{-1/2}$ by the bound $1 - \frac{1}{(1 + \sqrt{2})\sqrt{\kappa_F}}$ and
     deduces $O(\sqrt{\kappa_F}\log(1/\varepsilon))$ iteration complexity. In the composite setting
     where $\kappa_F := \Vert K \Vert^2 / (\mu_f \mu_{g^\star})$ can take any positive real value,
     the inequality $1 - \tau \le 1 - \frac{1}{(1 + \sqrt{2})\sqrt{\kappa_F}}$ requires a lower
     bound on $\kappa_F$ (for $0 < \kappa_F < (1 + \sqrt{2})^{-2}$, the right-hand side is strictly
     negative while $1 - \tau > 0$). Under the standard condition-number regime $1 \le \kappa_F$
     (equivalently $\mu_f \mu_{g^\star} \le \Vert K \Vert^2$), both $1 - \tau$ and $(1 + \tau)^{-1}$
     are bounded above by $1 - \frac{1}{(1 + \sqrt{2})\sqrt{\kappa_F}} \in (0, 1)$, recovering the
     stated contraction rate and $O(\sqrt{\kappa_F}\log(1/\varepsilon))$ complexity.
   - *Formalized statements* (`LinearRates.lean`):
     `Papers.arxiv_2104_01314.hasLipschitzGrad_comp_of_isStronglyConvexWith_fenchelConjugate`
     (unconditional $\Vert K \Vert^2 / \mu_{g^\star}$-smoothness of $g \circ K$),
     `Papers.arxiv_2104_01314.one_sub_asgardLinearTau_pow_le`,
     `Papers.arxiv_2104_01314.inv_one_add_asgardLinearTau_pow_le`, and
     `Papers.arxiv_2104_01314.asgardLinear_eps_complexity` (each assuming $1 \le \kappa_F$).
