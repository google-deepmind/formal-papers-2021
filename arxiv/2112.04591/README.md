# Variational Regularization in Inverse Problems and Machine Learning (`arXiv:2112.04591v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Martin Burger, *"Variational Regularization in Inverse Problems and
Machine Learning"* (`arXiv:2112.04591v1`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Formalization Notes

The following statement discrepancies were identified while formalizing Martin Burger,
*"Variational Regularization in Inverse Problems and Machine Learning"* (`arXiv:2112.04591v1`,
`main.tex`). Each entry includes a compiling Lean 4 counterexample
on canonical carriers satisfying all standing paper hypotheses, together with the repaired
theorem.

1. **Omitted data-noise term in abstract stability bound (Section 2.1, `main.tex` line 187)**
   - **Note**: Combining $u_n \in \Phi_{\alpha_n}(v_n)$ and
     $u^* \in \Phi_{\alpha_n}(v_{\alpha_n}^*)$ with the stability estimate Eq. (2.2)
     yields
     $$d_U(u^*, u_n) \le C_{\alpha_n} d_V(v_{\alpha_n}^*, v_n) \le C_{\alpha_n}\bigl(d_V(v_{\alpha_n}^*, v^*) + d_V(v^*, v_n)\bigr).$$
     Line 187 prints $d_U(u^*, u_n) \le C_{\alpha_n} d_V(v_{\alpha_n}^*, v^*)$, omitting the data
     noise term $d_V(v^*, v_n)$.
   - **Counterexample**: On $\mathcal{U} = \mathcal{V} = \mathbb{R}$ with $\Phi_\alpha(v) = \{v\}$,
     $C_\alpha = 1$, $u^* = v^* = 0$, $v_\alpha^* = 0$, and $v_n = 1/(n+1)$, the printed inequality
     reads $1/(n+1) \le 0$, which fails for every $n \in \mathbb{N}$
     (`Papers.arxiv_2112_04591.erratum_abstract_stability_omitted_noise_counterexample` in
     `Papers/arxiv_2112_04591/RegularizationBasics.lean`).
   - **Formalization**: Proved with the full bound $C_{\alpha_n}(d_V(v_{\alpha_n}^*, v^*) + d_V(v^*, v_n))$
     in `Papers.arxiv_2112_04591.dist_le_of_isSetValuedStable_of_inRegRange` and
     `Papers.arxiv_2112_04591.dist_le_of_isSetValuedStable_of_inPosRegRange`.

2. **Factor of $1/2$ in Radon population risk (Section 2.3, Example 2.2, `main.tex` line 270)**
   - **Note**: Integrating the constant noise second moment $\int_{\mathbb{R}} n^2 \, dG_\sigma(n)$
     over $[0, \pi) \times [0, L]$ of area $L\pi$ and multiplying by the prefactor $\frac{1}{2L\pi}$
     yields $\frac{1}{2} \int_{\mathbb{R}} n^2 \, dG_\sigma(n)$ rather than
     $\int_{\mathbb{R}} n^2 \, dG_\sigma(n)$.
   - **Counterexample**: For $G_\sigma = \mathcal{N}(0, 1)$, $L = 1$, and $\theta = \theta^* = 0$,
     the left-hand side equals $1/2$ while the printed right-hand side equals $1$
     (`Papers.arxiv_2112_04591.erratum_radonexample_factor_half_counterexample` in
     `Papers/arxiv_2112_04591/RegularizationBasics.lean`).
   - **Formalization**: Proved with $\frac{1}{2} \int_{\mathbb{R}} n^2 \, dG_\sigma(n)$ in
     `Papers.arxiv_2112_04591.radon_population_risk_eq`.

3. **$\Gamma$-limit of $D_{\alpha_n}$ outside $\mathrm{dom}(J)$ (Section 3.1, Lemma 3.3, `main.tex` lines 357--363)**
   - **Note**: Because $J : \mathcal{U} \to \mathbb{R} \cup \{+\infty\}$ is extended-real-valued
     and $0 \cdot (+\infty) = +\infty$ for $\alpha_n > 0$, the $\Gamma$-limit of
     $D_{\alpha_n}(u) = \frac{1}{2}\|Fu - v_n\|^2 + \alpha_n J(u)$ equals $\frac{1}{2}\|Fu - v^*\|^2$
     on $\mathrm{dom}(J) = \{u \in \mathcal{U} \mid J(u) \neq +\infty\}$ rather than everywhere on
     $\mathcal{U}$.
   - **Counterexample**: On $\mathcal{W} = \mathcal{V} = \mathbb{R}$ with $F = \mathrm{id}$,
     $H \equiv 0$ (so $J = \delta_{\{0\}}$), $v_n = v^* = 0$, and $\alpha_n = 1/(n+1)$, at
     $u = 1 \notin \mathrm{dom}(J)$ one has $D_0(1) = 1/2$ whereas $D_{\alpha_n}(u_n) = +\infty$
     eventually along every sequence $u_n \to 1$
     (`Papers.arxiv_2112_04591.erratum_gamma_limit_D_alpha_counterexample` in
     `Papers/arxiv_2112_04591/VariationalGammaConvergence.lean`).
   - **Formalization**: Proved the $\Gamma$-liminf inequality globally (`tikhonovFunctional_le_liminf`)
     and the recovery sequence on $\mathrm{dom}(J)$
     (`tikhonovFunctional_exists_recovery_of_ne_top`, `tikhonovFunctional_tendstoGamma`).

4. **Divergence criterion for $E_{\alpha_n}$ (Section 3.1, `main.tex` line 376)**
   - **Note**: Line 376 states that $E_{\alpha_n}$ converges to the functional identically
     equal to $+\infty$ whenever $\liminf_{n \to \infty} \|v_n - v^*\|^2 / \alpha_n > 0$. Even when
     $\|v_n - v^*\|^2 / \alpha_n \to +\infty$, $E_{\alpha_n}(u_n)$ can still converge to $0$ along
     $u_n \to u^*$ if $v_n - v^* \in \mathrm{range}(F)$.
   - **Counterexample**: On $\mathcal{W} = \mathcal{V} = \mathbb{R}$ with $F = \mathrm{id}$,
     $J(u) = \frac{1}{2}u^2$, $u^* = v^* = 0$, $v_n = 1/(n+1)$, and $\alpha_n = 1/(n+1)^3$, one has
     $\|v_n - v^*\|^2 / \alpha_n = n + 1 \to +\infty$, yet choosing $u_n = v_n \to 0$ gives
     $E_{\alpha_n}(u_n) = \frac{1}{2}(n+1)^{-2} \to 0$
     (`Papers.arxiv_2112_04591.erratum_rescaled_divergence_liminf_counterexample` in
     `Papers/arxiv_2112_04591/VariationalGammaConvergence.lean`).
   - **Formalization**: Proved divergence to $+\infty$ under the sufficient condition that $v_n - v^*$
     contains a component orthogonal to $\mathrm{range}(F)$ whose squared norm divided by $\alpha_n$
     tends to $+\infty$
     (`Papers.arxiv_2112_04591.rescaledTikhonovFunctional_tendsto_top_of_orthog`).

5. **Dual approximate source measure for a Banach-space norm (Section 3.2, `main.tex` line 454)**
   - **Note**: When $J(u) = \|u\|$ on a real Banach space $\mathcal{U}$, its Fenchel conjugate
     $J^*$ is the indicator of the closed unit dual ball $\{q \in \mathcal{U}^* \mid \|q\|_* \le 1\}$,
     so for $\nu > 0$ and $\alpha > 0$ the infimum
     $$e_{\alpha,\nu}(p^*) = \inf_{z \in \mathcal{V}} \Bigl(\nu J^*\Bigl(\frac{F^* z - p^*}{\nu}\Bigr) + \frac{\alpha}{2}\|z\|^2\Bigr)$$
     evaluates to $\frac{\alpha}{2}\bigl(\inf \{\|z\| \mid z \in \mathcal{V},\, \|F^* z - p^*\|_* \le \nu\}\bigr)^2$
     rather than $\alpha \inf \{\|z\| \mid z \in \mathcal{V},\, \|F^* z - p^*\|_* \le \nu\}$.
   - **Counterexample**: On $\mathcal{U} = \mathcal{V} = \mathbb{R}$ with $F = \mathrm{id}$,
     $J(u) = |u|$, $\alpha = 1$, $\nu = 1$, and $p^*(x) = 2x$, the left-hand side equals $1/2$
     whereas the printed right-hand side equals $1$
     (`Papers.arxiv_2112_04591.erratum_dual_approx_source_norm_counterexample` in
     `Papers/arxiv_2112_04591/QuantitativeEstimates.lean`).
   - **Formalization**: Proved the quadratic infimum identity in
     `Papers.arxiv_2112_04591.dualApproxSourceMeasure_norm_eq`.

6. **Unstated noiseless-data hypothesis $v = F u^*$ in Section 4.2 (`main.tex` lines 520--530)**
   - **Note**: Section 4.2 defines $G(u) = \|Fu - v\|^2 - \|\tilde{F}u - \tilde{v}\|^2$ and
     derives $F^* F(u_\alpha - u^*) + \alpha(p_\alpha - p^*) = F^*(Fu_\alpha - v) -
     \tilde{F}^*(\tilde{F}u_\alpha - \tilde{v}) - \alpha F^* z^*$ and the resulting Bregman bound
     without stating $v = F u^*$.
   - **Counterexample**: On $\mathcal{U} = \mathcal{V} = \tilde{\mathcal{V}} = \mathbb{R}$ with
     $F = \mathrm{id}$, $\tilde{F} = 0$, $J(u) = \frac{1}{2}u^2$, $u^* = 1$, $v = 0$,
     $\tilde{v} = 0$, $u_\alpha = 0$, $z^* = 1$, and $\alpha = 1$, all compiled hypotheses hold,
     yet the left-hand side equals $5/4$ while the right-hand side equals $1$
     (`Papers.arxiv_2112_04591.erratum_op_error_noiseless_counterexample` in
     `Papers/arxiv_2112_04591/GeneralizationBounds.lean`).
   - **Formalization**: Proved both the noiseless-data estimate under $v = F u^*$
     (`Papers.arxiv_2112_04591.op_error_bregman_estimate`,
     `Papers.arxiv_2112_04591.op_error_bregman_le_of_consistent`) and the general noisy-data
     estimate including $\frac{3}{2}\|Fu^* - v\|^2$
     (`Papers.arxiv_2112_04591.op_error_bregman_estimate_noisy`).

7. **Factor of $1/2$ in front of $G(\theta_\alpha)$ in Theorem 4.1 (Section 4.3, `main.tex` line 553)**
   - **Note**: Because $G(\theta_\alpha)$ in line 556 is defined with the factor $\frac{1}{2}$
     already inside both squared-norm expectations, the optimality expansion yields
     $1 \cdot G(\theta_\alpha)$ rather than $\frac{1}{2} G(\theta_\alpha)$.
   - **Counterexample**: On $\Theta = \mathbb{R}^2$, $\mathcal{X} = \{0, 1\}$, $\mathcal{Y} = \mathbb{R}$,
     $F(\theta)(x) = \theta_x$, $\mathbb{P} = \delta_{(1, 2)}$, $\mathbb{P}^1 = \delta_{(0, 0)}$,
     $J(\theta) = \frac{1}{4}(\theta_1 - 2)^2 + \theta_1$, $\alpha = 1$, $\theta^* = (0, 2)$,
     $\theta_\alpha = (0, 0)$, and $z^* \equiv 1$, every hypothesis of Theorem 4.1 holds, yet for
     every $p_\alpha \in \partial J(\theta_\alpha)$ the left-hand side equals $3$ while the printed
     right-hand side equals $2$
     (`Papers.arxiv_2112_04591.erratum_thm41_factor_half_counterexample` in
     `Papers/arxiv_2112_04591/RiskGeneralization.lean`).
   - **Formalization**: Proved with coefficient $1$ in front of $G(\theta_\alpha)$ in
     `Papers.arxiv_2112_04591.risk_generalization_bregman_estimate` and
     `Papers.arxiv_2112_04591.risk_generalization_bregman_estimate_empirical`.

## Source & Attribution

- **Title**: *Variational Regularization in Inverse Problems and Machine Learning*
- **Author(s)**: Martin Burger
- **Copyright**: Copyright © 2021 Martin Burger (retained under CC BY 4.0).
- **Source**: <https://arxiv.org/abs/2112.04591> (`arXiv:2112.04591v1`); arXiv `cs.LG` (2021);
  staged LaTeX source in `main.tex`.
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (<https://creativecommons.org/licenses/by/4.0/>, legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2112_04591.lean` and
  `Papers/arxiv_2112_04591/*.lean`) and companion `README.md` are an AI-generated
  mathematical formalization adapted from the source preprint. No endorsement by or affiliation
  with the original authors or copyright holders is implied.

## Mathematical Summary

The formalization covers all definitions, examples, lemmas, propositions, theorems, and corollaries
in Sections 2–4 of `arXiv:2112.04591v1`:

1. **Abstract regularization, learning risk, and Radon transform (Section 2)**: degenerate
   pseudodistances (`IsPseudoDist`), set-valued stability (`IsSetValuedStable`), range conditions
   (`InRegRange`, `InPosRegRange`), empirical and population risk functionals (`empiricalRisk`,
   `populationRisk`, `functionRisk`, `generalizationError`), empirical measures (`empiricalMeasure`),
   continuum data measures (`continuumDataMeasure`), and the planar Radon transform
   (`radonTransform`, `radon_population_risk_eq`, `radon_empirical_risk_eq`).
2. **Variational regularization, well-posedness, and $\Gamma$-convergence (Section 3.1)**:
   predual Fenchel conjugates (`fenchelConjugatePredual`), predual adjoints (`adjointFromPredual`,
   `hilbertBanachAdjoint`), weak-star sequential compactness on bounded sets, Tikhonov and rescaled
   Tikhonov functionals (`tikhonovFunctional`, `rescaledTikhonovFunctional`, `tikhonovArgMin`),
   generalized and symmetric Bregman distances (`bregmanDist`, `symBregmanDist`), subdifferential
   optimality and predual subgradient regularity (`mem_tikhonovArgMin_iff_subdifferential`,
   `exists_predual_subgradient_of_mem_tikhonovArgMin`), output uniqueness (`eq_of_mem_tikhonovArgMin`),
   existence and weak-star stability of minimizers (`exists_mem_tikhonovArgMin`,
   `exists_weakStar_subseq_mem_tikhonovArgMin`), $\Gamma$-convergence of $D_{\alpha_n}$ and
   $E_{\alpha_n}$ (`tikhonovFunctional_tendstoGamma`, `rescaledTikhonovFunctional_tendstoGamma`,
   `rescaledTikhonovFunctional_equicoercive`), subsequential and whole-sequence convergence to
   $J$-minimizing solutions, non-reconstructibility of non-$J$-minimizing solutions, and strong
   convergence under the weak-star Radon–Riesz property.
3. **Quantitative estimates, debiasing, and Bregman iteration (Section 3.2)**: Bregman stability
   (`bregman_stability_of_mem_tikhonovArgMin`), equivalence of the range condition and source
   condition (`inPosRegRange_tikhonovArgMin_iff_sourceCond`), quantitative Bregman error bounds and
   stochastic bias–variance decompositions (`bregman_error_estimate_of_sourceCond`,
   `integral_symBregmanDist_le_of_sourceCond`), higher-order source conditions
   (`resmerita_bregman_estimate`), approximate source measures (`sourceDistFunc`,
   `dualApproxSourceMeasure`, `dualApproxSourceMeasure_norm_eq`), two-step Bregman debiasing
   (`debiasArgMin`), and Bregman iteration (`bregmanStepArgMin`).
4. **Generalization error and regularized risk minimization (Section 4)**: three-term Bregman
   error decomposition at zero (`functionBregmanAtZero_eq_error_decomp`,
   `integral_samplingError_eq_zero`), operator-error Bregman bounds (`opGeneralizationError`,
   `op_error_bregman_estimate`, `op_error_bregman_le_of_consistent`,
   `op_error_bregman_estimate_noisy`), and regularized risk minimization bounds in $L^2_{\mathbb{P}}$
   (`riskRegFunctional`, `riskRegArgMin`, `riskGeneralizationError`,
   `risk_generalization_bregman_estimate`, `risk_generalization_bregman_estimate_empirical`).

## Section-to-Module Mapping

| Source location (`main.tex`) | Module | Key Lean declarations (`Papers.arxiv_2112_04591.*`) |
|:--- |:--- |:--- |
| Section 2.1 (Eq. (2.2), Definition 2.1) | `RegularizationBasics.lean` | `IsPseudoDist`, `IsSetValuedStable`, `InRegRange`, `InPosRegRange`, `dist_le_of_isSetValuedStable_of_inRegRange`, `preimageOp`, `selectedInverse`, `varRegFunctional` |
| Section 2.2 (risk minimization & empirical measure $\mathbb{P}^N$) | `RegularizationBasics.lean` | `empiricalRisk`, `populationRisk`, `functionRisk`, `generalizationError`, `regEmpiricalRisk`, `regRiskArgMinParam`, `regRiskArgMinFun`, `empiricalMeasure`, `populationRisk_empiricalMeasure_eq_empiricalRisk` |
| Section 2.3 (continuum data & Example 2.2) | `RegularizationBasics.lean` | `continuumDataMeasure`, `populationRisk_continuumDataMeasure_eq_integral`, `radonTransform`, `radon_population_risk_eq`, `radon_empirical_risk_eq` |
| Section 3 & Section 3.1 (Eq. (3.1), Definition 3.2) | `VariationalWellPosedness.lean` | `fenchelConjugatePredual`, `adjointFromPredual`, `hilbertBanachAdjoint`, `tikhonovFunctional`, `rescaledTikhonovFunctional`, `constrainedRegFunctional`, `tikhonovArgMin`, `bregmanDist`, `symBregmanDist`, `mem_tikhonovArgMin_iff_subdifferential`, `eq_of_mem_tikhonovArgMin` |
| Section 3.1 (Theorem 3.1, Lemmas 3.3–3.4) | `VariationalGammaConvergence.lean` | `exists_mem_tikhonovArgMin`, `mem_tikhonovArgMin_of_tendsto_weakStar`, `exists_weakStar_subseq_mem_tikhonovArgMin`, `tikhonovFunctional_tendstoGamma`, `rescaledTikhonovFunctional_tendstoGamma`, `rescaledTikhonovFunctional_equicoercive`, `rescaledTikhonovFunctional_tendsto_top_of_orthog` |
| Section 3.1 (Corollary 3.5 & consequences) | `VariationalConvergence.lean` | `exists_weakStar_subseq_isMinOn_constrainedRegFunctional`, `tendsto_reg_of_isMinOn_constrainedRegFunctional`, `tendsto_weakStar_of_unique_isMinOn_constrainedRegFunctional`, `tendsto_bregmanDist_of_unique_isMinOn_constrainedRegFunctional`, `not_tendsto_weakStar_of_not_isMinOn_constrainedRegFunctional`, `hilbert_weakStar_radonRiesz`, `exists_norm_subseq_of_radonRiesz` |
| Section 3.2 (Theorem 3.6, Lemma 3.7, Corollary 3.8, debiasing, Bregman iteration) | `QuantitativeEstimates.lean` | `bregman_stability_of_mem_tikhonovArgMin`, `inPosRegRange_tikhonovArgMin_iff_sourceCond`, `bregman_error_estimate_of_sourceCond`, `integral_symBregmanDist_le_of_sourceCond`, `resmerita_bregman_estimate`, `sourceDistFunc`, `dualApproxSourceMeasure`, `dualApproxSourceMeasure_norm_eq`, `debiasArgMin`, `bregmanStepArgMin`, `bregmanStepArgMin_eq_tikhonovArgMin`, `l2_diagonal_sourceCond_witness` |
| Sections 4.1–4.2 (error decomposition & operator errors) | `GeneralizationBounds.lean` | `functionBregmanAtZero`, `zero_mem_subdifferential_iff_isMinOn`, `functionBregmanAtZero_eq_error_decomp`, `integral_samplingError_eq_zero`, `opGeneralizationError`, `op_error_optimality_identity`, `op_error_bregman_estimate`, `op_error_bregman_le_of_consistent`, `op_error_bregman_estimate_noisy` |
| Section 4.3 (Eq. (4.1), Eq. (4.2), Theorem 4.1) | `RiskGeneralization.lean` | `riskRegFunctional`, `riskRegArgMin`, `riskGeneralizationError`, `isMinOn_risk_iff_inner_eq_zero`, `exists_subdifferential_of_mem_riskRegArgMin`, `risk_generalization_bregman_estimate`, `risk_generalization_bregman_estimate_empirical`, `l2_risk_generalization_witness` |

## Verification

- `lake build`
- `lake exe runLinter --no-build`
- `lake exe module-system 'Papers.arxiv_2112_04591'`
- `lake exe axioms --module 'Papers.arxiv_2112_04591'`
- See `## Formalization Notes` for documented statement discrepancies and compiling
  Lean 4 counterexamples.
