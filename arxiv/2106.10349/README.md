# Formalization of *The Perils of Learning Before Optimizing* (`arXiv:2106.10349v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Chris Cameron, Jason Hartford, Taylor Lundy, and Kevin Leyton-Brown,
*"The Perils of Learning Before Optimizing"* (`arXiv:2106.10349v2`).

## Source & Attribution

- **Title**: *The Perils of Learning Before Optimizing*
- **Author(s)**: Chris Cameron, Jason Hartford, Taylor Lundy, Kevin Leyton-Brown
- **Copyright**: Copyright © 2021 Chris Cameron, Jason Hartford, Taylor Lundy, Kevin Leyton-Brown (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.10349 (`arXiv:2106.10349v2`); arXiv cs.LG (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every mathematical definition, lemma, proposition, theorem, corollary, and proof in Sections 3–4
and Appendix A of `arXiv:2106.10349v2` is formalized and verified in Lean 4 under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom or external axioms. Three
compiled-source statement discrepancies (the $e / (1 - e)$ vs. $e / (e - 1)$ sign typo in
Section 3 Corollary (iii), the tacit continuity / range-attainment hypothesis on $\gamma$ in
Lemma 3.5 `thm:linear-e2e`, and the $\lvert l_i \rvert$ vs. signed $l_i$ coupling in the Section 4
Gaussian model) are documented with genuine-carrier counterexamples and sharp repairs in
[Formalization Notes](#formalization-notes). Empirical
simulation plots in Section 4.3 (Figure 1) and qualitative literature discussion in Sections 2 and
5 contain no additional theorem statements.

## Module Map

All declarations in `Papers/arxiv_2106_10349/` live inside `namespace Papers.arxiv_2106_10349`:

- [`Papers/arxiv_2106_10349.lean`](Papers/arxiv_2106_10349/):
  Top-level umbrella module re-exporting all paper modules.
- [`Papers/arxiv_2106_10349/Defs.lean`](Papers/arxiv_2106_10349/Defs.lean):
  Decision-focused vs. two-stage optimization predicates, Bayes optimality of conditional
  expectation for mean squared error, Price of Correlation (Definition 1), Boolean POC equivalence
  (`lemma:corr_gap`), and strict suboptimality of end-to-end learning (`prop:e2e-not-opt`).
- [`Papers/arxiv_2106_10349/EndToEndOptimality.lean`](Papers/arxiv_2106_10349/EndToEndOptimality.lean):
  End-to-end optimality on two-stage minimum cost flow, two-stage stochastic set cover, and
  monotone submodular cost minimization (`thm:e2e-opt`), together with the worst-case
  two-stage-to-end-to-end ratio lower bounds (Section 3 Corollary).
- [`Papers/arxiv_2106_10349/MultiTargetGap.lean`](Papers/arxiv_2106_10349/MultiTargetGap.lean):
  Elementwise multi-target objectives (Equation (5)), unbounded $\Theta(d N^2)$ two-stage gap
  (`thm:unbounded`), end-to-end optimality for multiplicative, range-attaining, and continuous
  kernels (`thm:linear-e2e`), linearity-expectation equivalence (`lemma:lin`), and universal strict
  two-stage suboptimality for every non-affine kernel (`thm:two_stage_gap`).
- [`Papers/arxiv_2106_10349/TwoStageOptimality.lean`](Papers/arxiv_2106_10349/TwoStageOptimality.lean):
  Two-stage exactness under affine kernels or conditional independence (`thm:linear` and Appendix A
  Banach-space target-affine generalization), Section 4 demand-weighted facility location IP,
  quadratically smoothed LP uniqueness, Gaussian latent-factor covariance identities, and
  counterexamples for [Formalization Notes](#formalization-notes).

Paper-independent Price of Correlation prerequisites from Agrawal, Ding, Saberi, and Ye
(*Operations Research* 60(1):150–162, 2012) are formalized in
`PaperLib/Optimization/StochasticProgramming/`:

- [`PaperLib/Optimization/StochasticProgramming/PriceOfCorrelation.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/StochasticProgramming/PriceOfCorrelation.lean)
- [`PaperLib/Optimization/StochasticProgramming/HubFlowCorrelation.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/StochasticProgramming/HubFlowCorrelation.lean)
- [`PaperLib/Optimization/StochasticProgramming/SetCoverCorrelation.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/StochasticProgramming/SetCoverCorrelation.lean)

## Statement-to-Formalization Correspondence

| Paper Location | Paper Statement | Lean 4 Declaration |
| :--- | :--- | :--- |
| Section 3 (`main.tex:155-185`) | Downstream loss $\mathcal{L}$, two-stage proxy $\tilde{\mathcal{L}}$, end-to-end optimality, MSE Bayes optimality | [`taskLoss`](Papers/arxiv_2106_10349/Defs.lean#L67-L68), [`IsTwoStageOptimal`](Papers/arxiv_2106_10349/Defs.lean#L121-L122), [`IsEndToEndOptimal`](Papers/arxiv_2106_10349/Defs.lean#L152-L154), [`mse_minimized_at_expectation`](Papers/arxiv_2106_10349/Defs.lean#L237-L259) |
| Section 3 Definition 1 (`main.tex:188-192`) | Price of Correlation $\mathrm{POC} = \mathcal{L}(z') / \mathcal{L}(z^*)$ | [`priceOfCorrelation`](Papers/arxiv_2106_10349/Defs.lean#L216-L217) |
| Section 3 Lemma (`lemma:corr_gap`) | $\mathrm{POC} = \mathcal{L}(z^*_{\mathrm{two\text{-}stage}}; x) / \mathcal{L}(z^*; x)$ over Boolean random variables | [`lemma_corr_gap_proxy_eq`](Papers/arxiv_2106_10349/Defs.lean#L270-L276), [`lemma_corr_gap`](Papers/arxiv_2106_10349/Defs.lean#L282-L297), [`lemma_corr_gap_multilinear_ext`](Papers/arxiv_2106_10349/Defs.lean#L301-L322) |
| Section 3 Proposition (`prop:e2e-not-opt`) | $\mathcal{L}(z^*; x) < \mathcal{L}(z^*_{\mathrm{end\text{-}to\text{-}end}}; x)$ in general | [`prop_e2e_not_opt`](Papers/arxiv_2106_10349/Defs.lean#L584-L592), [`prop_e2e_not_opt_inf_cost`](Papers/arxiv_2106_10349/Defs.lean#L377-L443), [`prop_e2e_not_opt_bool`](Papers/arxiv_2106_10349/Defs.lean#L464-L525) |
| Section 3 Theorem (`thm:e2e-opt`) | End-to-end optimality for (i) min cost flow, (ii) set cover, (iii) monotone submodular min | [`thm_e2e_opt_min_cost_flow`](Papers/arxiv_2106_10349/EndToEndOptimality.lean#L129-L143), [`thm_e2e_opt_set_cover`](Papers/arxiv_2106_10349/EndToEndOptimality.lean#L187-L264), [`thm_e2e_opt_monotone_submodular`](Papers/arxiv_2106_10349/EndToEndOptimality.lean#L385-L415) |
| Section 3 Corollary (`main.tex:214-221`) | Worst-case two-stage/end-to-end ratios (i) $\Omega(2^d)$, (ii) $\Omega(\sqrt{d}\log\log d / \log d)$, (iii) $e / (e - 1)$ | [`cor_poc_e2e_min_cost_flow`](Papers/arxiv_2106_10349/EndToEndOptimality.lean#L427-L474), [`cor_poc_e2e_set_cover`](Papers/arxiv_2106_10349/EndToEndOptimality.lean#L482-L540), [`cor_poc_e2e_monotone_submodular`](Papers/arxiv_2106_10349/EndToEndOptimality.lean#L547-L606) |
| Section 3 Equation (5) (`eqn:element_wise`) | $f(y, z) = \sum_{i=1}^d \gamma(y_{1,i}, y_{2,i}) f_i(z) + C$ | [`elementwiseObjective`](Papers/arxiv_2106_10349/Defs.lean#L227-L228) |
| Section 3 Theorem (`thm:unbounded`) | Unbounded two-stage/end-to-end ratio as $d \to \infty$ for $\gamma(a, b) = a b$ | [`thm_unbounded`](Papers/arxiv_2106_10349/MultiTargetGap.lean#L227-L255), [`thm_unbounded_parametric`](Papers/arxiv_2106_10349/MultiTargetGap.lean#L195-L225), [`thm_unbounded_tendsto`](Papers/arxiv_2106_10349/MultiTargetGap.lean#L187-L193) |
| Section 3 Lemma (`thm:linear-e2e`) | End-to-end optimality for Equation (5) objectives | [`lemma_linear_e2e_mul`](Papers/arxiv_2106_10349/MultiTargetGap.lean#L349-L365), [`lemma_linear_e2e_continuous`](Papers/arxiv_2106_10349/MultiTargetGap.lean#L383-L402), [`lemma_linear_e2e_mem_range`](Papers/arxiv_2106_10349/MultiTargetGap.lean#L326-L347) |
| Section 3 Lemma (`lemma:lin`) | Affine-linearity iff expectation commutes with $\gamma$ | [`lemma_lin`](Papers/arxiv_2106_10349/MultiTargetGap.lean#L485-L504), [`lemma_lin_homogeneous`](Papers/arxiv_2106_10349/MultiTargetGap.lean#L506-L514) |
| Section 3 Theorem (`thm:two_stage_gap`) | Strict two-stage suboptimality gap for every non-affine $\gamma$ ($d \ge 2$) | [`thm_two_stage_gap`](Papers/arxiv_2106_10349/MultiTargetGap.lean#L617-L685) |
| Section 3 Theorem (`thm:linear`) & Appendix A | Two-stage optimality for (i) affine $\gamma$, (ii) $(Y_1 \perp Y_2) \mid X$, and target-affine $f$ | [`thm_linear_cond1`](Papers/arxiv_2106_10349/TwoStageOptimality.lean#L197-L219), [`thm_linear_cond2`](Papers/arxiv_2106_10349/TwoStageOptimality.lean#L263-L275), [`thm_linear_general_affine`](Papers/arxiv_2106_10349/TwoStageOptimality.lean#L297-L318) |
| Section 4 (`main.tex:283-309`) | Demand-weighted facility location IP, smoothed QP uniqueness, Gaussian latent-factor covariance | [`facilityLocationObj`](Papers/arxiv_2106_10349/TwoStageOptimality.lean#L328-L329), [`quadraticallySmoothedLP_unique_min`](Papers/arxiv_2106_10349/TwoStageOptimality.lean#L385-L414), [`gaussianLatentFactor_covariance_signed`](Papers/arxiv_2106_10349/TwoStageOptimality.lean#L494-L517) |

## Formalization Notes

This document records three statement discrepancies identified in the compiled LaTeX source of
Chris Cameron, Jason Hartford, Taylor Lundy, and Kevin Leyton-Brown,
*The Perils of Learning Before Optimizing* (`arXiv:2106.10349v2`), together with their Lean 4
counterexamples and sharp repaired statements.

### 1. Sign Typo in Section 3 Corollary (iii) (`main.tex:219`)

- **Compiled statement (`main.tex:219`)**: Section 3 Corollary (iii) states that in the worst
  case, $\mathcal{L}(z^*_{\mathrm{two\text{-}stage}}; x) /
  \mathcal{L}(z^*_{\mathrm{end\text{-}to\text{-}end}}; x)$ is
  $\Omega\!\left(\frac{e}{1 - e}\right)$ for stochastic optimization minimization with a monotone
  submodular cost function.
- **Statement discrepancy**: Because $e > 1$, the denominator $1 - e$ is negative, so
  $\frac{e}{1 - e} < 0$, whereas the ratio of positive expected losses is at least $1$. In the
  cited Example 3 of Agrawal, Ding, Saberi, and Ye (*Operations Research* 60(1):150–162, 2012),
  the asymptotic Price of Correlation constant is $\frac{e}{e - 1} > 1$.
- **Formal counterexample & repair**:
  - Counterexample: [`erratum_cor_iii_sign_counterexample`](Papers/arxiv_2106_10349/TwoStageOptimality.lean#L528-L562)
    proves $\frac{e}{1 - e} < 0 < 1 < \frac{e}{e - 1}$ and shows on the monotone submodular
    instances for all $d \ge 2$ that the realized ratio $1 / C$ is strictly positive and strictly
    exceeds $\frac{e}{1 - e}$.
  - Sharp repair: [`cor_poc_e2e_monotone_submodular`](Papers/arxiv_2106_10349/EndToEndOptimality.lean#L547-L606)
    proves that the realized two-stage-to-end-to-end ratio equals $1 / C$ and converges to
    $\frac{e}{e - 1}$ as $d \to \infty$.

### 2. Tacit Continuity / Range-Attainment Condition in Lemma `thm:linear-e2e` (`main.tex:243-245` & `appendix.tex:150-169`)

- **Compiled statement (`main.tex:243-245`)**: Lemma 3.5 (``) states that
  $\mathcal{L}(z^*; x) = \mathcal{L}(z^*_{\mathrm{end\text{-}to\text{-}end}}; x)$ whenever the
  objective function has the elementwise form
  $f(y, z) = \sum_{i=1}^d \gamma(y_{1,i}, y_{2,i}) f_i(z) + C$ of Equation (5) (`main.tex:229`),
  without restricting $\gamma : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$.
- **Statement discrepancy**: In Appendix A (`appendix.tex:151, 164`), the proof sets
  $y'_{i,1} = \mathbb{E}[\gamma(y_{i,1}, y_{i,2})]$ and $y'_{i,2} = 1$ and rewrites
  $\gamma(\mathbb{E}[\gamma(y_{i,1}, y_{i,2})], 1) = \mathbb{E}[\gamma(y_{i,1}, y_{i,2})]$, which
  specializes to the bilinear kernel $\gamma(a, b) = a \cdot b$ of Theorem 3.4 (`thm:unbounded`)
  or, more generally, requires $\mathbb{E}[\gamma(y_{1,i}, y_{2,i})] \in \mathrm{range}(\gamma)$
  (automatic when $\gamma$ is continuous on $\mathbb{R}^2$ by the intermediate value theorem). For
  discontinuous $\gamma : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ whose range is disconnected
  and excludes $0$ (for example $\gamma(u) = 1$ if $u = (0, 0)$ and $4$ otherwise), the expected
  coefficient vector $(1, 5/2)$ can lie strictly between the attainable deterministic proxy rays
  $\{(1, 1), (1, 4), (4, 1), (4, 4)\}$, preventing any deterministic prediction $\hat{y}$ from
  eliciting $z^*$.
- **Formal counterexample & repair**:
  - Counterexample: [`erratum_lemma_linear_e2e_discontinuous_counterexample`](Papers/arxiv_2106_10349/TwoStageOptimality.lean#L568-L614)
    constructs an Equation (5) instance on $d = 2$ with two-point distribution $\mu$ and
    discontinuous $\gamma : \mathbb{R} \times \mathbb{R} \to \{1, 4\}$ where
    $\mathcal{L}(z^*; x) = 10$ at the stochastic optimum $z^* = 0$, whereas every proxy-optimal
    decision $z'$ for any deterministic prediction $\hat{y} \in \mathbb{R}^2 \times \mathbb{R}^2$
    incurs $\mathcal{L}(z'; x) = 41 / 4 > 10$ (so `¬ IsEndToEndOptimal μ obj Set.univ 0`).
  - Sharp repairs: [`lemma_linear_e2e_mul`](Papers/arxiv_2106_10349/MultiTargetGap.lean#L349-L365)
    (for $\gamma(a, b) = a \cdot b$),
    [`lemma_linear_e2e_continuous`](Papers/arxiv_2106_10349/MultiTargetGap.lean#L383-L402)
    (for arbitrary continuous $\gamma : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$), and
    [`lemma_linear_e2e_mem_range`](Papers/arxiv_2106_10349/MultiTargetGap.lean#L326-L347)
    (whenever each coordinate expectation lies in $\mathrm{range}(\gamma)$).

### 3. Absolute-Value vs. Signed Coupling in Section 4 Latent-Factor Model (`main.tex:304-308` vs. `main.tex:322`)

- **Compiled statement (`main.tex:304-308` & `main.tex:322`)**: Section 4.2 specifies the
  synthetic Gaussian benchmark $\mathcal{D}$ for facilities $j \in F_1$ via
  $l_i \sim \mathcal{N}(0, \rho^2 \sigma_{li}^2)$,
  $T_{i,j} \sim \mathcal{N}(\mu_{i,j} + \lvert l_i \rvert, (1 - \rho^2)\sigma_t^2)$, and
  $D_i \sim \mathcal{N}(l_i + \mu_i, \sigma_d)$. Section 4.3 (`main.tex:322`) states that positive
  $\rho > 0$ induces positive correlation (making two-stage underestimate $\mathbb{E}[D_i T_{i,j}]$)
  and negative $\rho < 0$ induces negative correlation (making two-stage overestimate
  $\mathbb{E}[D_i T_{i,j}]$).
- **Statement discrepancy**: Under $l_i \sim \mathcal{N}(0, \rho^2 \sigma_{li}^2)$, the law of
  $l_i$ is symmetric around $0$ ($-l_i \stackrel{d}{=} l_i$), so the odd moment
  $\mathbb{E}[l_i \lvert l_i \rvert]$ vanishes identically and
  $\mathrm{Cov}(D_i, T_{i,j}) = 0$ for all $\rho \in [-1, 1]$ under the literal $\lvert l_i \rvert$
  shift in `main.tex:305`.
- **Formal counterexample & repair**:
  - Counterexample: [`erratum_latent_factor_abs_gaussian_counterexample`](Papers/arxiv_2106_10349/TwoStageOptimality.lean#L622-L684)
    instantiates `ProbabilityTheory.gaussianReal` on the product Gaussian space of `main.tex:304-308`
    and proves `ProbabilityTheory.covariance D T_abs P = 0` for all $\rho \in \mathbb{R}$, alongside
    `ProbabilityTheory.covariance D T_signed P = (ρ * σ_li) ^ 2` when $\lvert l_i \rvert$ is
    replaced by $l_i$.
  - Sharp repair: [`latentFactorCovariance_signed`](Papers/arxiv_2106_10349/TwoStageOptimality.lean#L419-L461)
    and [`gaussianLatentFactor_covariance_signed`](Papers/arxiv_2106_10349/TwoStageOptimality.lean#L494-L517)
    prove $\mathrm{Cov}(D_i, T_{i,j}) = \rho \sigma_l^2$ under the signed latent-factor coupling
    $T_{i,j} = \mu_{i,j} + \rho l_i + \varepsilon_{i,j}$ (positive for $\rho > 0$, zero for
    $\rho = 0$, negative for $\rho < 0$).
