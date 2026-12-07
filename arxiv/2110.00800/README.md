# State Dependent Performative Prediction with Stochastic Approximation (`arXiv:2110.00800v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Qiang Li and Hoi-To Wai, *State Dependent Performative Prediction with Stochastic Approximation*.

## Formalization Notes

The following discrepancies were identified when formalizing `main.tex` (`arXiv:2110.00800v1`). Each item includes a compiling Lean 4 counterexample in [`ErrataCounterexamples.lean`](Papers/arxiv_2110_00800/ErrataCounterexamples.lean) under the paper's standing assumptions, together with the repaired or explicitly scoped formulation used in the main theorems.

### 1. Assumption 4: Diagonal vs. Off-Diagonal Poisson Equation (`main.tex:370–375`)

- **Note**: The Poisson equation in Assumption 4 (`main.tex:372–374`) asks for a two-argument solution $\widehat{\nabla \ell} \colon \mathbb{R}^d \times \mathsf{Z} \to \mathbb{R}^d$ satisfying
  $$\nabla \ell(\theta'; z) - \nabla f(\theta'; \theta) = \widehat{\nabla \ell}(\theta'; z) - \mathrm{P}_{\theta} \widehat{\nabla \ell}(\theta'; z) \qquad \forall \theta, \theta' \in \mathbb{R}^d,\; z \in \mathsf{Z},$$
  with $\theta'$ and $\theta$ varying independently. However, the proof of Lemma 2 (`main.tex:925`) only evaluates the Poisson equation on the diagonal $\theta' = \theta$. Because $\widehat{\nabla \ell}(\theta'; z)$ omits $\theta$ as an argument, requiring the identity for all $\theta, \theta'$ simultaneously is over-constrained across varying $\theta$: for example, if $\mathrm{P}_\theta(z_0, \cdot)$ is independent of $\theta$ at even a single state $z_0$, then $\widehat{\nabla \ell}(\theta'; z_0) - \mathrm{P}_\theta \widehat{\nabla \ell}(\theta'; z_0)$ is independent of $\theta$ while $\nabla f(\theta'; \theta)$ varies with $\theta$.
- **Counterexample (`erratum_off_diagonal_poisson_impossible` in `ErrataCounterexamples.lean`)**: On $E = \mathbb{R}$, $Z = \mathbb{R}$, taking $\mathcal{D}(\theta) = (1 - \pi(\theta))\delta_0 + \pi(\theta)\delta_1$ with $\pi(\theta) = \frac{2(1+\theta^2)}{6(1+\theta^2)+1}$, a two-point Markov kernel $\mathrm{P}_\theta$ having $\mathcal{D}(\theta)$ as its stationary distribution and $\mathrm{P}_\theta(z, \cdot) = \frac{3}{4}\delta_0 + \frac{1}{4}\delta_1$ for $z \le 0$, and $\ell(\theta; z) = \frac{1}{2}\theta^2 + \theta\,\mathrm{clamp}_{[0,1]}(z)$ satisfies Assumptions 1–6 together with a uniformly bounded $\frac{1}{4}$-smooth diagonal Poisson solution (`IsPoissonSolution`), yet admits no off-diagonal `IsFullPoissonSolution`.
- **Formalization resolution**: [`Defs.lean`](Papers/arxiv_2110_00800/Defs.lean) defines both the diagonal predicate `IsPoissonSolution` (used in `MainLemmas.lean`, `MainTheorem.lean`, and `NonConvex.lean`) and the literal two-parameter predicate `IsFullPoissonSolution` (with `IsFullPoissonSolution.isPoissonSolution`).

### 2. Local Linear-Growth Bound for the Poisson Solution (`main.tex:403–406`)

- **Note**: `main.tex:403–406` states that Assumptions 2, 3, and 5 imply the existence of $\overline{L}, \widehat{L} > 0$ such that
  $$\lVert \nabla \ell(\theta; z) \rVert \le \overline{L}(1 + \lVert \theta - \theta_{\mathrm{PS}} \rVert), \qquad \max\bigl\{\lVert \widehat{\nabla \ell}(\theta; z) \rVert,\, \lVert \mathrm{P}_\theta \widehat{\nabla \ell}(\theta; z) \rVert\bigr\} \le \widehat{L}(1 + \lVert \theta - \theta_{\mathrm{PS}} \rVert).$$
  The first inequality follows unconditionally from Assumptions 1–3 and performative stability of $\theta_{\mathrm{PS}}$ (proved as `norm_gradL_le_linear_growth` in [`Defs.lean`](Papers/arxiv_2110_00800/Defs.lean)). However, on an unbounded state space $\mathsf{Z}$, the second inequality for $\widehat{\nabla \ell}$ and $\mathrm{P}_\theta \widehat{\nabla \ell}$ does not follow from Assumptions 1–6 alone without an additional mixing/boundedness hypothesis.
- **Counterexample (`erratum_unbounded_poisson_solution` in `ErrataCounterexamples.lean`)**: On $E = \mathbb{R}$, $Z = \mathbb{R}$, taking $\mathcal{D}(\theta) = \delta_0$, $\ell(\theta; z) = \frac{1}{2}\theta^2 - \theta \sin z$, and $\mathrm{P}_\theta(z, \cdot) = (1 - (1 + z^2)^{-1})\delta_z + (1 + z^2)^{-1}\delta_0$ satisfies Assumptions 1–6 (including `IsFullPoissonSolution` with $L_{\mathrm{PH}} = 0$ and $\theta_{\mathrm{PS}} = 0$), yet every Poisson equation solution satisfies $h(0, z) = h(0, 0) - (1 + z^2)\sin z$ and violates `HasLocallyBoundedPoisson` for every $\widehat{L} > 0$.
- **Formalization resolution**: `HasLocallyBoundedPoisson` is included explicitly as a hypothesis in [`MainLemmas.lean`](Papers/arxiv_2110_00800/MainLemmas.lean) and [`MainTheorem.lean`](Papers/arxiv_2110_00800/MainTheorem.lean).

### 3. Uniform Boundedness Constant $\overline{\Delta}$ in Lemma 3 and Theorem 1 (`main.tex:441–442, 558–566, 1138–1157`)

- **Note**: In the proof of Lemma 3(i) (`main.tex:1138–1157`), summing the intermediate recursion (`main.tex:1119–1124`) introduces $\sum_{k=1}^t \gamma_k^2$, and `main.tex:1152–1154` replaces $\sum_{s=1}^t (1/2)^{t-s} \sum_{k=1}^s \gamma_k^2$ by $\sum_{\ell=1}^t \gamma_\ell^2 (1/2)^{t-\ell}$ and estimates the resulting bound as
  $$\overline{\Delta}_{\text{paper}} := 3\Delta_0 + \frac{\varsigma}{9\widehat{L}^2}\bigl(2(2\sigma^2 + \mathcal{C}_1) + \tilde{\mu}\widehat{L}\bigr).$$
  For large $\mathcal{C}_1$ or $\widehat{L}$ (and for constant step sizes), the factor $\frac{\varsigma}{9\widehat{L}^2}$ is too small relative to the actual scale $\frac{\varsigma}{\widehat{L}}(\frac{2}{\tilde{\mu}}(2\sigma^2 + \mathcal{C}_1) + \widehat{L})$. As a result, nonnegative sequences satisfying the combined Poisson MSE recursion (`main.tex:550–556`) under the step-size condition of Theorem 1 (`main.tex:429–431`) can exceed both verbatim Lemma 3(i) and the resulting Lemma 3(ii) bound.
- **Counterexample (`erratum_paper_barDelta_and_bdDelta_fail` in `ErrataCounterexamples.lean`)**: For $\tilde{\mu} = 1$, $L = 1$, $\sigma = 1$, $L_{\mathrm{PH}} = 3650$, $\overline{L} = 1$, $\widehat{L} = 100$, the admissible constant step size $\gamma_k = 1 / 15000$, and $\Delta_k = 3(1 - (1499999 / 1500000)^k)$, `Δ` is nonnegative and satisfies the combined Poisson MSE recursion (`main.tex:550–556`) for every $k \ge 1$, while `paperBarDelta` and the verbatim Lemma 3(ii) RHS both stay strictly below $2.9 < \Delta_k$ for all sufficiently large $k$.
- **Formalization resolution**: [`StepSize.lean`](Papers/arxiv_2110_00800/StepSize.lean) defines the amended constant
  $$\overline{\Delta} := 6\Delta_0 + \frac{14\varsigma}{3\widehat{L}}\Bigl(\frac{2}{\tilde{\mu}}(2\sigma^2 + \mathcal{C}_1) + \widehat{L}\Bigr),$$
  and [`MainTheorem.lean`](Papers/arxiv_2110_00800/MainTheorem.lean) proves `ubSeq_bounds` (showing $\Delta_k \le \overline{\Delta}/2 = 3\Delta_0 + \frac{7\varsigma}{3\widehat{L}}(\frac{2}{\tilde{\mu}}(2\sigma^2 + \mathcal{C}_1) + \widehat{L})$, with the factor-of-2 doubling in $\overline{\Delta}$ providing proof slack for Lemma 3(ii)), `lemma_repaired_bdd_part1`, `lemma_repaired_bdd_part2`, and Theorem 1 (`thm_main_bounded_mse`, `thm_main_convergence`, `thm_main_exp_transient`, `cor_main_harmonic_rate`) directly by strong induction on the combined Poisson MSE recursion (`main.tex:550–556`) while retaining the verbatim fluctuation constant `fluctuationConst` ($\mathds{C}$).

### 4. Missing Standing Hypotheses in Corollary 1 (`main.tex:482–488, 720–759`)

- **Note**: The boxed statement of Corollary 1 (`main.tex:482–488`) explicitly lists Assumptions 2', 3', 4, 5, and the biased-drift condition (`main.tex:458–460`), whereas the proof in Appendix B (`main.tex:720–759`, invoking Karimi et al., COLT 2019, Theorem 2) additionally uses: (i) lower boundedness of the performative risk $V$ (`BddBelow`), (ii) the gradient-norm bias upper bound in Appendix B (`main.tex:747–752`, `HasGradBiasUpperBound`), and (iii) uniform boundedness of the Poisson solution (`HasUniformlyBoundedPoisson`); in addition, (iv) for general step-size schedules $\{\gamma_k\}$, the finite-time weighted bound requires a small-step cap and adjacent-ratio bound (`hgamma_cap`, `hgamma_ratio`), whereas for the Corollary 1 schedule $\gamma_k = \alpha / \sqrt{k}$, the $\mathcal{O}((1 + \log K)/\sqrt{K} + c_0)$ rate holds for every $\alpha > 0$ without any small-step cap or adjacent-ratio hypothesis.
- **Counterexamples (`erratum_cor_ncvx_counterexample_unbounded_below` and `erratum_cor_ncvx_counterexample_no_grad_bias_upper_bound` in `ErrataCounterexamples.lean`)**: Explicit controlled Markov SA instances on $E = \mathbb{R}$, $Z = \mathbb{R}$ with $c_0 = 0$ and $\gamma_k = 1 / \sqrt{k + 1}$ satisfy all explicitly listed assumptions of Corollary 1 (and in the second example also $V(\theta) = 1 - \cos \theta \in [0, 2]$), yet keep $\mathbb{E}[\lVert \nabla V(\theta_{\mathsf{K}}) \rVert^2] = 1$ for every $K \ge 1$ when either lower boundedness of $V$ or the Appendix B gradient-norm bias upper bound (`HasGradBiasUpperBound`) is omitted.
- **Formalization resolution**: In [`NonConvex.lean`](Papers/arxiv_2110_00800/NonConvex.lean), the general-schedule bound `nonconvex_markov_sa_weighted_bound` states hypotheses (i)–(iv) explicitly (including `hgamma_cap` and `hgamma_ratio`), while the Corollary 1 theorems `cor_nonconvex_inv_sqrt_rate_prod` and `cor_nonconvex_inv_sqrt_rate_stopping` require only (i)–(iii) and hold for every $\alpha > 0$ on $\gamma_k = \alpha / \sqrt{k}$ (via prefix splitting). [`NonConvexWitness.lean`](Papers/arxiv_2110_00800/NonConvexWitness.lean) constructs a concrete non-convex positive-bias model satisfying them jointly.

## Source & Attribution

- **Title**: *State Dependent Performative Prediction with Stochastic Approximation*
- **Author(s)**: Qiang Li, Hoi-To Wai
- **Copyright**: Copyright © 2021 Qiang Li, Hoi-To Wai (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.00800 (`arXiv:2110.00800`, formalized from `arXiv:2110.00800v1`); arXiv math.OC (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Completeness Notes

The formalization covers all definitions, assumptions, lemmas, theorems, corollaries, and analytical models in `main.tex` (`arXiv:2110.00800v1`), including a self-contained proof of the finite-time biased Markovian stochastic approximation rate underlying Corollary 1. Four statement-level discrepancies identified during formalization (diagonal vs. off-diagonal Poisson equation in Assumption 4, explicit inclusion of the Poisson local linear-growth bound from Section 3, the repaired uniform boundedness constant `barDelta` in Lemma 3 and Theorem 1, and explicit inclusion of `BddBelow`, uniform Poisson boundedness, and the Appendix B gradient-bias upper bound in Corollary 1, plus step-size conditions for general schedules) are documented with compiling counterexamples in `## Formalization Notes`. Empirical simulation figures in Section 5 and Appendix D (Figures 1–4) report numerical experiment plots outside theorem scope, while all underlying analytical models, kernels, utilities, and loss functions are formalized.

## Module Map

### Supporting Foundation Modules (`PaperLib`)

- `PaperLib.Optimization.Performative.Stability`: universe-polymorphic performative risk (`Performative.performativeRisk`), decoupled risk and gradient (`Performative.decoupledRisk`, `Performative.decoupledGrad`), performative stability (`Performative.IsPerformativeStable`), differentiation under the integral sign, global Hilbert-space minimizers, and repeated risk minimization contraction (`Performative.existsUnique_isPerformativeStable`) with critical-threshold sharpness.
- `PaperLib.Probability.StochasticApproximation.RandomizedStopping`: randomized stopping and step-weighted average machinery for non-convex stochastic approximation.

### Paper Modules (`Papers.arxiv_2110_00800`)

- [`../arxiv_2110_00800.lean`](Papers/arxiv_2110_00800/): public export of all paper modules.
- [`Defs.lean`](Papers/arxiv_2110_00800/Defs.lean): controlled Markov SA (`IsControlledMarkovSA`), conditional disintegration and Poisson martingale orthogonality, Ionescu–Tulcea path-space realization (`exists_isControlledMarkovSA`), Assumptions 1–6 and 2'–3', and unconditional linear gradient growth (`norm_gradL_le_linear_growth`).
- [`StepSize.lean`](Papers/arxiv_2110_00800/StepSize.lean): effective monotonicity `effMu`, contraction products `prodFactor`, constants (`constC1`–`constC3`, `paperBarDelta`, `barDelta`, `fluctuationConst`), step-size admissibility (`IsAdmissibleStepSize`), constant and `O(1 / k)` harmonic schedule existence, and Lemma 4 (`sum_sq_mul_prodFactor_le`).
- [`MainLemmas.lean`](Papers/arxiv_2110_00800/MainLemmas.lean): Lemma 1 (`lemma_one_step_square`), iterate square-integrability, iterated MSE expansion (`iterated_mse_expansion`), Lemma 2 (`lemma_poisson_decomp`), and combined Poisson MSE inequality (`poisson_mse_ineq`).
- [`MainTheorem.lean`](Papers/arxiv_2110_00800/MainTheorem.lean): amended Lemma 3 (`lemma_repaired_bdd_part1`, `lemma_repaired_bdd_part2`), Theorem 1 (`thm_main_bounded_mse`, `thm_main_convergence`, `thm_main_exp_transient`), constant step-size rate (`cor_main_const_step_rate`), `O(1 / k)` harmonic rate (`cor_main_harmonic_rate`), and 2D joint satisfiability witness (`exists_thm_main_joint_witness_2d`).
- [`NonConvexScore.lean`](Papers/arxiv_2110_00800/NonConvexScore.lean): mean-field drift `meanFieldGrad`, log-density score gradient `scoreGrad`, performative risk score decomposition (`performativeRisk_grad_eq_add_score`), and derivation of the biased-drift bound (`IsBiasedDrift`) and the Appendix B gradient-norm bias upper bound (`HasGradBiasUpperBound`).
- [`NonConvexRate.lean`](Papers/arxiv_2110_00800/NonConvexRate.lean): integrability, martingale orthogonality (`sa_integrable_and_martingale`), and finite-horizon telescoping (`master_weighted_gradV_sum_le`).
- [`NonConvex.lean`](Papers/arxiv_2110_00800/NonConvex.lean): self-contained finite-time biased Markovian SA bound (Appendix B, `nonconvex_markov_sa_weighted_bound`) and Corollary 1 (`cor_nonconvex_inv_sqrt_rate_prod`, `cor_nonconvex_inv_sqrt_rate_stopping`).
- [`NonConvexWitness.lean`](Papers/arxiv_2110_00800/NonConvexWitness.lean): genuinely non-convex positive-bias joint witness (`exists_cor_ncvx_witness`).
- [`GaussianExample.lean`](Papers/arxiv_2110_00800/GaussianExample.lean): Section 5 & Appendix A.1 Gaussian mean estimation with `AR(1)` controlled Markov feedback, stationary variance reduction, and closed-form Poisson solution.
- [`StrategicBestResponse.lean`](Papers/arxiv_2110_00800/StrategicBestResponse.lean): Example 1 & Appendix A.2/D strategic classification empirical laws, exact best response, RBCD controlled Markov kernel `abrKernel`, path-space realization, and Algorithm 2 minibatch updates.
- [`StrategicClassification.lean`](Papers/arxiv_2110_00800/StrategicClassification.lean): RBCD geometric ergodicity, asymptotic convergence, constructive Poisson series `abrPoissonSol`, and credit-scoring logistic loss (`isStronglyConvexLoss_credLoss`) and quadratic/logistic agent utility models.
- [`ErrataCounterexamples.lean`](Papers/arxiv_2110_00800/ErrataCounterexamples.lean): compiling counterexamples for the four statement discrepancies in `## Formalization Notes`.

## Verification

Verified on the checked-out commit under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

```bash
lake build PaperLib.Optimization.Performative.Stability PaperLib.Probability.StochasticApproximation.RandomizedStopping
lake exe runLinter --no-build PaperLib.Optimization.Performative.Stability PaperLib.Probability.StochasticApproximation.RandomizedStopping
lake env .lake/build/bin/module-system Papers.arxiv_2110_00800 PaperLib.Optimization.Performative.Stability PaperLib.Probability.StochasticApproximation.RandomizedStopping
```
