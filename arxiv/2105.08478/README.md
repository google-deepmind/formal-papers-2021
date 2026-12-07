# Uncertainty Quantification and Testing in a Stochastic Block Model with Two Unequal Communities

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of J. van Waaij and B. J. K. Kleijn, *"Uncertainty quantification and testing in a stochastic block model with two unequal communities"* (`arXiv:2105.08478v2`, compiled source `withmorepriors.tex`).

## Formalization Notes

The notes below record compiled-source statement discrepancies identified when formalizing J. van Waaij and B. J. K. Kleijn, *"Uncertainty quantification and testing in a stochastic block model with two unequal communities"* (`arXiv:2105.08478v2`, `withmorepriors.tex`), together with Lean 4 counterexamples constructed under all standing hypotheses of the paper and the amended hypotheses under which the proofs hold.

### 1. Homogeneous Stratum $m = 0$ in the Hierarchical Prior Normal Form

- **Compiled location**: Section 3, Eq. (5) (`withmorepriors.tex:633-638`).
- **Note**: Eq. (5) indexes the smallest community size over $m = 1, \ldots, \lfloor n/2 \rfloor$, omitting $m = 0$. However, the standing definition of the identifiable parameter space $\Theta_n = \bigcup_{m=0}^{\lfloor n/2 \rfloor} \Theta_{n,m}$ in Section 2 (`withmorepriors.tex:461-473`) explicitly includes $m = 0$ (describing $\Theta_{n,0} = \{(0,\ldots,0)\}$ for testing against the Erdős–Rényi model), Example 3.3 (`withmorepriors.tex:667-669`) takes $m \sim \mathrm{unif}\{0, \ldots, \lfloor n/2 \rfloor\}$, Examples 3.1 and 3.2 assign strictly positive probability to $m = 0$, and Corollary 6.2 in Section 6 (`withmorepriors.tex:1346-1358`) assumes $m_0, m_1 \in \{0, \ldots, \lfloor n/2 \rfloor\}$.
- **Formalization resolution**: `Papers.arxiv_2105_08478.hierarchicalPrior` in [`HierarchicalPriors.lean`](Papers/arxiv_2105_08478/HierarchicalPriors.lean) indexes $m \in \{0, \ldots, \lfloor n/2 \rfloor\}$ (`Finset.range (n / 2 + 1)`), normalizing properly to $1$ (`sum_hierarchicalPrior`) and agreeing with `bernoulliPrior`, `betaPrior`, and `uniformSizePrior` (`bernoulliPrior_eq_hierarchicalPrior`, `betaPrior_eq_hierarchicalPrior`, `uniformSizePrior_def`).

### 2. Reversed Hellinger-Affinity Inequality in the Dense Phase

- **Compiled locations**:
  - Theorem 4.1 (dense phase, `withmorepriors.tex:788-791`)
  - Corollary 5.2 (dense phase, `withmorepriors.tex:885-888`)
  - Corollary 6.2 (dense phase, `withmorepriors.tex:1354-1356`)
- **Note**: All three dense-phase statements write the condition $c \ge -\log \rho(p_n, q_n)$ (equivalently $\rho(p_n, q_n) \ge e^{-c}$), whereas the proof in Appendix C.3 (`withmorepriors.tex:2273-2277` and `withmorepriors.tex:2358-2383`) upper-bounds $\rho(p_n, q_n)^{n/2}$ by $e^{-cn/2}$, which requires $-\log \rho(p_n, q_n) \ge c$ (i.e., $c \le -\log \rho(p_n, q_n)$). Allowing $c \ge -\log \rho(p_n, q_n)$ permits arbitrarily large $c$ (even when $p_n \neq q_n$ are fixed), driving the claimed upper bounds to $0$ while the true error or non-coverage probabilities remain strictly bounded away from $0$.
- **Compiling counterexamples** (all at `n = 2`, `p = 1 / 2`, `q = 1 / 4`, uniform prior `bernoulliPrior 2 (1 / 2)` with `r = 1 / 2`, `g = 0`, `c = 10`, where `p ≠ q`, `p, q ∈ (0, 1)`, and `-log ρ(1/2, 1/4) ≤ 10`):
  - `Papers.arxiv_2105_08478.dense_bound_counterexample_flipped_ineq` in [`ExactRecovery.lean`](Papers/arxiv_2105_08478/ExactRecovery.lean)
  - `Papers.arxiv_2105_08478.credibleSet_coverage_dense_counterexample_flipped_ineq` in [`CredibleCoverage.lean`](Papers/arxiv_2105_08478/CredibleCoverage.lean)
  - `Papers.arxiv_2105_08478.posteriorOdds_paramStratum_dense_counterexample_flipped_ineq` in [`PosteriorOddsTesting.lean`](Papers/arxiv_2105_08478/PosteriorOddsTesting.lean)
- **Amended theorems**: Replacing $c \ge -\log \rho(p_n, q_n)$ by $c \le -\log \rho(p_n, q_n)$ yields `posterior_erase_dense_le`, `credibleSet_coverage_dense`, and `posteriorOdds_paramStratum_dense_le` (and all prior-specific specializations).

### 3. Beta-Bernoulli Hyperparameter Domain $\alpha, \beta > 0$ and Omitted $n \ge \alpha + \beta - 2$

- **Compiled locations**:
  - Appendix Lemma D.6 (`withmorepriors.tex:2777-2792`)
  - Beta-Bernoulli specializations (Example 3.2) in Theorem 4.1 (`withmorepriors.tex:788-791`), Theorem 4.2 (`withmorepriors.tex:835-845`), Corollary 5.2 (`withmorepriors.tex:885-888`), Corollary 5.4 (`withmorepriors.tex:917-929`), and Corollary 6.2 (`withmorepriors.tex:1354-1356`)
- **Note**:
  1. Appendix Lemma D.6 assumes $\alpha, \beta > 0$ and $n \ge \alpha + \beta - 2$, rewriting Gamma products via binomial expressions `binom(n + α + β - 2, m + α - 1)` (`withmorepriors.tex:2787`) and bounding their inverse reciprocals from below. When $0 < \alpha, \beta < 1$, the lower argument $m + \alpha - 1$ becomes negative at $m = 0$, and the ratio between strata $m_1 = 0$ and $m_2 = 1$ diverges as $\alpha, \beta \to 0^+$ (for instance, at $n = 2$ with $\alpha = \beta = a > 0$, `betaPrior_two_symm_ratio` shows the prior ratio equals $(a + 1) / a$, exceeding $(2e)^2$ when $a = 1 / 100$).
  2. Moreover, the five main-text Beta-Bernoulli specializations (Example 3.2, `withmorepriors.tex:654`) state only $\alpha, \beta > 0$ and omit the sample-size condition $n \ge \alpha + \beta - 2$. Even when $1 \le \alpha, \beta$, when $n < \alpha + \beta - 2$ neither the $(2e)^n$ prior-ratio bound nor the downstream finite-sample Beta bounds hold in general (for instance, at $n = 2$ with $\alpha = a > 0, \beta = 1$, `betaPrior_two_one_ratio` shows the prior ratio equals $1 / a + (a + 1) / 2$, exceeding $(2e)^2$ for large $a$).
- **Compiling counterexamples** (constructed on genuine `ParamSpace 2` models with `p ≠ q`, `p, q ∈ (0, 1)`, covering both `0 < α, β < 1` with `α + β - 2 ≤ n` and `1 ≤ α, β` with `n < α + β - 2`):
  - **Prior ratio**: `betaFoldedRatio_counterexample_of_lt_one`, `betaFoldedRatio_counterexample_of_gt_n` ([`PriorRatioBounds.lean`](Papers/arxiv_2105_08478/PriorRatioBounds.lean)); `betaPrior_ratio_counterexample_of_lt_one`, `betaPrior_ratio_counterexample_of_gt_n` ([`BetaPrior.lean`](Papers/arxiv_2105_08478/BetaPrior.lean))
  - **Exact recovery**: `posterior_erase_dense_beta_counterexample_of_lt_one`, `posterior_erase_dense_beta_counterexample_of_gt_n` ([`ExactRecovery.lean`](Papers/arxiv_2105_08478/ExactRecovery.lean))
  - **Almost-exact recovery**: `posterior_compl_hammingBall_beta_counterexample_of_lt_one`, `posterior_compl_hammingBall_beta_counterexample_of_gt_n` ([`AlmostExactRecovery.lean`](Papers/arxiv_2105_08478/AlmostExactRecovery.lean))
  - **Credible & enlarged credible coverage**: `credibleSet_coverage_dense_beta_counterexample_of_lt_one`, `credibleSet_coverage_dense_beta_counterexample_of_gt_n`, `enlargedCredibleSet_coverage_beta_counterexample_of_lt_one`, `enlargedCredibleSet_coverage_beta_counterexample_of_gt_n` ([`CredibleCoverage.lean`](Papers/arxiv_2105_08478/CredibleCoverage.lean))
  - **Posterior-odds testing**: `posteriorOdds_paramStratum_dense_beta_counterexample_of_lt_one`, `posteriorOdds_paramStratum_dense_beta_counterexample_of_gt_n` ([`PosteriorOddsTesting.lean`](Papers/arxiv_2105_08478/PosteriorOddsTesting.lean))
- **Amended theorems**: Finite-sample Beta-Bernoulli theorems require `1 ≤ α`, `1 ≤ β`, and `α + β - 2 ≤ n` (`betaFoldedRatio_le_two_mul_exp_pow`, `betaPrior_ratio_le`, `posterior_erase_dense_beta`, `posterior_compl_hammingBall_beta_le`, `credibleSet_coverage_dense_beta`, `enlargedCredibleSet_coverage_beta`, `posteriorOdds_paramStratum_dense_beta_le`, and complements). By contrast, the asymptotic `n → ∞` Beta recovery theorems (`recoversExactly_posteriorMode_dense_beta`, `recoversAlmostExactly_beta_of_MNS`) hold for all fixed `α > 0` and `β > 0` (matching Example 3.2 and Theorems 4.1–4.2), since `HasPriorSqrtRatioBound n (betaPrior n α β) (2 + 2 * Real.log 2)` holds for all sufficiently large `n` (`eventually_hasPriorSqrtRatioBound_betaPrior`).

## Source & Attribution

- **Title**: *Uncertainty quantification and testing in a stochastic block model with two unequal communities*
- **Author(s)**: J. van Waaij, B. J. K. Kleijn
- **Copyright**: Copyright © 2021 J. van Waaij, B. J. K. Kleijn (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.08478 (`arXiv:2105.08478v2`, dated 2021-05-18); arXiv math.ST (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

- **Namespace**: All declarations across all 15 submodules live inside `namespace Papers.arxiv_2105_08478`.
- **Compiled-source coverage**: Formalizes all compiled definitions, assumptions, lemmas, propositions, theorems, corollaries, and proofs of `withmorepriors.tex` (Sections 1–6 and Appendices A–D; `%`-commented draft fragments in the source file are excluded). Three compiled-source statement discrepancies are documented and repaired with explicit finite-sample counterexamples in `## Formalization Notes`.
- **Canonical carriers & bridges**:
  - Random graphs and planted bisection laws on `SimpleGraph (Fin n)` bridged directly to `SimpleGraph.inhomogeneousRandomMeasure` (`PaperLib.Probability.Combinatorics.BinomialRandomGraph.Inhomogeneous`), `SimpleGraph.binomialRandom` (`Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs`), and `TauCeti.Combinatorics.SimpleGraph.Measurable`.
  - Parameter geometry bridged to `hammingDist`; Bernoulli Hellinger affinities bridged to `InformationTheory.hellingerAffinity` (`PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds`) and `ProbabilityTheory.bernoulliMeasure`; disagreement edge counts `(S_n, T_n)` bridged to `ProbabilityTheory.binomial`.
  - Beta-Bernoulli priors formulated via `ProbabilityTheory.beta` and `ProbabilityTheory.betaPDFReal`; credible sets, `k`-enlargements, prior predictives, and Bayes posteriors bridged to `PaperLib.Statistics.Bayesian.CredibleConfidence` (`priorPredictive`, `localPriorPredictive`, `IsBayesPosterior`, `enlargeUnder`, `IsCredibleSet`, `IsConfidenceSet`).
- **Joint non-vacuity**: `Papers.arxiv_2105_08478.intended_domain_nonvacuity_witness` in `PosteriorOddsTesting.lean` constructively instantiates the uniform sparse, dense (folded Bernoulli, Beta-Bernoulli, and uniform-on-class-size), enlarged credible-set, and posterior-odds bounds jointly on an unequal-community model (`n = 5`, `m₀ = 2` vs `m₁ = 0`, `p = 1 - 10⁻⁶`, `q = 10⁻⁶`).

## Module Map

| Module | Source Coverage & Contents |
|:--- |:--- |
| [`AffinityBounds.lean`](Papers/arxiv_2105_08478/AffinityBounds.lean) | Appendix D (Lemmas D.1–D.4) bounds, Bernoulli Hellinger affinity + `hellingerAffinity` bridge, Kesten–Stigum equivalences (Eq. (1)) |
| [`PriorRatioBounds.lean`](Papers/arxiv_2105_08478/PriorRatioBounds.lean) | Folded Bernoulli and Beta weight-ratio bounds (Appendix D, Lemmas D.5–D.6) + `n = 2` Beta ratio identities & counterexamples |
| [`ParamSpace.lean`](Papers/arxiv_2105_08478/ParamSpace.lean) | Identifiable parameter space $\Theta_n$, strata $\Theta_{n,m}$, symmetrized Hamming metric/balls/shells, $V_{ab}$, $|D_1|, |D_2|$ |
| [`GraphLaw.lean`](Papers/arxiv_2105_08478/GraphLaw.lean) | Planted bisection edge probabilities, likelihood, `graphMeasure`, `inhomogeneousRandomMeasure`/`binomialRandom` bridges, `graphKernel` |
| [`BayesianModel.lean`](Papers/arxiv_2105_08478/BayesianModel.lean) | `IsPrior`/`IsPosPrior`, `priorMeasure`, predictives, `posteriorMass`, `posteriorMeasure`, `posteriorKernel`, `n = 2` formulas |
| [`BayesDisintegration.lean`](Papers/arxiv_2105_08478/BayesDisintegration.lean) | Bayes disintegration, `CredibleConfidence` predictive/posterior bridges, `RecoversExactly`/`RecoversAlmostExactly`, Kleijn's lemma |
| [`HierarchicalPriors.lean`](Papers/arxiv_2105_08478/HierarchicalPriors.lean) | Hierarchical normal form, folded Bernoulli(`r`) prior + `binomial` folding law, uniform-on-class-size prior |
| [`LikelihoodRatioTest.lean`](Papers/arxiv_2105_08478/LikelihoodRatioTest.lean) | Disagreement counts `(S_n, T_n)` joint `binomial` laws, likelihood ratio, graph `hellingerAffinity`, pairwise testing power |
| [`BetaPrior.lean`](Papers/arxiv_2105_08478/BetaPrior.lean) | `IsPosPrior` completions, Beta-Bernoulli prior + mixture integral, repaired `(2 e)^n` bound, `HasPriorSqrtRatioBound` |
| [`PosteriorConcentration.lean`](Papers/arxiv_2105_08478/PosteriorConcentration.lean) | General posterior concentration (Proposition 2.4), Hamming-shell bounds, binomial-exponential tail sum |
| [`Uncertainty.lean`](Papers/arxiv_2105_08478/Uncertainty.lean) | Credible sets, `k`-enlargements, frequentist coverage (Lemmas 5.1 and 5.3), `CredibleConfidence` bridges, posterior odds (Theorem 6.1) |
| [`ExactRecovery.lean`](Papers/arxiv_2105_08478/ExactRecovery.lean) | MAP estimator `posteriorMode`, Theorem 4.1 (uniform, Chernoff–Hellinger, bounded Eq. (2), repaired dense phase), dense-phase counterexamples |
| [`AlmostExactRecovery.lean`](Papers/arxiv_2105_08478/AlmostExactRecovery.lean) | Ball-mode `posteriorBallMode`, Theorem 4.2, direct `(p, q)` Mossel–Neeman–Sly Eq. (1) recovery, Beta counterexamples |
| [`CredibleCoverage.lean`](Papers/arxiv_2105_08478/CredibleCoverage.lean) | Corollaries 5.2 and 5.4 on credible-set and `⌈γ n⌉`-enlarged coverage across all priors + 5 counterexamples |
| [`PosteriorOddsTesting.lean`](Papers/arxiv_2105_08478/PosteriorOddsTesting.lean) | Corollary 6.2 on stratum posterior-odds testing (including `m₀ = 0`), Type II error/power/consistency, 3 counterexamples, `intended_domain_nonvacuity_witness` |

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2105_08478
lake exe axioms --module Papers.arxiv_2105_08478
```
