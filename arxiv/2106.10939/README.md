# Asymptotic Genealogies for a Class of Generalized Wright–Fisher Models (`arXiv:2106.10939v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Thierry Huillet and Martin Möhle, *"Asymptotic genealogies for a class of generalized Wright–Fisher models"* (`arXiv:2106.10939v2`, `main.tex`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Overview

The paper studies exchangeable Cannings population models of fixed size $N$ whose offspring counts $(\nu_1, \dots, \nu_N)$ follow a symmetric multinomial distribution mixed by random simplex weights $W_i = X_i / (X_1 + \dots + X_N)$, where $(X_i)_{i \ge 1}$ are i.i.d. strictly positive random variables. Assuming regular tail variation $\mathbb{P}(X > x) \sim x^{-\alpha}\ell(x)$ as $x \to \infty$ for $\alpha \ge 0$ and a slowly varying function $\ell$, Theorem 1 establishes a complete six-regime classification of the asymptotic genealogies and pair coalescence probabilities $c_N$:

1. **Finite second moment ($\mathbb{E}[X^2] < \infty$, in particular $\alpha > 2$)**: attraction to the continuous-time Kingman coalescent with $c_N \sim \mathbb{E}[X^2] / (\mu^2 N)$, where $\mu = \mathbb{E}[X]$.
2. **Boundary $\alpha = 2$**: attraction to the continuous-time Kingman coalescent with $c_N \sim (\int_0^N 2t\mathbb{P}(X > t)\,\mathrm{d}t) / (\mu^2 N)$, and $c_N \sim 2\ell^*(N) / (\mu^2 N)$ when $\ell^*(\infty) = \infty$ (where $\ell^*(x) = \int_1^x (\ell(t)/t)\,\mathrm{d}t$).
3. **Heavy-tailed finite mean ($1 < \alpha < 2$)**: attraction to the continuous-time $\mathrm{Beta}(2 - \alpha, \alpha)$-coalescent with $c_N \sim \Gamma(2 - \alpha)\Gamma(\alpha + 1)\ell(N) / (\mu^\alpha N^{\alpha - 1})$.
4. **Boundary $\alpha = 1$**: attraction to the continuous-time Bolthausen–Sznitman coalescent with $c_N \to 0$; when $\mathbb{E}[X] = \infty$, $a_N \to \infty$, and $\ell^*(a_N) \sim a_N / N$, $c_N \sim \ell(a_N)/\ell^*(a_N) \sim N\ell(a_N)/a_N$, whereas when $\mathbb{E}[X] < \infty$, $c_N \sim \ell(N)/\mu$.
5. **Infinite-mean heavy tail ($0 < \alpha < 1$)**: attraction to the discrete-time Poisson–Dirichlet $\mathrm{PD}(\alpha, 0)$-coalescent with $c_N \to 1 - \alpha$.
6. **Slowly varying tail ($\alpha = 0$)**: attraction to the discrete-time star-shaped coalescent with $c_N \to 1$.

The formalization covers all definitions, lemmas, Theorem 1 (all six regimes), Section 2 Remarks 1–2, all six Section 3 examples (Pareto, log-power slowly varying tails, Yule–Simon, Sibuya and $\alpha$-stable laws, a discrete PGF family, and the boundary $\alpha = 0$ law $\mathbb{P}(X > x) = (1 + \log x)^{-\beta}$), all Section 4 proof lemmas and Remark 4, Appendix Lemmas 4–5 and Corollary 1, and five localized source clarifications with both formal counterexample/impossibility theorems and sharp repaired theorems (see `## Formalization Notes` below).

## Source & Attribution

- **Title**: *Asymptotic genealogies for a class of generalized Wright–Fisher models*
- **Author(s)**: Thierry Huillet, Martin Möhle
- **Copyright**: Copyright © 2021 Thierry Huillet, Martin Möhle (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.10939 (`arXiv:2106.10939v2`); arXiv math.PR (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

### Reusable `PaperLib/` Foundations

- `PaperLib/Analysis/Asymptotics/KaramataIntegral.lean`: uniform-moment-ratio sequence Karamata integral theorems for slowly and regularly varying functions at $0^+$ and $\infty$.
- `PaperLib/Analysis/Asymptotics/MonotoneDensityZero.lean`: zero-side monotone density theorem for Laplace–Stieltjes transforms $G(x) = \int_{(x, x_0)} g(t)\,\mathrm{d}t$.
- `PaperLib/Probability/Moments/LaplaceMoments.lean`: Laplace-transform differentiation and factorial/power moment identities for nonnegative random variables.
- `PaperLib/Probability/Moments/BinghamDoney.lean`: Bingham–Doney Tauberian equivalence between regular tail variation and Laplace-transform expansion at $0^+$.
- `PaperLib/Probability/MarkovProcess/Coalescent/Basic.lean`: partitions of `Fin n`, merger block sizes, and discrete coalescent transition matrices.
- `PaperLib/Probability/MarkovProcess/Coalescent/Family.lean`: consistency and projective families of $\Xi$-coalescent transition matrices.
- `PaperLib/Probability/MarkovProcess/Coalescent/Cannings.lean`: exchangeable Cannings models, factorial moments, and collision probabilities $\Phi_j^{(N)}(k_1, \dots, k_j)$.
- `PaperLib/Probability/MarkovProcess/Coalescent/Exchangeable.lean`: exchangeable probability vectors on the $(N - 1)$-simplex and mixed multinomial Cannings offspring laws.
- `PaperLib/Probability/MarkovProcess/Coalescent/JumpPathLaw.lean`: finite-dimensional jump-chain laws and continuous-time Markov jump processes for $\Xi$-coalescents.
- `PaperLib/Probability/MarkovProcess/Coalescent/Convergence.lean`: weak convergence of rescaled Cannings genealogical block-counting processes to continuous-time and discrete-time $\Xi$-coalescents.
- `PaperLib/Probability/MarkovProcess/Coalescent/DomainOfAttraction.lean`: domains of attraction (`InContinuousDomainOfAttraction`, `InDiscreteDomainOfAttraction`) for Kingman, $\mathrm{Beta}(2 - \alpha, \alpha)$, Bolthausen–Sznitman, Poisson–Dirichlet $\mathrm{PD}(\alpha, 0)$, and star-shaped coalescents.

### Paper Modules (`namespace Papers.arxiv_2106_10939`)

- `Papers/arxiv_2106_10939/Model.lean`: i.i.d. positive sequences (`IsIIDPosSeq`), partial sums $S_N$, simplex weights $W_i = X_i / S_N$, mixed multinomial offspring distribution (`offspringLaw`), collision probabilities (`modelPhi`), coalescence probability $c_N$ (`modelCoalescenceProb`), effective population size $N_e = 1 / c_N$ (`modelEffectivePopSize`), regular tail variation (`HasRegularTail`), and $\ell^*(x) = \int_1^x (\ell(t)/t)\,\mathrm{d}t$ (`logIntegralStar`).
- `Papers/arxiv_2106_10939/WeightMoments.lean`: Section 4 Lemmas 1–3 (including Eqs. (9)–(11)), Appendix Lemma 4 and Remark 5, and Appendix Lemma 5 & Corollary 1 with counterexamples and uniform-bound repairs.
- `Papers/arxiv_2106_10939/KingmanRegime.lean`: Theorem 1(i) ($\mathbb{E}[X^2] < \infty$ and $\alpha > 2$).
- `Papers/arxiv_2106_10939/KingmanBoundary.lean`: Theorem 1(ii) ($\alpha = 2$, unconditional Kingman attraction with $\int_0^N 2t\mathbb{P}(X > t)\,\mathrm{d}t$ scaling and sharp $\ell^*(\infty) = \infty$ regime).
- `Papers/arxiv_2106_10939/KingmanCounterexample.lean`: explicit counterexample to Theorem 1(ii) at $\alpha = 2$ with $\mathbb{E}[X^2] < \infty$.
- `Papers/arxiv_2106_10939/BetaRegime.lean`: Theorem 1(iii) ($1 < \alpha < 2$, $\mathrm{Beta}(2 - \alpha, \alpha)$-coalescent).
- `Papers/arxiv_2106_10939/BolthausenSetup.lean`: Theorem 1(iv) finite-mean subcase ($\alpha = 1$, $\mathbb{E}[X] < \infty$) and Karamata/Potter-bound setup for infinite mean.
- `Papers/arxiv_2106_10939/BolthausenRegime.lean`: Theorem 1(iv) ($\alpha = 1$, unconditional Bolthausen–Sznitman attraction, $c_N \to 0$, and infinite-mean $a_N$ scaling) and repaired Remark 4 (Section 4).
- `Papers/arxiv_2106_10939/BolthausenCounterexamples.lean`: counterexamples to Theorem 1(iv) at $\alpha = 1$ with $\mathbb{E}[X] < \infty$ and to the $\alpha \in (0, 1)$ typo in Remark 4 (Section 4).
- `Papers/arxiv_2106_10939/DiscreteRegime.lean`: Theorem 1(v) ($0 < \alpha < 1$, discrete-time $\mathrm{PD}(\alpha, 0)$-coalescent) and Theorem 1(vi) ($\alpha = 0$, discrete-time star-shaped coalescent).
- `Papers/arxiv_2106_10939/ExamplesContinuous.lean`: Section 3 Examples 1, 2, and 6 (Pareto, log-power slowly varying tails, and $\mathbb{P}(X > x) = (1 + \log x)^{-\beta}$).
- `Papers/arxiv_2106_10939/ExamplesDiscrete.lean`: Section 3 Example 3 (Yule–Simon distribution: exact PMF, falling factorial moments, mean, second moment, and all five coalescent regimes).
- `Papers/arxiv_2106_10939/ExamplesDiscreteSibuya.lean`: Section 3 Examples 4 and 5 (Sibuya and $\alpha$-stable laws with Lévy witness at $\alpha = 1/2$, and discrete PGF $f(s) = (b+1)s + b((1-s)^\alpha - 1)$).
- `Papers/arxiv_2106_10939/MainTheoremAndRemarks.lean`: unified six-regime Theorem 1 (`IsIIDPosSeq.theorem1`), effective population size summary (`modelPhi_coalescent_summary`), and Section 2 Remarks 1 and 2.

## Source Correspondence

| Source (`main.tex`) | Lean Declaration (`Papers.arxiv_2106_10939.*`) | Module |
|---|---|---|
| §1 Eqs. (1)–(5) (lines 166–304) | `IsIIDPosSeq`, `partialSum`, `simplicialWeight`, `offspringLaw`, `modelPhi`, `modelCoalescenceProb`, `modelEffectivePopSize` | `Model.lean` |
| §1 Definition 1 (lines 342–357) | `ProbabilityTheory.InContinuousDomainOfAttraction`, `ProbabilityTheory.InDiscreteDomainOfAttraction` | `DomainOfAttraction.lean` |
| §2 Eqs. (6)–(7) (lines 387–417) | `HasRegularTail`, `logIntegralStar` | `Model.lean` |
| §2 Theorem 1(i) (lines 418–426) | `IsIIDPosSeq.theorem1_part_i_of_integrable_sq`, `IsIIDPosSeq.theorem1_part_i_of_hasRegularTail` | `KingmanRegime.lean` |
| §2 Theorem 1(ii) (lines 427–432) | `IsIIDPosSeq.theorem1_part_ii_unconditional_kingman`, `IsIIDPosSeq.theorem1_part_ii_divergent`, `exists_counterexample_theorem1_ii_finite_second_moment` | `KingmanBoundary.lean`, `KingmanCounterexample.lean` |
| §2 Theorem 1(iii) (lines 433–440) | `IsIIDPosSeq.inContinuousDomainOfAttraction_beta_of_hasRegularTail`, `IsIIDPosSeq.isEquivalent_modelCoalescenceProb_of_hasRegularTail_Ioo`, `IsIIDPosSeq.tendsto_modelCoalescenceProb_zero_of_hasRegularTail_Ioo` | `BetaRegime.lean` |
| §2 Theorem 1(iv) (lines 441–447) | `IsIIDPosSeq.inContinuousDomainOfAttraction_bolthausenSznitman_of_hasRegularTail`, `IsIIDPosSeq.isEquivalent_modelCoalescenceProb_of_hasRegularTail_one_infinite_mean`, `IsIIDPosSeq.isEquivalent_modelCoalescenceProb_of_hasRegularTail_one_integrable`, `exists_counterexample_theorem1_iv_finite_mean` | `BolthausenSetup.lean`, `BolthausenRegime.lean`, `BolthausenCounterexamples.lean` |
| §2 Theorem 1(v)–(vi) (lines 448–462) | `IsIIDPosSeq.inDiscreteDomainOfAttraction_poissonDirichletZero_of_hasRegularTail`, `IsIIDPosSeq.inDiscreteDomainOfAttraction_starShaped_of_hasRegularTail`, `IsIIDPosSeq.theorem1` | `DiscreteRegime.lean`, `MainTheoremAndRemarks.lean` |
| §2 Remarks 1 & 2 (lines 491–524) | `remark1_const_slowlyVarying`, `harmonicTailMeasure_bolthausenSznitman`, `remark2_counterexample_inv_partialSum`, `remark2_u_gt_delta_irrelevant` | `MainTheoremAndRemarks.lean` |
| §3 Example 1 (lines 551–594) | `pareto_regime_gt_two`, `pareto_regime_two`, `pareto_regime_Ioo_one_two`, `pareto_regime_one`, `pareto_regime_Ioo_zero_one` | `ExamplesContinuous.lean` |
| §3 Example 2 (lines 598–626) | `logPower_regime_gt_two`, `logPower_regime_two`, `logPower_regime_Ioo_one_two`, `logPower_regime_one`, `logPower_regime_Ioo_zero_one`, `logPower_regime_zero`, `exists_logPower_model`, `not_hasRegularTail_zero_logPower_of_one_le` | `ExamplesContinuous.lean` |
| §3 Example 3 (lines 628–673) | `yuleSimon_regime_gt_two`, `yuleSimon_regime_two`, `yuleSimon_regime_Ioo_one_two`, `yuleSimon_regime_one`, `yuleSimon_regime_Ioo_zero_one` | `ExamplesDiscrete.lean` |
| §3 Example 4 (lines 674–697) | `sibuya_regime_Ioo_zero_one`, `hasRegularTail_of_laplaceX_exp_neg_rpow`, `alphaStable_regime_Ioo_zero_one`, `levyHalf_regime_Ioo_zero_one` | `ExamplesDiscreteSibuya.lean` |
| §3 Example 5 (lines 698–716) | `example5_regime_Ioo_one_two` | `ExamplesDiscreteSibuya.lean` |
| §3 Example 6 (lines 719–724) | `logInvTail_regime_zero` | `ExamplesContinuous.lean` |
| §4 Lemmas 1–3, Eqs. (9)–(11) (lines 731–957) | `IsIIDPosSeq.exists_prob_partialSum_le_pow`, `IsIIDPosSeq.isEquivalent_integral_div_add_rpow`, `IsIIDPosSeq.integral_prod_simplicialWeight_eq`, `IsIIDPosSeq.isEquivalent_integral_prod_simplicialWeight_Ioo` | `WeightMoments.lean` |
| §4 Remark 4 (lines 1425–1438) | `IsIIDPosSeq.isEquivalent_modelPhi_of_hasRegularTail_one_infinite_mean`, `exists_counterexample_section4_remark` | `BolthausenRegime.lean`, `BolthausenCounterexamples.lean` |
| Appendix Lemma 4 & Remark 5 (lines 1489–1500) | `tendsto_monotoneDensityZero_tail`, `tendsto_monotoneDensityZero_Ioi`, `tendsto_monotoneDensityZero_deriv` | `WeightMoments.lean` |
| Appendix Lemma 5 & Corollary 1 (lines 1547–1620) | `karamata_slowlyVarying_integral_seq_atZero`, `karamata_slowlyVarying_integral_seq_atTop`, `karamata_regularlyVarying_integral_seq_atZero`, `karamata_regularlyVarying_integral_seq_atTop`, `exists_karamatalemma_counterexample`, `exists_karamatacorollary_counterexample` | `WeightMoments.lean` |

## Formalization Notes

During formalization of `arXiv:2106.10939v2` (`main.tex`), five localized boundary/hypothesis points were identified where the literal compiled statement needs an additional sharp condition or parameter correction. For each item below, the formalization proves both an explicit counterexample or impossibility theorem under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and a sharp repaired theorem used throughout all downstream results.

### 1. Boundary condition $\mathbb{E}[X^2] = \infty$ ($\ell^*(\infty) = \infty$) in Theorem 1(ii) (`main.tex:427–432`, `arXiv:2106.10939v2`)

- **Compiled statement (`main.tex:427–432`)**:
  *"(ii) If (6) holds with $\alpha=2$ then the model is in the domain of attraction of the continuous-time Kingman coalescent and the coalescence probability $c_N$ satisfies $c_N\sim 2\ell^*(N)/(\mu^2N)$ as $N\to\infty$, where $\mu:=\mathbb{E}(X)$ and $\ell^*$ is defined via (7)."*
- **Mathematical note**: At `main.tex:1074–1076`, the proof uses $\int_0^x t\mathbb{P}(X > t)\,\mathrm{d}t \sim \int_1^x \ell(t)/t\,\mathrm{d}t = \ell^*(x)$ as $x \to \infty$. When $\ell$ is locally integrable on $[1, \infty)$ and $\int_1^\infty (\ell(t)/t)\,\mathrm{d}t < \infty$ (equivalently $\mathbb{E}[X^2] < \infty$), $\int_0^x 2t\mathbb{P}(X > t)\,\mathrm{d}t \to \mathbb{E}[X^2]$ whereas $2\ell^*(x) \to 2\ell^*(\infty)$, and $\mathbb{E}[X^2]$ depends on the full distribution of $X$ rather than its tail factor $\ell$ alone. For $\mathbb{P}(X > x) = x^{-2}(1 + \log x)^{-2}$ ($x \ge 1$, $1$ for $x < 1$), we have $\ell(x) = (1 + \log x)^{-2}$ ($x \ge 1$), $\ell^*(x) = 1 - (1 + \log x)^{-1} \to 1$, and $\mathbb{E}[X^2] = 3 \ne 2 = 2\ell^*(\infty)$, so $c_N \sim 3 / (\mu^2 N) \not\sim 2\ell^*(N) / (\mu^2 N)$. Unconditional Kingman attraction and $c_N \sim (\int_0^N 2t\mathbb{P}(X > t)\,\mathrm{d}t) / (\mu^2 N)$ remain valid for every $\alpha = 2$ regular-tail model.
- **Formalized counterexample (`KingmanCounterexample.lean`)**: `Papers.arxiv_2106_10939.exists_counterexample_theorem1_ii_finite_second_moment`.
- **Sharp repaired theorems (`KingmanBoundary.lean`, `MainTheoremAndRemarks.lean`)**: `Papers.arxiv_2106_10939.IsIIDPosSeq.not_integrable_sq_iff_tendsto_logIntegralStar_atTop`, `IsIIDPosSeq.theorem1_part_ii_unconditional_kingman`, `IsIIDPosSeq.isEquivalent_modelCoalescenceProb_of_hasRegularTail_two`, `IsIIDPosSeq.theorem1_part_ii_divergent`, and `IsIIDPosSeq.isEquivalent_modelCoalescenceProb_of_hasRegularTail_two_divergent`.

### 2. Boundary conditions $\mathbb{E}[X] = \infty$ ($\ell^*(\infty) = \infty$) and $a_N \to \infty$ in Theorem 1(iv) (`main.tex:441–447`, `arXiv:2106.10939v2`)

- **Compiled statement (`main.tex:441–447`)**:
  *"(iv) If (6) holds with $\alpha=1$, then the model is in the domain of attraction of the continuous-time Bolthausen–Sznitman coalescent. If $(a_N)_{N\in\mathbb{N}}$ is a sequence of positive real numbers satisfying $\ell^*(a_N)\sim a_N/N$ as $N\to\infty$, where $\ell^*$ is defined via (7), then the coalescence probability $c_N$ satisfies $c_N\sim\ell(a_N)/\ell^*(a_N)\sim N\ell(a_N)/a_N$ as $N\to\infty$."*
- **Mathematical note**: Two boundary conditions are needed for the scaling formula $c_N \sim \ell(a_N)/\ell^*(a_N) \sim N\ell(a_N)/a_N$:
  1. **Infinite mean ($\mathbb{E}[X] = \infty$, equivalently $\ell^*(\infty) = \infty$)**: At `main.tex:1312–1315`, the proof uses $\int_0^x \mathbb{P}(X > t)\,\mathrm{d}t \sim \int_1^x \ell(t)/t\,\mathrm{d}t = \ell^*(x)$ as $x \to \infty$. When $\mathbb{E}[X] = \int_0^\infty \mathbb{P}(X > t)\,\mathrm{d}t < \infty$ (implying $\ell^*(\infty) < \infty$ when $\ell$ is locally integrable on $[1, \infty)$), $\int_0^x \mathbb{P}(X > t)\,\mathrm{d}t \to \mu = \mathbb{E}[X]$ while $\ell^*(x) \to \ell^*(\infty)$. Any sequence $a_N \sim \ell^*(\infty) N$ satisfies $\ell^*(a_N) \sim a_N / N$ and $\ell(a_N)/\ell^*(a_N) \sim \ell(N)/\ell^*(\infty)$, whereas $c_N \sim \ell(N)/\mu$, and $\ell^*(\infty)$ need not equal $\mu$. For $\mathbb{P}(X > x) = x^{-1}(1 + \log x)^{-2}$ ($x \ge 1$, $1$ for $x < 1$) with $a_N = \max(1, N)$, $\ell^*(a_N) \sim a_N / N$ holds with $\ell^*(\infty) = 1$ and $\mu = 2$, yielding $c_N / (\ell(a_N)/\ell^*(a_N)) \to 1/2 \ne 1$.
  2. **Divergence $a_N \to \infty$**: Even when $\mathbb{E}[X] = \infty$, because $\ell^*(1) = \int_1^1 (\ell(t)/t)\,\mathrm{d}t = 0$, the asymptotic relation $\ell^*(a_N) \sim a_N / N$ admits spurious roots $a_N \to 1^+$. For example, when $\ell \equiv 1$ (so $\ell^*(x) = \log x$), the positive sequence $a_N = 1 + 1/(N + 1) \to 1^+$ satisfies $\ell^*(a_N) = \log(1 + 1/(N + 1)) \sim 1/N \sim a_N / N$, yet $\ell(a_N)/\ell^*(a_N) \sim N \to \infty$ rather than $c_N \to 0$. Requiring $a_N \to \infty$ excludes this spurious branch near $1$.

  Unconditional Bolthausen–Sznitman attraction and $c_N \to 0$ remain valid for all $\alpha = 1$ regular-tail models.
- **Formalized counterexample (`BolthausenCounterexamples.lean`)**: `Papers.arxiv_2106_10939.exists_counterexample_theorem1_iv_finite_mean`.
- **Sharp repaired theorems (`BolthausenSetup.lean`, `BolthausenRegime.lean`, `MainTheoremAndRemarks.lean`)**: `IsIIDPosSeq.inContinuousDomainOfAttraction_bolthausenSznitman_of_hasRegularTail`, `IsIIDPosSeq.tendsto_modelCoalescenceProb_zero_of_hasRegularTail_one`, `IsIIDPosSeq.exists_seq_logIntegralStar_isEquivalent_div`, `IsIIDPosSeq.isEquivalent_modelCoalescenceProb_of_hasRegularTail_one_infinite_mean`, and `IsIIDPosSeq.isEquivalent_modelCoalescenceProb_of_hasRegularTail_one_integrable`.

### 3. Parameter regime typo ($\alpha \in (0, 1)$ vs. $\alpha = 1$) in Remark 4 (Section 4, `main.tex:1425–1438`, `arXiv:2106.10939v2`)

- **Compiled statement (`main.tex:1425–1438`)**:
  *"Suppose that (6) holds with $\alpha\in(0,1)$. Using the same techniques as in the previous proof, it follows for all $j\in\mathbb{N}$ and $k_1,\ldots,k_j\ge 2$ that $\Phi_j^{(N)}(k_1,\ldots,k_j) = (N)_j\mathbb{E}(W_1^{k_1}\cdots W_j^{k_j}) \sim \frac{\Gamma(j)\Gamma(k_1-1)\cdots\Gamma(k_j-1)}{\Gamma(k)}c_N^j$, $N\to\infty$, where $c_N\sim N\ell(a_N)/a_N\sim\ell(a_N)/\ell^*(a_N)\to 0$ as $N\to\infty$."*
- **Mathematical note**: When $\alpha \in (0, 1)$, $c_N \to 1 - \alpha \ne 0$ and $\Phi_j^{(N)}(k_1, \dots, k_j)$ converges to the positive discrete-time $\mathrm{PD}(\alpha, 0)$ limit $\alpha^{j-1} \frac{\Gamma(j)}{\Gamma(k)} \prod_{i=1}^j \frac{\Gamma(k_i - \alpha)}{\Gamma(1 - \alpha)}$ rather than decaying as $c_N^j \to 0$. For the Pareto$(1, 1/2)$ distribution ($\alpha = 1/2$, $\ell \equiv 1$), $c_N \to 1/2 \ne 0$ and $\Phi_1^{(N)}(3) \to 3/8 \ne 1/4 = \frac{\Gamma(1)\Gamma(2)}{\Gamma(3)} c_\infty^1$. The multi-block asymptotic belongs instead to the preceding proof's regime $\alpha = 1$ (with $\mathbb{E}[X] = \infty$). (In the preceding line `main.tex:1418`, $\Phi_2^{(N)}(k_1, \dots, k_j)/c_N \to 0$ likewise has a minor subscript typo for $\Phi_j^{(N)}(k_1, \dots, k_j)/c_N \to 0$.)
- **Formalized counterexample (`BolthausenCounterexamples.lean`)**: `Papers.arxiv_2106_10939.exists_counterexample_section4_remark`.
- **Sharp repaired theorems (`BolthausenRegime.lean`)**: `IsIIDPosSeq.isEquivalent_modelPhi_of_hasRegularTail_one_infinite_mean` and `IsIIDPosSeq.tendsto_modelPhi_div_of_hasRegularTail_one`.

### 4. Uniform moment-ratio bound across $N$ in Appendix Lemma 5 (`main.tex:1547–1564`) and Appendix Corollary 1 (`main.tex:1597–1610`, `arXiv:2106.10939v2`)

- **Compiled statement (`main.tex:1547–1564`, `1597–1610`)**:
  Appendix Lemma 5 assumes that $g_N : (0, \infty) \to [0, \infty)$ satisfies $0 < \int_0^\infty g_N(t)\,\mathrm{d}t < \infty$, $\int_0^a t^{-\eta} g_N(t)\,\mathrm{d}t < \infty$, and $\int_a^\infty t^\eta g_N(t)\,\mathrm{d}t < \infty$ for each $N \in \mathbb{N}$, concluding $\int_0^\infty L(x_N t) g_N(t)\,\mathrm{d}t \sim L(x_N) \int_0^\infty g_N(t)\,\mathrm{d}t$ as $N \to \infty$ (with $x_N \to 0$ or $x_N \to \infty$). Appendix Corollary 1 similarly assumes only $0 < \int_0^\infty t^\eta f_N(t)\,\mathrm{d}t < \infty$ for each $N \in \mathbb{N}$ and $\eta \in (\gamma - \varepsilon, \gamma + \varepsilon)$, concluding $\int_0^\infty \varphi(x_N t) f_N(t)\,\mathrm{d}t \sim \varphi(x_N) \int_0^\infty t^\gamma f_N(t)\,\mathrm{d}t$.
- **Mathematical note**: Pointwise finiteness for each fixed $N$ does not prevent the normalized measures $g_N(t)\,\mathrm{d}t / \int_0^\infty g_N(s)\,\mathrm{d}s$ from concentrating at rapidly shrinking scales $t \to 0^+$ where $L(x_N t) / L(x_N)$ fails to tend to $1$. With the bounded slowly varying function $L(u) = (1 + |\log u|)^{-1} \in (0, 1]$, $x_N = (N + 1)^{-1} \to 0^+$, and $g_N = \mathbf{1}_{[b_N, 2b_N]}$ where $b_N = \mathrm{e}^{-(N + 1)^2}$, all pointwise integrability hypotheses hold while $\int_0^\infty L(x_N t) g_N(t)\,\mathrm{d}t / (L(x_N) \int_0^\infty g_N(t)\,\mathrm{d}t) \to 0 \ne 1$. Adding a uniform normalized moment-ratio bound $\int_0^a t^{-\eta} g_N(t)\,\mathrm{d}t \le C \int_0^\infty g_N(t)\,\mathrm{d}t$ and $\int_a^\infty t^\eta g_N(t)\,\mathrm{d}t \le C \int_0^\infty g_N(t)\,\mathrm{d}t$ (respectively $\int_0^\infty t^{\gamma \pm \eta} f_N(t)\,\mathrm{d}t \le C \int_0^\infty t^\gamma f_N(t)\,\mathrm{d}t$ in Corollary 1), together with the standard Karamata boundedness-away-from-the-limit hypothesis on $L$ (boundedness on compact intervals away from $0$ or $\infty$), repairs both statements and holds in every Section 4 application.
- **Formalized counterexamples (`KaramataIntegral.lean`, `WeightMoments.lean`)**: `Asymptotics.exists_not_isEquivalent_integral_mul_seq_without_uniform_bound` (`KaramataIntegral.lean`), `Papers.arxiv_2106_10939.exists_karamatalemma_counterexample`, and `Papers.arxiv_2106_10939.exists_karamatacorollary_counterexample` (`WeightMoments.lean`).
- **Sharp repaired theorems (`KaramataIntegral.lean`, `WeightMoments.lean`)**: `Asymptotics.IsSlowlyVaryingAtZero.isEquivalent_integral_mul_seq`, `Asymptotics.IsSlowlyVarying.isEquivalent_integral_mul_seq`, `Asymptotics.IsRegularlyVaryingAtZero.isEquivalent_integral_mul_seq`, and `Asymptotics.IsRegularlyVarying.isEquivalent_integral_mul_seq` (`KaramataIntegral.lean`), recalled in `WeightMoments.lean` as `Papers.arxiv_2106_10939.karamata_slowlyVarying_integral_seq_atZero`, `karamata_slowlyVarying_integral_seq_atTop`, `karamata_regularlyVarying_integral_seq_atZero`, and `karamata_regularlyVarying_integral_seq_atTop`.

### 5. Realizability boundary at $\alpha = 0$ in Example 2 (`main.tex:598–626`, `arXiv:2106.10939v2`)

- **Compiled statement (`main.tex:598–626`)**:
  Example 2 fixes $\alpha \ge 0$ and considers a positive random variable $X$ with tail $\mathbb{P}(X > x) \sim x^{-\alpha}\ell(x)$ as $x \to \infty$, where $\ell(x) := c(\log x)^{\beta - 1}$ ($x > 1$) for constants $c > 0$ and $\beta > 0$.
- **Mathematical note**: All six conditional regime results (`logPower_regime_*`) hold under the regular-tail hypothesis `HasRegularTail μ X α (logPowerEll c β)`. At the boundary $\alpha = 0$, however, no probability distribution can satisfy $\mathbb{P}(X > x) \sim c(\log x)^{\beta - 1}$ when $\beta \ge 1$, since $c(\log x)^{\beta - 1}$ does not converge to $0$ as $x \to \infty$ whereas any probability tail satisfies $\mathbb{P}(X > x) \to 0$. Consequently, an actual probability distribution realizing Example 2 exists if and only if $\alpha > 0$ or ($\alpha = 0$ and $0 < \beta < 1$).
- **Formalized impossibility and existence theorems (`ExamplesContinuous.lean`)**: `Papers.arxiv_2106_10939.not_hasRegularTail_zero_logPower_of_one_le` and `Papers.arxiv_2106_10939.exists_logPower_model`.
