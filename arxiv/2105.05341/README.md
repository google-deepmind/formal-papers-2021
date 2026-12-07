# An Encoding Approach for Stable Change Point Detection

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the definitions, constructions, algorithms, and asymptotic and finite-sample
theorems in Xiaodong Wang and Fushing Hsieh (2021), *An Encoding Approach for Stable Change Point
Detection* (`arXiv:2105.05341v1`), proved under standard Lean axioms.

## Source & Attribution

- **Title**: *An Encoding Approach for Stable Change Point Detection*
- **Author(s)**: Xiaodong Wang, Fushing Hsieh
- **Copyright**: Copyright © 2021 Xiaodong Wang, Fushing Hsieh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.05341 (`arXiv:2105.05341v1`); arXiv stat.ME (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

- **Theorem 2 (`main.tex`, lines 334–340; proof lines 342–367, `arXiv:2105.05341v1`)**: The printed statement defines $C_i = \{j : \hat{\tau}_i^{(j)} / N \to \gamma_i^* \text{ as } N \to \infty\}$ with $|C_i| \ge 1$ and treats $\hat{\tau}_i^{(j)}$ as absent for $j \notin C_i$, without explicitly requiring consecutive-segment parameter jumps ($\exists j,\, p_{i-1}^{(j)} \neq p_i^{(j)}$, cf. `main.tex:210`) and channel-jump inclusion ($p_{i-1}^{(j)} \neq p_i^{(j)} \implies j \in C_i$, contrast Theorem 1 at `main.tex:257-258`). Without channel-jump inclusion, omitted jumping channels distort the empirical segment means in $\hat{r}_t$ and the within-group variance minimizer $\hat{\tau}$ need not converge to $\gamma^*$, as proved in the 3-channel, 2-change-point product-Bernoulli counterexample `Papers.arxiv_2105_05341.multi_change_point_consistency_literal_false` (`Papers/arxiv_2105_05341/MultiChangeCounterexample.lean`). The sharp repair adding `hp_jump : ∀ i, ∃ j, p j i.castSucc ≠ p j i.succ` and `hC_jump : ∀ i j, p j i.castSucc ≠ p j i.succ → j ∈ C i` is formalized in `Papers.arxiv_2105_05341.multi_change_point_consistency` (`Papers/arxiv_2105_05341/MultiChangeConsistency.lean`), together with its concrete product-Bernoulli witness `Papers.arxiv_2105_05341.exists_multi_change_point_consistency_witness` (`Papers/arxiv_2105_05341/MultiChangeWitness.lean`).
- **Theorem 1 (`main.tex`, lines 283–289) & Theorem 3 (`main.tex`, lines 406–418, `arXiv:2105.05341v1`)**: `single_change_point_consistency` (`SingleChangeConsistency.lean`) minimizes over interior cuts $0 < \tau < N$ (the domain where the empirical segment proportions $\hat{p}_{1,\tau}^{(j)}, \hat{p}_{2,\tau}^{(j)}$ and $\hat{G}(\tau/N)$ are defined) and includes standard measurability hypotheses. `stability_error_control` (`StabilityDetection.lean`) explicitly parameterizes cross-channel independence `hindep` across $j = 1, \dots, V$ (used in the proof at `main.tex:431`), measurability, and non-degeneracy domain guards (`0 < V`, `𝒜.Nonempty`, `𝒩.Nonempty`, `𝒜, 𝒩 ⊆ {1, ..., N}`) matching the denominators and time horizon of Eqs. (14)–(15).
- **Multinomial chi-square display (`main.tex`, line 188, `arXiv:2105.05341v1`)**: The unnumbered display formula for $\chi_\tau^2$ in Section 3.2 prints segment proportions $\hat{p}_{1,\tau}^{(j)}$ and $\hat{p}_{2,\tau}^{(j)}$ in place of expected counts; `multinomialChiSqStat` (`MultivariateEncoding.lean`) formalizes the exact printed formula.

## Mathematical Scope

All declarations reside in `namespace Papers.arxiv_2105_05341` and are proved under standard Lean
axioms without `sorry` or additional axioms:

- **Univariate Bernoulli likelihood & recurrence-time search (Section 2.2)**: segment event counts,
  binomial log-likelihood identities, AIC/BIC penalized log-likelihood loss (Eq. 1), recurrence-time
  sequences `{R_t}_{t=1}^{M+1}`, single-linkage recurrence-time clustering (`Algorithm 1`),
  quadratic `O(M^2)` candidate partition generation (`candidatePartitions_length`), and a concrete
  recovery verification (`example_searchBernoulliChangePoints`).
- **Multivariate encoding & within-group variance aggregation (Sections 3.1–3.3)**: excursion and
  subarea ball encoding indicators, segment subarea probability integrals, single-cut multinomial
  chi-square statistic, piecewise-constant reconstructed parameter sequences, within-group variance
  objective `\hat{G}` (Eqs. 7–8), and design matrix representation.
- **Single and multiple change-point consistency (Section 3.4, Theorems 1 & 2)**: piecewise-rational
  single-cut variance kernel `g(\hat{\gamma}, \gamma)`, convergence in probability of the normalized
  single-cut minimizer `\hat{\tau}_N / N` to `\gamma^*` (`single_change_point_consistency`) with an
  explicit product-Bernoulli witness (`exists_single_change_point_consistency_witness`), multi-cut
  separation bounds and uniform segmentwise approximation, counterexample to the literal statement
  of Theorem 2 without channel-jump inclusion (`multi_change_point_consistency_literal_false`;
  see `## Formalization Notes`), convergence in probability of the normalized multi-cut minimizer
  `\hat{\tau}(N) / N` to `\gamma^*` under consecutive-segment jumps and channel-jump inclusion
  (`multi_change_point_consistency`), and an explicit `k = 2`, `V = 2` product-Bernoulli witness
  (`exists_multi_change_point_consistency_witness`).
- **Stability change-point detection (Section 4, Theorem 3)**: subsample selection probabilities
  `p^{(j)}(t)`, aggregate selection proportions `\Pi^V(t)`, thresholded stability selection sets
  `\mathcal{S}^V_\pi`, admissive and noisy time windows, finite-sample exponential upper bounds on
  expected false positive and false negative proportions (`stability_false_positive_rate_le`,
  `stability_false_negative_rate_le`, and joint `stability_error_control`), and a concrete
  product-Bernoulli witness (`exists_stability_detection_witness`).
- **Subsampling weighting, evaluation & genomic encoding (Sections 5, 6, 7.1)**: min-max scaled
  simple loss weights (Eq. 16), weighted design matrix factorization (Eq. 17), iterative segment
  partition entropy weights `iterativeEntropyWeights` (Eq. 18) connected to
  `InformationTheory.pmfShannonEntropyReal`, Adjusted Rand Index (`adjustedRandIndex`) with
  symmetry, upper bound `≤ 1`, self-identity `= 1`, and concrete witness
  (`example_adjustedRandIndex_self`), and CpG dinucleotide encoding (`cpgDinucleotideEncode`) over
  canonical `InformationTheory.Coding.Nucleotide`. Empirical simulation experiments (Section 6) and
  real-data case studies (Sections 7.1–7.3) are numerical applications outside the formal theorem
  statements.

## Module Map

- `Papers/arxiv_2105_05341/BernoulliLikelihood.lean`: segment binomial log-likelihood, AIC/BIC
  penalized loss (Eq. 1), and recurrence-time sequence properties (Section 2.2).
- `Papers/arxiv_2105_05341/BernoulliSearch.lean`: Algorithm 1 single-linkage recurrence-time
  clustering, window boundary extraction, candidate partition enumeration, and a concrete
  recovery verification (Section 2.2).
- `Papers/arxiv_2105_05341/MultivariateEncoding.lean`: excursion and subarea encoding, segment
  subarea probabilities, single-cut chi-square statistic, piecewise segment means, within-group
  variance, and design matrix (Sections 3.1–3.3).
- `Papers/arxiv_2105_05341/SingleChangeKernel.lean`: normalized single-cut variance kernel
  `g(\hat{\gamma}, \gamma)` and deterministic cut-perturbation bounds (Section 3.4).
- `Papers/arxiv_2105_05341/SingleChangeConsistency.lean`: proof of Theorem 1
  (`single_change_point_consistency`, Section 3.4).
- `Papers/arxiv_2105_05341/SingleChangeWitness.lean`: concrete product-Bernoulli model jointly
  inhabiting all hypotheses of Theorem 1 (`exists_single_change_point_consistency_witness`).
- `Papers/arxiv_2105_05341/MultiChangeSetup.lean`: ordered `k`-cut configurations, multi-cut
  within-group variance objective (Eqs. 7–8), separation parameters, and pigeonhole lemma
  (Sections 3.3–3.4).
- `Papers/arxiv_2105_05341/MultiChangeBounds.lean`: deterministic variance upper bound at true
  change points and lower bound under separation (Section 3.4).
- `Papers/arxiv_2105_05341/MultiChangeApprox.lean`: uniform interior approximation for multi-cut
  reconstructed parameters `abs_reconstructedParamVec_sub_le` (Section 3.4).
- `Papers/arxiv_2105_05341/MultiChangeConsistency.lean`: proof of repaired Theorem 2
  (`multi_change_point_consistency`, Section 3.4).
- `Papers/arxiv_2105_05341/MultiChangeWitness.lean`: concrete `k = 2`, `V = 2` product-Bernoulli
  model jointly inhabiting all hypotheses of Theorem 2
  (`exists_multi_change_point_consistency_witness`).
- `Papers/arxiv_2105_05341/MultiChangeCounterexampleSetup.lean`: 3-channel, 2-change-point
  counterexample model, empirical bad event, and ordered-cut minimizer supporting
  `MultiChangeCounterexample.lean`.
- `Papers/arxiv_2105_05341/MultiChangeCounterexample.lean`: concrete counterexample showing that
  Theorem 2 is false as literally stated without channel-jump identification
  (`multi_change_point_consistency_literal_false`).
- `Papers/arxiv_2105_05341/StabilityDetection.lean`: stability selection sets, admissive/noisy
  windows, finite-sample false positive and false negative bounds (`stability_false_positive_rate_le`,
  `stability_false_negative_rate_le`, `stability_error_control`), and concrete witness (Section 4,
  Theorem 3).
- `Papers/arxiv_2105_05341/WeightingAndEvaluation.lean`: simple loss weights, iterative entropy
  weights, Adjusted Rand Index, and CpG dinucleotide encoding (Sections 5, 6, 7.1).
