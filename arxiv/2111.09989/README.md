# Formalization of `arXiv:2111.09989`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Aristomenis Tsopelakos and Georgios Fellouris, *Sequential anomaly detection under sampling constraints* (arXiv metadata title: *Sequential anomaly detection with sampling constraints*), `arXiv:2111.09989v2` (compiled LaTeX source: `arxiv.tex`).

## Source & Attribution

- **Title**: *Sequential anomaly detection with sampling constraints* (compiled LaTeX title: *Sequential anomaly detection under sampling constraints*)
- **Author(s)**: Aristomenis Tsopelakos, Georgios Fellouris
- **Copyright**: Copyright © 2021 Aristomenis Tsopelakos, Georgios Fellouris (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.09989 (`arXiv:2111.09989v2`); arXiv math.ST (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Verification Scope

- **Axioms**: Every theorem in `Papers.arxiv_2111_09989` is proved using **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) only.
- **Coverage**: All compiled mathematical definitions, constructions, propositions, theorems, corollaries, lemmas, analytical tables, and remarks in `arxiv.tex` are formalized in `namespace Papers.arxiv_2111_09989` (root export `Papers/arxiv_2111_09989.lean`).
- **Formalization divergences & sharp repairs**: Five localized discrepancies in `arxiv.tex` were identified during formalization (see [Formalization Notes](#formalization-notes) and `Errata.lean`):
  1. Missing boundary slope conditions in Theorem 5.1 Eqs. (35)–(36) and (38)–(39) (`arxiv.tex:534-553, 580-596`): we prove both the unconditionally sharp repaired forms (`xOptSharp`, `yOptSharp`, `cStarSharp`, `asympDenomSharp`) and the paper's exact formulas under the sharp slope conditions, together with four optimization-level counterexamples (`OptimizationSharp.lean`) and two policy-level counterexamples on genuine Gaussian models (`Errata.lean`).
  2. Asymmetric `(\alpha, \beta)` failure of the printed symmetric bound `\phi(\alpha \wedge \beta)` in Lemma C.1 (`arxiv.tex:1604`) and Lemma C.2(iii) (`arxiv.tex:1631`) when `\ell < u`: we prove the sharp bound `\max\{\phi(\alpha, \beta), \phi(\beta, \alpha)\}`, prove `\phi(\alpha \wedge \beta)` when `\ell = u`, and give a genuine Bernoulli policy counterexample when `\ell < u`.
  3. Index typo `\pi_j^R(n) < \rho_i` for `\pi_i^R(n) < \rho_i` in Lemma A.2(iii) (`arxiv.tex:1344`): proved in corrected form (`AppendixA.lean`) with a genuine Bernoulli counterexample to the literal print (`Errata.lean`).
  4. Denominator typo `I / \phi` for `I` in Eq. (58) (Section 5.8, `arxiv.tex:961`) for the heterogeneous example when `|A| = \ell < M/2`: proved in corrected form (`SpecialCases.lean`) with a genuine Gaussian counterexample (`Errata.lean`).
  5. Reciprocal typo in the exponential-model Remark of Section 6.2 (`arxiv.tex:1103`) printing `J / I` for `\theta = I / J` (and omitting `\lambda \neq 1`, `r = 1`): proved in corrected form (`Models.lean`, `EqualizingRule.lean`) with an explicit counterexample (`Errata.lean`).
- **Non-formal paper sections**: Section 7 (`arxiv.tex:1114-1212`) includes Monte Carlo simulation plots (Figures 1–3) whose empirical curves are not formal theorems; all analytical Section 7 parameter identities and exact rational asymptotic relative efficiency (ARE) values are formally proved in `Models.lean` and `SpecialCases.lean`. Section 6.3 (`arxiv.tex:1110-1113`) and Section 8 (`arxiv.tex:1214-1224`) are literature review and future-work discussion without formal claims.

## Module Architecture

| Module | Paper Section(s) | Main Contents |
|---|---|---|
| `Defs.lean` | Sections 1–2 | `IsExpDecaying`, asymptotic filters (`asympRateFilter`, `AsympLe`/`Ge`/`Eq`), `AnomalyProblem`, `AnomalySpace`, `canonicalSpace`, `samplingFiltration`, `IsSamplingRule`, `IsStoppingRule`, `IsDecisionRule`, error/sampling constraints, `optimalExpectedTime`, `IsAsymptoticallyOptimal`. |
| `Optimization.lean` | Section 5.1, 5.5 | KL summaries (`minAnomKL`, `harmAnomKL`, `anomBudget`, `minNullKL`, `harmNullKL`, `nullBudget`, `klRatio`), paper parameters `xOpt`, `yOpt`, `cStar`, `fullSamplingThreshold` (`Q_A`), Proposition 5.2. |
| `OptimizationMaxMin.lean` | Appendix C | Simplex reduction (`budgetSimplex`, `reducedBudget`, `liftSampling`), exact max-min attainment (`linMaxPair`, `intMaxPair`, `lowerMaxPair`, `upperMaxPair`), continuity in `r'`. |
| `OptimizationSharp.lean` | Section 5.2, App. C | Four slope counterexamples (`lowerMax_counterexample_case34/35`, `upperMax_counterexample_case37a/b`) and unconditionally sharp parameters `xOptSharp`, `yOptSharp`, `cStarSharp`, `fullSamplingThresholdSharp`, `asympDenomSharp`. |
| `Models.lean` | Sections 5.8, 6.2, 7 | Concrete Gaussian (`gaussianLocationProblem`, `simHomogProblem`, `simHeteroProblem`), exponential (`expRateProblem`), and Bernoulli (`bernoulliProblem`) models with exact KL divergences. |
| `LogLikelihood.lean` | Section 3.1 | Local/pairwise/global LLRs (`localLLR`, `pairLLR`), `centeredLLR` martingale, change-of-measure on `\mathcal{F}_n^R` and `\mathcal{F}_T^R`, stopped test-martingale bounds, optional stopping identity. |
| `OrderStats.lean` | Section 3.1 | Order statistics of local LLRs, `topK`, `posCount`, `clampedTopK`, gap and threshold characterizations. |
| `StoppingRules.lean` | Section 3.2 | Gap, intersection, and gap-intersection stopping/decision rules (`paperStoppingRule`, `paperDecisionRule`), **Proposition 3.1** (`satisfiesErrorConstraints_paperStoppingRule`), `consistencyTime` (`\sigma_A^R`), `IsExpConsistent`. |
| `AppendixA.lean` | Appendix A | **Lemma A.1** (`lemma_A1_*`) and **Lemma A.2** (`lemma_A2_*`, repaired part (iii)). |
| `Consistency.lean` | Section 3.3, App. B | **Theorem 3.1** (`theorem_3_1`, `theorem_3_1_eq`, `theorem_3_1_lt`) exponential consistency criterion. |
| `LowerBoundLemmas.lean` | Appendix C | Binary KL `binKL`/`binKLSym`, extended `EReal` integral `extendedIntegral`, **Lemma C.1** (`lemma_C1_*`, without extra integrability assumption) and **Lemma C.2** (`lemma_C2_i/ii/iii_eq/iii_sharp`). |
| `LowerBound.lean` | Section 5.2, App. C | **Theorem 5.1** (`theorem_5_1_i`, `theorem_5_1_ii_*`, `theorem_5_1_sharp`) universal asymptotic lower bounds. |
| `UpperBound.lean` | Section 5.3, App. D | **Theorem 5.2** (`theorem_5_2_sharp`, `theorem_5_2_paper`) first-order asymptotic optimality criterion. |
| `Probabilistic.lean` | Section 4, 5.6 | `IsProbabilisticRule`, `samplingMarginal`, `IsBernoulliRule`, `IsChernoffRule`, **Proposition 4.1** (`proposition_4_1`), concrete Bernoulli/Chernoff constructions on `AnomalySpace` and `canonicalSpace`. |
| `ProbabilisticCons.lean` | Section 4, App. B | Azuma–Hoeffding concentration (`isExpDecaying_max_abs_centeredSampleFreq_ge`), `visitStopTime` (`\tau_n^D`), **Lemma B.1** (`lemma_B1_*`), **Lemma B.2** (`lemma_B2`), **Theorem 4.1** (`theorem_4_1`). |
| `ProbabilisticAO.lean` | Sections 5.4–5.6, App. D | **Theorem 5.3** (`theorem_5_3_sharp/paper`), **Corollary 5.1** (`corollary_5_1_sharp/paper`), unconditional **Theorem 5.1** (`theorem_5_1_sharp_unconditional`), `optimalExpectedTime_asympEq_sharp`, **Proposition 5.1** (`proposition_5_1_sharp/paper`), Eq. (48) (`fullSampling_asympEq_iff_sharp`), **Corollary 5.2** (`corollary_5_2_sharp/paper`), **Proposition 5.2** (`proposition_5_2_sharp/paper`), existence of AO Bernoulli/Chernoff rules, simple random sample kernel. |
| `EqualizingRule.lean` | Section 6.2 | Positive-drift random walk survival, empirical-frequency equalizing rule (`IsEqualizingRule`, `equalizingRule`), **Proposition 6.1** (`proposition_6_1`, `proposition_6_1_homogeneous`), and exponential-model Remark witness. |
| `SpecialCases.lean` | Sections 5.7–5.8, 6.1, 7 | Homogeneous Tables 1–2, Eqs. (53)–(56), unconditional `homog_asympEq_*`, **Corollary 5.3** (`corollary_5_3_under`, `corollary_5_3_all`); heterogeneous two-tier Eqs. (58) (repaired)–(60), `Q_A < M`, and unconditional `hetero_asympEq_*`; deterministic `tandemRule` and its asymptotic optimality; `asympRelEff` (`ARE`, unconditional `tendsto_asympRelEff`, Eqs. (62)–(66)); Section 7 exact rational ARE values. |
| `Errata.lean` | Verified Discrepancies | Genuine-carrier counterexamples (`erratum_1_*` through `erratum_5_*`) under standard Lean axioms. |

## Paper-to-Lean Index

| Paper Item (`arxiv.tex`) | Lean Declaration (`Papers.arxiv_2111_09989.*`) | Module |
|---|---|---|
| Proposition 3.1 (Eqs. (18)–(19), L303–319) | `satisfiesErrorConstraints_paperStoppingRule` | `StoppingRules.lean` |
| Theorem 3.1 (Section 3.3, L344–354) | `theorem_3_1` (`theorem_3_1_eq`, `theorem_3_1_lt`) | `Consistency.lean` |
| Proposition 4.1 (Section 4, L400–406) | `proposition_4_1` | `Probabilistic.lean` |
| Theorem 4.1 (Section 4, L418–426) | `theorem_4_1` (`theorem_4_1_lt`, `theorem_4_1_eq`) | `ProbabilisticCons.lean` |
| Theorem 5.1 (Section 5.2, L473–602) | `theorem_5_1_sharp_unconditional`, `theorem_5_1_i`, `theorem_5_1_ii_*` | `LowerBound.lean`, `ProbabilisticAO.lean` |
| Theorem 5.2 (Section 5.3, L632–635) | `theorem_5_2_sharp`, `theorem_5_2_paper` | `UpperBound.lean` |
| Theorem 5.3 (Section 5.4, L701–707) | `theorem_5_3_sharp`, `theorem_5_3_paper` | `ProbabilisticAO.lean` |
| Corollary 5.1 (Section 5.4, L718–724) | `corollary_5_1_sharp`, `corollary_5_1_paper` | `ProbabilisticAO.lean` |
| Proposition 5.1 (Section 5.4, L732–738) | `proposition_5_1_sharp`, `proposition_5_1_paper` | `ProbabilisticAO.lean` |
| Full-sampling equivalence (Eq. (48), L766–769) | `fullSampling_asympEq_iff_sharp`, `fullSampling_asympEq_iff_paper` | `ProbabilisticAO.lean` |
| Corollary 5.2 (unnamed, L782–786) | `corollary_5_2_sharp`, `corollary_5_2_paper` | `ProbabilisticAO.lean` |
| Proposition 5.2 (Section 5.5, L795–798) | `proposition_5_2_sharp`, `proposition_5_2_paper` | `Optimization.lean`, `ProbabilisticAO.lean` |
| Section 5.6 Bernoulli & Chernoff AO (L819–827) | `exists_bernoulliRule_asymptoticallyOptimal_sharp`, `exists_chernoffRule_asymptoticallyOptimal_sharp` | `ProbabilisticAO.lean` |
| Section 5.7 Homogeneous Tables 1–2 (L829–941) | `homog_table1_ge/lt`, `homog_table2_*`, `homog_asympEq_eq/lt` | `SpecialCases.lean` |
| Corollary 5.3 (Section 5.7, L907–914) | `corollary_5_3_under`, `corollary_5_3_all` | `SpecialCases.lean` |
| Section 5.8 Heterogeneous Example (L948–984) | `hetero_prefix_*`, `hetero_asympEq_*`, `hetero_fullSamplingThreshold_lt_M` | `SpecialCases.lean` |
| Section 6.1 Tandem Sampling & ARE (L1014–1055) | `tandemRule`, `tandemRule_asymptoticallyOptimal_*`, `asympRelEff_*` | `SpecialCases.lean` |
| Proposition 6.1 & Remark (L1078–1106) | `proposition_6_1`, `proposition_6_1_homogeneous`, `expRateProblem_equalizing_nontermination` | `EqualizingRule.lean` |
| Section 7 Analytical ARE Values (L1175–1191) | `simHomogProblem_ARE_*`, `simHeteroProblem_ARE_*` | `SpecialCases.lean` |
| Lemma A.1 (Appendix A, L1251–1261) | `lemma_A1_anom`, `lemma_A1_null`, `lemma_A1_pair_*` | `AppendixA.lean` |
| Lemma A.2 (Appendix A, L1338–1350) | `lemma_A2_i`, `lemma_A2_ii`, `lemma_A2_iii` | `AppendixA.lean` |
| Lemma B.1 (Appendix B, L1436–1440) | `lemma_B1_stop`, `lemma_B1_fixed` | `ProbabilisticCons.lean` |
| Lemma B.2 (Appendix B, L1472–1474) | `lemma_B2` | `ProbabilisticCons.lean` |
| Lemma C.1 (Appendix C, L1597–1607) | `lemma_C1_ssubset`, `lemma_C1_ssupset`, `lemma_C1_incomparable`, `lemma_C1_eq_lu` | `LowerBoundLemmas.lean` |
| Lemma C.2 (Appendix C, L1617–1634) | `lemma_C2_i`, `lemma_C2_ii`, `lemma_C2_iii_eq`, `lemma_C2_iii_sharp` | `LowerBoundLemmas.lean` |

## Building

```bash
lake build
```

## Formalization Notes

This section records verified mathematical discrepancies found in the compiled LaTeX source `arxiv.tex` of Aristomenis Tsopelakos and Georgios Fellouris, *Sequential anomaly detection under sampling constraints* (`arXiv:2111.09989v2`). Each item is repairable, backed by a genuine-carrier counterexample proved from standard Lean axioms in `Papers/arxiv_2111_09989/Errata.lean` (and `OptimizationSharp.lean`), and paired with a sharp repaired statement proved in the main formalization.

### 1. Missing Boundary Slope Conditions in Theorem 5.1 Equations (35)–(36) and (38)–(39)

- **Location**: `arxiv.tex`, lines 534–553 (Eqs. (35)–(36)) and lines 580–596 (Eqs. (38)–(39)), `arXiv:2111.09989v2`.
- **Discrepancy**: In Theorem 5.1(ii), for the boundary cases `|A| = \ell > 0` with `r > 1` (Eqs. (35)–(36)) and `|A| = u < M` with `r < 1` (Eqs. (38)–(39)), the closed-form maximizer formulas for `(x_A, y_A)` implicitly assume the slope condition `\hat{K}_A \le \theta_A \check{K}_A` (when `|A| = \ell > 0, r > 1`) and `\theta_A \check{K}_A \le \hat{K}_A` (when `|A| = u < M, r < 1`), equivalently that shifting sampling budget from `A^c` to `A` (respectively `A` to `A^c`) decreases the active objective. When the opposite strict inequality holds, the printed formulas (35)–(36) and (38)–(39) fail to maximize the Appendix C reduced max-min program and can yield a printed lower bound strictly larger than the true optimal expected stopping time `\mathcal{J}_A(\alpha, \beta, \ell, u, K)`.
- **Counterexamples (standard Lean axioms)**:
  - Optimization-level counterexamples in `OptimizationSharp.lean` (bundled in `Papers.arxiv_2111_09989.erratum_1_optimization_counterexamples`):
    - `Papers.arxiv_2111_09989.lowerMax_counterexample_case34` (Eq. (35))
    - `Papers.arxiv_2111_09989.lowerMax_counterexample_case35` (Eq. (36))
    - `Papers.arxiv_2111_09989.upperMax_counterexample_case37a` (Eq. (38))
    - `Papers.arxiv_2111_09989.upperMax_counterexample_case37b` (Eq. (39))
  - Policy-level counterexamples on concrete 3-source Gaussian models in `Errata.lean`:
    - `Papers.arxiv_2111_09989.erratum_1_policy_lower_eq_35`: on `slopeErratumLowerProblem` (`M = 3, \ell = 2, u = 3`, `I = J = (2, 8, 2)`, `A = \{0, 1\}`, `r = 2, K = 1`), the feasible constant sampling rule `R(n) = \{2\}` achieves `\mathcal{J}_A(\alpha, \beta, K) \sim |\log \beta|`, refuting both printed lower bounds in Eq. (35) (equal to `\frac{9}{8}|\log \beta|`).
    - `Papers.arxiv_2111_09989.erratum_1_policy_upper_eq_38`: on `slopeErratumUpperProblem` (`M = 3, \ell = 0, u = 1`, `I = J = (2, 2, 8)`, `A = \{0\}`, `r = 2/3, K = 1`), the feasible constant sampling rule `R(n) = \{0\}` achieves `\mathcal{J}_A(\alpha, \beta, K) \sim \frac{1}{2}|\log \beta|`, refuting both printed lower bounds in Eq. (38) (equal to `\frac{13}{24}|\log \beta|`).
- **Repair**: Exact unconditionally sharp maximizers `xOptSharp`, `yOptSharp`, `cStarSharp`, `fullSamplingThresholdSharp`, and `asympDenomSharp` are defined and verified in `OptimizationSharp.lean`, and all downstream theorems (Theorems 5.1–5.3, Corollaries 5.1–5.2, Propositions 5.1–5.2) are proved unconditionally for the sharp parameters as well as for the printed parameters `xOpt`/`yOpt`/`cStar` under the explicit boundary slope hypotheses (`LowerBound.lean`, `UpperBound.lean`, `ProbabilisticAO.lean`). Note that in the homogeneous setup and in the heterogeneous two-tier setup of Section 5.8, the slope condition holds automatically whenever `r = 1`.

### 2. Asymmetric Error Bound in Lemma C.1 and Lemma C.2(iii)

- **Location**: `arxiv.tex`, line 1604 (Lemma C.1) and line 1631 (Lemma C.2(iii)), `arXiv:2111.09989v2`.
- **Discrepancy**: For incomparable sets `A, C \in \mathcal{P}_{\ell, u}` (and in Lemma C.2(iii)), the source writes the symmetric bound `\phi(\alpha \wedge \beta) = (1 - 2(\alpha \wedge \beta)) \log \frac{1 - (\alpha \wedge \beta)}{\alpha \wedge \beta}` on the right-hand side. While this holds when `\ell = u` (where any decision `\Delta \neq A` simultaneously causes a false alarm and a missed detection, bounding `\mathsf{P}_A(\Delta \neq A) \le \alpha \wedge \beta`), it fails when `\ell < u` and `\alpha, \beta` are asymmetric (`\alpha + \beta < 1`): data processing yields `\max\{\phi(\alpha, \beta), \phi(\beta, \alpha)\}`, where `\phi(x, y) = x \log(x / (1 - y)) + (1 - x) \log((1 - x) / y)`.
- **Counterexample (standard Lean axioms)**: `Papers.arxiv_2111_09989.erratum_2_lemma_C1_and_C2_iii` (`Errata.lean`) constructs a 2-source Bernoulli model (`M = 2, \ell = 0, u = 1`, `p_0 = 1/100, p_1 = 1/2`) and a valid 1-step policy `(R, T, \Delta)` satisfying `SatisfiesErrorConstraints` at `\alpha = 1/50, \beta = 51/100` (`\alpha + \beta < 1`) for which `A = \{0\}, C = \{1\}` has `I_0 \mathsf{E}_A[N_0(T)] + J_1 \mathsf{E}_A[N_1(T)] = \frac{49}{100}\log 99 < \frac{96}{100}\log 49 = \phi(\alpha \wedge \beta)`.
- **Repair**: `LowerBoundLemmas.lean` proves `lemma_C1_eq_lu` and `lemma_C2_iii_eq` (with `\phi(\alpha \wedge \beta)`) when `\ell = u`, and proves the unconditionally valid asymmetric bounds `lemma_C1_incomparable` and `lemma_C2_iii_sharp` (with `\max\{\phi(\alpha, \beta), \phi(\beta, \alpha)\}`) for general `\ell \le u`, with `lemma_C1_*` formulated via `extendedIntegral` (`EReal`) under `P_A(T < \infty) = 1` alone (no extra integrability assumption on `\Lambda_{A, C}^R(T)`), which suffices for all cases of Theorem 5.1 (`LowerBound.lean`).

### 3. Source-Index Typo in Lemma A.2(iii)

- **Location**: `arxiv.tex`, line 1344 (Lemma A.2(iii)), `arXiv:2111.09989v2`.
- **Discrepancy**: In Lemma A.2(iii), the first summability hypothesis is printed as `\sum_{n=1}^\infty \mathsf{P}_A(\pi_j^R(n) < \rho_i) < \infty` (with subscript `j` instead of `i`). Because source `i \in A` is never constrained to be sampled under this literal condition, the pairwise LLR `\Lambda_{ij}^R(n) / n` need not stay above `\rho_i I_i + \rho_j J_j - \zeta`.
- **Counterexample (standard Lean axioms)**: `Papers.arxiv_2111_09989.erratum_3_lemma_A2_iii_typo` (`Errata.lean`) constructs a 2-source Bernoulli model (`M = 2, \ell = 0, u = 2`, `A = \{0\}`, `i = 0, j = 1`) and the deterministic rule `R(n) = \{1\}` with `\rho_i = \rho_j = 1, \zeta = 1/4`: both printed series vanish identically, yet `\mathsf{P}_A(\Lambda_{01}^R(n) / n < I_0 + J_1 - 1/4) = 1` for every `n \ge 1`.
- **Repair**: Replacing `\pi_j^R(n) < \rho_i` with `\pi_i^R(n) < \rho_i` (matching the proof at `arxiv.tex:1367` and the usage in Appendix D) restores the theorem; proved as `Papers.arxiv_2111_09989.lemma_A2_iii` (`AppendixA.lean`).

### 4. Denominator Typo in Section 5.8 Equation (58)

- **Location**: `arxiv.tex`, line 961 (Eq. (58), Section 5.8), `arXiv:2111.09989v2`.
- **Discrepancy**: In the two-tier heterogeneous example (`M` even, `\ell < M/2 < u`, `r = 1`, `I_i = J_i = I` for `1 \le i \le M/2`, `I_i = J_i = I/\phi` for `M/2 < i \le M` with `\phi \in (0, 1]`, and `A = \{1, \dots, |A|\}`), when `|A| = \ell < M/2`, the complement `A^c` still contains source `\ell + 1 \le M/2` with `J_{\ell+1} = I \le I/\phi`. Therefore `J_A^* = \min_{j \notin A} J_j = I`, not `I/\phi`, so the leading factor in Eq. (58) is `|\log \alpha| / I` rather than `|\log \alpha| / (I / \phi)`. (The asymptotic relative efficiency formula Eq. (66) in Section 6.1 is unaffected because the factor cancels in the ratio `\mathcal{J}_A(M) / \mathcal{J}_A(K)`.)
- **Counterexample (standard Lean axioms)**: `Papers.arxiv_2111_09989.erratum_4_heterogeneous_eq_53` (`Errata.lean`) proves on a 4-source heterogeneous Gaussian model (`M = 4, \ell = 1, u = 3, r = 1, I = 1/2, \phi = 1/2, A = \{0\}, K = 2`) that `\mathcal{J}_A(\alpha, \beta, K) \sim 2 |\log \alpha|`, refuting the printed Eq. (58) value `|\log \alpha|`.
- **Repair**: Proved unconditionally with denominator `I` in `Papers.arxiv_2111_09989.hetero_asympEq_card_eq_l_repaired` (`SpecialCases.lean`).

### 5. Reciprocal Formula for `\theta = I / J` in the Section 6.2 Remark

- **Location**: `arxiv.tex`, lines 1100–1106 (Remark following Proposition 6.1), `arXiv:2111.09989v2`.
- **Discrepancy**: For exponential null density `f_0 = \mathrm{Exp}(1)` and anomalous density `f_1 = \mathrm{Exp}(\lambda)` (`\lambda > 0, \lambda \neq 1`), the KL divergences are `I = D_{\mathrm{KL}}(f_1 \| f_0) = \log \lambda + 1/\lambda - 1` and `J = D_{\mathrm{KL}}(f_0 \| f_1) = -\log \lambda + \lambda - 1`. Line 1103 prints `\theta = I / J = (-\log \lambda + \lambda - 1) / (\log \lambda + 1/\lambda - 1)`, which is the reciprocal `J / I`. In addition, the remark omits the standing non-degeneracy hypothesis `\lambda \neq 1` and the symmetric log-error ratio `r = 1` used to write `x_A = 1 / (1 + (M - 1)\theta), y_A = \theta x_A` (for `r = 1`, `x_A + y_A < 1 \iff M > 2` still holds with the corrected `\theta = I / J`).
- **Counterexample (standard Lean axioms)**: `Papers.arxiv_2111_09989.erratum_5_exp_remark_klRatio_inv` and `Papers.arxiv_2111_09989.erratum_5_exp_remark_klRatio_ne` (`Errata.lean`) prove on `expRateProblem` (`Models.lean`) that the printed fraction equals `\theta^{-1}` for all `\lambda > 0, \lambda \neq 1`, and at `\lambda = 2` satisfies `\theta < 1 < \theta_{\text{printed}}`.
- **Repair**: Corrected KL formulas, `\theta = I / J`, and the resulting non-termination witness for `M > 2`, `\lambda > 0`, `\lambda \neq 1`, `r = 1` are proved in `Models.lean` and `EqualizingRule.lean` (`expRateProblem_equalizing_nontermination`, `expRateProblem_canonical_equalizing_witness`).
