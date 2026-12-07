# Optimal Sampling Gaps for Adaptive Submodular Maximization (`arXiv:2104.01750v5`)

> This formalization is of v5 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Shaojie Tang and Jing Yuan, *Optimal Sampling Gaps for Adaptive Submodular Maximization* (`arXiv:2104.01750v5`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms.

## Formalization Notes

The notes below record mathematical statement discrepancies identified while formalizing Shaojie Tang and Jing Yuan, *Optimal Sampling Gaps for Adaptive Submodular Maximization*, `arXiv:2104.01750v5` (`online-nonmonotone.tex`).

### 1. Omitted $f(\emptyset) \ge 0$ Hypothesis in Definition 6, Theorem 1, and Corollary 2

- **Compiled location**: `online-nonmonotone.tex`, Section 3.4, Definition 6; Section 4, Theorem 1; and Section 4.1, Corollary 2 (lines 359–362).
- **Note**: Corollary 2 states that if $f$ is policywise submodular with respect to $p(\phi)$ and $(V, \mathcal{I})$, each item is included in $T$ with probability at least $r \in [0, 1]$, and for every $T$ there exists an $\alpha$-approximate $\mathcal{I}^T_\emptyset$-restricted policy $\pi^\alpha_T$ satisfying $f_{\mathrm{avg}}(\pi^\alpha_T) \ge \alpha f_{\mathrm{avg}}(\pi^*_T)$, then
  $$\frac{f_{\mathrm{avg}}(\pi^*_V)}{\mathbb{E}_T[f_{\mathrm{avg}}(\pi^\alpha_T)]} \le \frac{1}{\alpha r}.$$
  Unlike Corollary 1 immediately above it (lines 349–353), Corollary 2 omits the hypothesis $f(\emptyset) \ge 0$, and Definition 6 (the sampling gap) and Theorem 1 (`thm_main_samplingGap_eq_inv`) likewise omit $f(\emptyset) \ge 0$. Theorem 2 guarantees $\mathbb{E}_T[f_{\mathrm{avg}}(\pi^*_T)] \ge (1 - r)f(\emptyset) + r f_{\mathrm{avg}}(\pi^*_V)$, which yields the multiplicative bound $\alpha((1 - r)f(\emptyset) + r f_{\mathrm{avg}}(\pi^*_V)) \le \mathbb{E}_T[f_{\mathrm{avg}}(\pi^\alpha_T)]$, but when $f(\emptyset) < 0$ the $(1 - r)f(\emptyset)$ term is strictly negative and the literal ratio bound $1 / (\alpha r)$ (and $1 / r$ at $\alpha = 1$ in Definition 6 and Theorem 1) can fail even when $\mathbb{E}_T[f_{\mathrm{avg}}(\pi^\alpha_T)] > 0$.
- **Counterexample (`Papers.arxiv_2104_01750.cor2_counterexample_without_emptyExpected_nonneg`)**: Take $V = \{0\}$, $O = \{0\}$, $\mathcal{I} = \{\emptyset, \{0\}\}$, deterministic prior $p$, $r = 1 / 2$, $\alpha = 1$, $T = \{0\}$ with probability $1 / 2$ and $T = \emptyset$ with probability $1 / 2$, $\pi^1_T = \pi^*_T$, and $f(\emptyset, \phi) = -1$, $f(\{0\}, \phi) = 3$. Then $f$ is policywise submodular, $f_{\mathrm{avg}}(\pi^*_V) = 3$, and $\mathbb{E}_T[f_{\mathrm{avg}}(\pi^1_T)] = \frac{1}{2}(-1) + \frac{1}{2}(3) = 1 > 0$, so
  $$\frac{f_{\mathrm{avg}}(\pi^*_V)}{\mathbb{E}_T[f_{\mathrm{avg}}(\pi^1_T)]} = 3 > 2 = \frac{1}{\alpha r} = \frac{1}{r}.$$
- **Formalized repairs**:
  - `Papers.arxiv_2104_01750.samplingGap` and `Papers.arxiv_2104_01750.thm_main_samplingGap_eq_inv`: restore $0 \le f(\emptyset)$ (`0 ≤ emptyExpected f p`) alongside `0 < expectedSampleOptUtility` in the definition of the sampling gap (Definition 6) so that Theorem 1 holds as `samplingGap r = 1 / r` for $0 < r \le 1$.
  - `Papers.arxiv_2104_01750.cor2_approx_mul_le`: proves the unconditional multiplicative bound $\alpha((1 - r)f(\emptyset) + r f_{\mathrm{avg}}(\pi^*_V)) \le \mathbb{E}_T[f_{\mathrm{avg}}(\pi^\alpha_T)]$ for $\alpha \ge 0$ without requiring $f(\emptyset) \ge 0$.
  - `Papers.arxiv_2104_01750.cor2_approx_sampling_ratio_le`: proves the ratio bound $f_{\mathrm{avg}}(\pi^*_V) / \mathbb{E}_T[f_{\mathrm{avg}}(\pi^\alpha_T)] \le 1 / (\alpha r)$ under the restored hypothesis $0 \le f(\emptyset)$ (together with $\alpha > 0$, $0 < r \le 1$, and $\mathbb{E}_T[f_{\mathrm{avg}}(\pi^\alpha_T)] > 0$).

### 2. Double-Counting of Seeds with Incoming Live Edges in Eq. (7)

- **Compiled location**: `online-nonmonotone.tex`, Section 5, Application 3, Eq. (7) (lines 418–421).
- **Note**: The prose immediately preceding Eq. (7) (lines 416–417) defines $f(S, \phi)$ as "the number of individuals that can be reached by at least one seed from $S$ through live edges (including $S$)", whereas Eq. (7) writes
  $$f(S, \phi) = |\{v \mid \exists u \in S, w \in V, \phi(u)((w, v)) = 1\}| + |S|,$$
  omitting $v \notin S$ in the first term. Whenever a seed $v \in S$ also has an incoming live edge revealed from some seed $u \in S$, the literal display formula counts $v$ in both terms, whereas the prose reachability definition counts $v$ once. Both the proof of Proposition 3 (lines 564–573) and the Figure 1 evaluations in Eqs. (14)–(15) (lines 586–593) use the prose reachability cardinality.
- **Counterexample (`Papers.arxiv_2104_01750.viralMarketingLiteralEq11_ne_viralMarketingUtility_fin2`)**: On $V = \{0, 1\}$ with a single deterministic live edge $(0, 1)$ and seed set $S = \{0, 1\}$, the literal display expression (`viralMarketingLiteralEq11`) evaluates to $|\{1\}| + |\{0, 1\}| = 3$, whereas the reachability cardinality (`viralMarketingUtility`) equals $|\{0, 1\}| = 2$.
- **Formalization**: `Papers.arxiv_2104_01750.viralMarketingUtility` formalizes the prose reachability cardinality used throughout Proposition 3 and Lemma 7, while `Papers.arxiv_2104_01750.viralMarketingLiteralEq11_eq_of_disjoint` establishes exact equality with the literal display formula whenever no seed in $S$ has an incoming live edge revealed from $S$.

## Source & Attribution

- **Title**: *Optimal Sampling Gaps for Adaptive Submodular Maximization*
- **Author(s)**: Shaojie Tang, Jing Yuan
- **Copyright**: Copyright © 2021 Shaojie Tang, Jing Yuan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.01750 (`arXiv:2104.01750v5`); arXiv cs.LG (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

- **Formalized results**: Every mathematical definition, construction, lemma, proposition, theorem, corollary, and proof in `online-nonmonotone.tex` (Sections 3–5 and the Appendix, including Figure 1 from `Picture1.jpg`) is formalized in `namespace Papers.arxiv_2104_01750` under standard Lean axioms on top of `PaperLib.Optimization.AdaptiveSubmodular.{Basic,Policy,IndepFamily}`.
- **Amended hypotheses and source notes**: Definition 6, Theorem 1, and Corollary 2 require $0 \le f(\emptyset)$ (present in Corollary 1) for the ratio upper bound, and Eq. (7) in Application 3 double-counts seeds with incoming live edges relative to the prose reachability cardinality; both points are formalized with counterexamples and repairs in `## Formalization Notes`.
- **Non-theorem sections**: Section 6 (*Performance Evaluation*) consists of empirical experiments on benchmark networks and synthetic active-learning datasets rather than mathematical theorems.

## Module Map

All modules live under `Papers/arxiv_2104_01750/` in `namespace Papers.arxiv_2104_01750`:

- [Defs.lean](Papers/arxiv_2104_01750/Defs.lean): Upper rank (`upperRank`), restricted independence systems $\mathcal{I}^R_S$ (`restrictIndep`), independence-system lemmas (Lemmas 1–3), conditional distributions (`condPrior`), conditional policy marginal utility (`condPolicyMarginal`), restricted and optimal conditional policies (`IsRestrictedPolicy`, `IsOptimalCondPolicy`, `optCondPolicy`), policywise submodularity (`IsPolicywiseSubmodular`), policy-adaptive submodularity (`IsPolicyAdaptiveSubmodular`), marginal sampling rates (`HasMinSamplingRate`, `HasExactSamplingRate`), and the sampling gap (`samplingGap`).
- [SamplingGap.lean](Papers/arxiv_2104_01750/SamplingGap.lean): Conditioned utility (`condUtility`) and preservation of policywise submodularity (Lemma 4), the branching restricted policy $\pi_T$ (`sampledBranchPolicy`, Lemma 5), and the inductive sampling bound for exact marginal sampling rate $r$ (Theorem 2).
- [MainTheorem.lean](Papers/arxiv_2104_01750/MainTheorem.lean): Independent coordinate thinning (`thinSamplePMF`) extending Theorem 2 to arbitrary distributions with minimum marginal rate $r \in [0, 1]$ (`thm1_expectedSampleOptUtility_ge_of_minRate`), Corollary 1 (`cor1_sampling_ratio_le`, `samplingGap_le_inv`), Corollary 2 (`cor2_approx_mul_le`, `cor2_approx_sampling_ratio_le`) with a counterexample when $f(\emptyset) < 0$ (`cor2_counterexample_without_emptyExpected_nonneg`), the Section 4.2 single-item lower bound (`inv_le_samplingGap`), and Theorem 1 (`thm_main_samplingGap_eq_inv`, showing `samplingGap r = 1 / r` for $0 < r \le 1$).
- [Applications.lean](Papers/arxiv_2104_01750/Applications.lean): Implication from policy-adaptive submodularity to adaptive and policywise submodularity (Lemma 6), Bayesian pool-based active learning (`activeLearningUtility`, Proposition 1), and independent item states (`IsProductPrior`, equivalence with `ProbabilityTheory.iIndepFun`, Proposition 2).
- [ViralMarketing.lean](Papers/arxiv_2104_01750/ViralMarketing.lean): Independent Cascade diffusion model with full-adoption feedback (`liveEdgePMF`, `icRealization`, `icPrior`, `reachedNodes`, `viralMarketingUtility`), comparison with Eq. (7), and policywise submodularity of adaptive viral marketing (Proposition 3).
- [Separation.lean](Papers/arxiv_2104_01750/Separation.lean): Formalization of the 7-vertex Independent Cascade network and decision tree of Figure 1 (`Picture1.jpg`) and proof that policy-adaptive submodularity is strictly stronger than policywise submodularity (Lemma 7).

## Source-to-Lean Correspondence

| Compiled Source Item (`online-nonmonotone.tex`) | Lean Declaration(s) |
|:--- |:--- |
| Section 3.1, Lemma 1 | `restrictIndep_isHereditaryFamily`, `restrictIndep_subset` |
| Section 3.1, Lemma 2 | `restrictIndep_singleton_compl_isHereditaryFamily`, `upperRank_restrictIndep_singleton_compl_lt` |
| Section 3.1, Lemma 3 | `restrictIndep_mono_left` |
| Section 3.3, Definitions 1–4 | `AdaptiveSubmodular.condMarginal`, `condPolicyMarginal`, `IsRestrictedPolicy`, `IsOptimalCondPolicy`, `optCondPolicy` |
| Section 3.4, Definitions 5–6 (Policywise Submodularity & Sampling Gap) | `IsPolicywiseSubmodular`, `HasMinSamplingRate`, `HasExactSamplingRate`, `samplingGap` |
| Section 4, Theorem 1 | `thm_main_samplingGap_eq_inv` |
| Section 4.1, Lemma 4 | `condUtility`, `condPolicyMarginal_condUtility_eq`, `IsPolicywiseSubmodular.condUtility` |
| Section 4.1, Theorem 2 & Lemma 5 | `sampledBranchPolicy`, `sampledBranchPolicy_isRestrictedPolicy`, `thm1_expectedSampleOptUtility_ge`, `thm1_expectedSampleOptUtility_ge_of_minRate` |
| Section 4.1, Corollary 1 | `cor1_sampling_ratio_le`, `samplingGap_le_inv` |
| Section 4.1, Corollary 2 | `cor2_approx_mul_le`, `cor2_approx_sampling_ratio_le`, `cor2_counterexample_without_emptyExpected_nonneg` |
| Section 4.2, Lower Bound of $1/r$ | `lowerBoundFun`, `lowerBoundPrior`, `lowerBoundSamplePMF`, `inv_le_samplingGap` |
| Section 5, Definitions 7–8 (Policy-Adaptive & Adaptive Submodularity) | `IsPolicyAdaptiveSubmodular`, `AdaptiveSubmodular.IsAdaptiveSubmodular` |
| Section 5, Lemma 6 | `IsPolicyAdaptiveSubmodular.isAdaptiveSubmodular`, `IsPolicyAdaptiveSubmodular.isPolicywiseSubmodular`, `lem2_policyAdaptive_imp_adaptive_and_policywise` |
| Section 5, Application 1 (Proposition 1) | `activeLearningUtility`, `activeLearningUtility_isPolicyAdaptiveSubmodular`, `prop1_activeLearning_isPolicywiseSubmodular` |
| Section 5, Application 2 (Proposition 2) | `IsProductPrior`, `isProductPrior_iff_iIndepFun`, `prop2_independent_adaptiveSubmodular_isPolicywiseSubmodular`, `prop2_iIndepFun_adaptiveSubmodular_isPolicywiseSubmodular` |
| Section 5, Application 3 (Proposition 3) | `viralMarketingUtility`, `prop3_viralMarketing_isPolicywiseSubmodular` |
| Section 5 & Figure 1, Lemma 7 | `fig1_condPolicyMarginal_psiB`, `fig1_condPolicyMarginal_bot`, `fig1_viralMarketing_not_isPolicyAdaptiveSubmodular`, `lem7_policyAdaptive_strictly_stronger_than_policywise` |
