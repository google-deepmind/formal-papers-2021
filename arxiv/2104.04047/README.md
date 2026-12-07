# Heterogeneous Dense Subhypergraph Detection (`arXiv:2104.04047v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mingao Yuan and Zuofeng Shang, *"Heterogeneous Dense Subhypergraph
Detection"* (`arXiv:2104.04047v1`, 2021).

## Source & Attribution

- **Title**: *Heterogeneous Dense Subhypergraph Detection*
- **Author(s)**: Mingao Yuan, Zuofeng Shang
- **Copyright**: Copyright © 2021 Mingao Yuan, Zuofeng Shang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.04047 (`arXiv:2104.04047v1`); arXiv stat.ML (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled definition, intermediate lemma, and main theorem in `main.tex` (`arXiv:2104.04047v1`, Sections 1–4) is formalized in `namespace Papers.arxiv_2104_04047` with zero `sorry`s and verified exclusively under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Five discrepancies and boundary conditions identified in the compiled source text are formally documented—each with a disproof theorem on the literal claim and, where repairable, the sharp corrected theorem—in [Formalization Notes](#formalization-notes).

## Module Map

| Module | Source correspondence (`main.tex`) | Headline declarations |
| --- | --- | --- |
| `Papers/arxiv_2104_04047/Model.lean` | Sections 1–2 (models, risk, $h(x)$, Chernoff bounds) | `Hyperedge`, `HypergraphSample`, `toUniformHypergraph`, `adjacencyTensor`, `nullMeasure`, `plantedMeasure`, `klRate`, `testRisk`, `IsAsymptoticallyPowerful`, `IsAsymptoticallyPowerless` |
| `Papers/arxiv_2104_04047/ScanTest.lean` | Section 2, Theorem 2.2 (`main.tex:340–348`) | `optimalSignalSubset`, `scanStat`, `scanTest`, `thm2_scanTest_asymptotically_powerful` |
| `Papers/arxiv_2104_04047/LikelihoodRatio.lean` | Section 2, Theorem 2.1 (`main.tex:270–300`) likelihood setup | `logOddsTilt`, `bernoulliCGF`, `bernoulliKL`, `avgLR`, `truncAvgLR`, `integral_truncAvgLR_nullMeasure`, `testRisk_ge_of_second_moment` |
| `Papers/arxiv_2104_04047/Indistinguishability.lean` | Sections 2 & 4, Lemmas 4.1–4.3 (`main.tex:542–578`) | `Scenario1`, `Scenario2`, `denseSignalSubsets`, `zetaD`, `lem1_existsUnique_zetaD`, `lem1_zetaD_lt_sq_and_logOddsTilt_le_two_mul`, `lem2_cTerm_tendsto_atTop`, `lem3_card_ge_of_mem_denseSignalSubsets_scenario1`, `edgeRate_inv_ge_one` |
| `Papers/arxiv_2104_04047/Section2Witnesses.lean` | Section 2, Theorem 2.1 (`main.tex:249–256`) non-vacuity witnesses | `exists_thm1_indistinguishable_model_m3`, `exists_thm1_indistinguishable_scenario1_model_m3` |
| `Papers/arxiv_2104_04047/Scenario1Counterexample.lean` | Section 2, Eq. (5) (`main.tex:228`) asymptotic counterexample | `scenario1_global_vs_local_heterogeneity_counterexample` |
| `Papers/arxiv_2104_04047/SecondMoment.lean` | Sections 2 & 4, Theorem 2.1 (`main.tex:249–256`) | `thm1_second_moment_truncAvgLR_limsup_le_one`, `thm1_testRisk_eventually_ge`, `thm1_all_tests_asymptotically_powerless`, `thm1_minimax_testRisk_tendsto_one` |
| `Papers/arxiv_2104_04047/Theorem1Counterexample.lean` | Sections 1–2, Theorem 2.1 (`main.tex:193–194, 249–256`) literal risk counterexample | `thm1_literal_all_tests_powerless_counterexample` |
| `Papers/arxiv_2104_04047/RankOne.lean` | Sections 3 & 4, Lemma 4.5 (`main.tex:602–634`) | `lem_function_powerSumRatio_bound`, `rankOneProb`, `RankOneHeterogeneityCond`, `oddCutEdgeCount`, `odd_m3_literal_cut_counterexample`, `adaptiveEdgeEstimator`, `regAdaptiveEdgeEstimator` |
| `Papers/arxiv_2104_04047/AdaptiveConsistency.lean` | Sections 3 & 4, Lemma 4.4 (`main.tex:586–599`) | `adaptiveScanStat`, `adaptiveScanTest`, `rank1lemma1_card_optimalSignalSubset_ge`, `adaptiveRootDiff_ideal_eq_weightSum_pow_div_factorial`, `rank1_nullExpectedOddCut_div_tendsto_one` |
| `Papers/arxiv_2104_04047/AdaptiveConsistencyBounds.lean` | Section 4, Lemma 4.6 (`main.tex:637–675`) | `rank1_adaptiveEdgeEstimator_deterministic_bounds`, `rank1lemma2_adaptiveEdgeEstimator_consistency`, `rank1_nullMeasure_subEdgeCount_univ_concentrates` |
| `Papers/arxiv_2104_04047/AdaptivePlantedConsistency.lean` | Section 3, Theorem 3.1 (`main.tex:484–505`) planted consistency | `rank1_plantedMeasure_adaptiveEdgeEstimator_consistent_at` |
| `Papers/arxiv_2104_04047/AdaptiveNullCutBounds.lean` | Section 3, Theorem 3.1 (`main.tex:450–482`) cut & inactive bounds | `regFloorVal`, `activeSubsetFamily`, `rank1_nullMeasure_activeOddCut_concentrates`, `rank1_nullMeasure_inactiveSmallSubsets_le` |
| `Papers/arxiv_2104_04047/AdaptiveNullCutBias.lean` | Section 3, Theorem 3.1 (`main.tex:450–482`) odd-cut bias & stability | `adaptiveRootDiff_ge_of_ideal_close`, `idealOddCutWeightSum_sub_nullExpectedOddCut_le`, `one_add_sum_sq_div_mul_nullExpectedEdges_le` |
| `Papers/arxiv_2104_04047/AdaptiveNullTypeI.lean` | Section 3, Theorem 3.1 (`main.tex:450–482`) null Type I error | `rank1_nullMeasure_adaptiveScanStat_ge_tendsto_zero` |
| `Papers/arxiv_2104_04047/AdaptivePower.lean` | Section 3, Theorem 3.1 (`main.tex:387–391`) repaired power | `thm3_adaptiveScanTest_asymptotically_powerful`, `exists_detectable_hypergraph_model_m3` |
| `Papers/arxiv_2104_04047/AdaptiveCounterexampleHelpers.lean` | Section 3, Theorem 3.1 (`main.tex:387–391`) $m = 4$ counterexample setup | `choose_4_bounds_m4`, `plantedMeasure_real_abs_sum_div_sub_one_gt_le`, `nullExpectedOddCut_const_half_m4`, `counterexample_m4_signal_and_cond3` |
| `Papers/arxiv_2104_04047/AdaptiveCounterexample.lean` | Section 3, Theorem 3.1 (`main.tex:387–391`) literal boundary counterexample | `thm3_literal_counterexample_m4` |
| `Papers/arxiv_2104_04047/AdaptiveWitness.lean` | Section 3 (`main.tex:367`), polynomial weight witness | `thm3_polyWeightExample_3_4` |

## Formalization Notes

The following five discrepancies were identified in the compiled LaTeX source `main.tex` (`arXiv:2104.04047v1`) during formalization:

1. **Boundary/cut edge count $A_{D, D^c}$ for odd uniformity $m \ge 3$ (`main.tex`, Section 3, unnumbered display on line 376)**
   - **Compiled statement**: The paper defines
     $$A_{D,D^c}=\frac{1}{m!}\sum_{k=1}^{t_m}\binom{m}{2k-1}\sum_{\substack{\{i_1,\ldots,i_{2k-1}\}\subset D^c\\ \{i_{2k},\ldots,i_m\}\subset D}}A_{i_1\ldots i_m},$$
     where $t_m = m/2$ for even $m$ and $t_m = (m+1)/2$ for odd $m$.
   - **Discrepancy**: Placing $2k - 1$ indices in $D^c$ and $m - (2k - 1)$ indices in $D$ counts hyperedges with an *odd* number of vertices in $D^c$ (equivalently, an *even* number of vertices in $D$ when $m$ is odd). In contrast, the binomial expansion used in the proof on lines 415–420 of `main.tex`,
     $$\left(\sum_{i\in \mathcal{V}-D}W_i-\sum_{i\in D}W_i\right)^m = \left(\sum_{i\in \mathcal{V}}W_i\right)^m - 2\sum_{k=1}^{t_m}\binom{m}{2k-1}\left(\sum_{i\in \mathcal{V}-D}W_i\right)^{2k-1}\left(\sum_{i\in D}W_i\right)^{m-2k+1},$$
     requires $\{i_1,\ldots,i_{2k-1}\} \subset D$ and $\{i_{2k},\ldots,i_m\} \subset D^c$ (an odd number of vertices in $D$). For even $m$, $m - (2k - 1)$ is also odd so the two sums coincide; for odd $m \ge 3$ they differ (for $m = 3$, line 376 sums edges with $2$ or $0$ vertices in $D$ instead of $1$ or $3$ vertices in $D$).
   - **Formal counterexample & repair**: Disproved for $m = 3$ by `Papers.arxiv_2104_04047.odd_m3_literal_cut_counterexample` in `Papers/arxiv_2104_04047/RankOne.lean`. Formalized with `oddCutHyperedges` / `oddCutEdgeCount` (`Odd (e ∩ D).card`), which satisfies the exact binomial identity for all $m \ge 2$ (`adaptiveRootDiff_ideal_eq_weightSum_pow_div_factorial` in `Papers/arxiv_2104_04047/AdaptiveConsistency.lean`).

2. **Omitted subset-vs-ambient normalization in Scenario 1 heterogeneity condition (`main.tex`, Section 2, Equation (5), line 228; Section 4, line 570)**
   - **Compiled statement**: Equation (5) reads
     $$\max_{S\subset \mathcal{V},|S|=n}\max_{D\subset S,|D|<n/(N/n)^{\gamma_N}}\frac{|D|^{(m)}N}{N^{(m)}|D|}\frac{\mu_{D,m}}{\mu_{S,m}}\leq\delta.$$
   - **Discrepancy**: In the proof of Lemma 4.3 (`main.tex`, line 570), Equation (5) is applied to deduce
     $$(\eta_S-1)^2\frac{|D|^{(m)}}{|D|}\mu_{D,m} \leq \delta (\eta_S-1)^2\frac{|S|^{(m)}}{|S|}\mu_{S,m},$$
     which requires $|S|^{(m)}/|S|$ in place of $N^{(m)}/N$, i.e., $\frac{|D|^{(m)}|S|}{|S|^{(m)}|D|}\frac{\mu_{D,m}}{\mu_{S,m}} \le \delta$. When $n = O(N^{0.5-\delta})$ and $m \ge 2$, $N^{(m)}/N \gg |S|^{(m)}/|S|$, so the printed inequality with $N^{(m)}/N$ holds asymptotically along a full sequence satisfying `Scenario1` scale/density assumptions (Eq. (6)), `SparsityCondition`, and `IndistinguishabilityCondition`, even when a dense small subset $D_0 \subset S_0$ ($|D_0| < n / (N/n)^{\gamma_N}$, $D_0 \in E_{S_0}$) violates line 570 and Lemma 4.3 (`main.tex:556–575`).
   - **Formal counterexample & repair**: Disproved asymptotically by `Papers.arxiv_2104_04047.scenario1_global_vs_local_heterogeneity_counterexample` in `Papers/arxiv_2104_04047/Scenario1Counterexample.lean`. Formalized in `Scenario1` (`Papers/arxiv_2104_04047/Indistinguishability.lean`) with the intended $|S|^{(m)}/|S|$ normalization used on line 570.

3. **Trailing `= o(1)` on $\mu_{S,m}^{-1}$ in Scenario 2 (`main.tex`, Section 2, Equation (7), line 236)**
   - **Compiled statement**: Equation (7) prints
     $$\max_{S\subset \mathcal{V},|S|=n}\frac{1}{\mu_{S,m}}=o\left(\frac{\log\frac{N}{n}}{\log n}\right)=o(1).$$
   - **Discrepancy**: Because $p_e \in [0, 1]$, the normalized edge rate satisfies $\mu_{S,m} = \mathbb{E}_0[A_S] / \binom{|S|}{m} \le 1$, so $\mu_{S,m}^{-1} \ge 1$ whenever $\mu_{S,m} > 0$ and cannot be $o(1)$.
   - **Formal proof & repair**: Proven in `Papers.arxiv_2104_04047.edgeRate_inv_ge_one` (`Papers/arxiv_2104_04047/Indistinguishability.lean`). Formalized in `Scenario2` (`Papers/arxiv_2104_04047/Indistinguishability.lean`) using the intended condition $\max_{|S|=n} \mu_{S,m}^{-1} = o(\log(N/n)/\log n)$.

4. **Literal `IsAsymptoticallyPowerless` ($\phi_N(T) \to 1$) for arbitrary tests in Theorem 2.1 (`main.tex`, Section 1, lines 193–194; Section 2, Theorem 2.1, lines 249–256)**
   - **Compiled statement**: Section 1 defines a test $T$ as *asymptotically powerless* if $\phi_N(T) = \mathbb{P}_0(T = 1) + \max_{|S| = n} \mathbb{P}_S(T = 0) \to 1$, and Theorem 2.1 states that under Condition (8) *all tests are asymptotically powerless*.
   - **Discrepancy**: While contiguity and the truncated second-moment bound imply the sharp lower bound $\liminf_{k \to \infty} \phi_{N_k}(T_k) \ge 1$ for every test sequence $T_k \in \{0, 1\}$, an arbitrary test need not have $\limsup \phi_{N_k}(T_k) \le 1$. In fact, an inverted test (rejecting when edge counts are low on a fixed subset $S_0$) can satisfy $\phi_{N_k}(T_k) \to 2$ under all hypotheses of Theorem 2.1, falsifying $\phi_{N_k}(T_k) \to 1$.
   - **Formal counterexample & repair**: Disproved by `Papers.arxiv_2104_04047.thm1_literal_all_tests_powerless_counterexample` in `Papers/arxiv_2104_04047/Theorem1Counterexample.lean` ($\phi_{N_k}(T_k) \to 2$). Repaired in `Papers/arxiv_2104_04047/SecondMoment.lean` via the unconditional risk lower bound `thm1_testRisk_eventually_ge` ($\phi_{N_k}(T_k) \ge 1 - o(1)$ for every $\{0,1\}$-valued test), the minimax risk convergence theorem `thm1_minimax_testRisk_tendsto_one` ($\inf_T \phi_{N_k}(T) \to 1$), and `thm1_all_tests_asymptotically_powerless` under the upper-risk hypothesis $\limsup_{k \to \infty} \phi_{N_k}(T_k) \le 1$.

5. **Boundary separation vs. $+O(1 / |D|)$ diagonal odd-cut bias for $m \ge 4$ in Theorem 3.1 (`main.tex`, Section 3, Theorem 3.1, lines 387–391)**
   - **Compiled statement**: Theorem 3.1 states that if $n = o(N)$, $\rho_S \mathbb{E}_0[A_{D^*_S}] \to \infty$, and Condition (13) holds ($\min_{|S| = n} \max_{D \subset S} \frac{|D|^{(m)} \mu_{D,m} h(\rho_S - 1)}{|D| \log(N / |D|)} \ge 1 + \epsilon$), then under the rank-1 heterogeneity condition (14) the adaptive scan test $\widehat{T}_n$ is asymptotically powerful ($\phi_{N_k}(\widehat{T}_{n_k}) \to 0$).
   - **Discrepancy**: Unlike the ideal binomial expectation $(2 \sum_{i \in D} W_i) \dots$, the true null expectation $\mathbb{E}_0[A_{D, D^c}]$ omits non-injective $m$-tuples in $A_{\mathcal{V}}$ and $A_{D, D^c}$. For $m \ge 4$, this diagonal discrepancy introduces an additive relative overestimate in $\widehat{p}_{D, m}$ of order $\ge c_m / |D|$ (specifically $\ge 6 / |D|$ when $m = 4$ and $W$ is constant). If $\rho_{k, S} - 1 \to 0$ faster than $1 / |D|$ (for instance $m = 4$, $n_k = M_k^2$, $N_k = M_k^4$, $W_{k, i} \equiv 1 / 2$, $\delta_4 = 0$, $\rho_{k, S} = 1 + 1 / n_k$), all literal hypotheses of Theorem 3.1 hold while $\widehat{p}_{D, m} / \mathbb{E}_0[A_D]$ exceeds $\rho_{k, S_0}$ on all large $D \subseteq S_0$, causing $A_{D} / \widehat{p}^*_{D, m} \le 1$ with high $\mathbb{P}_{S_0}$-probability and driving $\phi_{N_k}(\widehat{T}_{n_k}) \to 1$.
   - **Formal counterexample & repair**: Disproved for $m = 4$ by `Papers.arxiv_2104_04047.thm3_literal_counterexample_m4` in `Papers/arxiv_2104_04047/AdaptiveCounterexample.lean`. Repaired sharply for all $m \ge 2$ under the paper's qualitative `RankOneHeterogeneityCond` in `Papers.arxiv_2104_04047.thm3_adaptiveScanTest_asymptotically_powerful` (`Papers/arxiv_2104_04047/AdaptivePower.lean`) by adding the constant signal-separation hypothesis $\exists c > 0,\ \forall k\ S,\ |S| = n_k \implies 1 + c \le \rho_{k, S}$ (vanishing local alternatives $\rho_{k, S} \to 1$ would require quantitative bias and concentration control of order $o_P(\rho_{k, S} - 1)$ beyond `RankOneHeterogeneityCond`), and illustrated on the paper's heterogeneous weight family `polyWeightExample 3 4` (`main.tex:367`) in `Papers.arxiv_2104_04047.thm3_polyWeightExample_3_4` (`Papers/arxiv_2104_04047/AdaptiveWitness.lean`).
