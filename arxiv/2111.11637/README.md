# Formalization of `arXiv:2111.11637v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *On the Capacity of MISO Optical Intensity Channels With Per-Antenna Intensity Constraints*
- **Author(s)**: Ru-Han Chen, Longguang Li, Jian Zhang, Wenyi Zhang, Jing Zhou
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2111.11637 (`arXiv:2111.11637v2`); DOI: https://doi.org/10.1109/tit.2022.3150856; IEEE Transactions on Information Theory
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Mathematical Scope

This formalization covers all compiled mathematical definitions, propositions, lemmas, theorems, corollaries, algorithms, remarks, and Examples 1–3 of `revised_version_black.tex` (`arXiv:2111.11637v2`) inside `namespace Papers.arxiv_2111_11637`, built on shared `Mathlib`, `TauCeti`, and `PaperLib` carriers. All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external megatheorems, and zero open-conjecture axioms.

- Five statement-level discrepancies identified in the source text (Theorems 6 and 9, three parts of Proposition 10, the Section VII deterministic total-average Remark, and the Example 3(2) OOK expectation value) are formally refuted by counterexample theorems and paired with repaired sharp theorems; see [Formalization Notes](#formalization-notes).
- Numerical capacity-bound plots and floating-point ODE/optimization curves from Section V-D (Figs. 1–4) are not reproduced numerically, whereas all mathematical theorems, capacity bounds, asymptotics, signaling algorithms, and Examples 1–3 (including Figure 6) are formalized.

---

## Module Map

Root entry point: [Papers/arxiv_2111_11637.lean](Papers/arxiv_2111_11637/).

1. **[Defs.lean](Papers/arxiv_2111_11637/Defs.lean)** — Channel gains and intensity predicates (`IsGainVector`, `IsIntensityVector`, `IsOrderedIntensity`, `IsStrictOrderedIntensity`), AWGN kernels and capacities (`ecCapacity`, `bcCapacity`, `btaCapacity`), stop-loss transforms, comonotonicity, `(h, α)`-decomposability, maximally convex law `maxConvexMeasure`, greedy maps, and dual/variance quantities (`gammaE`, `gammaB`, `maxVarE`, `optThresholdB`, `rawOptThresholdB`, `maxVarB`).
2. **[ChannelBasics.lean](Papers/arxiv_2111_11637/ChannelBasics.lean)** — Data-processing MISO-to-SISO reduction (`channelMutualInfo_misoAwgnKernel_eq`), EC-OIC reflection symmetry (`ecCapacity_one_sub`), BC-OIC saturation (`bcCapacity_eq_half_of_ge_half`), mergeability (`ecCapacity_merge`, `bcCapacity_merge`, `lemma:mergeability`), and unnormalized scale invariance (`unnormalized_capacity_eq`).
3. **[Prelims.lean](Papers/arxiv_2111_11637/Prelims.lean)** — Quantile Galois inequality (`prop_quantile`), stop-loss transform identities and area representation (`prop_area`), convex-order characterization and variance order (`convexOrder_iff_stopLossIntegral_le`, `variance_le_of_convexOrder`), and comonotonicity quantile characterization (`isComonotonicLaw_iff_quantile`).
4. **[MaxConvex.lean](Papers/arxiv_2111_11637/MaxConvex.lean)** — Partial gain sums, residual means, moments and variance `maxVarE` of `maxConvexMeasure`, piecewise-linear SLT majorization (`convexOn_le_maxConvexSLT`), and comonotonic decomposability (`prop_mcd`, Proposition `Prob:MCD`).
5. **[LogConcaveDensity.lean](Papers/arxiv_2111_11637/LogConcaveDensity.lean)** — Log-concave density bounds, `TP₂` shift-kernel monotonicity (`logConcave_tp2`), and closure of `[0, 1]`-supported log-concave densities under positive linear combinations (`pi_linearComb_has_logConcave_density`).
6. **[EfronMonotonicity.lean](Papers/arxiv_2111_11637/EfronMonotonicity.lean)** — Efron's conditional-expectation monotonicity theorem (`efron_condExp_monotone`) and constructive conditional-expectation decomposition (`remark_decomp2`, Remark `decomp2`).
7. **[GreedyDecomp.lean](Papers/arxiv_2111_11637/GreedyDecomp.lean)** — Parametrized greedy-map SLT step (`prop_slt`), necessity of stop-loss conditions (`lemma_necessary`), and inductive greedy threshold existence (`exists_greedyMap_chain`).
8. **[Decomposition.lean](Papers/arxiv_2111_11637/Decomposition.lean)** — Main decomposability characterizations (`thm_main`, `thm_main2`), SISO capacity monotonicity (`siso_ecCapacity_monotoneOn`), BC-OIC optimal intensity allocation (`bcCapacity_eq_iSup_ecCapacity_min`, Remark `opt_power`), and equivalent SISO capacity expressions (`corollary_ecc`, `corollary_bcmc`).
9. **[UpperBounds.lean](Papers/arxiv_2111_11637/UpperBounds.lean)** — SISO and total-average MISO upper bounds (`ecCapacity_le_siso`, `bcCapacity_le_siso`, `bcCapacity_le_bta`, `ecCapacity_le_bta`), maximum-variance upper bounds (`ecCapacity_le_maxVarE`, `bcCapacity_le_maxVarB`), and counterexample `disproof_raw_bcmc_max_var_bnd`.
10. **[EntropyMax.lean](Papers/arxiv_2111_11637/EntropyMax.lean)** — Dual profile optimization and KKT existence of maximum-entropy `[0, 1]` densities achieving `gammaE` and `gammaB` (`exists_maxEntropyMeasure_ec`, `exists_maxEntropyMeasure_bc`), plus first-entry reduction `gammaE_eq_tail_of_first_eq_one`.
11. **[LowerBounds.lean](Papers/arxiv_2111_11637/LowerBounds.lean)** — Smoothing and AWGN EPI lower bounds for EC-OIC and BC-OIC (`ecCapacity_ge_lowerBound`, `bcCapacity_ge_lowerBound`, Theorems `ecmc:lbd`, `bcmc:lbd`).
12. **[DualityBounds.lean](Papers/arxiv_2111_11637/DualityBounds.lean)** — Three-piece auxiliary density duality upper bounds for EC-OIC (`ecCapacity_le_duality_nonneg`, `ecCapacity_le_duality_nonpos`, Theorem `ubd:ecc`) and BC-OIC (`bcCapacity_le_duality`, Theorem `ubd:bcc`).
13. **[Asymptotics.lean](Papers/arxiv_2111_11637/Asymptotics.lean)** — Low-SNR capacity slopes (`ecCapacity_lowSNR_tendsto`, `bcCapacity_lowSNR_tendsto`, `disproof_raw_thm_lowsnr_bc`, Theorem `thm:lowsnr`) and high-SNR asymptotic capacities (`ecCapacity_highSNR_tendsto`, `bcCapacity_highSNR_tendsto`, Theorem `thm:highsnr`).
14. **[Signaling.lean](Papers/arxiv_2111_11637/Signaling.lean)** — Iterative greedy signaling (`iterGreedyRemainder`, `iterGreedySignal`, `algorithm_iteration_decomposable`, `exists_iterGreedy_thresholds`, `Algorithm:iteration`) and Appendix E threshold uniqueness and monotonicity lemmas (`appE_lemma1_stopLoss_unique`, `appE_lemma2_monotone_thresholds`).
15. **[PartitionSignaling.lean](Papers/arxiv_2111_11637/PartitionSignaling.lean)** — Interval-partition characterization (`Prop:Partition`), three formal counterexamples (`disproof_prop_partition_upper_domain`, `disproof_prop_partition_eta_nonunique`, `disproof_prop_partition_count_le`), repaired partition equivalence (`prop_partition_repaired`, `prop_partition_repaired_last`), `Algorithm:partition` signaling equivalence (`iterGreedySignal_eq_partitionSignal`, `algorithm_partition_decomposable`), and BC-OIC realization (`bc_partition_realization`).
16. **[SignalingExamples.lean](Papers/arxiv_2111_11637/SignalingExamples.lean)** — Deterministic total-average remark (`disproof_remark_totalAvg_raw_signal`, `remark_deterministic_partition_totalAvg`) and Examples 1–3 (`example1_maxConvex_signaling`, `example2_ec_maxEntropy_signaling`, `example3_normalization_and_merge`, `example3_maxEntropy_signaling`, `disproof_example3_ook_mean`, `example3_ook_realization`, `example3_8ask_signaling`).

---

## Verification Summary

All modules compile cleanly on `HEAD` with zero `sorry`s, pass scoped `lake build`, `lake exe runLinter --no-build`, scoped `lake exe module-system`, and `lake exe axioms --module` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Source reference: Ru-Han Chen, Longguang Li, Jian Zhang, Wenyi Zhang, and Jing Zhou, *On the Capacity of MISO Optical Intensity Channels With Per-Antenna Intensity Constraints*, `arXiv:2111.11637v2` (`revised_version_black.tex`).

Every formalizable statement in `revised_version_black.tex` is verified in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with five statement-level discrepancies identified and repaired with formal counterexamples and sharp repaired theorems.

---

### 1. BC-OIC Maximum-Variance Threshold (Theorem 6 & Theorem 9)

- **Source location**: Theorem 6 (`revised_version_black.tex`, Section V-B.2), Appendix B, and Theorem 9 (Section V-C.1).
- **Discrepancy**:
  1. Appendix B defines
     $$\beta^* = \inf \left\{ \beta \in (\alpha_{n_t}, \alpha_1] : \mathsf{H}_{[k_\beta]} (1 - 2\beta) - 2 (1 - \mathsf{H}_{[k_\beta]}) \bar{\alpha}_{k_\beta} \le 0 \right\}.$$
     When $\alpha_{n_t} < 1/2$ and $\nu'(\beta) > 0$ on all of $(\alpha_{n_t}, \alpha_1]$ (for example when $\alpha_1 < 1/2$ is small enough relative to the residual means), the candidate set is empty. The unguarded infimum is then $+\infty$ (or `0` under real `sInf ∅ = 0` in `rawOptThresholdB`), producing a zero variance formula strictly below both the BC-OIC capacity upper bound and the low-SNR capacity slope.
  2. Theorem 6 writes $k_\beta = \{k \in [n_t] : \alpha_k \ge \beta\}$ as a subset rather than its cardinality $|\{k \in [n_t] : \alpha_k \ge \beta\}|$, and Theorem 6 omits the regime $\alpha_{n_t} \ge 1/2$ (which Appendix B excludes and where $V_{\max}^{\mathrm{B}} = 1/4$).
- **Formal disproofs**:
  - `Papers.arxiv_2111_11637.disproof_raw_bcmc_max_var_bnd` (`UpperBounds.lean`): for `n = 2`, `h = ![1/2, 1/2]`, `α = ![1/4, 1/8]`, `σ = 1` (satisfying all standing assumptions), `rawOptThresholdB = 0`, `branchVarB h α 0 = 0`, and `(1/2) log (1 + 0 / σ²) < bcCapacity h α 1`.
  - `Papers.arxiv_2111_11637.disproof_raw_thm_lowsnr_bc` (`Asymptotics.lean`): for the same `n = 2`, `h = ![1/2, 1/2]`, `α = ![1/4, 1/8]`, `σ² * bcCapacity h α σ` fails to converge to `branchVarB h α (rawOptThresholdB ...) / 2 = 0`.
- **Sharp repair**:
  - Define `optThresholdB` via `sInf (insert (α 0) {...})` so $\beta^* = \alpha_1$ when $\nu'(\beta) > 0$ throughout $(\alpha_{n_t}, \alpha_1]$; resolve $k_\beta$ as cardinality `thresholdCard α β`; set `maxVarB = 1 / 4` when $1 / 2 \le \alpha_{n_t}$. Proved in `bcCapacity_le_maxVarB` (`UpperBounds.lean`) and `bcCapacity_lowSNR_tendsto` (`Asymptotics.lean`).

---

### 2. Interval Partition Characterization (Proposition 10)

- **Source location**: Proposition 10 (`revised_version_black.tex`, Section VII) and Appendix E.
- **Discrepancies**:
  1. **Upper domain endpoint (Proposition 10)**: At index $i - 1$ (corresponding to $\kappa_{i-1}^*$), Proposition 10 specifies $\kappa \in [0, \min\{\kappa_i^*, \mathsf{H}_{[i-1]}\}]$ in 1-based indexing (i.e., `min (v_{k+1}) H_{[k+1]}` in 0-based `Fin n` indexing). When $v_k^* \le \mathsf{H}_{[k]} < \min\{v_{k+1}^*, \mathsf{H}_{[k+1]}\}$, evaluating at $\kappa = \min\{v_{k+1}^*, \mathsf{H}_{[k+1]}\}$ leaves insufficient measure in $[\kappa, 1] \setminus \bigcup_{j > k} \mathcal{P}_j$ to attain $h_k$.
  2. **Non-uniqueness of $\eta_{i-1}(\kappa)$ (Proposition 10)**: The condition $\mu([\kappa, \eta_{i-1}(\kappa)] \setminus \bigcup_{m=i}^{n_t} \mathcal{P}_m) = h_{i-1}$ (`rawEtaCond`) does not uniquely determine $\eta_{i-1}(\kappa)$ on $[\kappa + h_{i-1}, 1]$ whenever $\eta_{i-1}(\kappa)$ reaches the left endpoint of a later set $\mathcal{P}_m$ of nonzero measure, even at $\kappa = v_k^*$ inside the repaired domain.
  3. **Non-strict threshold count $N_{i-1}(\kappa)$ (Proposition 10)**: The statement defines $N_{i-1}(\kappa) = |\{j : \kappa_j^* \le \eta_{i-1}(\kappa),\, i-1 < j \le n_t\}|$ (`rawPartitionCount`), whereas Appendix E shifts to strict inequality $\kappa_j^* < \eta_{i-1}(\kappa)$. When $\eta_{i-1}(\kappa) = \kappa_j^*$ for some $j > i - 1$, non-strict counting overcounts by $h_j \alpha_j$.
- **Formal disproofs** (`PartitionSignaling.lean`, with `n = 3`, `h = ![1/4, 1/4, 1/2]`, `α = ![3/4, 1/2, 1/4]`, `ν = maxConvexMeasure h α`, `v = ![0, 1/4, 1/2]`):
  - `Papers.arxiv_2111_11637.disproof_prop_partition_upper_domain`
  - `Papers.arxiv_2111_11637.disproof_prop_partition_eta_nonunique`
  - `Papers.arxiv_2111_11637.disproof_prop_partition_count_le`
- **Sharp repair**:
  - Restrict the domain to $\kappa \in [0, \min\{v_{k+1}^*, \mathsf{H}_{[k]}\}]$ (i.e., $\mathsf{H}_{[i-2]}$ in 1-based indexing), define `partitionEta` as the minimal endpoint $\inf\{\eta \ge \kappa : \mu([\kappa, \eta) \setminus \bigcup_{j > k} \mathcal{P}_j) = h_k\}$, and define `partitionCount` with strict inequality $v_j^* < \eta$. Proved in `prop_partition_repaired` and `prop_partition_repaired_last` (`PartitionSignaling.lean`).
- **Typographical note**: Proposition 10 and Appendix E write $\bigcup_{m=i}^{n_t} \mathcal{P}_i$ with subscript $\mathcal{P}_i$ instead of $\mathcal{P}_m$.

---

### 3. Section VII Deterministic Total-Average Remark (`revised_version_black.tex`)

- **Source location**: Remark following Algorithm 2 (`revised_version_black.tex`, Section VII).
- **Discrepancy**: For descending gains $h_1 \ge \cdots \ge h_{n_t}$, the Remark writes $X_k = (S - \mathsf{H}_{[k]})_+ / h_k$ as a special case of Algorithm 2 with $\mathcal{P}_k = [\mathsf{H}_{[k-1]}, \mathsf{H}_{[k]})$. With the upper cumulative sum $\mathsf{H}_{[k]}$ instead of $\mathsf{H}_{[k-1]}$ and without peak clipping to $[0, 1]$, this expression can exceed `1` and fails $\sum_k h_k X_k = S$.
- **Formal disproof**: `Papers.arxiv_2111_11637.disproof_remark_totalAvg_raw_signal` (`SignalingExamples.lean`): for `n = 3`, `h = ![2/5, 2/5, 1/5]`, and `s = 1`, `rawTotalAvgSignal h 0 1 = 3/2 ∉ [0, 1]` and `∑ k, h k * rawTotalAvgSignal h k.1 1 = 4/5 ≠ 1`.
- **Sharp repair**: Use the clipped lower-gain formula `detTotalAvgSignal` $X_k = \min((S - \mathsf{H}_{[k-1]})_+ / h_k, 1)$, formalized in `remark_deterministic_partition_totalAvg` (`SignalingExamples.lean`), which coincides with Algorithm 2 on $\mathcal{P}_k = [\mathsf{H}_{[k-1]}, \mathsf{H}_{[k]})$ and minimizes total average intensity $\sum_k W_k$ for descending gains.

---

### 4. Example 3(2) Nonequiprobable OOK Mean (`revised_version_black.tex`)

- **Source location**: Section VII, Example 3(2) (`revised_version_black.tex`).
- **Discrepancy**: For $\mathcal{S}_{\textnormal{OOK}} = \{0, 1\}$ with $\mathbb{P}\{S = 1\} = 0.1$, normalized channel gains $\mathbf{h} = (0.4, 0.6)^{\mathsf{T}}$, and $\mathbf{a}^{\dagger} = (0.1, 0.1)^{\mathsf{T}}$, the text writes $\mathbb{E}[S] = 0.15 = \mathbf{h}^{\mathsf{T}}\mathbf{a}^{\dagger}$, whereas $\mathbb{E}[S] = 0.1$ and $\mathbf{h}^{\mathsf{T}}\mathbf{a}^{\dagger} = 0.4(0.1) + 0.6(0.1) = 0.1$.
- **Formal disproof and repair**: `Papers.arxiv_2111_11637.disproof_example3_ook_mean` (`SignalingExamples.lean`) proves `∫ s, s ∂νOOK = 1/10`, `∑ k, h k * aDagger k = 1/10`, and both `≠ 3/20`; `Papers.arxiv_2111_11637.example3_ook_realization` verifies `(h, a†)`-decomposability and spatial-repetition feasibility in the unnormalized $3 \times 1$ BC-OIC.

---

### 5. Minor Numerical Rounding and Bracket Notes (`revised_version_black.tex`)

- **Example 2**: The partition expression $\mathcal{P}_2 = [0.4, 0.564) \cup [(0.964, 1)$ contains a typographical extra left parenthesis; Figure 6 (`interval.pdf`) and `example2_ec_maxEntropy_signaling` verify $\mathcal{P}_1 = [0.4, 0.564) \cup [0.964, 1)$ (in 0-based indexing).
- **Example 3(3)**: For equiprobable `8`ASK with $\mathbf{h} = (0.4, 0.6)$ and $\bm{\alpha} = (0.4, 0.1)$ ($\mathbf{h}^{\mathsf{T}}\bm{\alpha} = 0.22$), the values $\Delta = 0.0629$ and $\kappa_2^* = 0.226$ are rounded decimal approximations of the exact rationals $\Delta = 11/175$ and $\kappa_2^* = 79/350$ verified in `example3_8ask_signaling` (`SignalingExamples.lean`).
