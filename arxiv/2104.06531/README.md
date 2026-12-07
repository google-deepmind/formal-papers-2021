# Formalization of `arXiv:2104.06531v1` — *A Refined Probabilistic Error Bound for Sums*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

None. (See [Formalization Notes](#formalization-notes).)

## Source & Attribution

- **Title**: *A Refined Probabilistic Error Bound for Sums*
- **Author**: Eric Hallman (Department of Mathematics, North Carolina State University)
- **Copyright**: Copyright © 2021 Eric Hallman (retained under the Creative Commons Attribution 4.0 International license)
- **Source**: [https://arxiv.org/abs/2104.06531](https://arxiv.org/abs/2104.06531) (`arXiv:2104.06531v1`, `math.NA`, dated 2021-04-13; `main.tex` and `ex_shared.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (full legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original work is provided "as-is" without warranties or conditions of any kind, as set forth in Section 5 of the Creative Commons Attribution 4.0 International Public License ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2104_06531.lean` and `Papers/arxiv_2104_06531/*.lean`) and companion documentation (`README.md`) are an AI-generated mathematical formalization adapted from the source preprint `arXiv:2104.06531v1`, translating its definitions, probabilistic models, lemmas, and theorems into machine-checked Lean 4 statements and proofs. No endorsement by, or affiliation with, the original author is implied.

## Scope & Foundations

This directory formalizes all mathematical definitions, probabilistic rounding and data models, lemmas, and theorems in Sections 1–5 of Eric Hallman, *A Refined Probabilistic Error Bound for Sums* (`arXiv:2104.06531v1`, dated 2021-04-13), strictly inside `namespace Papers.arxiv_2104_06531` and exported via `Papers/arxiv_2104_06531.lean` (`Papers.arxiv_2104_06531`):

- **Empirical experiments (Section 6)**: Section 6 of the paper presents empirical Matlab R2021a floating-point simulations (`fp16` and `bfloat16` via Higham and Pranesh's `chop` routine) and contains no formal mathematical theorems; accordingly, Sections 1–5 constitute the entire mathematical scope formalized here.
- **Reusable probability & numerical-analysis foundations**:
  - `PaperLib.NumericalAnalysis.FloatingPoint.Basic` (`FloatingPoint.flSum`, `FloatingPoint.IsFloatRound`)
  - `PaperLib.Probability.Martingale.MaximalAzuma` (conditional Hoeffding bounds on predictable intervals, maximal Azuma–Hoeffding inequalities with $\mathcal{F}_0$-measurable variance envelopes, and predictable bad-event relaxations)
  - `TauCeti.Probability.Moments.Azuma` and `TauCeti.Analysis.SpecialFunctions.Exp.Chord`

## Mathematical Overview & Section Mapping

All paper-specific declarations below live in `namespace Papers.arxiv_2104_06531`.

1. **Section 2 — Notation, Stochastic Rounding, and Probabilistic Models (`Defs.lean` & `FirstBound.lean`)**:
   - Exact partial sums $s_k$ (`exactPartialSum`), left-to-right recursive computed sums $\hat{s}_k$ (`recSum`, bridged directly to `FloatingPoint.flSum` via `recSum_eq_flSum` and `recSum_eq_flSum_take`), forward errors $E_k = \hat{s}_k - s_k$ (`forwardError`, `forwardError_succ`), and the Euclidean partial-sum vector $\mathbf{s}_n = (s_2, \ldots, s_n) \in \mathbb{R}^{n-1}$ (`partialSumVec`, `norm_partialSumVec_sq_eq_sum_Icc`).
   - Logarithmic failure-probability factor $\lambda(\delta) = \sqrt{2 \log(2 / \delta)}$ (`failFactor`, including the slow-growth benchmark $\lambda(10^{-16}) \le 9$ in `failFactor_ten_pow_neg_sixteen_le_nine`) and all-orders exponential factor $\tilde{\gamma}_n(u, \delta)$ (`gammaTilde`).
   - Two-point stochastic rounding (`stochRoundMeasure`), proving unbiasedness (`integral_stochRoundMeasure`, `integral_relErr_stochRoundMeasure`), positive- and negative-argument relative-error interval width bounds $b_k - a_k \le 2u$ (`ae_relErr_mem_Icc_stochRoundMeasure`, `ae_relErr_mem_Icc_stochRoundMeasure_of_neg`), and the general $|\delta| \le 2u$ bound (`ae_abs_relErr_le_two_mul_stochRoundMeasure`).
   - Probabilistic models of roundoff errors and random summands (`IsSimpleRoundoff`, `isSimpleRoundoff_of_zero_head` for the $\delta_1 = 0$ convention, `IsMeanIndepRoundoff`, `IsIntervalData`, `IsRefinedRoundoff`) formulated on `MeasureTheory.Filtration.natural` and the joint filtration `refinedFiltration`, together with the inclusion `IsSimpleRoundoff.isMeanIndepRoundoff`.
   - Predictable-interval and bad-event maximal Azuma–Hoeffding concentration inequalities (Lemma 2.3 and its two maximal/bad-event generalizations) proved at general measure-theoretic generality in `PaperLib.Probability.Martingale.MaximalAzuma` and recalled 1-to-1 in `FirstBound.lean` (`azumaHoeffding_predictable`, `maximalAzumaHoeffding_predictable`, `maximalAzumaHoeffding_bad_event`).
2. **Section 3 — First Structural Bound (`FirstBound.lean`)**:
   - Exact forward-error expansion $E_n = \sum_{k=2}^n s_k \delta_k \prod_{j=k+1}^n (1 + \delta_j)$ (`forwardError_eq_sum`, `forwardError_eq_sum_Icc`, Lemma 3.1).
   - High-probability maximal cumulative-product bound $\max_{1 \le k \le n} \lvert \prod_{j=k+1}^n (1 + \delta_j) - 1 \rvert \le \tilde{\gamma}_n(u, \delta_0)$ (`measureReal_max_abs_prod_one_add_sub_one_gt_le`, `measureReal_max_Icc_abs_prod_one_add_sub_one_gt_le`, Lemma 3.2).
   - General reversed-filtration bridge for random data independent of the roundoffs (`measureReal_abs_forwardError_gt_le_of_indep_data`), Theorem 3.3 (`measureReal_abs_forwardError_gt_le_simple`, `IsSimpleRoundoff.measureReal_abs_forwardError_gt_le`), and the Section 3.1 stochastic-rounding $u \leftarrow 2u$ specialization (`measureReal_abs_forwardError_gt_le_simple_stochastic`).
3. **Section 4 — Second Structural Bound (`SecondBound.lean`)**:
   - Order-$j$ error polynomial components $S_k^{(j)}$ (`orderErrorTerm`), vanishing for $k \le j$ (`orderErrorTerm_eq_zero_of_le`), hockey-stick identities (`orderErrorTerm_one_eq_sum`, `orderErrorTerm_succ_eq_sum`), and finite order decomposition $E_k = \sum_{j=1}^{n-1} S_k^{(j)}$ (`forwardError_eq_sum_orderErrorTerm`, Eq. (4.1)).
   - Martingale property of $k \mapsto S_{k+1}^{(j)}$ under mean-independent roundoffs (`martingale_orderErrorTerm`, `IsMeanIndepRoundoff.martingale_orderErrorTerm`, `IsRefinedRoundoff.martingale_orderErrorTerm`).
   - Theorem 4.1 (`measureReal_abs_forwardError_gt_le_mainStructural_of_norm_bound`, `measureReal_abs_forwardError_gt_le_mainStructural_geom`, `measureReal_abs_forwardError_gt_le_mainStructural`, `IsMeanIndepRoundoff.measureReal_abs_forwardError_gt_le`), provided in both unguarded geometric-sum form $\sum_{j=0}^{n-2} \kappa^j$ (valid for all $\kappa \ge 0$, including $\kappa = 1$) and closed-form quotient $(1 - \kappa^{n-1})/(1 - \kappa)$ for $n \ge 2$ and $\kappa \ne 1$.
4. **Section 5 — A Priori Bounds for Random Data (`RandomData.lean`)**:
   - Maximal partial-sum concentration for $|s_k - k \mu_x|$ and $|s_k|$ (`measureReal_max_abs_partialSum_sub_mul_gt_le`, `measureReal_max_abs_partialSum_gt_le`) and Euclidean norm concentration $\|\mathbf{s}_n\|_2 \le n^{3/2} |\mu_x| + n C_x \sqrt{2 \log(2n / \delta_0)}$ (`measureReal_partialSumVec_norm_gt_le`, `measureReal_partialSumVec_norm_gt_le_sbound`, Eq. (5.1)).
   - Theorem 5.1 (`measureReal_abs_forwardError_gt_le_mainGeneral_geom`, `measureReal_abs_forwardError_gt_le_mainGeneral`, `IsRefinedRoundoff.measureReal_abs_forwardError_gt_le`) and Theorem 5.2 (`measureReal_abs_forwardError_gt_le_simpleGeneral`, `measureReal_abs_forwardError_gt_le_simpleGeneral_of_models`, `measureReal_abs_forwardError_gt_le_simpleGeneral_of_sum_iIndepFun`, `measureReal_abs_forwardError_gt_le_simpleGeneral_stochastic`).
   - Non-degenerate `n = 3` intended-domain joint non-vacuity witnesses (`exists_fin3_intended_domain_simple_witness`, `exists_fin3_intended_domain_refined_witness`) on `Fin 3 → Bool × Bool` with $\mu_x = 1 \ne 0$, $C_x = 1/2 > 0$, $u = 1/8$, genuinely data- and roundoff-dependent predictable intervals $[a_k, b_k]$, $\kappa \ne 1$, and sample-path forward-error variation.

## Source-to-Lean Correspondence

| Paper Item (`main.tex`) | Lean Module | Key Declarations (`Papers.arxiv_2104_06531.*`) |
|:--- |:--- |:--- |
| Sec. 2.1, Notation & $\lambda(\delta)$ (lines 55–67) | `Defs.lean` | `exactPartialSum`, `recSum`, `recSum_eq_flSum`, `forwardError`, `forwardError_succ`, `partialSumVec`, `norm_partialSumVec_sq_eq_sum_Icc`, `failFactor`, `failFactor_ten_pow_neg_sixteen_le_nine` |
| Sec. 2.2, Eq. `` (lines 75–81, 95) | `Defs.lean` | `stochRoundMeasure`, `isProbabilityMeasure_stochRoundMeasure`, `integral_stochRoundMeasure`, `integral_relErr_stochRoundMeasure`, `ae_relErr_mem_Icc_stochRoundMeasure`, `ae_relErr_mem_Icc_stochRoundMeasure_of_neg`, `ae_abs_relErr_le_two_mul_stochRoundMeasure`, `exists_nontrivial_stochRoundMeasure` |
| Sec. 2.2, Models ``, ``, ``, `` (lines 84–112) | `Defs.lean` | `IsSimpleRoundoff`, `isSimpleRoundoff_of_zero_head`, `IsMeanIndepRoundoff`, `IsIntervalData`, `IsRefinedRoundoff`, `IsSimpleRoundoff.isMeanIndepRoundoff`, `IsMeanIndepRoundoff.ae_abs_le_two_mul`, `IsRefinedRoundoff.ae_abs_le_two_mul` |
| Sec. 2.3, Lemma `` & maximal/bad-event generalizations (lines 116–146) | `FirstBound.lean` (backed by `PaperLib/Probability/Martingale/MaximalAzuma.lean`) | `azumaHoeffding_predictable`, `maximalAzumaHoeffding_predictable`, `maximalAzumaHoeffding_bad_event` |
| Sec. 3, Lemma `` & Eq. `` (lines 150–164) | `FirstBound.lean` | `forwardError_eq_sum`, `forwardError_eq_sum_Icc` |
| Sec. 3, Lemma `` (lines 167–179) | `Defs.lean`, `FirstBound.lean` | `gammaTilde`, `measureReal_max_abs_prod_one_add_sub_one_gt_le`, `measureReal_max_Icc_abs_prod_one_add_sub_one_gt_le` |
| Sec. 3, Thm. `` & Sec. `` (lines 182–200) | `FirstBound.lean` | `measureReal_abs_forwardError_gt_le_of_indep_data`, `measureReal_abs_forwardError_gt_le_simple`, `IsSimpleRoundoff.measureReal_abs_forwardError_gt_le`, `measureReal_abs_forwardError_gt_le_simple_stochastic` |
| Sec. 4, Eq. ``, hockey-stick identities & martingale property (lines 206–227) | `SecondBound.lean` | `orderErrorTerm`, `orderErrorTerm_eq_zero_of_le`, `orderErrorTerm_one_eq_sum`, `orderErrorTerm_succ_eq_sum`, `forwardError_eq_sum_orderErrorTerm`, `martingale_orderErrorTerm` |
| Sec. 4, Thm. `` (lines 229–256) | `SecondBound.lean` | `measureReal_abs_forwardError_gt_le_mainStructural_of_norm_bound`, `measureReal_abs_forwardError_gt_le_mainStructural_geom`, `measureReal_abs_forwardError_gt_le_mainStructural`, `IsMeanIndepRoundoff.measureReal_abs_forwardError_gt_le_geom`, `IsMeanIndepRoundoff.measureReal_abs_forwardError_gt_le` |
| Sec. 5, Eq. `` (lines 263–274) | `RandomData.lean` | `measureReal_max_abs_partialSum_sub_mul_gt_le`, `measureReal_max_abs_partialSum_gt_le`, `measureReal_partialSumVec_norm_gt_le`, `measureReal_partialSumVec_norm_gt_le_sbound` |
| Sec. 5, Thm. `` (lines 276–282) | `RandomData.lean` | `measureReal_abs_forwardError_gt_le_mainGeneral_geom`, `measureReal_abs_forwardError_gt_le_mainGeneral`, `IsRefinedRoundoff.measureReal_abs_forwardError_gt_le_geom`, `IsRefinedRoundoff.measureReal_abs_forwardError_gt_le` |
| Sec. 5, Thm. `` (lines 287–293) | `RandomData.lean` | `measureReal_abs_forwardError_gt_le_simpleGeneral`, `measureReal_abs_forwardError_gt_le_simpleGeneral_of_models`, `measureReal_abs_forwardError_gt_le_simpleGeneral_of_sum_iIndepFun`, `measureReal_abs_forwardError_gt_le_simpleGeneral_stochastic` |
