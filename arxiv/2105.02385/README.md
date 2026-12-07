# `arxiv-2105.02385`: A Gladyshev Theorem for Trifractional Brownian Motion and $n$-th Order Fractional Brownian Motion

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Xiyue Han, *"A Gladyshev theorem for trifractional Brownian motion and $n$-th order fractional Brownian motion"* (`arXiv:2105.02385`, DOI [`10.1214/21-ecp422`](https://doi.org/10.1214/21-ecp422)), proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero external megatheorems.

## Source & Attribution

- **Title**: *A Gladyshev theorem for trifractional Brownian motion and $n$-th order fractional Brownian motion*
- **Author(s)**: Xiyue Han
- **Copyright**: Copyright © 2021 Xiyue Han (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.02385 (`arXiv:2105.02385v1`); DOI: https://doi.org/10.1214/21-ecp422; Electronic Communications in Probability
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized results**: Every definition, construction, proposition, lemma, theorem, and corollary in `TriGladysehv_210504.tex` is formalized in `Papers.arxiv_2105_02385`, built atop reusable paper-independent process infrastructure in `PaperLib.Probability.Process.*`. All paper theorems assume only centered Gaussianity and covariance matching Section 1 (`trifbmCov H K` / `nfbmCov H m`), with no unstated sample-path continuity assumption.
- **Source discrepancies and repairs**: See [Formalization Notes](#formalization-notes) for the verified counterexamples and sharp repairs to Proposition 2.3 (adding the non-degeneracy hypothesis) and Lemma 3.1(d) (exact for `H * K ≤ 1 / 2` and repaired with `k ^ (2 * H * K - 1)` for `1 / 2 ≤ H * K`), plus the proof-display exponent note for Eq. (3.12).

## Module Map

### Shared Process Infrastructure (`PaperLib/Probability/Process/`)

- `PaperLib.Probability.Process.PathDifferentiability`: Rational Cauchy difference-quotient criteria for `C¹` and `C²` regularity on compact intervals and `(0, ∞)`, measurability of path-regularity events on `ℝ≥0 → ℝ`, and transfer across processes with equal law (`ae_contDiffOn_Ioi_one_of_map_eq`, `ae_contDiffOn_Ioi_two_of_map_eq`).
- `PaperLib.Probability.Process.TrifractionalBrownian`: Trifractional Brownian covariance `trifbmCov`, Laplace integral representation and positive semidefiniteness (`isCovarianceKernel_trifbmCov`), `IsTrifractionalBrownianMotion`, and Kolmogorov–Chentsov continuous realization (`exists_continuous_isTrifractionalBrownianMotion`).
- `PaperLib.Probability.Process.TrifractionalSmoothness`: Almost sure `C²` pathwise differentiability on `(0, ∞)` for any trifractional Brownian motion (`IsTrifractionalBrownianMotion.ae_contDiffOn_Ioi`).
- `PaperLib.Probability.Process.NthFractionalBrownian`: Normalization constant `nfbmConst`, covariance kernel `nfbmCov`, double-integral shift recursion (`nfbmCov_succ_eq_integral`), `IsNthOrderFractionalBrownianMotion`, inductive `(n - 1)`-times continuously differentiable realization (`exists_contDiff_isNthOrderFractionalBrownianMotion`), positive semidefiniteness (`isCovarianceKernel_nfbmCov`), and `C¹`/`C²` pathwise transfer.

### Paper Formalization (`Papers/arxiv_2105_02385/`)

- `Papers.arxiv_2105_02385.Defs`: `weightedQuadraticVar`, `HasCriticalExponentOn`, `incrCov`, `doubleIncrCovSum`, `scaledDoubleIncrCovSum`, constants `trifbmBoundConst₁`/`₂`/`₃`, Isserlis moment/covariance/fourth-moment identities, Borel–Cantelli, `C²` divergence helpers, and Gaussian covariance helpers.
- `Papers.arxiv_2105_02385.GaussianLpConvergence`: Proposition 2.3 unconditional `L^p` convergence (`prop_lp_convergence_unconditional`), non-degeneracy repair (`prop_lp_convergence`, `prop_lp_convergence_of_var_zero_one_pos`), constant-process counterexample (`prop_lp_counterexample_const_process`), and dyadic law transfer (`tendsto_atTop_ae_weightedQuadraticVar_of_cov_eq`).
- `Papers.arxiv_2105_02385.TrifractionalCovarianceBounds`: Covariance difference formulas, mixed partial derivative bounds (Eq. (3.6)), and Lemma 3.1(a)–(b) (`lemma_upper_bound_1a`, `lemma_upper_bound_1b_ge`, `lemma_upper_bound_1b_lt`).
- `Papers.arxiv_2105_02385.TrifractionalBoundaryBounds`: Lemma 3.1(c)–(d), sharp `H * K ≤ 1 / 2` bound (`lemma_upper_bound_1d_of_le_half`), repaired `1 / 2 ≤ H * K` bound (`lemma_upper_bound_1d_of_half_le`), and explicit counterexample witness (`lemma_upper_bound_1d_counterexample_exists`).
- `Papers.arxiv_2105_02385.TrifractionalMomentBounds`: Dyadic partial-sum bounds, expectation limit (`tendsto_integral_weightedQuadraticVar_trifbm_zero`), and variance summability (`summable_variance_weightedQuadraticVar_trifbm`).
- `Papers.arxiv_2105_02385.TrifractionalDoubleSumBounds`: Gaussian small-ball lower-tail divergence (`tendsto_atTop_ae_weightedQuadraticVar_trifbm_of_lt_half`), diagonal covariance lower bound (`scaledDoubleIncrCovSum_trifbm_diag_ge`), and row limit (`tendsto_scaledDoubleIncrCovSum_trifbm_left`).
- `Papers.arxiv_2105_02385.TrifractionalTheorems`: `trifbm_scale_cov`, `IsTrifractionalBrownianMotion.scale`, Theorem 2.1 (`thm_tri_new`), Theorem 2.4 (`thm_tri_ip`), Corollary 2.6 (`cor_estimate`, `cor_estimate_estimator`), and joint non-vacuity instantiations (`trifractional_exists_thm_and_ip_subcritical`, `trifractional_exists_thm_and_ip_critical`).
- `Papers.arxiv_2105_02385.NthOrderFractionalTheorems`: `nfbm_scale_cov`, `IsNthOrderFractionalBrownianMotion.scale`, structure-function identity Eq. (2.2) (`nfbm_structure_eq`), unit-step asymptotic (`nfbm_structure_asymp`), dyadic sum bound Eq. (3.15) (`nfbm_sum_diag_incrCov_le`), Theorem 2.2 (`nfbm_thm`), Theorem 2.5 (`thm_nfbm_ip`), and concrete witnesses (`nthOrderFractional_exists_thm_and_ip`, `nthOrderFractional_concrete_witness`).

## Source-to-Lean Correspondence

| Paper Reference | Lean 4 Declaration(s) |
| :--- | :--- |
| Section 1 (`C_{H,K}`, `G_{H,n}`) | `ProbabilityTheory.trifbmCov`, `ProbabilityTheory.nfbmCov` (used via centered Gaussian + covariance hypotheses) |
| Eq. (1.1) | `Papers.arxiv_2105_02385.weightedQuadraticVar` |
| Eq. (2.1) | `Papers.arxiv_2105_02385.HasCriticalExponentOn` |
| Eq. (2.2) | `Papers.arxiv_2105_02385.nfbm_structure_eq` |
| Theorem 2.1 | `Papers.arxiv_2105_02385.thm_tri_new`, `thm_tri_new_a`, `thm_tri_new_b` |
| Theorem 2.2 | `Papers.arxiv_2105_02385.nfbm_thm`, `nfbm_thm_subcritical`, `nfbm_thm_supercritical` |
| Proposition 2.3 | `Papers.arxiv_2105_02385.prop_lp_convergence_unconditional`, `prop_lp_convergence`, `prop_lp_counterexample_const_process` |
| Eq. (2.6) | `Papers.arxiv_2105_02385.incrCov` |
| Theorem 2.4 | `Papers.arxiv_2105_02385.thm_tri_ip`, `thm_tri_ip_a`, `thm_tri_ip_b` |
| Theorem 2.5 | `Papers.arxiv_2105_02385.thm_nfbm_ip` |
| Corollary 2.6 | `Papers.arxiv_2105_02385.cor_estimate`, `cor_estimate_estimator` |
| Lemma 3.1(a) | `Papers.arxiv_2105_02385.lemma_upper_bound_1a` |
| Lemma 3.1(b) | `Papers.arxiv_2105_02385.lemma_upper_bound_1b_ge`, `lemma_upper_bound_1b_lt` |
| Lemma 3.1(c) | `Papers.arxiv_2105_02385.lemma_upper_bound_1c` |
| Lemma 3.1(d) | `Papers.arxiv_2105_02385.lemma_upper_bound_1d_of_le_half`, `lemma_upper_bound_1d_of_half_le`, `lemma_upper_bound_1d_counterexample_exists` |
| Eq. (3.15) | `Papers.arxiv_2105_02385.nfbm_sum_diag_incrCov_le` |

## Formalization Notes

Source: Xiyue Han, *"A Gladyshev theorem for trifractional Brownian motion and $n$-th order fractional Brownian motion"*, `arXiv:2105.02385` (`TriGladysehv_210504.tex`).

1. **Proposition 2.3 (`TriGladysehv_210504.tex:317-327`, `arXiv:2105.02385`) — missing non-degeneracy hypothesis (repaired)**
   - **Discrepancy**: The source proposition assumes only that `X` is a centered Gaussian process satisfying Eq. (2.5) (`\sup_{n \in \mathbb{N}} 2^n \sum_{k=1}^{2^n} \mathbb{E}[(X(k/2^n) - X((k-1)/2^n))^2] < \infty`), and asserts that the weighted quadratic variation converges in $L^p$ for all $p \in (1, \infty)$ to some **non-constant** random variable. Without a non-degeneracy hypothesis ruling out degenerate increments, this non-constancy conclusion does not hold: for the constant standard Gaussian process $X(t, \omega) = \omega$ on `(ℝ, gaussianReal 0 1)`, the supremum in Eq. (2.5) is $0 < \infty$, while every dyadic weighted quadratic variation vanishes identically, so the $L^p$ limit is almost surely constant ($0$).
   - **Verified counterexample**: `Papers.arxiv_2105_02385.prop_lp_counterexample_const_process` (`Papers/arxiv_2105_02385/GaussianLpConvergence.lean`, proved under standard Lean axioms).
   - **Sharp repair and downstream soundness**: `Papers.arxiv_2105_02385.prop_lp_convergence_unconditional` proves $L^p$ convergence without non-degeneracy, while `Papers.arxiv_2105_02385.prop_lp_convergence` and `Papers.arxiv_2105_02385.prop_lp_convergence_of_var_zero_one_pos` prove strict positivity of the limit variance and non-constancy of the limit under the sharp non-degeneracy condition `∃ n₀ : ℕ, ∃ k₀ ∈ Finset.Icc 1 (2 ^ n₀), 0 < incrCov X P n₀ n₀ k₀ k₀` (respectively `0 < incrCov X P 0 0 1 1`). Both downstream critical-exponent $L^p$ theorems (Theorem 2.4(b) and Theorem 2.5) satisfy `0 < incrCov ... 0 0 1 1` and are proved unconditionally under their stated hypotheses.

2. **Lemma 3.1(d) (`TriGladysehv_210504.tex:431-433, 467-470`, `arXiv:2105.02385`) — valid for `H * K ≤ 1 / 2`, fails for `H * K > 1 / 2` (repaired)**
   - **Discrepancy**: For `H ∈ (0, 1)`, `K ∈ (0, 1)`, `m, n ∈ ℕ`, and `1 < k ≤ 2^n`, Lemma 3.1(d) states `\phi^{(m,n)}_{1,k} \le 2 H K (k - 1)^{2 H K - 1} 2^{-2 H K n}` (Eq. (3.5)). In the proof, evaluating $t^{2HK-1}$ at the left endpoint $(k - 1)/2^n$ requires the exponent $2HK - 1 \le 0$, i.e., $H K \le 1/2$. When $H K > 1/2$, $t \mapsto t^{2HK-1}$ is strictly increasing on $(0, \infty)$ and the stated bound fails: for $H = 15/16$, $K = 4/5$ ($H K = 3/4 > 1/2$), $m = 0$, $n = 12$, $k = 2$, we have $2 H K (k - 1)^{2HK-1} 2^{-2HK n} = \frac{3}{2} \cdot 2^{-18} < \phi^{(0,12)}_{1,2}$.
   - **Verified counterexample**: `Papers.arxiv_2105_02385.lemma_upper_bound_1d_counterexample` and joint non-vacuity witness `Papers.arxiv_2105_02385.lemma_upper_bound_1d_counterexample_exists` on the canonical continuous trifractional Brownian motion realization (`Papers/arxiv_2105_02385/TrifractionalBoundaryBounds.lean`, proved under standard Lean axioms).
   - **Sharp repair and downstream soundness**: `Papers.arxiv_2105_02385.lemma_upper_bound_1d_of_le_half` proves Eq. (3.5) verbatim under the sharp hypothesis `H * K ≤ 1 / 2` (which suffices for all downstream invocations in Theorem 2.4(a)), and `Papers.arxiv_2105_02385.lemma_upper_bound_1d_of_half_le` proves the repaired universal upper bound `\phi^{(m,n)}_{1,k} \le 2 H K k^{2 H K - 1} 2^{-2 H K n}` for `1 / 2 ≤ H * K`.

3. **Eq. (3.12) (`TriGladysehv_210504.tex:508`, `arXiv:2105.02385`) — proof-display exponent typo (repaired)**
   - **Discrepancy**: The displayed inequality in the proof of Eq. (3.12) writes `(jk)^{4HK-2}` and `k^{2HK-1}` where squaring Eq. (3.1) (`(jk)^{HK-1}`) yields `(jk)^{2HK-2}` and `k^{2HK-2}`. The resulting Big-O summability bounds for `Var[S_n^α]` remain true and are proved directly in `Papers.arxiv_2105_02385.summable_variance_weightedQuadraticVar_trifbm` (`Papers/arxiv_2105_02385/TrifractionalMomentBounds.lean`).
