# A Different Perspective On The Stochastic Convex Feasibility Problem (`arXiv:2108.12029`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of James Renegar and Song Zhou,
*A Different Perspective On The Stochastic Convex Feasibility Problem*
(`arXiv:2108.12029`, `https://arxiv.org/abs/2108.12029`; source file
`stochastic_convex_feasibility.tex`, submitted `2021-08-26`,
corresponding to `arXiv:2108.12029v1`).

## Scope

- **Source version**: `arXiv:2108.12029` (`stochastic_convex_feasibility.tex`, submitted
  `2021-08-26`, `arXiv:2108.12029v1`).
- **Compiled TeX coverage**: Covers all formalizable compiled definitions, propositions,
  theorems, algorithms, quantitative remarks, and proofs in Sections 1–4 up to `\end{document}`
  (`line 361`), excluding `%`-commented lines.
- **Indexing & formalization conventions**:
  - Iteration indices `m : ℕ` are `0`-indexed: `polyakFMIter ... 0 = x₀`, `polyakFMEps ... m`
    (resp. `confidentPFMEps ... m`) is the observed sample maximum `ε_m` at `x_m` computed during
    the `(m + 1)`-th iteration (corresponding to `k = m + 1` in the `1`-based pseudocode), and
    `polyakFMIter ... (m + 1)` is `x_{m+1}`.
  - Ambient Hilbert space completeness (`[CompleteSpace E]`), Borel measurability
    (`[MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]`), joint measurability of
    `f` and the subgradient selection `g`, existence of a nearest feasible point
    `z₀ ∈ VariationalAnalysis.nearestPts (feasibleSet f) x₀`, and the open Lipschitz
    neighborhood `U ⊇ Metric.closedBall z₀ ‖x₀ - z₀‖` are explicit hypotheses on the theorem
    signatures.

## Module Overview and Source Correspondence

Umbrella module: [`Papers/arxiv_2108_12029.lean`](Papers/arxiv_2108_12029/).

| Source section & label | Content | Formal declarations & modules |
|:--- |:--- |:--- |
| Section 2 (``) | Feasible set $X_\Omega$, sublevel events $\Omega(x, \epsilon)$, minibatch argmax/max | [`feasibleSet`](Papers/arxiv_2108_12029/Algorithm.lean), [`convex_feasibleSet`](Papers/arxiv_2108_12029/Algorithm.lean), [`isClosed_feasibleSet`](Papers/arxiv_2108_12029/Algorithm.lean), [`sublevelSet`](Papers/arxiv_2108_12029/Algorithm.lean), [`measurableSet_sublevelSet`](Papers/arxiv_2108_12029/Algorithm.lean), [`batchMaxIdx`](Papers/arxiv_2108_12029/Algorithm.lean), [`batchMaxVal`](Papers/arxiv_2108_12029/Algorithm.lean), [`prob_batchMaxVal_le`](Papers/arxiv_2108_12029/Algorithm.lean) |
| Section 2 (``, `PolyakFM`) | `PolyakFM` update, iterate trajectories, and infinite product law | [`polyakFMStep`](Papers/arxiv_2108_12029/Algorithm.lean), [`measurable_polyakFMStep`](Papers/arxiv_2108_12029/Algorithm.lean), [`generalPolyakFMIter`](Papers/arxiv_2108_12029/Algorithm.lean), [`polyakFMIter`](Papers/arxiv_2108_12029/Algorithm.lean), [`polyakFMEps`](Papers/arxiv_2108_12029/Algorithm.lean), [`polyakFMMeasure`](Papers/arxiv_2108_12029/Algorithm.lean) |
| Section 2 (``, ``, Remark) | One-step unit and extrapolated ($0 < \delta < 2$) Polyak squared-distance decrease | [`polyakStep_norm_sub_sq_le`](Papers/arxiv_2108_12029/Deterministic.lean), [`extrapolatedPolyakStep_norm_sub_sq_le`](Papers/arxiv_2108_12029/Deterministic.lean), [`extrapolatedPolyakStep_norm_sub_sq_lt`](Papers/arxiv_2108_12029/Deterministic.lean) |
| Section 2 (`lines 84–86, 109, 160`, ``) | Subgradient norm bound $\\|g_\omega\\| \le M$, nearest feasible point, Fejér monotonicity, distance decrease | [`norm_le_of_mem_subdifferential_of_lipschitz`](Papers/arxiv_2108_12029/Deterministic.lean), [`existsUnique_nearestPt_feasibleSet`](Papers/arxiv_2108_12029/Deterministic.lean), [`apply_le_mul_infDist`](Papers/arxiv_2108_12029/Deterministic.lean), [`polyakFMIter_mem_closedBall`](Papers/arxiv_2108_12029/Deterministic.lean), [`polyakFMStep_infDist_sq_le`](Papers/arxiv_2108_12029/Deterministic.lean), [`polyakFMIter_infDist_sq_le`](Papers/arxiv_2108_12029/Deterministic.lean) |
| Section 2 (`Remark 1`, `line 124`) | Two-sided inverse minibatch probability bounds $\frac{1}{L\Gamma} \le \frac{1}{p} < \frac{2}{L\Gamma}$ | [`minibatch_inv_prob_bounds`](Papers/arxiv_2108_12029/Deterministic.lean) |
| Section 2 (`Proof of Theorem \ref{thm.ba}`, ``–``) | First hitting times, compound Bernoulli process, and adapted stochastic dominance | [`firstHitENat`](Papers/arxiv_2108_12029/BernoulliHitting.lean), [`bernoulliCount`](Papers/arxiv_2108_12029/BernoulliHitting.lean), [`tsum_prob_bernoulliCount_lt`](Papers/arxiv_2108_12029/BernoulliHitting.lean), [`prob_bernoulliCount_lt_concentration`](Papers/arxiv_2108_12029/BernoulliHitting.lean), [`stochDom_adapted_counter`](Papers/arxiv_2108_12029/BernoulliHitting.lean), [`hittingTime_bounds_of_adapted_counter`](Papers/arxiv_2108_12029/BernoulliHitting.lean) |
| Section 2 (``, ``) | General expected hitting-time bound $\mathbb{E} = \frac{1}{p}(\frac{M\,\mathrm{dist}(x_0, X_\Omega)}{\epsilon})^2$ and tail concentration | [`polyakFM_hittingTime_bounds`](Papers/arxiv_2108_12029/Convergence.lean), [`polyakFM_ae_finite`](Papers/arxiv_2108_12029/Convergence.lean), [`polyakFM_lintegral_iter_le`](Papers/arxiv_2108_12029/Convergence.lean), [`polyakFM_expected_iter_le`](Papers/arxiv_2108_12029/Convergence.lean), [`polyakFM_concentration`](Papers/arxiv_2108_12029/Convergence.lean) |
| Section 3 (``) | Hölderian growth assumption and distance-to-feasibility bound | [`HasHolderGrowth`](Papers/arxiv_2108_12029/Growth.lean), [`HasHolderGrowth.infDist_le`](Papers/arxiv_2108_12029/Growth.lean), [`infDist_le_of_prob_sublevelSet_ge`](Papers/arxiv_2108_12029/Deterministic.lean) |
| Section 3 (``, ``–``) | Improved complexity expressions, aligned vs unaligned dyadic stage sums, and disproof of eq. (3.5) | [`growthMinFactor`](Papers/arxiv_2108_12029/Growth.lean), [`growthIterBound`](Papers/arxiv_2108_12029/Growth.lean), [`dyadicLevel`](Papers/arxiv_2108_12029/Growth.lean), [`dyadicNumStages`](Papers/arxiv_2108_12029/Growth.lean), [`alignedDyadicLevel`](Papers/arxiv_2108_12029/Growth.lean), [`aligned_dyadic_stage_sum_le`](Papers/arxiv_2108_12029/Growth.lean), [`aligned_dyadic_floor_stage_sum_le`](Papers/arxiv_2108_12029/Growth.lean), [`dyadic_stage_sum_le_forward`](Papers/arxiv_2108_12029/Growth.lean), [`not_dyadic_stage_sum_le`](Papers/arxiv_2108_12029/Growth.lean), [`not_dyadic_floor_stage_sum_le`](Papers/arxiv_2108_12029/Growth.lean) |
| Section 3 (``, ``) | Improved hitting-time expectation and concentration bounds under Hölderian growth | [`polyakFM_growth_hittingTime_bounds`](Papers/arxiv_2108_12029/Convergence.lean), [`polyakFM_growth_ae_finite`](Papers/arxiv_2108_12029/Convergence.lean), [`polyakFM_growth_lintegral_iter_le`](Papers/arxiv_2108_12029/Convergence.lean), [`polyakFM_growth_expected_iter_le`](Papers/arxiv_2108_12029/Convergence.lean), [`polyakFM_growth_concentration`](Papers/arxiv_2108_12029/Convergence.lean) |
| Section 4 (``, `confidentPFM`) | Dynamic minibatch sizes $L_k = \lceil \frac{1}{\Gamma} \ln(\frac{2k^2}{\alpha}) \rceil$, iterates, and product measure | [`confidentBatchSize`](Papers/arxiv_2108_12029/Algorithm.lean), [`confidentBatchSize_pos`](Papers/arxiv_2108_12029/Algorithm.lean), [`confidentPFMIter`](Papers/arxiv_2108_12029/Algorithm.lean), [`confidentPFMEps`](Papers/arxiv_2108_12029/Algorithm.lean), [`confidentPFMMeasure`](Papers/arxiv_2108_12029/Algorithm.lean) |
| Section 4 (``, ``–``) | High-confidence $1 - \alpha$ guarantee and deterministic general & Hölderian-growth iteration bounds | [`confidentGrowthIterBound`](Papers/arxiv_2108_12029/Growth.lean), [`confidentPFMNoError`](Papers/arxiv_2108_12029/Confidence.lean), [`confidentPFM_step_error_prob_le`](Papers/arxiv_2108_12029/Confidence.lean), [`confidentPFM_prob_error_lt`](Papers/arxiv_2108_12029/Confidence.lean), [`lt_confidentPFM_prob_noError`](Papers/arxiv_2108_12029/Confidence.lean), [`confidentPFM_prob_noError`](Papers/arxiv_2108_12029/Confidence.lean), [`confidentPFM_stage_steps_le`](Papers/arxiv_2108_12029/Confidence.lean), [`confidentPFM_iter_bound`](Papers/arxiv_2108_12029/Confidence.lean), [`confidentPFM_growth_iter_bound`](Papers/arxiv_2108_12029/Confidence.lean) |
| Intended-Domain Witnesses | Half-disk non-vacuity witness ($d = 1$ and $d = 2$) and convex counterexample to eq. (3.5) | [`intended_domain_witness_linear_and_quadratic`](Papers/arxiv_2108_12029/Witness.lean), [`unaligned_dyadic_proof_step_counterexample`](Papers/arxiv_2108_12029/Witness.lean) |

## Main Results

1. **General Hitting-Time & Concentration Bounds (`polyakFM_hittingTime_bounds`, Theorem 2.1)**:
   For any $0 < \Gamma < 1$, $0 < \epsilon < M\,\mathrm{dist}(x_0, X_\Omega)$, and minibatch size
   $L \ge 1$, let $p := 1 - (1 - \Gamma)^L$ and $\mathbb{E} := \frac{1}{p} \left(\frac{M\,\mathrm{dist}(x_0, X_\Omega)}{\epsilon}\right)^2$.
   Under the product probability measure `polyakFMMeasure P L`, the first hitting time $\tau$
   of $\{k \mid 1 - \Gamma \le P(\Omega(x_k, \epsilon))\}$ is almost surely finite, has expected
   value at most $\mathbb{E}$, and satisfies for all integers $k \ge 2\mathbb{E}$:
   $$\mathrm{Prob}(\tau = k) \le \frac{1}{2} \left( \frac{1}{1 + \frac{1}{2}\frac{p}{1 - p}} \right)^{k - \lceil 2\mathbb{E} \rceil}.$$
2. **Improved Complexity Under Hölderian Growth (`polyakFM_growth_hittingTime_bounds`, Theorem 3.1)**:
   If `HasHolderGrowth P f z₀ x₀ μ_g d Δ` holds on $\mathcal{B} \setminus X_\Omega$ with
   $\mu_g > 0$, $d \ge 1$, and $\Gamma < \Delta \le 1$, then the first hitting time $\tau'$ of
   $\{k \mid 1 - \Gamma \le P(\Omega(x_k, \epsilon)) \text{ and } \mathrm{dist}(x_k, X_\Omega) \le (\epsilon/\mu_g)^{1/d}\}$
   is almost surely finite with expectation and geometric tail concentration governed by
   $$\mathbb{E}' = \frac{4}{p} \left( 1 + \left(\frac{M}{\mu_g^{1/d} \epsilon^{1 - 1/d}}\right)^2 \min \left\{ \frac{1}{4^{1 - 1/d} - 1},\, \log_2 \left(\frac{M\,\mathrm{dist}(x_0, X_\Omega)}{\epsilon}\right) \right\} \right)$$
   (where the first argument of $\min$ is omitted when $d = 1$, leaving $\log_2(M\,\mathrm{dist}(x_0, X_\Omega)/\epsilon)$).
3. **High-Confidence Algorithm (`confidentPFM_prob_noError`, `confidentPFM_iter_bound`, `confidentPFM_growth_iter_bound`, Theorem 4.1)**:
   With batch sizes $L_m = \lceil \frac{1}{\Gamma} \ln(\frac{2(m+1)^2}{\alpha}) \rceil$,
   `confidentPFM` produces pairs $(x_m, \epsilon_m)$ satisfying $P(\Omega(x_m, \epsilon_m)) \ge 1 - \Gamma$
   for all $m \ge 0$ with probability strictly greater than $1 - \alpha$ (hence $\ge 1 - \alpha$).
   Deterministically, for $0 < \epsilon < M\,\mathrm{dist}(x_0, X_\Omega)$, some $m \ge 0$ satisfies
   $m + 1 \le 1 + \lfloor (M\,\mathrm{dist}(x_0, X_\Omega)/\epsilon)^2 \rfloor$ and $\epsilon_m \le \epsilon$;
   on error-free trajectories under `HasHolderGrowth` with $\Gamma < \Delta$, some $m \ge 0$
   satisfies $\epsilon_m \le \epsilon$, $P(\Omega(x_m, \epsilon)) \ge 1 - \Gamma$,
   $\mathrm{dist}(x_m, X_\Omega) \le (\epsilon/\mu_g)^{1/d}$, and
   $$m + 1 \le 5 + 4 \left(\frac{M}{\mu_g^{1/d} \epsilon^{1 - 1/d}}\right)^2 \min \left\{ \frac{1}{4^{1 - 1/d} - 1},\, \log_2 \left(\frac{M\,\mathrm{dist}(x_0, X_\Omega)}{\epsilon}\right) \right\}.$$

## Formalization Notes

Reference source: `stochastic_convex_feasibility.tex` (James Renegar
and Song Zhou, *A Different Perspective On The Stochastic Convex Feasibility Problem*,
`arXiv:2108.12029`, `https://arxiv.org/abs/2108.12029`, submitted `2021-08-26`, corresponding to
`arXiv:2108.12029v1`).

Only active compiled TeX strictly preceding `\end{document}` (`line 361`) is considered below.
`%`-commented lines are excluded from both the formalization and these notes.

All main theorem and proposition statements (``, ``,
``, ``) hold verbatim as stated. One intermediate dyadic re-indexing
step in the proof of `` (the unnumbered geometric-sum display following
`eq. (3.3)`, `lines 260–266`, also invoked in the proof of `` at `line 354`) requires
a shifted dyadic schedule in the proof, as documented below.

### Proof-Step Discrepancy

#### 1. Off-by-one dyadic re-indexing in the proof of Theorem 3.1 (`lines 260–266` and `line 354`)

- **Source location**: Section 3, Proof of Theorem 3.1 (``), unnumbered
  geometric-sum display following `eq. (3.3)` (``, `lines 260–266`), and Section 4,
  Proof of Theorem 4.1 (``), `line 354`.
- **Note**:
  1. At `line 245`, the proof defines the forward dyadic accuracy levels
     $e_i := (1/2)^i M\,\mathrm{dist}(x_0, X_\Omega)$ for $i \ge 0$ and
     $I := \lceil \log_2(M\,\mathrm{dist}(x_0, X_\Omega) / \epsilon) \rceil$, so that
     $e_{I-1} > \epsilon \ge e_I$ and $e_{i-1} = 2^{I-i} e_{I-1} > 2^{I-i} \epsilon$.
  2. At `lines 258–259`, for $2 \le i \le I$, this yields the valid inequality
     $$\frac{\mathrm{dist}(x_{k_{i-1}}, X_\Omega)}{e_i} \le \frac{2}{\mu^{1/d} (2^{I-i} \epsilon)^{1 - 1/d}}.$$
  3. Summing the squares over $i = 2, \dots, I$ in `eq. (3.2)` (``) gives
     $$\sum_{i=2}^I \left(\frac{1}{4^{1 - 1/d}}\right)^{I - i} = \sum_{j=0}^{I-2} \left(\frac{1}{4^{1 - 1/d}}\right)^j,$$
     which starts at $j = 0$ (term $1$). Instead, the unnumbered display at `lines 262, 265` writes
     $$\sum_{i=1}^{I-1} \left(\frac{1}{4^{1 - 1/d}}\right)^{I - i} = \sum_{j=1}^{I-1} \left(\frac{1}{4^{1 - 1/d}}\right)^j \le \min \left\{ I - 1,\, \frac{1}{4^{1 - 1/d} - 1} \right\}.$$
     Shifting the summation range from $2 \le i \le I$ to $1 \le i \le I - 1$ without shifting
     the exponent from $I - i$ to $I - 1 - i$ drops the $j = 0$ term ($1$) and replaces it by
     $(4^{1 - 1/d})^{-(I-1)} < 1$ whenever $d > 1$. For the unaligned forward schedule
     $e_i = (1/2)^i M\,\mathrm{dist}(x_0, X_\Omega)$, both the continuous stage sum in `eq. (3.2)`
     and the floored stage sum $N'$ at `line 271` can therefore exceed $p\,\mathbb{E}'$ (by up to
     a factor of $4^{1 - 1/d}$ when $d > 1$).
- **Lean counterexamples**:
  - `Papers.arxiv_2108_12029.not_dyadic_stage_sum_le` in [`Growth.lean`](Papers/arxiv_2108_12029/Growth.lean) shows that
    the continuous stage-sum inequality for `dyadicLevel M dist₀ i = (1/2)^i * (M * dist₀)`
    fails at $(M, \mathrm{dist}_0, \epsilon, \mu_g, d) = (1, 5, 1, 1, 2)$, where $I = 3$, the
    left-hand side equals $4 + 8/5 + 16/5 = 44/5$, and $p\,\mathbb{E}' = 8$.
  - `Papers.arxiv_2108_12029.not_dyadic_floor_stage_sum_le` in [`Growth.lean`](Papers/arxiv_2108_12029/Growth.lean) shows
    that the floored stage-sum inequality for `dyadicLevel` fails at
    $(M, \mathrm{dist}_0, \epsilon, \mu_g, d) = (1, 9, 1, 1/10, 2)$, where $I = 4$, the floored
    sum equals $4 + 8 + 17 + 35 = 64$, and $p\,\mathbb{E}' = 44$.
  - `Papers.arxiv_2108_12029.unaligned_dyadic_proof_step_counterexample` in
    [`Witness.lean`](Papers/arxiv_2108_12029/Witness.lean) constructs a genuine stochastic convex feasibility instance on
    `EuclideanSpace ℝ (Fin 2)` over a three-atom probability space `Fin 3` satisfying every
    standing and local hypothesis of Theorems 3.1 and 4.1 ($M = 1$, $\mathrm{dist}(x_0, X_\Omega) = 5$,
    $\epsilon = 1$, $\mu_g = 1/10$, $d = 2$, $\Delta = 1/4$, $\Gamma = 1/5$, $L = 1$, $p = 1/5$),
    together with an explicit trajectory whose stage hitting times $k_0 = 0, k_1 = 1, k_2 = 2$
    for the forward schedule $e_i = (1/2)^i M\,\mathrm{dist}(x_0, X_\Omega)$ yield a floored stage
    sum of $4 + 12 + 32 = 48 > 44 = p\,\mathbb{E}'$.
- **Amended formalization**:
  - Defining the endpoint-aligned dyadic schedule
    $\tilde{e}_i := (1/2)^i (2^I \epsilon)$ (`Papers.arxiv_2108_12029.alignedDyadicLevel` in
    [`Growth.lean`](Papers/arxiv_2108_12029/Growth.lean)), we have $\tilde{e}_0 = 2^I \epsilon \ge M\,\mathrm{dist}(x_0, X_\Omega)$,
    $\tilde{e}_I = \epsilon$, and $\tilde{e}_{i-1} = 2^{I - i + 1} \epsilon$ for $2 \le i \le I$, so
    the exponents $I - i + 1$ range over $\{1, \dots, I - 1\}$. In [`Growth.lean`](Papers/arxiv_2108_12029/Growth.lean),
    `aligned_dyadic_stage_sum_le` and `aligned_dyadic_floor_stage_sum_le` establish the exact
    stage-sum bound $p\,\mathbb{E}'$, proving Theorem 3.1
    (`Papers.arxiv_2108_12029.polyakFM_growth_hittingTime_bounds` in
    [`Convergence.lean`](Papers/arxiv_2108_12029/Convergence.lean)) and Theorem 4.1
    (`Papers.arxiv_2108_12029.confidentPFM_growth_iter_bound` in
    [`Confidence.lean`](Papers/arxiv_2108_12029/Confidence.lean)) verbatim as stated.
  - For completeness, `dyadic_stage_sum_le_forward` and `dyadic_floor_stage_sum_le_forward` in
    [`Growth.lean`](Papers/arxiv_2108_12029/Growth.lean) also prove the sharp bound for the unaligned forward schedule
    $e_i$ (with $\frac{4^{1 - 1/d}}{4^{1 - 1/d} - 1}$ replacing $\frac{1}{4^{1 - 1/d} - 1}$ when
    $d > 1$).

### Minor Editorial Notes

- **Section 2, Remark after Proposition 2.2 (`line 157`)**: Prints
  `x_+ = x = \delta \smfrac{h(x)}{\| g \|^2} g` instead of
  `x_+ = x - \delta \smfrac{h(x)}{\| g \|^2} g` (`extrapolatedPolyakStep_norm_sub_sq_le` in
  [`Deterministic.lean`](Papers/arxiv_2108_12029/Deterministic.lean) formalizes the intended subtraction).
- **Section 3, Proof of Theorem 3.1 (`line 249`)**: Writes $e_{k_i}$ in the denominator of
  `\frac{M \, \dist(x_{k_{i-1}}, X_{\Omega})}{e_{k_i}}` rather than $e_i$ (written $e_i$ in
  `eq. (3.2)` on `line 251`).
- **Section 4, Remark 2 (`line 330`)**: Omits the closing parenthesis in
  `O( \frac{k}{\Gamma} \log( \frac{k}{\alpha})`.
- **Section 4, Proof of Theorem 4.1 (`lines 344, 348`)**: Writes
  $I = \lceil \frac{M \, \dist(x_0, X_\Omega)}{\epsilon} \rceil$ at `line 344` omitting $\log_2$
  (present at `line 245`), and writes $e_{k_i}$ for $\epsilon_{k_i}$ at `line 348` (written
  $\epsilon_{k_I}$ at `line 356`).

## Source & Attribution

- **Title**: *A Different Perspective On The Stochastic Convex Feasibility Problem*
- **Author(s)**: James Renegar, Song Zhou
- **Copyright**: Copyright © 2021 James Renegar, Song Zhou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.12029 (`arXiv:2108.12029`); arXiv math.OC (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
