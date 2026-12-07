# A Resolution of St. Petersburg Paradox (`arXiv:2111.14635`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of V. I. Yukalov, *"A Resolution of St. Petersburg Paradox"*, `arXiv:2111.14635`, *Journal of Mathematical Economics* 97 (2021) 102537, from `main.tex` (1,800 lines, `CC BY 4.0`).

## Formalization Notes

Source checked: `main.tex` (`arXiv:2111.14635`, *J. Math. Econ.* 97 (2021) 102537). No version suffix `vN` is recorded in the local staging files (`SOURCE_LICENSE.txt` only); all line numbers below refer to the staged `main.tex`.

---

### 1. Normalization of the General Finite-Toss Bernoulli Lottery (Section 2.3, Eq. (5))

- **Source location**: `main.tex`, lines 269–279 .
- **Note**: For a general finite-toss Bernoulli lottery
  $$L_n = \{x_1, p_1 \mid x_2, p_2 \mid \dots \mid x_n, p_n \mid 0, p_n\},$$
  Eq. (5) states the normalization identity
  $$\sum_{m=1}^n p_m + p_n = 1.$$
  In the original fair-coin game $p_m = 2^{-m}$, the remaining tail mass after $n$ tosses coincides with $p_n = 2^{-n}$. For a general probability distribution $\{p_m\}_{m \ge 1}$, however, the complementary probability of receiving $0$ is $1 - \sum_{m=1}^n p_m$, which equals $p_n$ for all $n \ge 1$ if and only if $p_n = 2^{-n}$ for all $n \ge 1$.
- **Lean counterexample & characterization (`Papers/arxiv_2111_14635/BernoulliGame.lean`)**:
  - [`erratum_eq5_unique_half_pow`](Papers/arxiv_2111_14635/BernoulliGame.lean): proves that if $\sum_{m=1}^n p_m + p_n = 1$ holds for all $n \ge 1$, then $p_n = (1/2)^n$ for every $n \ge 1$.
  - [`counterexampleProb`](Papers/arxiv_2111_14635/BernoulliGame.lean), [`counterexampleProb_pos`](Papers/arxiv_2111_14635/BernoulliGame.lean), [`counterexampleProb_strictAntiOn`](Papers/arxiv_2111_14635/BernoulliGame.lean), [`counterexampleProb_tsum`](Papers/arxiv_2111_14635/BernoulliGame.lean): defines $p_m = \frac{2}{3} \cdot 3^{-(m-1)}$, a strictly positive, strictly decreasing probability distribution with $\sum_{m=1}^\infty p_m = 1$ and prefix sums $< 1$.
  - [`sum_Icc_add_counterexampleProb_ne_one`](Papers/arxiv_2111_14635/BernoulliGame.lean) (and [`sum_Icc_add_counterexampleProb_one_ne_one`](Papers/arxiv_2111_14635/BernoulliGame.lean)): proves $\sum_{m=1}^n p_m + p_n = 1 + 3^{-n} \neq 1$ for every $n \ge 1$.
- **Formalized statement**: Replace the fallback probability $p_n$ in $L_n$ by `bernoulliTailMass p n` ($= 1 - \sum_{m=1}^n p_m$), yielding `sum_Icc_add_bernoulliTailMass`, `counterexample_repaired_tail`, and the genuine finite-horizon `PMF (Fin (n + 1))` [`generalBernoulliPMF`](Papers/arxiv_2111_14635/BernoulliGame.lean).

---

### 2. Proof Step in Theorem 3 (Section 5, Eq. (23))

- **Source location**: `main.tex`, lines 869–880 (proof of Theorem 3, Eq. (23)).
- **Note**: Theorem 3 itself — that normalizability of Eq. (19) when $U_{\max} \to \infty$ forces $\beta < 0$ — is true (`not_summable_def4_nonneg_of_not_bddAbove`, `beta_lt_zero_of_normalized_def4_of_not_bddAbove`, and `not_summable_def4_nonneg_of_nonneg`, `beta_lt_zero_of_normalized_def4`). However, the intermediate claim in its proof at Eq. (23) states that as $U_{\max} \to \infty$,
  $$p(L_{\max}) = \begin{cases} 1, & \beta \ge 0, \\ 0, & \beta < 0. \end{cases}$$
  On the original Bernoulli game ($U_n = n + 1$ for $n \ge 0$, equivalently $n \ge 1$ shifted by 1), the infinite denominator $\sum_n U_n e^{\beta U_n}$ diverges whenever $\beta \ge 0$. Interpreting Eq. (23) via finite truncations $L_1, \dots, L_{N+1}$ (as specified on lines 710–713), the probability of the largest-utility lottery $L_{N+1}$ does not converge to $1$ for any $\beta \ge 0$:
  - at $\beta = 0$, $p_N(L_{\max}) = 2 / (N + 2) \to 0$;
  - at $\beta > 0$, $p_N(L_{\max}) \to 1 - e^{-\beta} < 1$ (and in fact $p_N(L_{\max}) \le (1 + e^{-\beta}/2)^{-1} < 1$ for every $N \ge 1$).
- **Lean counterexample (`Papers/arxiv_2111_14635/StochasticChoice.lean`)**:
  - [`not_summable_stPetersburg_den_of_nonneg`](Papers/arxiv_2111_14635/StochasticChoice.lean): non-summability of the infinite denominator for $U_n = n + 1$ and $\beta \ge 0$.
  - [`stPetersburg_last_prob_zero`](Papers/arxiv_2111_14635/StochasticChoice.lean) and [`tendsto_stPetersburg_last_prob_zero`](Papers/arxiv_2111_14635/StochasticChoice.lean): at $\beta = 0$, $p_N(L_{\max}) = 2/(N + 2) \to 0$.
  - [`stPetersburg_last_prob_lt_one`](Papers/arxiv_2111_14635/StochasticChoice.lean) and [`tendsto_stPetersburg_last_prob_of_pos`](Papers/arxiv_2111_14635/StochasticChoice.lean): for $\beta > 0$, $p_N(L_{\max}) \to 1 - e^{-\beta} < 1$.
- **Amended argument**: Instead of claiming $p(L_{\max}) = 1$, Theorem 3 holds both because the infinite denominator $\sum_n U_n e^{\beta U_n}$ diverges for $\beta \ge 0$ (`not_summable_def4_nonneg_of_not_bddAbove`, `not_summable_def4_nonneg_of_nonneg`) and because the finite-$N$ truncated expectations diverge to $+\infty$ (`tendsto_finiteTilted_def4_mean_atTop_of_nonneg`).

---

### 3. Strictness of $\beta > 0$ in the Remark After Theorem 3 (Section 5)

- **Source location**: `main.tex`, lines 884–885 (`\textbf{Remark}` immediately following Theorem 3).
- **Note**: The Remark states that when $\min_n U_n \to -\infty$, normalization condition (13) ($\sum_n p(L_n) U_n = U$ with $|U| < \infty$) implies that "$\beta$ must be semi-positive" ($\beta \ge 0$). Under Definition 4 Eq. (20) ($p(L_n) = |U_n|^{-1} e^{\beta U_n} / Z$ for $U_n < 0$), normalizability of Eq. (20) alone already forces $\beta \ge 0$ (since for $\beta < 0$ every summand $|U_n|^{-1} e^{\beta U_n} \ge -\beta > 0$), while $\beta = 0$ is excluded whenever condition (13) is required: at $\beta = 0$, each summand of $\sum_n p(L_n) U_n$ equals $-1 / Z$, so even when $Z = \sum_n |U_n|^{-1} < \infty$ defines a genuine `PMF ℕ`, the global mean series diverges to $-\infty$.
- **Lean theorems & counterexample (`Papers/arxiv_2111_14635/StochasticChoice.lean`)**:
  - [`not_summable_def4_neg_of_beta_neg`](Papers/arxiv_2111_14635/StochasticChoice.lean) and [`beta_nonneg_of_normalized_def4_neg`](Papers/arxiv_2111_14635/StochasticChoice.lean): for $U_n < 0$ and $\beta < 0$, every partition summand satisfies $|U_n|^{-1} e^{\beta U_n} \ge -\beta > 0$, so normalizability of Eq. (20) forces $\beta \ge 0$.
  - [`not_summable_def4_neg_mean_at_zero`](Papers/arxiv_2111_14635/StochasticChoice.lean): general obstruction showing that for any $U_n < 0$ with $\sum_n |U_n|^{-1} < \infty$, the expected utility series at $\beta = 0$ fails to be summable.
  - [`summable_stPetersburg_neg_counterexample_den`](Papers/arxiv_2111_14635/StochasticChoice.lean), [`stPetersburgNegCounterexamplePMF`](Papers/arxiv_2111_14635/StochasticChoice.lean), and [`stPetersburg_neg_counterexample_mean_tendsto_atBot`](Papers/arxiv_2111_14635/StochasticChoice.lean): explicit witness $U_n = -(n + 1)^2$ at $\beta = 0$, forming a valid `PMF ℕ` whose partial expected utilities tend to $-\infty$.
  - [`beta_pos_of_normalized_def4_neg_and_mean`](Papers/arxiv_2111_14635/StochasticChoice.lean) and [`beta_pos_of_infiniteTiltedProb_def4_neg`](Papers/arxiv_2111_14635/StochasticChoice.lean): complete proof that normalizability of Eq. (20) together with finite global mean (13) forces strict $0 < \beta$ (witnessed non-vacuously on $U_n = -(n + 1)$ at $\beta = 1$ in [`beta_pos_def4_neg_nonvacuous_witness`](Papers/arxiv_2111_14635/StochasticChoice.lean)).
- **Formalized statement**: For any $U_n < 0$ (and in particular when $\inf_n U_n = -\infty$), normalizability of Eq. (20) together with finite global mean (13) requires strict $\beta > 0$.

---

### 4. Numerical Slips in Martingale Roulette Evaluation (Section 10)

- **Source location**: `main.tex`, lines 1360–1366.
- **Note**:
  1. Line 1366 prints $U_3 = -1.166\, x_0$ after line 1364 correctly printed $U_3 = -0.166\, x_0$; the exact value from Eq. (52) is $U_3 = \bigl(1 - (20/19)^3\bigr) x_0 = -\frac{1141}{6859}\, x_0 \approx -0.166351\, x_0$.
  2. Line 1360 prints $p_1(L_1) = 0.671$ and $p_2(L_2) = 0.328$ (which also sum to $0.999$); the exact values from Eq. (20) are $p_1(L_1) = 39/58 \approx 0.672414$ and $p_2(L_2) = 19/58 \approx 0.327586$.
  3. Line 1366 prints $p_1(L_3) = 0.579$ and $p_2(L_4) = 0.421$; the exact values are $p_1(L_3) = 29679/51358 \approx 0.577885$ and $p_2(L_4) = 21679/51358 \approx 0.422115$.
- **Lean verification (`Papers/arxiv_2111_14635/PriorsAndVariants.lean`)**:
  - [`rouletteStopProb_one`](Papers/arxiv_2111_14635/PriorsAndVariants.lean), [`rouletteContinueProb_one`](Papers/arxiv_2111_14635/PriorsAndVariants.lean), [`roulette_stage_three_exact_values`](Papers/arxiv_2111_14635/PriorsAndVariants.lean), and [`roulette_numerical_bounds`](Papers/arxiv_2111_14635/PriorsAndVariants.lean) prove the exact rational values and decimal enclosures $U_3 = -(1141/6859)\, x_0 \neq -1.166\, x_0$ (for $x_0 > 0$), $p_1(L_1) = 39/58 \in (0.672, 0.673)$, and $p_1(L_3) = 29679/51358 \in (0.5778, 0.5779)$.

## Source & Attribution

- **Title**: *A Resolution of St. Petersburg Paradox*
- **Author(s)**: V. I. Yukalov
- **Copyright**: Copyright © 2021 V. I. Yukalov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.14635 (`arXiv:2111.14635v1`); J. Math. Econ. 97 (2021) 102537
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: All formal mathematical definitions, theorems, equations, and numerical evaluations in Sections 2–3 and 5–10 of `arXiv:2111.14635` (`main.tex`) are formalized in Lean 4 inside `namespace Papers.arxiv_2111_14635` across the four modules in [`Papers/arxiv_2111_14635/`](Papers/arxiv_2111_14635/). Sections 1, 4, and 11 contain historical, neurophysiological, and concluding discussion without separate formal mathematical statements, while the Shore–Johnson axiomatic uniqueness theorem mentioned in passing in Sections 4–5 is cited contextually rather than assumed or axiomatized (the variational KL minimization itself in Theorem 2 is proved directly).

## Section-to-Module Mapping

| Source section(s) | Lean module | Main formalized content |
|:--- |:--- |:--- |
| Secs. 2–3 (`Eqs. (1)–(8)`, Thm. 1) | [`BernoulliGame.lean`](Papers/arxiv_2111_14635/BernoulliGame.lean) | Finite-horizon Bernoulli lotteries as `PMF (Fin (n + 1))`; linear & geometric payoff limits; Seidl's unbounded-utility divergence theorem; logarithmic utility (`2 ln 2`); Menger's super-exponential & bounded-utility dichotomy; exact Eq. (5) characterization and counterexample. |
| Sec. 5 (`Defs. 1–4`, Thms. 2–3, `Eqs. (9)–(23)`) | [`StochasticChoice.lean`](Papers/arxiv_2111_14635/StochasticChoice.lean) | Stochastic preference, indifference, and optimality; Kullback–Leibler Lagrangian minimization & strict uniqueness on `Fin N` bridged to `InformationTheory.klDiv` and `Measure.tilted`; first & second variations; Luce priors and canonical attributes; `β → ±∞` limits; Theorem 3 necessity of `β < 0`; counterexamples for Eq. (23) and strict `β > 0` necessity for the remark after Theorem 3. |
| Secs. 6–7 (`Thm. 4`, `Eqs. (24)–(28)`, `(B1)–(B8)`) | [`ParadoxResolution.lean`](Papers/arxiv_2111_14635/ParadoxResolution.lean) | Continuous weight maximization at `1 / \|β\|` and discrete existence of finite stochastically optimal lotteries; original Bernoulli `PMF ℕ+` with `Z = (4 sinh²(\|β\|/2))⁻¹`; floor bracket `⌊1/\|β\|⌋ ≤ n_opt ≤ ⌊1/\|β\|⌋ + 1`; mean `coth(\|β\|/2)`, second moment, variance, standard deviation, and unique disbelief root `\|β*\| ∈ (1.156, 1.158)` giving `n_opt = 1`; non-vacuity witness. |
| Secs. 8–10 (`Eqs. (30)–(53)`, `(L1)–(L5)`, `(20)`) | [`PriorsAndVariants.lean`](Papers/arxiv_2111_14635/PriorsAndVariants.lean) | General priors (`log`-concave optimality, power & logarithmic priors); logit value transformations (`b x^γ + c` optimization); repeated Bernoulli games on dyadic (`2^k`), `ℕ+` (`β < -ln 2` iff), and continuous domains (`N_opt = 2^(1/\|β\| - 1)` when `\|β\| ≤ 1`, boundary `N = 1` when `\|β\| > 1`); American martingale roulette (`p = 18/38`), bounded `arctan` utility, and neutral-belief stopping probabilities `p₁(L_n) → 20/39`, `p₂(L_{n+1}) → 19/39`. |

## Key Formalized Statements & Discrepancy Notes

- **Original & General Bernoulli Games**: [`origBernoulliPMF`](Papers/arxiv_2111_14635/BernoulliGame.lean), [`origExpectedUtility_eq`](Papers/arxiv_2111_14635/BernoulliGame.lean), [`expectedUtility_geom_ne_two`](Papers/arxiv_2111_14635/BernoulliGame.lean), [`bernoulli_paradox_unbounded_of_prob`](Papers/arxiv_2111_14635/BernoulliGame.lean), [`tsum_log_origProb`](Papers/arxiv_2111_14635/BernoulliGame.lean), [`menger_divergent_payoffs_of_unbounded_utility`](Papers/arxiv_2111_14635/BernoulliGame.lean), [`bounded_expectedUtility_of_bounded_utility`](Papers/arxiv_2111_14635/BernoulliGame.lean).
- **KL Minimization, `β < 0` & `β > 0` Necessity**: [`klInformationFunctional_finiteTiltedProb_lt`](Papers/arxiv_2111_14635/StochasticChoice.lean), [`klDiv_finiteTiltedMeasure_le`](Papers/arxiv_2111_14635/StochasticChoice.lean), [`hasDerivAt_klInformationFunctional_finiteTiltedProb`](Papers/arxiv_2111_14635/StochasticChoice.lean), [`second_variation_finiteTiltedProb_pos`](Papers/arxiv_2111_14635/StochasticChoice.lean), [`tendsto_finiteTiltedProb_atTop_one_of_unique_max`](Papers/arxiv_2111_14635/StochasticChoice.lean), [`beta_lt_zero_of_normalized_def4_of_not_bddAbove`](Papers/arxiv_2111_14635/StochasticChoice.lean), [`beta_lt_zero_of_normalized_def4`](Papers/arxiv_2111_14635/StochasticChoice.lean), [`beta_pos_of_normalized_def4_neg_and_mean`](Papers/arxiv_2111_14635/StochasticChoice.lean).
- **Paradox Resolution & Belief Fixed Point**: [`exists_stochastically_optimal_of_linear_growth`](Papers/arxiv_2111_14635/ParadoxResolution.lean), [`origPartitionZ_eq_inv_four_sinh_sq`](Papers/arxiv_2111_14635/ParadoxResolution.lean), [`isOptimalTossCount_mem_floor_bracket`](Papers/arxiv_2111_14635/ParadoxResolution.lean), [`existsUnique_disbelief_fixedPoint`](Papers/arxiv_2111_14635/ParadoxResolution.lean), [`disbelief_fixedPoint_bounds`](Papers/arxiv_2111_14635/ParadoxResolution.lean), [`isOptimalTossCount_eq_one_of_disbelief_root`](Papers/arxiv_2111_14635/ParadoxResolution.lean), [`paradoxResolution_nonvacuous_witness`](Papers/arxiv_2111_14635/ParadoxResolution.lean).
- **General Priors, Repeated Games & Martingale Roulette**: [`priorPosteriorWeight_strict_max_of_log_strictConcave`](Papers/arxiv_2111_14635/PriorsAndVariants.lean), [`strict_max_powerPriorWeight`](Papers/arxiv_2111_14635/PriorsAndVariants.lean), [`strict_max_logPriorWeight`](Papers/arxiv_2111_14635/PriorsAndVariants.lean), [`strict_max_powerLogitWeight`](Papers/arxiv_2111_14635/PriorsAndVariants.lean), [`summable_intRepeatedWeight_iff`](Papers/arxiv_2111_14635/PriorsAndVariants.lean), [`strict_max_continuousRepeatedWeight_ge_one_of_abs_le_one`](Papers/arxiv_2111_14635/PriorsAndVariants.lean), [`tendsto_martingaleExpectedUtility_arctan`](Papers/arxiv_2111_14635/PriorsAndVariants.lean), [`tendsto_rouletteStopProb`](Papers/arxiv_2111_14635/PriorsAndVariants.lean).
- **Statement Discrepancies**: Four minor discrepancies found during formalization (Eq. (5) normalization, Theorem 3's proof at Eq. (23), the remark after Theorem 3, and Section 10 roulette numerical slips) are documented with compiling Lean counterexamples and amended statements in `## Formalization Notes`.
