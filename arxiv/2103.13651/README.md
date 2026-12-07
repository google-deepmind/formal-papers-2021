# Formalization of `arXiv:2103.13651v6` (`IR-NS`)

> This formalization is of v6 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Natasa Krejic, Natasa Krklec Jerinkic, and Tijana Ostojic, *"An inexact restoration-nonsmooth algorithm with variable accuracy for stochastic nonsmooth convex optimization problems in machine learning and stochastic linear complementarity problems"*, `arXiv:2103.13651v6` (under standard Lean axioms).

## Formalization Notes

### 1. Theorem 3.4: Stopping-Time vs. Fixed-Index Formulation and Optional-Stopping Bias

- **Source location**: `oktobar_NKNKJTO_clean.tex` (`arXiv:2103.13651v6`), Section 3 ("Convergence analysis"), Theorem 3.4 (lines 443–473).
- **Note**: Theorem 3.4 defines the deterministic ceiling
  $$\overline{k} = \left\lceil \frac{R^2(\overline{t} + f(x_0) - f^*)}{\eta \overline{\alpha}} \varepsilon^{-2} \right\rceil$$
  and states that after at most $\overline{k}$ iterations, $E[f(x_{\overline{k}}) - f^*] \le \varepsilon$. Two mathematical gaps affect this statement and its proof (lines 453–472):
  1. **Stopping time vs. fixed index**: The proof chooses $\overline{k}$ as the **first** (path-dependent, random) iteration $k_{\mathrm{stop}}$ at which $\|\overline{g}_k\| \le \varepsilon / R$, showing $k_{\mathrm{stop}} \le \overline{k}$ and $f_{N_{k_{\mathrm{stop}}+1}}(x_{k_{\mathrm{stop}}}) - f_{N_{k_{\mathrm{stop}}+1}}(x^*) \le \varepsilon$. Because the descent inequality $f(x_{k+1}) \le f(x_k) - \eta \alpha_k \|\overline{g}_k\|^2 + t_k$ (eq. (3.3)) allows non-monotone upward jumps $+t_k$ after $k_{\mathrm{stop}}$ (with $\sum_{k=0}^\infty t_k \le \overline{t}$), the suboptimality $f(x_k) - f^*$ need not stay below $\varepsilon$ at the fixed deterministic index $\overline{k} \ge k_{\mathrm{stop}}$.
  2. **Optional-stopping sample-selection bias**: At lines 471–472, the proof writes $E[f(x_{k_{\mathrm{stop}}}) - f^*] = E[E[f_{N_{k_{\mathrm{stop}}+1}}(x_{k_{\mathrm{stop}}}) - f_{N_{k_{\mathrm{stop}}+1}}(x^*) \mid \mathcal{F}_{k_{\mathrm{stop}}}]] \le \varepsilon$. Because $k_{\mathrm{stop}}$ is a random stopping time defined via the sampled subgradient $\overline{g}_{k_{\mathrm{stop}}} \in \partial f_{N_{k_{\mathrm{stop}}+1}}(x_{k_{\mathrm{stop}}})$, $k_{\mathrm{stop}}$ depends on the sample $f_{N_{k_{\mathrm{stop}}+1}}$ itself. Conditional unbiasedness at fixed deterministic iterations (eq. (2.6)) therefore does not imply unbiasedness at $k_{\mathrm{stop}}$.
- **Lean counterexamples**:
  - `Papers.arxiv_2103_13651.literal_fixed_kBar_theorem34_counterexample` (`Papers/arxiv_2103_13651/Complexity.lean`) constructs a deterministic `IsIRNSTrajectory` counterexample on $E = \mathbb{R}^1$ with $f(x) = \frac{1}{2} x^2$, $x^* = 0$, $x_0 = 0$, $x_k \in D = [-2, 2]$, $\alpha_k = \frac{1}{2}$, $\sum_{k=0}^\infty t_k \le 8 = \overline{t}$, and $\varepsilon = \frac{1}{16}$, where $f(x_{\overline{k}}) - f^* = \frac{1}{8} > \frac{1}{16} = \varepsilon$.
  - `Papers.arxiv_2103_13651.stochastic_fixed_kBar_theorem34_counterexample` (`Papers/arxiv_2103_13651/StochasticCounterexamples.lean`) strengthens this to a full stochastic SAA counterexample satisfying Assumptions A1–A5, Steps S0–S4, genuine random sampling from $P$, and exact conditional unbiasedness (eq. (2.6)) with respect to the natural iterate filtration $\mathcal{F}_k = \sigma(x_0, \dots, x_k)$, where $E[f(x_{\overline{k}}) - f^*] = \frac{1}{8} > \frac{1}{16} = \varepsilon$.
  - `Papers.arxiv_2103_13651.stochastic_optional_stopping_theorem34_counterexample` (`Papers/arxiv_2103_13651/StochasticCounterexamples.lean`) constructs a full stochastic i.i.d. SAA counterexample (with independent draws `Prod.fst ⟂ᵢ[μ] Prod.snd`) satisfying Assumptions A1–A5, Steps S0–S4, and eq. (2.6), where at the random first hitting time $k_{\mathrm{stop}}(\omega) = \inf\{k : \|\overline{g}_k(\omega)\| \le \varepsilon / R\}$ the empirical stopping suboptimality satisfies $E[f_{N_{k_{\mathrm{stop}}+1}}(x_{k_{\mathrm{stop}}}) - f_{N_{k_{\mathrm{stop}}+1}}(x^*)] \le \varepsilon$, yet the true expected suboptimality satisfies $E[f(x_{k_{\mathrm{stop}}}) - f^*] \ge \frac{1}{32} > \frac{1}{64} = \varepsilon$, directly demonstrating optional-stopping bias.
- **Amended formalization**:
  - `Papers.arxiv_2103_13651.exists_stopping_iter_le_complexityBound` proves the pathwise stopping-time complexity bound: there exists $k_{\mathrm{stop}} \le \overline{k}$ such that $\|\overline{g}_{k_{\mathrm{stop}}}\| \le \varepsilon / R$, $f_{N_{k_{\mathrm{stop}}+1}}(x_{k_{\mathrm{stop}}}) - f_{N_{k_{\mathrm{stop}}+1}}(x^*) \le \varepsilon$, and $f(x_{k_{\mathrm{stop}}}) - f^* \le \varepsilon + 2 t_{k_{\mathrm{stop}}}$.
  - `Papers.arxiv_2103_13651.exists_true_suboptimality_iter_le_complexityBound` and `Papers.arxiv_2103_13651.ae_true_suboptimality_complexity` prove an unconditional pathwise and expected-value $\mathcal{O}(\varepsilon^{-2})$ complexity bound for the true objective $f$ without any optional-stopping unbiasedness assumption: within $\lfloor 4 \overline{t} / \varepsilon \rfloor + \lfloor 4 R^2 (\overline{t} + f_0 - f^*) / (\eta \overline{\alpha} \varepsilon^2) \rfloor$ iterations, the first index $k_{\mathrm{good}}(\omega)$ with $\|\overline{g}_k\| \le \varepsilon / (2 R)$ and $t_k \le \varepsilon / 4$ satisfies $f(x_{k_{\mathrm{good}}}) - f^* \le \varepsilon$ unconditionally (and $E[f(x_{k_{\mathrm{good}}}) - f^*] \le \varepsilon$ whenever integrable).
  - `Papers.arxiv_2103_13651.expected_stopping_suboptimality_le` proves $E[f(x_{k_{\mathrm{stop}}}) - f^*] \le \varepsilon$ under an explicit stopping-time unbiasedness assumption `hunbiased_stop`, which is strictly stronger than eq. (2.6) due to optional-stopping bias.
  - `Papers.arxiv_2103_13651.ae_first_hitting_complexity_and_expected_suboptimality` gives the end-to-end formulation for the random first-hitting time $k_{\mathrm{stop}}(\omega)$, proving the pathwise complexity and suboptimality bounds unconditionally for all $\omega$ and $E[f(x_{k_{\mathrm{stop}}}) - f^*] \le \varepsilon$ under `hunbiased_stop`.

## Source & Attribution

- **Title**: *An inexact restoration-nonsmooth algorithm with variable accuracy for stochastic nonsmooth convex optimization problems in machine learning and stochastic linear complementarity problems*
- **Author(s)**: Natasa Krejic, Natasa Krklec Jerinkic, Tijana Ostojic
- **Copyright**: Copyright © 2022 Natasa Krejic, Natasa Krklec Jerinkic, Tijana Ostojic (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.13651 (`arXiv:2103.13651v6`, dated November 2, 2022); arXiv `math.OC`
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Notes

- **Scope**: Formalizes all mathematical definitions, assumptions (Assumptions A1–A5), Algorithm 1 (`IR-NS`, Steps S0–S4), lemmas (Lemma 2.1, Lemma 2.2, Lemma 2.3, Lemma 3.1), convergence and complexity theorems (Theorem 3.1, Theorem 3.2, Theorem 3.3, Theorem 3.4, Corollary 3.1), and the mathematical formulations of the two Section 4 problem classes ($L_2$-regularized binary hinge loss and Expected Residual Minimization for Stochastic Linear Complementarity Problems). Empirical benchmark tables and experimental evaluation plots in Section 4 (`SPLICE`, `MUSHROOMS`, `ADULT9`, `MNIST`, and simulated SLCP scalar-product curves) are omitted.
- **Statement discrepancy in Theorem 3.4**: Theorem 3.4 is formalized in its mathematically sharp stopping-time, unconditional true-objective $\mathcal{O}(\varepsilon^{-2})$, and expected stopping-time forms (`exists_stopping_iter_le_complexityBound`, `exists_true_suboptimality_iter_le_complexityBound`, `ae_true_suboptimality_complexity`, `expected_stopping_suboptimality_le`, and `ae_first_hitting_complexity_and_expected_suboptimality`), accompanied by compiling deterministic and full stochastic i.i.d. SAA counterexamples (`literal_fixed_kBar_theorem34_counterexample`, `stochastic_fixed_kBar_theorem34_counterexample`, and `stochastic_optional_stopping_theorem34_counterexample`); see `## Formalization Notes`.

## Module Map

- **`Papers/arxiv_2103_13651/Defs.lean`**:
  - Core definitions: stochastic optimization problem (eq. (1.1), `StochasticOptProblem`), Sample Average Approximation (eq. (1.2), `saaObjective`), merit function `Φ` (`meritFun`), Algorithm 1 trajectory (`IRNSRun`, `IsIRNSTrajectory`), sublevel error `t_k` (eq. (3.2), `sublevelError`), strictly strong cluster points (`IsStrictlyStrongCluster`), worst-case complexity bound (`complexityBound`), and finite-sum infeasibility (`finiteSumInfeasibility`).
- **`Papers/arxiv_2103_13651/Algorithm.lean`**:
  - Lemma 2.1 (`armijo_exists_of_loewner`), Lemma 2.2 (`penalty_antitone_pos_tendsto`), Lemma 2.3 (`step3_wellDefined_of_loewner`, `step3_wellDefined_uniform_of_loewner`), and eq. (2.5) summability / sample-size divergence (`summable_and_tendsto_zero_h`, `summable_and_tendsto_zero_h_le_bound`, `tendsto_N_atTop_of_pos`).
- **`Papers/arxiv_2103_13651/Convergence.lean`**:
  - Lemma 3.1 (`iterates_mem_sublevel_of_unbiased`, `ae_forall_iterates_mem_sublevel_of_unbiased`, `ae_iterates_mem_sublevel_of_unbiased_of_prob`, `ae_iterates_mem_sublevel_of_unbiased_of_F_le`).
  - Assumptions A4–A5, discrepancy `t_k` (eq. (3.2), `sublevelError`), and Shapiro's Convex Uniform Law of Large Numbers bridge (`ae_tendsto_sublevelError_of_convex_dominated`).
  - Theorem 3.1 (`exists_cluster_point_isMinOn`, `ae_exists_cluster_point_isMinOn`, `ae_exists_cluster_point_isMinOn_of_assumptions`, `ae_exists_cluster_point_isMinOn_cumulative`).
  - Theorem 3.2 (`strictlyStrongCluster_isMinOn`, `ae_strictlyStrongCluster_isMinOn`, `ae_strictlyStrongCluster_isMinOn_of_assumptions`, `ae_strictlyStrongCluster_isMinOn_cumulative`).
  - Theorem 3.3 (`exists_cluster_point_isMinOn_of_summable`, `ae_exists_cluster_point_isMinOn_of_summable_of_assumptions`).
- **`Papers/arxiv_2103_13651/Complexity.lean`**:
  - Theorem 3.4 (`exists_stopping_iter_le_complexityBound`, `exists_true_suboptimality_iter_le_complexityBound`, `ae_true_suboptimality_complexity`, `expected_stopping_suboptimality_le`, `ae_first_hitting_complexity_and_expected_suboptimality`) and deterministic counterexample (`literal_fixed_kBar_theorem34_counterexample`).
  - Corollary 3.1 (`eventually_eq_Nmax_of_finiteSum`, `exists_uniform_lowerBound_of_strongConvexOn`, `finiteSum_convergence_and_complexity`, supporting arbitrary pre-`Nmax` subsampling and proving exact $\varepsilon$-suboptimality for all $k \ge k_0 + \mathcal{O}(\varepsilon^{-2})$).
- **`Papers/arxiv_2103_13651/StochasticCounterexamples.lean`**:
  - Full stochastic i.i.d. SAA counterexamples to Theorem 3.4 under Assumptions A1–A5, Steps S0–S4, and eq. (2.6) conditional unbiasedness (`stochastic_fixed_kBar_theorem34_counterexample`, `stochastic_optional_stopping_theorem34_counterexample`).
- **`Papers/arxiv_2103_13651/Applications.lean`**:
  - Section 4 $L_2$-regularized binary hinge loss (`hingeLossSample`, `hingeLossObjective`, strong convexity, lower boundedness, and sublevel compactness).
  - Section 4 Expected Residual Minimization for Stochastic Linear Complementarity Problems (`ncpMin`, `slcpErmSample`, `slcpErmObjective`, and exact complementarity equivalences).
  - Section 4 restoration sample sizes and Step S3 trial lower-bound rules (`fsRestorationSize`, `ermRestorationSize`, `fsTrialSampleSize`, `ermTrialSampleSize`).
  - Joint intended-domain non-vacuity theorem (`exists_joint_nondegenerate_irns_instance`).
