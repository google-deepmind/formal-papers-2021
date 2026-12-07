# Formalization of `arXiv:2110.12929`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the paper *"Convergence Rates of Average-Reward Multi-agent Reinforcement Learning via Randomized Linear Programming"* (`arXiv:2110.12929v1`).

## Formalization Notes

All notes below refer to the compiled LaTeX source of **arXiv:2110.12929v1** (single staged version; `\input` graph rooted at `main.tex`, excluding comments and un-`\input`ed files). Each discrepancy has a compiling Lean 4 counterexample on genuine intended-domain objects in [`Errata.lean`](Papers/arxiv_2110_12929/Errata.lean), paired with the amended theorem used in the convergence proofs.

---

### 1. Local Lagrangian reward sign (`algo.tex` line 39, ``)

- **Source statement**: Defines the local Lagrangian for agent $i$ as
  $$L_i(\mu, v) := \sum_a \mu(a)^T [(I - P_a) v + r^i(a)],$$
  with $+ r^i(a)$, and simultaneously states $L(\mu, v) = \sum_{i=1}^n L_i(\mu, v)$ as the Lagrangian of the minimization problem ``, whereas the LP objective is $\max_\mu \sum_i \sum_a \mu(a)^T r^i(a)$ under dual variables $v$ enforcing $\sum_a (I - P_a^T)\mu(a) = 0$.
- **Note**: Because the gradient step `` moves in direction $+\Delta_i^{t+1} \propto v(s') - v(s) + r^i(s, s', a) = -((I - P_a)v - r^i(a))_s$, the dual objective requires $(I - P_a)v - r^i(a)$ inside $\sum_a \mu(a)^T[\cdot]$ (up to the team sign convention in ``). With $+ r^i(a)$, `∑ i, L_i(μ, v)` disagrees with `globalLagrangian` (`∑ i, ∑ sa, μ(sa) * ((P_a v - v)_s + r^i(s, a))`).
- **Counterexample**: [`errata_localLagrangian_ne`](Papers/arxiv_2110_12929/Errata.lean) exhibits feasible `(uniformOccupancy, v) ∈ occupancySet 4 × valueBoundSet 1` on `(witnessMDP, witnessRewards)` where `globalLagrangian` differs strictly from `∑ i, printedLocalLagrangian`.
- **Amended formalization**: `localLagrangian`, `globalLagrangian`, `globalLagrangian_eq_sum_localLagrangian`, and `saddle_point_opt` in [`Formulation.lean`](Papers/arxiv_2110_12929/Formulation.lean).

---

### 2. Zero occupancy initialization (`algo.tex` line 101; cf. `prob_formulation.tex` line 99 ``)

- **Source statement**: `algo.tex` line 101 states *"We assume algorithm initialization as $\mu_i = 0$ and $v_i = 0$ for all $i \in \mathcal{N}$"* (`prob_formulation.tex` line 99 initializes $v^i = 0$ and uniform local policies $\pi_i$, without explicitly specifying $\mu_i^0$).
- **Note**: The vector $\mu_i^0 = 0$ does not lie in $\mathcal{U} = \mathrm{occupancySet}(\tau)$: it fails both unit normalization $\sum_{s,a} \mu(s,a) = 1$ and the state-marginal lower bound $\sum_a \mu(s,a) \ge \frac{1}{\sqrt{\tau}|\mathcal{S}|}$, and causes undefined division by zero in ``–`` as well as divergence of `D_{KL}(\mu^* \| \mu_i^0)`. Moreover, `appendix.tex` lines 418 and 518 require all agents to share a common initial vector ($\delta^0 = 0$, $\bar{\delta}^0 = 0$).
- **Counterexample**: [`errata_zero_notMem_occupancySet`](Papers/arxiv_2110_12929/Errata.lean) proves `0 ∉ occupancySet 4`.
- **Amended formalization**: Agents initialize at the common strictly positive uniform distribution `uniformOccupancy` (`uniformOccupancy_mem_occupancySet` in [`Formulation.lean`](Papers/arxiv_2110_12929/Formulation.lean); `rmapdOccupancy_mem_occupancySet` in [`Algorithm.lean`](Papers/arxiv_2110_12929/Algorithm.lean)).

---

### 3. Mean vs. consensus occupancy and team vs. local reward in Lemma 5 (`appendix.tex` line 99, ``)

- **Source statement**: Writes
  $$\frac{1}{n}\sum_{i=1}^n \sum_{s,a} (\widetilde{\mu}_i^t(s,a) - \mu^*(s,a))\,\mathbb{E}[\Delta_i^{t+1}(s,a)\mid\mathcal{F}_t] = \frac{\beta}{n}\sum_{i=1}^n \sum_a (\overline{\mu}^t(a) - \mu^*(a))^T[(P_a - I)v_i^t + r_a].$$
- **Note**: In the proof (`appendix.tex` lines 149 and 686), each agent evaluates its stochastic dual gradient using its consensus occupancy $\widetilde{\mu}_i^t$ and local reward $r^i(a)$, so no agent averaging to $\overline{\mu}^t$ or team averaging to $r_a$ takes place at step $t$.
- **Counterexample**: [`errata_occupancy_decrement_mismatch`](Papers/arxiv_2110_12929/Errata.lean) evaluates both sides on `(witnessMDP, witnessRewards)` and `Matrix.lazyPeriodicFinThree 0` for explicit feasible $\mu_i \in \mathrm{occupancySet}(4)$ and $v_i = 0 \in \mathrm{valueBoundSet}(1)$, obtaining distinct values (difference $-1/768$).
- **Amended formalization**: `condExp_rmapdDualGrad` and `occupancy_decrement` in [`StepLemmas.lean`](Papers/arxiv_2110_12929/StepLemmas.lean) prove the exact identity with $\widetilde{\mu}_i^t$ and local reward `localReward`.

---

### 4. Omitted $1/\eta$ factor and conditioning filtration in Lemma 3 (`appendix.tex` lines 49, 60, 315–322, 412, 512, ``)

- **Source statement**:
  1. Line 318 drops the importance-sampling ratio factor $\mu_i^t(s,a) / \widetilde{\mu}_i^t(s,a)$ when passing from line 315 to line 318, writing $\mathbb{E}[\|d_i^{t+1}\|^2 \mid \mathcal{F}_t] \le 4\alpha^2$ instead of $(2/\eta)\alpha^2$ (since $\widetilde{\mu}_i^t(s,a) \ge w_{ii}^t \mu_i^t(s,a) \ge \eta \mu_i^t(s,a)$ yields $\mu_i^t/\widetilde{\mu}_i^t \le 1/\eta$, and $\|e_s - e_{s'}\|_2^2 \le 2$).
  2. Lines 49, 60, 412, and 512 state bounds on $\mathbb{E}[\|\delta^{t+1}\| \mid \mathcal{F}_t]$ and $\mathbb{E}[\|\delta^t\| \mid \mathcal{F}_t]$ even though $\delta^t$ and earlier increments $q^0, \dots, q^{t-1}$ are already $\mathcal{F}_t$-measurable; the unrolled convolution bound holds unconditionally in total expectation $\mathbb{E}[\|\delta^t\|]$.
- **Counterexample**: [`errata_primalGrad_second_moment_gt_four_alpha_sq`](Papers/arxiv_2110_12929/Errata.lean) constructs a symmetric doubly stochastic periodic network `etaSmallW` with $\eta = 1/20$, $B = 1$ (`isPeriodicNetwork_etaSmallW`) and feasible occupancies in `occupancySet 4` on `witnessMDP` where $\mathbb{E}[\|d_0\|^2 \mid \mathcal{F}_0] > 4\alpha^2 = 4$ (while obeying $(2/\eta)\alpha^2 = 40$).
- **Amended formalization**: `condExp_sum_sq_rmapdPrimalGrad_le` in [`ConsensusError.lean`](Papers/arxiv_2110_12929/ConsensusError.lean) proves the $(2/\eta)\alpha^2$ conditional second-moment bound and unconditional Lemma 3 bounds (`integral_norm_vConsensusErr_le`, `integral_norm_muConsensusErr_le`). Furthermore, [`Convergence.lean`](Papers/arxiv_2110_12929/Convergence.lean) (`condExp_norm_euclidean_rmapdPrimalGrad_le`, `integral_mean_l2_rmapdValue_sub_le`) avoids Jensen's inequality in the first moment and cancels $\widetilde{\mu}_i^t(s,a)$ directly against $\mu_i^t(s,a)/\widetilde{\mu}_i^t(s,a)$ to recover $\mathbb{E}[\|d_i^{t+1}\|_2 \mid \mathcal{F}_t] \le \sqrt{2}\,|\alpha|$ without any $1/\eta$ dependence, preserving the $\eta$-free rate scaling in Theorem 1.

---

### 5. Geometric-sum index and Frobenius norm in Lemma 3 proof (`appendix.tex` lines 53, 67, 398–403, 418, 518)

- **Source statement**:
  1. Writes $\sum_{u=0}^{t-1} \rho^u = (1 - \rho^{t-1}) / (1 - \rho)$ (line 418) and uses $Z_t(\Gamma, \rho) = 1 + \frac{\Gamma(1 - \rho^{t-1})}{1 - \rho}$ (lines 53, 67, 518), whereas lines 369 and 403 contain $t - 1$ summands $l = 0, \dots, t - 2$ giving $\sum_{l=0}^{t-2} \rho^{t-2-l} = (1 - \rho^{t-1}) / (1 - \rho)$ (for $t \ge 1$).
  2. Lines 398–403 write the Frobenius norm $\|\cdot\|_F$ on $(I_n - \frac{1}{n}\mathbf{e}\mathbf{e}^T) \otimes I_{|\mathcal{S}|}$ and assume it is $\le 1$.
- **Note**: First, $\sum_{u=0}^{t-1} \rho^u$ equals $(1 - \rho^t)/(1 - \rho)$, not $(1 - \rho^{t-1})/(1 - \rho)$ (differing at $t = 1$: $1$ vs. $0$). Second, the Frobenius norm of $(I_n - \frac{1}{n}\mathbf{e}\mathbf{e}^T)\otimes I_d$ is $\sqrt{(n - 1)d} > 1$ whenever $(n - 1)d > 1$, whereas the $L^2$ operator norm is $\le 1$.
- **Counterexamples**: [`errata_geom_sum_index_mismatch`](Papers/arxiv_2110_12929/Errata.lean) ($t = 1$, $\rho = \mathrm{rhoConst}(\mathrm{Fin}\ 3, 2, 1/2)$) and [`errata_frobenius_norm_gt_one`](Papers/arxiv_2110_12929/Errata.lean) ($n = 3, d = 2$, squared Frobenius norm $= 4 > 1$).
- **Amended formalization**: `norm_kronIdMap_one_sub_completeConsensus_le` (operator $L^2$ norm) and `one_add_sum_gamma_mul_rho_eq` (with $t - 1$ off-by-one aligned to $t \ge 1$) in [`Consensus.lean`](Papers/arxiv_2110_12929/Consensus.lean), used throughout [`ConsensusError.lean`](Papers/arxiv_2110_12929/ConsensusError.lean).

---

### 6. Coefficient and iterate form in Lemma 7 (`appendix.tex` lines 125–126, 769, ``)

- **Source statement**: States for the mean value vector $\overline{v}^t = \frac{1}{n}\sum_i v_i^t$:
  $$\mathbb{E}[\|\overline{v}^{t+1} - v^*\|^2 \mid \mathcal{F}_t] \le \|\overline{v}^t - v^*\|^2 + \frac{2\alpha}{n}\left(\overline{v}^t - v^*\right)^T\left(\frac{1}{n}\sum_{i=1}^n \sum_a (I - P_a)^T \widetilde{\mu}_i^t(a)\right) + \frac{1}{n}\mathcal{O}(\alpha^2),$$
  and line 769 writes $\frac{1}{n^2}\sum_i \|q_i^{t+1}\|^2$ in place of $\|\frac{1}{n}\sum_i q_i^{t+1}\|^2$ with the $\frac{2\alpha}{n^2}$ cross term and $\widetilde{\mu}_i^t$ rather than $\mu_i^t$ (cf. line 302 $\mathbb{E}[d_i^{t+1}\mid \mathcal{F}_t] = \alpha \sum_a (I - P_a)^T \mu_i^t(a)$).
- **Note**: Expanding $\|\overline{v}^t + \frac{1}{n}\sum_i q_i^{t+1} - v^*\|^2$ without projection yields cross term $\frac{2}{n}(\overline{v}^t - v^*)^T \sum_i \mathbb{E}[q_i^{t+1}\mid\mathcal{F}_t]$ carrying factor $2\alpha/n$ (rather than $2\alpha/n^2$), and projection nonexpansiveness applies per agent ($\|v_i^{t+1} - v^*\|^2 \le \|\widetilde{v}_i^t + d_i^{t+1} - v^*\|^2$) before averaging over $i$, not directly to $\overline{v}^{t+1}$ unless the $1/\eta$ factor in $\mathbb{E}[\|d_i^{t+1}\|^2 \mid \mathcal{F}_t] \le (2/\eta)\alpha^2$ is also retained.
- **Counterexample**: [`errata_value_decrement_coeff_mismatch`](Papers/arxiv_2110_12929/Errata.lean) evaluates the exact distribution on a 2-state uniform MDP (`errataMDP`, `errataRewards`) with $n = 3$, $\alpha = 1/10$, and $v_i = 0$: Jensen's inequality gives $\mathbb{E}[\|\overline{v}^{t+1} - v^*\|^2] \ge 441/800 = 0.55125 > 157/300 = 0.5233\dots$, strictly violating the printed right-hand side.
- **Amended formalization**: `value_decrement` in [`Convergence.lean`](Papers/arxiv_2110_12929/Convergence.lean) proves the agent-averaged Lyapunov recursion for $\frac{1}{n}\sum_{i=1}^n \|v_i^t - v^*\|_2^2$ using $\mu_i^t$ and the exact $(2/\eta)\alpha^2$ variance term (further absorbed by choosing $\eta^{-1} < D(\Gamma, \rho) / 8$ from `inv_eta_lt_networkConst_div_eight` in `Consensus.lean`, yielding `O(α² D(Γ, ρ))` in Theorem 1).

---

### 7. Duality-gap sign in Theorem 1 and Markov coefficient in Lemma 2 (`conv_analysis.tex` lines 67, 99; `appendix.tex` lines 263, 842–951, 1025)

- **Source statement**:
  1. `conv_analysis.tex` lines 67 and 99 (``, ``) and `appendix.tex` line 263 write the duality gap as $\mathcal{D}_t = \lambda^* + \sum_a \overline{\mu}^t(a)^T[(I - P_a)v^* + r_a]$ with $+r_a$, whereas `appendix.tex` line 1019 uses $(v^* - P_a v^*) - r_a$.
  2. `appendix.tex` lines 842–859, 924, 933, 951 alternate between $\sqrt{|\mathcal{S}||\mathcal{A}|}$ and $|\mathcal{S}||\mathcal{A}|$ and between $n$ and $\sqrt{n}$ when applying Hölder / $L^1$–$L^2$ bounds.
  3. `appendix.tex` line 1025 (``) writes Markov's inequality as $X \le \frac{3}{2}\mathbb{E}[X]$ with probability at least $2/3$.
- **Discrepancies**:
  1. With $+r_a$, at any optimal stationary occupancy $\mu^*$, $\mathcal{D}_t$ equals $2\lambda^*$ rather than $0$; whenever $\lambda^* > 0$, $\mathbb{E}[\mathcal{D}_t(\hat{\mu})]$ stays bounded away from $0$ and cannot satisfy Theorem 1's $O(T^{-1/2})$ decay.
  2. For a nonnegative random variable $X$, Markov's inequality $\mathbb{P}(X \ge c\,\mathbb{E}[X]) \le 1/c$ yields $\mathbb{P}(X \le c\,\mathbb{E}[X]) \ge 2/3$ only for $c \ge 3$, not $c = 3/2$.
- **Counterexamples**: [`errata_dualityGap_sign_mismatch`](Papers/arxiv_2110_12929/Errata.lean) exhibits `constOneRewards ≡ 1` on `witnessMDP` at $T = 10^9$ where `E[printedDualityGap μ̂] = 2` strictly exceeds the Theorem 1 bound, and [`errata_markov_three_halves`](Papers/arxiv_2110_12929/Errata.lean) exhibits a symmetric Bernoulli random variable with $\mathbb{E}[X] = 1$ and $\mathbb{P}(X \le 3/2) = 1/2 < 2/3$.
- **Amended formalization**: [`Convergence.lean`](Papers/arxiv_2110_12929/Convergence.lean) (`dualityGapFn`, `kl_divergence_martingale`) and [`Rates.lean`](Papers/arxiv_2110_12929/Rates.lean) (`duality_gap_rate`, `duality_gap_rate_avgOccupancy`, `rmapd_convergence_in_probability`) use the $-r_a$ sign, exact explicit constants matching $\sqrt{n}\,|\mathcal{S}|\,|\mathcal{A}|$, and Markov threshold $c = 3$.

---

### 8. Unrounded trial count $K$ and $\Omega(\cdot)$ notation in Theorem 2 (`Introduction.tex` line 40, `conv_analysis.tex` line 156, `appendix.tex` line 1077)

- **Source statement**: Writes $K = \log_{1/3}(\delta / 2)$ without ceiling rounding in `conv_analysis.tex` line 156 (``) and `appendix.tex` line 1077, and states the sample-complexity upper bound using $\Omega(\cdot)$ in `Introduction.tex` line 40 (Table 1) and `conv_analysis.tex` line 156 (`appendix.tex` line 1054 states the upper bound using $\tilde{\mathcal{O}}(\cdot)$).
- **Note**: An integer number of independent trials requires ceiling rounding $K = \lceil \log(2/\delta)/\log 3 \rceil$; for $\delta = 1/2$, $\log_{1/3}(1/4) = \log 4 / \log 3 \in (1, 2)$ is non-integral and flooring to $1$ fails $(1/3)^K \le \delta/2$. Moreover, Theorem 2 bounds the number of samples from above ($\mathcal{O}(\cdot)$), not from below ($\Omega(\cdot)$).
- **Counterexample**: [`errata_unrounded_trials`](Papers/arxiv_2110_12929/Errata.lean) verifies $1 < \log(2/\delta)/\log 3 < 2$ at $\delta = 1/2$ alongside failure of the floor and validity of `mrmapdTrials`.
- **Amended formalization**: `mrmapdTrials`, `mrmapdTotalSamples_le`, `mrmapd_pac_guarantee`, and `mrmapd_sample_complexity` in [`SampleComplexity.lean`](Papers/arxiv_2110_12929/SampleComplexity.lean).

## Source & Attribution

- **Title**: *Convergence Rates of Average-Reward Multi-agent Reinforcement Learning via Randomized Linear Programming*
- **Author(s)**: Alec Koppel, Amrit Singh Bedi, Bhargav Ganguly, Vaneet Aggarwal
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2110.12929 (`arXiv:2110.12929`, single staged version `arXiv:2110.12929v1`); arXiv math.OC (2021-10-21)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Compiled mathematical coverage**: Formalizes every formalizable assumption, definition, LP formulation, algorithm (`Algorithm 1` RMAPD and `Algorithm 2` M-RMAPD), intermediate lemma (`Lemmas 1–7`, including Wang Lemma A.7 and A.8), and main theorem (`Theorem 1` expected duality-gap convergence rate and `Theorem 2` high-probability PAC sample complexity) appearing in the compiled LaTeX `\input` graph (`Introduction.tex`, `prob_formulation.tex`, `algo.tex`, `conv_analysis.tex`, and Appendices A–I of `appendix.tex`).
- **Omitted non-mathematical content**: Empirical gridworld plots and numerical experiment descriptions (`experiments.tex`, `conclusion.tex`, Appendix J of `appendix.tex`) do not state mathematical theorems and are not formalized.
- **Source discrepancies & repairs**: Minor typographical sign, factor, and indexing discrepancies identified during formalization in `arXiv:2110.12929v1` are verified via compiling counterexamples in [`Errata.lean`](Papers/arxiv_2110_12929/Errata.lean) and documented in `## Formalization Notes`; `Convergence.lean`, `Rates.lean`, and `SampleComplexity.lean` establish the sharp amended bounds.

## Upstream Canonical Carriers

The formalization builds directly on canonical shared carriers across `Mathlib`, `TauCeti`, and `PaperLib`:

- **Time-varying stochastic networks**: `PaperLib.LinearAlgebra.TimeVaryingStochastic.Basic` (`Matrix.mem_doublyStochastic_iff_sum`, `Matrix.IsPeriodicStronglyConnected`, `Matrix.timeVaryingTransition`, `Matrix.completeConsensus`, `Matrix.kronIdMap`, `Matrix.lazyPeriodicFinThree`).
- **Unichain MDPs & average-cost LP duality**: `PaperLib.Probability.Decision.MarkovDecisionProcess.{UnichainAverageCost,UnichainLP}` (`IsMDPTransitionKernel`, `IsUnichainMDP`, `mdpPolicyTransitionMatrix`, `policyAverageCost`, `policyStationary`, `policyBias`, `IsPolicyPoisson`, `optimalAverageCost`, `optimalAvgGreedyRule`) and `PaperLib.Probability.MarkovChain.Unichain`.
- **Markov mixing & concentration**: `PaperLib.Probability.MarkovChain.MixingMcDiarmid` (`tvDistVec`, `mixingDist`, `markovChainLaw_map_eval`) and `TauCeti.Probability.Process.MarkovChain`.
- **Information theory & scalar bounds**: `PaperLib.InformationTheory.Entropy.Shannon` (`InformationTheory.discreteKLDiv`), `TauCeti.InformationTheory.KullbackLeibler.{Finite,Pinsker}`, and `TauCeti.Analysis.SpecialFunctions.Exp.QuadraticBound`.
- **Probability & trajectories**: `Mathlib.Probability.Kernel.IonescuTulcea.Traj`, `Mathlib.Probability.Kernel.Composition.MeasureCompProd`, `Mathlib.MeasureTheory.Constructions.Pi`, and `Mathlib.MeasureTheory.Integral.Bochner.Basic`.

## Section-to-Module Inventory

| Source Section / Appendix | Content | Lean Module (`Papers.arxiv_2110_12929.*`) |
| --- | --- | --- |
| Sec. 2 ($w_{ij}^t = w_{ji}^t$), Sec. 4, App. A–B (``, ``) | `IsPeriodicNetwork`, backward products $\Phi(t,s)$, deterministic Kronecker consensus recurrence, `Fin 3` witness | [`Consensus.lean`](Papers/arxiv_2110_12929/Consensus.lean) |
| Sec. 2–3, Sec. 4 (``, ``, ``, ``) | Multi-agent MDP, factorized policies, dual LP optimality, differential bias bound, KL projection onto `occupancySet τ`, saddle point | [`Formulation.lean`](Papers/arxiv_2110_12929/Formulation.lean) |
| Sec. 4.1, App. H–I (``, ``, ``) | Wang Lemma A.7 performance-difference identity, occupancy-to-policy duality gap, burn-in Markov McDiarmid policy evaluation | [`PolicyEval.lean`](Papers/arxiv_2110_12929/PolicyEval.lean) |
| Sec. 2–3 (``, ``–``) | RMAPD iterates, invariants ($0 < \mu_i^t$, $\mu_i^t \in \mathcal{U}$, $v_i^t \in \mathcal{V}$), Ionescu–Tulcea measure `rmapdLaw`, conditional expectations | [`Algorithm.lean`](Papers/arxiv_2110_12929/Algorithm.lean) |
| App. A, C–E (``–``) | Pathwise KL decrement (`Lemma 4`), conditional dual gradient identity (`Lemma 5`), conditional second-moment bound (`Lemma 6`) | [`StepLemmas.lean`](Papers/arxiv_2110_12929/StepLemmas.lean) |
| App. B (``, ``, ``) | Conditional increment bounds and unconditional expected `PiLp 2` and `L¹` consensus error bounds (`Lemma 3(i)–(ii)`) | [`ConsensusError.lean`](Papers/arxiv_2110_12929/ConsensusError.lean) |
| Sec. 4, App. A, F (``, ``) | Direct first-moment $L^2$ consensus bound, repaired value decrement (`Lemma 7`), one-step Lyapunov descent (`Lemma 1`) | [`Convergence.lean`](Papers/arxiv_2110_12929/Convergence.lean) |
| Sec. 4, App. G–H (``, ``) | Consensus cross-term integration, expected duality-gap decay rate (`Theorem 1`), Markov single-run PAC guarantee (`Lemma 2`) | [`Rates.lean`](Papers/arxiv_2110_12929/Rates.lean) |
| Sec. 1 Table 1, Sec. 4.2, App. I (``, ``) | M-RMAPD two-stage product measure `mrmapdLaw`, high-probability union bound, explicit total sample complexity (`Theorem 2`) | [`SampleComplexity.lean`](Papers/arxiv_2110_12929/SampleComplexity.lean) |
| All assumptions & Theorems 1–2 | Non-degenerate 3-agent, 2-state, binary-action MDP with heterogeneous rewards and periodic network instantiating main theorems | [`Witness.lean`](Papers/arxiv_2110_12929/Witness.lean) |
| Compiled preprint discrepancies | Lean 4 counterexamples witnessing 8 source discrepancies on genuine intended-domain objects | [`Errata.lean`](Papers/arxiv_2110_12929/Errata.lean) |

## Key Formalized Theorems

- `Papers.arxiv_2110_12929.saddle_point_opt`: global LP optimality and saddle-point decomposition on `occupancySet τ × valueBoundSet tMix`.
- `Papers.arxiv_2110_12929.kl_decrement_deterministic`, `occupancy_decrement`, `mean_square_dual`: RMAPD mirror-ascent contraction and stochastic dual gradient moment identities (`Lemmas 4–6`).
- `Papers.arxiv_2110_12929.integral_norm_vConsensusErr_le`, `integral_norm_muConsensusErr_le`, `integral_mean_l2_rmapdValue_sub_le`: expected primal and dual consensus disagreement bounds (`Lemma 3` and the $1/\eta$-free primal $L^2$ bound).
- `Papers.arxiv_2110_12929.value_decrement`, `kl_divergence_martingale`: repaired value decrement (`Lemma 7`) and one-step Lyapunov descent (`Lemma 1`).
- `Papers.arxiv_2110_12929.duality_gap_rate`, `duality_gap_rate_avgOccupancy`: `Theorem 1` expected time-averaged duality gap convergence at rate $O\!\left(\tilde{t}_{\mathrm{mix}}\sqrt{\sqrt{n}\,\mathcal{E}_0\,|\mathcal{S}|\,|\mathcal{A}|\,D(\Gamma,\rho)/T}\right)$.
- `Papers.arxiv_2110_12929.rmapd_convergence_in_probability`: `Lemma 2` single-run $\varepsilon$-optimality with probability at least $2/3$.
- `Papers.arxiv_2110_12929.mrmapd_pac_guarantee`, `mrmapd_sample_complexity`: `Theorem 2` multi-run $(1-\delta)$-confidence global optimality with explicit finite-sample upper bound.
- `Papers.arxiv_2110_12929.witness_joint_hypotheses`, `witness_mrmapd_sample_complexity_concrete`: concrete 3-agent joint witness confirming non-vacuity of all standing assumptions and main bounds.
