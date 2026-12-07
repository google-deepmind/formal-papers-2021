# A Lyapunov Theory for Finite-Sample Guarantees of Asynchronous Q-Learning and TD-Learning Variants (`arXiv:2102.01567v4`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the finite-sample convergence theory for Markovian stochastic approximation and asynchronous value-based reinforcement learning algorithms developed in Zaiwei Chen, Siva Theja Maguluri, Sanjay Shakkottai, and Karthikeyan Shanmugam (2021; updated 2023-09-04, `arXiv:2102.01567v4`).

## Formalization Notes

All entries below apply to `Paper.tex` (`arXiv:2102.01567v4`). Each item identifies a statement discrepancy in the source text, provides a compiling Lean counterexample on genuine intended-domain objects, and notes the corresponding amended formulation proved under standard Lean axioms.

---

### 1. Empty Mixing Window When $t_k = 0$ and Step-Size Threshold Window (Appendix A: Condition A.1, Theorem A.1, Lemma A.6, Theorem A.3)

#### Note
- In Condition A.1, Lemma A.6, and Theorem A.1 (Appendix A), the mixing-window step-size sum is written as $\alpha_{k-t_k,k-1} := \sum_{j=k-t_k}^{k-1} \alpha_j$. When $t_k = 0$ (which holds whenever $t_\delta(\mathcal{M}) = 0$, e.g., on an i.i.d. chain where $P$ has identical rows and $\alpha_k \ge \|P^0 - \mu\|_{\mathrm{TV}}$), the summation range $[k, k - 1]$ is empty and $\alpha_{k-t_k,k-1} = 0$. Consequently, Condition A.1 holds vacuously for large step sizes such as $\alpha_k \equiv 1/2$, while the proof of Lemma A.6 (Appendix A.2.4) silently absorbs the discretization term $\alpha_k^2$ from Lemma A.5 into $\alpha_k \alpha_{k-t_k,k-1}$ using $\alpha_k \le \alpha_{k-t_k,k-1}$, which fails when $t_k = 0$.
- In Theorem A.3(2)(b)–(c), the hypothesis requires choosing $\bar{h}$ so that the *initial* window $\alpha_{0,K-1}$ satisfies the upper bound, whereas the proof (Appendix A.3, Lemma A.7 and the diminishing-step recursion) instead uses the post-burn-in condition $\alpha_{k-t_k,k-1} \le \min(\varphi_2/(\varphi_3 A^2), 1/(4A))$ and $\alpha_{k-t_k} \le 2\alpha_k$ for $k \ge t_k$.

#### Compiling Counterexample
- [`sa_erratum_empty_window_counterexample`](Papers/arxiv_2102_01567/Counterexamples.lean) constructs the 2-state uniform Markov chain `saEx1Mat ≡ 1/2` (`saEx1Stat ≡ 1/2`), contractive operator `saEx1F(x, b) = (1/2)x ± 1` on `EuclideanSpace ℝ (Fin 1)`, zero additive noise (satisfying Assumption 2.4 with $A_2 = B_2 = 1 > 0$), and constant step size $\alpha_k \equiv 1/2$. Here `t_k = 0`, `K = 0`, and `IsLiteralStepSeq` holds, while both the $k = 0$ Moreau recursion bound (Lemma A.6) and the $k = 1$ MSE bound (Theorem A.1) are strictly violated.

#### Amended Formulation
- `IsAdmissibleStepSeq` ([`MarkovianSA/Defs.lean`](Papers/arxiv_2102_01567/MarkovianSA/Defs.lean)), `sa_main_bound_admissible` ([`MarkovianSA/Drift.lean`](Papers/arxiv_2102_01567/MarkovianSA/Drift.lean)), and `sa_bound_*_admissible` ([`MarkovianSA/StepSizes.lean`](Papers/arxiv_2102_01567/MarkovianSA/StepSizes.lean)) replace the window width $t_k$ in the step-size bound and variance sum by $\max(t_k, 1)$ starting from $\max(K, 1)$. `sa_main_bound_literal` recovers the literal $\alpha_{k-t_k,k-1}$ bound whenever `[Nontrivial Y]`, $0 < \alpha_k$, and $\alpha_0 < 1/2$ (guaranteeing $1 \le t_k$).
- `exists_polyStep_lag_threshold`, `sa_convergence_linearStep`, and `sa_convergence_polyStep` ([`MarkovianSA/StepSizes.lean`](Papers/arxiv_2102_01567/MarkovianSA/StepSizes.lean)) establish the post-burn-in window and $\alpha_{k-t_k} \le 2\alpha_k$ conditions for large $h$.

---

### 2. Q-Learning Polynomial Step-Size Variance Term (Appendix B.2)

#### Note
- In part (2) of the diminishing-step $Q$-learning theorem in Appendix B.2, for $\alpha_k = \alpha / (k + h)^\xi$ with $\xi \in (0, 1)$, the variance term is written as $c_{Q,2}' \frac{\log(|\mathcal{S}||\mathcal{A}|)}{(1-\beta_1)^2} \frac{t_k(\mathcal{M}_Y)}{k+h}$, omitting both the factor $\alpha$ in the numerator and the exponent $\xi$ on $(k + h)$ in the denominator that appear in Theorem 2.1(2)(c) and Theorem A.3(2)(c).

#### Compiling Counterexample
- [`qEx2_polyStep_counterexample`](Papers/arxiv_2102_01567/Counterexamples.lean) constructs the ergodic 2-state, 1-action uniform MDP `(qEx2P ≡ 1/2, qEx2Pi ≡ 1, qEx2R(true, 0) = 1, qEx2R(false, 0) = 0)` with $\gamma = 1/2$, $\xi = 1/4$, $\alpha_0 = 1$, and $Q_0 = 0$. For every $h > 0$ and $K_1' \in \mathbb{R}$, there exists $k \ge K_1'$ where $\mathbb{E}[\|Q_k - Q^*\|_\infty^2]$ strictly exceeds the literal Appendix B.2 right-hand side.

#### Amended Formulation
- `qLearning_polyStep_bound` ([`RL/QLearning.lean`](Papers/arxiv_2102_01567/RL/QLearning.lean)) states the exact variance term $\frac{\alpha}{(k+h)^\xi}$, matching Theorem A.3(2)(c).

---

### 3. V-Trace Zero-Vector Norm Bound and Diminishing-Step Constants (Section 3.2, Corollary 3.4, and Appendix C)

#### Note
- In Appendix C.1 (`Paper.tex` line 1388), the derivation obtains $|[F(\mathbf{0}, y)](s)| \le \bar{\rho}\,\eta(\gamma,\bar{c})$, then writes $\|F(\mathbf{0}, y)\|_\infty \le \eta(\gamma, \bar{c})$, omitting the factor $\bar{\rho}$ (whereas Proposition 3.2(1)(b), `Paper.tex` line 431, states $\bar{\rho}\,\eta(\gamma,\bar{c})$).
- In the diminishing-step V-trace theorem (Appendix C.2), the definition of $c_{V,1}'$ omits an opening parenthesis after `3` (`3\|V_0 - V_{\pi_{\bar{\rho}}}\|_\infty + \|V_0\|_\infty + 1)^2`), and the proof cites Theorem 2.1(2)(c) where linear step sizes (Theorem 2.1(2)(b)(iii)) are used. In the discussion following Corollary 3.4, the $D_{\min}^{-3}$ factor equals $1$ under the stated condition $\bar{\rho} = 1/\min_{s,a}\pi_b(a\mid s)$.

#### Compiling Counterexample
- [`vTrace_erratum_zero_norm_bound`](Papers/arxiv_2102_01567/Counterexamples.lean) constructs the ergodic 2-state, 2-action MDP `(exKernel, exTargetPi, vtExBehavPi)` with $R \equiv 1$, $\gamma = 1/2$, $\bar{c} = 1$, $\bar{\rho} = 2$, $n = 1$, where `vTraceEta (1/2) 1 1 = 1 < 2 = linftySeminorm Bool (vTraceOp R (1/2) exTargetPi vtExBehavPi 1 2 1 0 y)`.

#### Amended Formulation
- `norm_vTraceOp_zero_le` ([`RL/VTrace/Operators.lean`](Papers/arxiv_2102_01567/RL/VTrace/Operators.lean)) proves $\|F(\mathbf{0}, y)\|_\infty \le \bar{\rho}\,\eta(\gamma,\bar{c})$, `vTraceMinD_eq_one_of_le` ([`RL/VTrace.lean`](Papers/arxiv_2102_01567/RL/VTrace.lean)) establishes $D_{\min} = 1$, and `vTrace_linearStep_bound` proves the linear diminishing-step bound with $3(\|V_0 - V_{\pi_{\bar{\rho}}}\|_\infty + \|V_0\|_\infty + 1)^2$.

---

### 4. $n$-Step TD Constants $\hat{c}_1$, State-Space Scaling $|\mathcal{S}|$, and $n_{\mathrm{optimal}}$ (Section 1.1, Theorem 3.5, Corollary 3.6, and Appendix D)

#### Discrepancies
1. **Constant $\hat{c}_1$**: In Theorem 3.5 and the diminishing-step $n$-step TD theorem in Appendix D.2, the proof identifies $A = 4$ and $B = 1/(1-\gamma)$ (or $A = 3$ using Proposition 3.3(1)(a) with $A_1 = 2, A_2 = 0$), so $B/A = \frac{1}{4(1-\gamma)}$ (or $\frac{1}{3(1-\gamma)}$), whereas the statement replaces $B/A$ by the constant $4$, which is smaller than $B/A$ for $\gamma > 11/12$ (and for $\gamma > 15/16$ even with $A = 4$). Additionally, the Appendix D.2 proof writes exponent $k - (\alpha(t_\alpha(\mathcal{M}_S) + n))$ in place of $k - (t_\alpha(\mathcal{M}_S) + n)$.
2. **State-space scaling**: In Corollary 3.6 (`Paper.tex` lines 562–569), using $\hat{c}_2 = 228(4(1-\gamma)\|V_\pi\|_2 + 1)^2$ and $\|V_\pi\|_2 \le |\mathcal{S}|^{1/2}/(1-\gamma)$ squares $\|V_\pi\|_2$ inside $\hat{c}_2$, giving $\hat{c}_2 = \mathcal{O}(|\mathcal{S}|)$ rather than $\tilde{\mathcal{O}}(|\mathcal{S}|^{1/2})$ (which correspondingly weakens the worst-case dependence on $\mathcal{K}_{\min}$ from $\mathcal{K}_{\min}^{-2.5}$ to $\mathcal{K}_{\min}^{-3}$ in the comparison with V-trace).
3. **Optimal $n$ formula**: Section 1.1 and the discussion after Corollary 3.6 write $n_{\mathrm{optimal}} \sim \min(1, \lfloor 1/\log(1/\gamma)\rceil)$ instead of $\max(1, \lfloor 1/\log(1/\gamma)\rceil)$, which gives $0$ for small $\gamma$ (e.g., $\gamma = 1/10$) and returns $1$ for large $\gamma$ (e.g., $\gamma = 9/10$, where $n = 2$ yields strictly smaller $n/(1-\gamma^n)^2$).

#### Compiling Counterexamples
- [`nStepTD_erratum_c1_counterexample`](Papers/arxiv_2102_01567/Counterexamples.lean): on the ergodic 2-state MDP `(tdExP, tdExPi, tdExR)` at $\gamma = 31/32$ and $V_0 = 0$, both $(\|V_0 - V_\pi\|_2 + \|V_0\|_2 + 4)^2$ and $(\|V_0 - V_\pi\|_2 + \|V_0\|_2 + \frac{1}{4(1-\gamma)})^2$ are strictly smaller than `nStepTDConstC1 γ V₀ Vπ`.
- [`nStepTD_erratum_c2_linear_card`](Papers/arxiv_2102_01567/Counterexamples.lean): on the uniform $d$-state MDP ($1 \le d$) with $R \equiv 1$ and $\gamma = 1/2$, $3648\,d < \mathrm{nStepTDConstC2}\,(1/2)\,V_\pi$.
- [`nStepTD_erratum_optimal_n_formula`](Papers/arxiv_2102_01567/Counterexamples.lean): verifies $\min(1, \lfloor 1/\log(10)\rceil) = 0$, $\min(1, \lfloor 1/\log(10/9)\rceil) = 1$, and $2/(1-(9/10)^2)^2 < 1/(1-9/10)^2$.

#### Amended Formulations
- `nStepTDConstC1`, `nStepTD_constStep_bound`, `nStepTD_linearStep_bound`, `nStepTD_sampleComplexity`, `n_optimal_eq_one_of_le_exp_neg_one`, and `n_two_lt_one_of_gt_sqrt_two_sub_one` ([`RL/NStepTD.lean`](Papers/arxiv_2102_01567/RL/NStepTD.lean)), with `nStepTDConstC1_le_four_of_le` specializing to constant $4$ for $\gamma \le 11/12$.

---

### 5. $\mathrm{TD}(\lambda)$ Cross-Term Factor and Lemma E.2(2) Lag / Expectation (Theorem 3.7 and Appendix E.2)

#### Discrepancies
1. **Term `(6)` factor ($2\alpha$ vs. $2\alpha^2$)**: In the Appendix E.2 Lyapunov decomposition and its truncation-error lemma (part (3)), expanding $\|(V_k - V_\pi) + \alpha(F_k^\tau - V_k) + \alpha(F_k - F_k^\tau)\|_2^2$ gives cross-term $2\alpha^2 (F_k^\tau - V_k)^\top (F_k - F_k^\tau)$ rather than $2\alpha (F_k^\tau - V_k)^\top (F_k - F_k^\tau)$. Bounding the resulting $\alpha^2(\gamma\lambda)^{\tau+1} \le \alpha^3$ by $\alpha^2$ (and $\alpha^4 \le \alpha^2$ in part (1)) requires $\alpha \le 1$.
2. **Lemma E.2(2) expectation and lag**: Lemma E.2(2) in Appendix E.2 omits $\mathbb{E}[\cdot]$ around $\|V_k - V_\pi\|_2^2$ on the right-hand side and writes lag $t_\alpha(\mathcal{M}_S) + \tau$ for $k \ge 2\tau + t_\alpha(\mathcal{M}_S)$, whereas the variance numerator in Theorem 3.7 is $t_\alpha(\mathcal{M}_S) + \tau + 1$ for $k \ge t_\alpha(\mathcal{M}_S) + 2\tau + 1$.

#### Compiling Counterexamples
- [`tdLambda_erratum_term6_counterexample`](Papers/arxiv_2102_01567/Counterexamples.lean): on `(tdExP, tdExPi, tdExR)` ($\gamma = 1/2$, $\lambda = 1/20000$, $\alpha = 1/10000$, $\tau = 0$, $t_\alpha = 1$, $k = 2$), along the positive-probability trajectory event $S_0 = S_1 = S_2 = S_3 = \mathrm{false}$, $2\alpha^2\langle F_{\mathrm{trunc}} - V_k, F_{\mathrm{full}} - F_{\mathrm{trunc}}\rangle < 2\alpha\langle F_{\mathrm{trunc}} - V_k, F_{\mathrm{full}} - F_{\mathrm{trunc}}\rangle$ and the literal $2\alpha$ identity fails.
- [`tdLambda_erratum_lag_counterexample`](Papers/arxiv_2102_01567/Counterexamples/TDLambdaLag.lean): on the 2-state ergodic MDP `(lagP, lagPi, lagR)` ($\gamma = 1/2$, $\lambda = 10^{-100}$, $\alpha = 1/40000$, $V_0 \equiv 10^5$, $\tau = 0$, $t_\alpha = 1$, $k = 2^{21}$), every Theorem 3.7 hypothesis holds and $\mathbb{E}[\circled{2}] \ge 19000\,\alpha^2$, while on the positive-probability alternating cylinder event $E$, the literal un-expected lag-$(t_\alpha + \tau)$ right-hand side is strictly less than $2100\,\alpha^2 < \mathbb{E}[\circled{2}]$.

#### Amended Formulations
- `tdLambda_lyapunov_decomp`, `tdLambda_drift_term6_le`, `integral_tdLambda_drift_term2_le`, and `tdLambda_finite_sample_bound` ([`RL/TDLambda.lean`](Papers/arxiv_2102_01567/RL/TDLambda.lean)).

## Source & Attribution

- **Title**: *A Lyapunov Theory for Finite-Sample Guarantees of Asynchronous Q-Learning and TD-Learning Variants*
- **Author(s)**: Zaiwei Chen, Siva Theja Maguluri, Sanjay Shakkottai, Karthikeyan Shanmugam
- **Copyright**: Copyright © 2021 Zaiwei Chen, Siva Theja Maguluri, Sanjay Shakkottai, Karthikeyan Shanmugam (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2102.01567 (`arXiv:2102.01567v4`, submitted 2021-02-02, updated 2023-09-04); arXiv cs.LG (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the accompanying [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, propositions, theorems, corollaries, joint non-vacuity witnesses, and source-discrepancy counterexamples are formalized completely with zero `sorry`s **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms or external axiomatic pillars. All declarations live strictly inside `namespace Papers.arxiv_2102_01567`.

Where statements in `arXiv:2102.01567v4` implicitly use standard positivity/size preconditions (such as $2 \le d$ or $2 \le |\mathcal{S}|$ where $\log d > 0$ appears, $1 \le n$ in multi-step algorithms, or $0 \le \alpha$ and $\alpha_0 < 1/2$), those conditions are made explicit in the Lean signatures. Statement discrepancies between `Paper.tex` (`arXiv:2102.01567v4`) and the mathematically sound formulations proved here are documented with compiling counterexamples in [Formalization Notes](#formalization-notes). Additionally, `RL/QLearning.lean` retains an auxiliary section (`HighProbabilityComparison`) formalizing the concentration-to-expectation comparison from `arXiv:2102.01567v1` Appendix B.4, which was removed in `v4`.

## Canonical Upstream Carriers Used

Rather than duplicating standard mathematical foundations, all statements are formulated directly on canonical shared types from `Mathlib`, `TauCeti`, and `PaperLib`:

- **Iterate spaces & norms**: `EuclideanSpace ℝ ι`, `PiLp`, `Seminorm ℝ (EuclideanSpace ℝ ι)` (`Mathlib.Analysis.InnerProductSpace.PiL2`, `Mathlib.Analysis.Normed.Lp.PiLp`, `Mathlib.Analysis.Normed.Module.Seminorm.Norm`), and `gradient` (`TauCeti.Analysis.Calculus.Gradient`).
- **Finite Markov chains & geometric mixing**: `ProbabilityTheory.IsStochasticMatrix`, `ProbabilityTheory.IsStationaryMeasure`, `ProbabilityTheory.IsProbDist`, `ProbabilityTheory.tvDistVec`, `Matrix.IsIrreducible`, `Matrix.IsAperiodic`, `Matrix.IsPrimitive`, `Matrix.maxTvDist`, `Matrix.mixingTime` (`PaperLib.Probability.MarkovChain.FiniteMixing`), and `Matrix.IsUnichain` (`PaperLib.Probability.MarkovChain.Unichain`).
- **Filtered Markov trajectories & martingale-difference noise**: `TauCeti.Probability.IsMarkovChain`, `TauCeti.Probability.markovChainLaw` (`TauCeti.Probability.MarkovChain.Filtered.Basic`, `TauCeti.Probability.Process.MarkovChain`), and `MeasureTheory.IsMartingaleDifference` (`PaperLib.Probability.StochasticApproximation.MartingaleDifference`).
- **Finite MDPs & Bellman operators**: `ProbabilityTheory.IsMDPTransitionKernel`, `ProbabilityTheory.mdpPolicyTransitionMatrix`, `ProbabilityTheory.mdpPolicyCost`, `ProbabilityTheory.mdpPolicyBellmanOp`, `ProbabilityTheory.mdpPolicyValue`, `ProbabilityTheory.mdpBellmanQOp`, `ProbabilityTheory.mdpOptimalQValue`, and `ProbabilityTheory.mdpOptimalValue` (`PaperLib.Probability.Control.BellmanDuality`).
- **Matrix norm interpolation**: Schur/Hölder $\ell_p$ bounds from `PaperLib.Analysis.Matrix.OperatorNormSchur`.

## Module Inventory

- [`Papers/arxiv_2102_01567.lean`](Papers/arxiv_2102_01567/Umbrella.lean) — Umbrella module re-exporting the entire `Papers.arxiv_2102_01567` formalization.
- [`MoreauEnvelope.lean`](Papers/arxiv_2102_01567/MoreauEnvelope.lean) — Dual seminorms, norm-smoothness (`IsSmoothWrtNorm`), Baillon–Haddad gradient Lipschitzness (`dualSeminorm_gradient_sub_le`), generalized Moreau envelope `moreauEnvelope` (Proposition A.1), negative drift (Lemma A.1), $(p-1)$-smoothness of $\frac{1}{2}\|\cdot\|_p^2$, and the $\ell_2$/$\ell_\infty$ Lyapunov constants (Lemma 2.1).
- [`MarkovianSA/Defs.lean`](Papers/arxiv_2102_01567/MarkovianSA/Defs.lean) — Markovian SA recursion `saIterate` (Section 2.1), expected operator `expectedOp`, Lipschitz/contraction/noise assumptions (`IsUniformlyLipschitzBounded`, `IsExpectedContraction`, `saFixedPoint`, `HasGeometricTVMixing`, `IsAffineBoundedMartingaleDiff`), logarithmic mixing-time bound (`mixingTime_le_max_log`), burn-in `saBurnIn`, and step-size conditions `IsAdmissibleStepSeq` / `IsLiteralStepSeq`.
- [`MarkovianSA/Drift.lean`](Papers/arxiv_2102_01567/MarkovianSA/Drift.lean) — Finite-window iterate difference bounds (Lemma A.2, Corollary A.2), Markovian/discretization error bounds (Lemma A.3, Lemma A.4, Lemma A.5), martingale-difference vanishing, one-step Moreau recursion (Lemma A.6), and general finite-sample bounds `sa_main_bound_admissible` / `sa_main_bound_literal` (Theorem A.1).
- [`MarkovianSA/StepSizes.lean`](Papers/arxiv_2102_01567/MarkovianSA/StepSizes.lean) — Product and sum estimates for constant, linear, and polynomial step sizes (Lemma A.7, Lemma A.8), step-size specialization bounds (Theorem A.3, Theorem 2.1), and the general sample-complexity theorem (`exists_sampleComplexity`, Appendix B.3).
- [`RL/MDP.lean`](Papers/arxiv_2102_01567/RL/MDP.lean) — Reward Bellman $Q$-operator `bellmanRewardQOp` and optimal $Q$-value `optimalRewardQValue`, greedy optimal policy equivalence, primitive stochastic matrix geometric TV mixing, canonical MDP trajectory space `IsMDPTrajectory` (`exists_canonical_mdpTrajectory`), sliding-window Markov chains (`StepWindow`, `TraceWindow`), and non-negative matrix $\ell_p$ bounds (Appendix D.1).
- [`RL/QLearning/Operators.lean`](Papers/arxiv_2102_01567/RL/QLearning/Operators.lean) — Asynchronous Q-learning recursion `qLearningIterate`, Markovian SA equivalence `qLearningIterate_eq_saIterate`, ergodicity `IsQLearningErgodic`, geometric mixing of the 1-step window chain, and $\ell_\infty$ contraction of $\bar{F}$ (Proposition 3.1).
- [`RL/QLearning.lean`](Papers/arxiv_2102_01567/RL/QLearning.lean) — Constant-step finite-sample Q-learning bounds (Theorem 3.1 and single-pair fallback), linear/polynomial diminishing-step bounds (Appendix B.2), explicit sample complexity (Corollary 3.2), and an auxiliary concentration-to-expectation comparison (`HighProbabilityComparison`, retained from `arXiv:2102.01567v1` Appendix B.4, which was removed in `v4`).
- [`RL/VTrace/Operators.lean`](Papers/arxiv_2102_01567/RL/VTrace/Operators.lean) — Off-policy V-trace truncated importance weights (`vTraceC`, `vTraceRho`), discount factor `vTraceEta`, V-trace recursion `vTraceIterate`, Markovian SA reformulation, coverage/ergodicity `IsVTraceErgodic`, and $\ell_\infty$ contraction to $V_{\pi_{\bar{\rho}}}$ (Proposition 3.2).
- [`RL/VTrace.lean`](Papers/arxiv_2102_01567/RL/VTrace.lean) — Constant-step V-trace MSE bound (Theorem 3.3 plus single-state fallback), unbiased sample complexity when $\bar{\rho} \ge \max_{s,a}\pi(a\mid s)/\pi_b(a\mid s)$ (Corollary 3.4), and linear diminishing-step bound (Appendix C.2).
- [`RL/NStepTD.lean`](Papers/arxiv_2102_01567/RL/NStepTD.lean) — On-policy $n$-step TD recursion `nStepTDIterate`, uniform $\ell_p$ contraction (Proposition 3.3), constant-step and linear diminishing-step MSE bounds (Theorem 3.5 and Appendix D.2), sample complexity (`nStepTD_sampleComplexity`, Corollary 3.6), and bootstrapping optimality regimes (`n_optimal_eq_one_of_le_exp_neg_one`, `n_two_lt_one_of_gt_sqrt_two_sub_one`).
- [`RL/TDLambda/Operators.lean`](Papers/arxiv_2102_01567/RL/TDLambda/Operators.lean) — On-policy $\mathrm{TD}(\lambda)$ eligibility trace `eligibilityTrace`, full and truncated operators (`tdLambdaFullOp`, `tdLambdaTruncOp`), geometric truncation error (Lemma 3.1), logarithmic truncation horizon `tdLambdaTruncLevel`, and $\ell_p$ contraction (Proposition 3.4).
- [`RL/TDLambda.lean`](Papers/arxiv_2102_01567/RL/TDLambda.lean) — Six-term Euclidean Lyapunov expansion `tdLambda_lyapunov_decomp` (Appendix E.2), window drift bounds, error-term estimates (Lemma E.2 and Appendix E.2 truncation-error lemma), and constant-step $\mathrm{TD}(\lambda)$ MSE bound `tdLambda_finite_sample_bound` (Theorem 3.7).
- [`Counterexamples.lean`](Papers/arxiv_2102_01567/Counterexamples.lean) — Joint intended-domain non-vacuity witness `joint_intended_domain_nonvacuity` (simultaneously satisfying the Markovian SA, Q-learning, V-trace, $n$-step TD, and $\mathrm{TD}(\lambda)$ finite-sample bounds on a non-degenerate 2-state, 2-action MDP) plus compiling counterexamples for `## Formalization Notes` items 1–4 and 5(a).
- [`Counterexamples/TDLambdaLagMatrix.lean`](Papers/arxiv_2102_01567/Counterexamples/TDLambdaLagMatrix.lean) — Exact natural-number matrix-power kernel certificate and quadratic-form lower bound `lag_margin_mExact` supporting the `TD(0)` / `TD(λ)` counterexample.
- [`Counterexamples/TDLambdaLag.lean`](Papers/arxiv_2102_01567/Counterexamples/TDLambdaLag.lean) — Compiling counterexample `tdLambda_erratum_lag_counterexample` for `## Formalization Notes` item 5(b).
