# `arxiv-2109.11692`: Dimension-Free Rates for Natural Policy Gradient in Multi-Agent Reinforcement Learning

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Carlo Alfano and Patrick Rebeschini, *"Dimension-Free Rates for
Natural Policy Gradient in Multi-Agent Reinforcement Learning"* (`arXiv:2109.11692v1`,
`MARL_NPG.tex`).

All definitions, intermediate lemmas, propositions, theorems, and formalization note counterexamples are
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

This document records mathematical discrepancies identified in the compiled LaTeX source
`MARL_NPG.tex` (`arXiv:2109.11692v1`) of Carlo Alfano and Patrick
Rebeschini, *"Dimension-Free Rates for Natural Policy Gradient in Multi-Agent Reinforcement
Learning"*, together with explicit counterexamples and amended theorems formalized under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Proposition 6 (Section 2.2 & Appendix B.2)

- **Source location**: `MARL_NPG.tex`, Proposition 6 (lines 293–296)
  and Appendix B.2 (lines 602–636).
- **Note**:
  1. *Unmodified denominator and local-policy rate*: When $\gamma \rho < 1$ holds alongside
     $\gamma (\rho + \xi) \ge 1$, the stated prefactor expression
     $c' = \frac{\gamma (\rho + \xi) e^\beta}{1 - \gamma (\rho + \xi)}$ has a non-positive
     denominator and can become strictly negative. Moreover, when $\rho = 0$ and the policy depends
     outside $k$, the $t = 0$ reward difference $|V_k^\pi(s) - V_k^\pi(s')|$ can reach $1$ at
     radius $r = 0$, whereas $\gamma \rho$-scaled prefactors evaluate to $0$.
  2. *Nonlocal-policy coupling*: Without assuming local-state policy dependence
     $\pi_k(a_k \mid s) = \pi_k(a_k \mid s_k)$, single-site policy sensitivity couples
     multiplicatively with $\gamma \rho$ rather than yielding an uncoupled contraction factor
     $\gamma \rho$; in particular, the uncoupled bound with rate $\gamma \rho$ fails on a $3$-agent
     path MDP satisfying both `DobrushinDynamicsAssm` and `DobrushinPolicyAssm`.
- **Counterexamples (`Papers/arxiv_2109_11692/ValueDecayNonlocal.lean`)**:
  - `prop6_unrepaired_formula_counterexample`: exhibits a connected $2$-agent MDP (`Fin 2`) with
    $\gamma = 1/2$, $\rho = 1$, $\xi = 2$, $\beta = 0$ satisfying `DobrushinDynamicsAssm`,
    `DobrushinPolicyAssm`, $r_k \in [0, 1]$, and local-state policy dependence where
    $c' = -3 < 0$ and `VExpDecayProp` fails.
  - `prop6_zero_rho_and_nonlocal_counterexamples`: Part 1 exhibits a $2$-agent MDP with $\rho = 0$,
    $\xi = 1$, $\gamma = 1/2$, $\beta = 0$ where $|V_0^\pi(s) - V_0^\pi(s')| = 1 > 0$ at $r = 0$;
    Part 2 exhibits a $3$-agent path MDP ($0 - 1 - 2$) with $\beta = \ln 2$, $\rho = 1/4$,
    $\gamma = 1/2$, $\xi = 2$ and nonlocal policy $\pi_0(a_0 = s_2 \mid s) = 1$ where
    $|Q_0^\pi(s, a) - Q_0^\pi(s', a')| = \frac{1}{7} > \frac{1}{14}$ at $r = 1$.
- **Amended theorems**:
  - For local-state policies $\pi_k(a_k \mid s) = \pi_k(a_k \mid s_k)$ under $\gamma \rho < 1$:
    `qExpDecay_of_dobrushin`, `vExpDecay_of_dobrushin`, and `vExpDecay_of_dobrushin_of_one_le_xi`
    in `Papers/arxiv_2109_11692/ValueDecay.lean`.
  - For general nonlocal policies under single-site Dobrushin policy row-sum sensitivity
    $\sum_{j \in \mathcal{K}} e^{\beta d(i, j)} D_{ij} \le \xi_{\mathrm{row}}$ and
    $\gamma \rho (1 + \xi_{\mathrm{row}}) < 1$:
    `qExpDecay_of_dobrushin_policyRow` and `vExpDecay_of_dobrushin_policyRow` in
    `Papers/arxiv_2109_11692/ValueDecayNonlocal.lean`.

### 2. Unscaled Step Size in Section 3 (Eq. (3), Eq. (4), Eq. (5)) and Section 4 (Theorem 9, Eq. (9))

- **Source location**: `MARL_NPG.tex`, Section 3 (Eq. (3), Eq. (4), Eq. (5), lines 326–362)
  and Section 4 (Algorithm 1 and Theorem 9, Eq. (9), lines 390–423), compared with Appendix E.1
  (Lemma 18, lines 737–776).
- **Note**: Both Eq. (3) (line 327) and Algorithm 1 (line 397) write the
  parameter update with an explicit $(1 - \gamma)^{-1}$ factor,
  $\theta^{(t+1)} = \theta^{(t)} + \frac{\eta}{1 - \gamma} w^{(t)}$ (componentwise on
  $N_k^r$ in Algorithm 1), whereas Section 3 sets $\eta = \sqrt{2 \log |\mathcal{A}| / (\delta W^2 T)}$
  (line 339; and Eq. (5) implicitly takes $\eta = \sqrt{2 \log |\mathcal{A}| / (\delta K W^2 T)}$)
  and Theorem 9 sets $\eta = \sqrt{\frac{2 \log |\mathcal{A}|}{\delta K W^2 T}}$ (line 415) without
  a compensating $(1 - \gamma)$ factor. By contrast, Appendix E.1 (lines 749–750) writes
  $\theta^{(t+1)} - \theta^{(t)} = \eta w^{(t)}$. Substituting the unscaled $\eta$ into
  Eq. (3) or Algorithm 1 scales the effective parameter displacement by
  $(1 - \gamma)^{-1}$, causing the smoothness quadratic term to blow up relative to $(1 - \gamma)^{-1}$
  as $\gamma \to 1$. (Additionally, Eq. (4) at line 342 prints the minor index-range typo
  $\min_{t \le T}$ instead of $\min_{t < T}$ over $t \in \{0, \dots, T - 1\}$, cf. lines 339, 351,
  and 419.)
- **Counterexamples (`Papers/arxiv_2109_11692/ConvergenceErratum.lean`)**:
  - `centralized_npg_unscaled_stepsize_counterexample`: exhibits a connected $1$-agent softmax MDP
    ($K = 1$, $|\mathcal{S}| = 1$, $|\mathcal{A}| = 2$, $d = 1$, $T = 100$, $W = 1$, $\delta = 3$,
    $\kappa = 1$, $\gamma = 1 - \eta / (4\pi) \in (0, 1)$) satisfying every hypothesis of Section 3
    under Eq. (3) with unscaled $\eta = \sqrt{2 \log |\mathcal{A}| / (\delta W^2 T)}$,
    for which the iterates cycle periodically and both Eq. (4) and Eq. (5) fail.
  - `thm9_unscaled_stepsize_counterexample`: exhibits the corresponding connected $1$-agent softmax
    MDP under Algorithm 1 with $\eta = \sqrt{2 \log |\mathcal{A}| / (\delta K W^2 T)}$ where
    Eq. (9) strictly fails (even with $\kappa' = 2$, $\varepsilon_{\mathrm{stat}} = 0$,
    $\varepsilon_{\mathrm{bias}} = 0$, $r = 0$, and zero localization error).
- **Amended theorems**:
  - Section 3 (`Papers/arxiv_2109_11692/CentralizedNPG.lean`): `centralized_npg_time_avg_bound`,
    `centralized_npg_agarwal_bound`, and `centralized_marl_npg_bound` with $(1 - \gamma)$-scaled step
    size $\eta = (1 - \gamma)\sqrt{2 \log |\mathcal{A}| / (\delta W^2 T)}$ (resp.
    $(1 - \gamma)\sqrt{2 \log |\mathcal{A}| / (\delta K W^2 T)}$).
  - Section 4 (`Papers/arxiv_2109_11692/DecentralizedConvergence.lean`):
    `decentralized_npg_convergence`, `expected_decentralized_npg_convergence`,
    `decentralized_npg_convergence_card_globalAction`, and
    `expected_decentralized_npg_convergence_card_globalAction` with $(1 - \gamma)$-scaled step size.

### 3. Algorithm 2 and Proposition 19 (Appendix F)

- **Source location**: `MARL_NPG.tex`, Appendix F (Proposition 19, lines 866–877,
  and Algorithm 2, lines 881–899 vs. Section 4 line 429).
- **Note**:
  1. *Algorithm 2 Phase-2 rollout indexing, termination probability wording, and missing agent
     subscript*: Lines 893 and 896 sum rewards only over $h' > h$ rather than $h' \ge h$, omitting the
     $h' = h$ reward contribution, reducing the Phase-2 expected reward count from $1 / (1 - \gamma)$
     to $\gamma / (1 - \gamma)$ and biasing $\widehat{A}_k$ away from $\widetilde{A}_k^\pi$.
     Furthermore, lines 893 and 896 describe Phase 2 *"with termination probability $\gamma$"* rather
     than continuation probability $\gamma$ (termination probability $1 - \gamma$), which yields total
     expected sample length $\frac{1}{1 - \gamma} + \frac{1}{\gamma}$ rather than the
     $2 / (1 - \gamma)$ expected length claimed at line 429. They also omit the agent subscript $k$
     on $r(s_k(h'), a_k(h'))$ (which should read $r_k(s_k(h'), a_k(h'))$).
  2. *Proposition 19 pointwise gradient bound vs. second-moment bound*: Lines 874–876 cite an SPGD
     guarantee under a deterministic pointwise norm bound $\|v_t\| \le \rho$ and claim the sampled
     gradient is bounded by $8 B (B W + \frac{1}{1 - \gamma})$. Because the geometric-horizon rollout
     in Algorithm 2 has unbounded support $\mathbb{N}$, $\|v_t\|$ is not uniformly bounded pointwise;
     rather, the SPGD step satisfies the second-moment bound $\mathbb{E}[\|v_t\|^2] \le \rho^2$.
- **Counterexamples (`Papers/arxiv_2109_11692/Alg2UnbiasedMoment.lean`)**:
  - `alg2_literal_wording_erratum_counterexample`: constructs a genuine finite $1$-agent MDP with
    $\gamma = 1/4$ and $r_k \in [0, 1]$ proving both that (i) summing Phase 2 over $h' > h$ gives
    Phase-2 expected reward count $\gamma / (1 - \gamma) < 1 / (1 - \gamma)$ and biased estimate
    $0 \neq -1 = \widetilde{A}_0^\pi$, and (ii) literal *"termination probability $\gamma$"* in
    Phase 2 gives total expected episode length $\frac{1}{1 - \gamma} + \frac{1}{\gamma} \neq
    \frac{2}{1 - \gamma}$.
  - `prop19_pointwise_norm_counterexample`: exhibits a finite MDP ($B = 1$, $W = 1$, $\gamma = 1/2$)
    and a sample $z$ in the support of `localizedAlg2SamplerPMF` with rollout length $6$ where
    $\|v_k(w, z)\| = 28 > 24 = 8 B (B W + \frac{1}{1 - \gamma})$.
- **Amended theorems**:
  - `SamplerStatisticalError.lean`, `Alg2Rollout.lean`, and `Alg2UnbiasedMoment.lean`:
    `tsum_geom_episode_length`, `sampler_total_expected_length`, `tsum_geom_rollout_eq_localQ`,
    `tsum_geom_rollout_eq_localValue`, `alg2_expected_episode_length`,
    `tsum_phase2AdvantageEst_eq_localizedAdvantage`, `tsum_alg2StochGrad_eq_gradient_localizedLoss`,
    and `tsum_alg2StochGrad_norm_sq_le` prove exact unbiasedness, the second-moment bound
    $\mathbb{E}[\|v_k\|^2] \le \rho^2$, and expected length $2 / (1 - \gamma)$ under
    continuation probability $\gamma$ and $h' \ge h$ accumulation.
  - `ProjectedGradientStat.lean`: `spgd_convergence_closedBall` and `spgd_localizedLoss_stat_bound`
    prove the Proposition 19 excess-loss guarantee rigorously from the second-moment bound.

### 4. Proposition 20 (Appendix G)

- **Source location**: `MARL_NPG.tex`, Appendix G (Proposition 20, line 931 vs. proof lines 942–981).
- **Note**: Line 931 states the outside-neighborhood gradient bound as
  $\|\nabla_{(\theta_k)_{N^r_{-k}}} \pi_\theta(a_k \mid s)\|_2 \le \omega_r$ on the probability
  itself rather than on its logarithm. The proof in Appendix G decomposes the log-probability score
  gradient $\nabla_{(\theta_k)_{N^r_{-k}}} \log \pi_{\theta_k}(a_k \mid s)$. When an optimal
  action has small initial probability (so $\|\nabla \pi_\theta\|_2 = \pi_\theta \|\nabla \log
  \pi_\theta\|_2 \le \omega_r$ while $\|\nabla \log \pi_\theta\|_2$ remains of order $1$), the
  bound in Proposition 20 fails.
- **Counterexample (`Papers/arxiv_2109_11692/BiasAnalysis.lean`)**:
  - `prop20_missing_log_counterexample`: exhibits a $2$-agent softmax MDP at $r = 0$, $\gamma = 0$,
    $W = B = \kappa' = 1$, $\omega_r = e^{-10}$, $\varepsilon_{\mathrm{bias}} = 0$ satisfying all
    assumptions with $\|\nabla_{(\theta_k)_{N^r_{-k}}} \pi_\theta(a_k \mid s)\|_2 \le e^{-10}$
    while violating the Proposition 20 inequality.
- **Amended theorems (`Papers/arxiv_2109_11692/BiasAnalysis.lean`)**:
  - `localized_bias_le_full_bias`, `localized_bias_le_full_bias_of_localPolicy`, and
    `localized_bias_le_full_bias_of_hierarchicalSoftmax`, assuming the log-probability tail gradient
    bound $\|\nabla_{(\theta_k)_{N^r_{-k}}} \log \pi_{\theta_k}(a_k \mid s)\|_2 \le \omega_r$.

### Additional Clarifications

- **Appendix A**: Without assuming $\alpha_{r'} \le 1$, the general
  total-variation perturbation bound carries $\exp(2C \sum_{r'=r+1}^{r_{\max}} \alpha_{r'})$,
  which specializes to $e^{2C(r_{\max} - r)}$ when $\alpha_{r'} \le 1$
  (`hierarchicalSoftmax_probTvDist_le_of_alpha_le_one` in `SoftmaxPolicy.lean`).
- **Lemma 15 (Appendix C, line 647)**: The step
  $V_k^\star(s) = \max_{a \in \mathcal{A}} Q_k^\star(s, a)$ holds unconditionally for each
  agent's Bellman-optimal value and Q-functions (`optLocalValue_expDecay_of_optLocalQ_expDecay`)
  and for policies locally greedy with respect to $Q_k^{\pi^\star}$
  (`vExpDecay_of_qExpDecay_of_localGreedy` in `OptimalPolicyLocality.lean`).
- **Appendix D (lines 696, 707–728)**:
  1. Line 696 writes $\delta$-smoothness of $\pi_{\theta_k}(a_k \mid s_k)$ rather than
     $\log \pi_{\theta_k}(a_k \mid s_k)$ (cf. Sections 3–4, lines 330 and 404).
  2. Line 707 writes $\nabla_{\theta_k} L(w)$ for the $k$-th parameter block of
     $-\frac{1}{2}\nabla_w L(w)$ (`gradient_centralizedLoss_ofLp_eq` in `IndependentAgentsLoss.lean`),
     and lines 708–709 retain the network reward scaling $\frac{1}{K}$ inside the decoupled block
     gradient while line 720 drops $\frac{1}{K}$ inside $L_k$ (`singleAgentNPGLossGrad` vs.
     `singleAgentLoss` in `independentAgents_loss_grad_eq`).
  3. Lines 726–727 step from $\mathbb{E}[\min_{t<T} \frac{1}{K}\sum_k (V_k^{\pi^\star}(\rho) -
     V_k^{(t)}(\rho))]$ to $\mathbb{E}[\min_{t<T} \max_k (V_k^{\pi^\star}(\rho) - V_k^{(t)}(\rho))]$
     directly above the per-agent Agarwal et al. bound (line 714), where the minimum over $t < T$ sits
     inside agent $k$'s $\max_k$. Routing through each agent's time-averaged regret bound
     (`singleAgent_npg_time_avg_bound` → `independentAgents_npg_convergence` in
     `IndependentAgentsConvergence.lean`) establishes the exact $K$-independent convergence rate
     rigorously over arbitrary global initial distributions `ρ`.

## Source & Attribution

- **Title**: *Dimension-Free Rates for Natural Policy Gradient in Multi-Agent Reinforcement Learning*
- **Author(s)**: Carlo Alfano, Patrick Rebeschini
- **Copyright**: Copyright © 2021 Carlo Alfano, Patrick Rebeschini (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.11692 (`arXiv:2109.11692v1`, arXiv `cs.LG`, 2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/; legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: AI-generated Lean 4 formalization and
  documentation (`README.md`) adapted from the preprint `arXiv:2109.11692v1`.
- **Non-Endorsement Notice**: No endorsement by or affiliation with the original authors is implied.

## Architecture & Module Map

The umbrella module `Papers.arxiv_2109_11692` (`Papers/arxiv_2109_11692.lean`) re-exports 22
modules inside `namespace Papers.arxiv_2109_11692`:

| Module | Contents | Source Section / Appendix |
| --- | --- | --- |
| `Defs.lean` | Network neighborhoods, factored MDP, softmax policy, value/Q/advantage, visitation, Assumptions 1–3, localized loss, Alg. 1 NPG step, Assm. 16 | Sec. 2, 2.1, 2.2, 3, 4; App. C, G |
| `SoftmaxPolicy.lean` | Softmax TV sensitivity, hierarchical softmax TV decay, `DobrushinPolicyAssm`, `LocalPolicyAssm`, tail log-gradient bound | App. A, App. G remark |
| `IndependentAgents.lean` | `IsIndependentAgents`, `prodPMF`/PMF marginalization, value/Q/advantage/expected-value decoupling, Fisher score zero-expectation identities | Sec. 3.1 (Remark 8), App. D |
| `IndependentAgentsLoss.lean` | `globalNPGBlockLossGrad`, `gradient_centralizedLoss_ofLp_eq`, NPG block loss-gradient decoupling, `K := Unit` MDP specializations | App. D |
| `IndependentAgentsConvergence.lean` | Single-agent NPG reduction bounds (`singleAgent_npg_time_avg_bound`, `singleAgent_npg_agarwal_bound`), $K$-independent global convergence over arbitrary `ρ` | Sec. 3.1 (Remark 8), App. D |
| `KernelDecay.lean` | Lemmas 11, 12, 14, 13 (`abs_expectation_prodPMF_sub_le`, `probTvDist_mdpTrans_splice_le_exp`, `sum_exp_mul_nStepSiteSens_le_pow`, `probTvDist_nStepMarginal_ball_le`) | App. B.1 |
| `OptimalPolicyLocality.lean` | Lemma 15 (`optVExpDecay_of_qExpDecay`, `optLocalValue_expDecay_of_optLocalQ_expDecay`, `vExpDecay_of_qExpDecay_of_localGreedy`) and Prop. 17 (`optimal_action_local_of_minInfluence`, `optLocalQ_optimal_action_local_of_minInfluence`) | App. C |
| `ValueDecay.lean` | Range bounds (`localValue_nonneg_and_le`, `localQ_nonneg_and_le`) and Prop. 6 for local-state policies (`qExpDecay_of_dobrushin`, `vExpDecay_of_dobrushin`) | Sec. 2.2 (Prop. 6), App. B.2 |
| `ValueDecayNonlocal.lean` | Nonlocal row-sum Prop. 6 extension (`qExpDecay_of_dobrushin_policyRow`, `vExpDecay_of_dobrushin_policyRow`) and Prop. 6 formalization note counterexamples | Sec. 2.2, App. B.2 |
| `RegretLemma.lean` | Performance difference, KL telescoping, separable $\ell^2$ $\delta$-smoothness, App. E.1 Lemma 18 (`npg_regret_lemma`, `npg_regret_lemma_card_globalAction`) | Sec. 3, 4; App. E.1 (Lemma 18) |
| `SharedMDPBounds.lean` | Double-sum visitation normalization, Cauchy–Schwarz / Jensen `tsum` bounds, expectation regret envelope, uniform MDP bounds | Sec. 3, 4; App. E.2 |
| `CentralizedNPG.lean` | Centralized NPG bounds (`centralized_npg_time_avg_bound`, `centralized_npg_agarwal_bound`, `centralized_marl_npg_bound`) with $(1 - \gamma)$-scaled step size | Sec. 3 (Eq. (4), Eq. (5)) |
| `SamplerStatisticalError.lean` | Geometric-horizon visitation equivalence, $2 / (1 - \gamma)$ episode length and second moments | Sec. 4; App. F (Alg. 2) |
| `Alg2Rollout.lean` | Phase-2 rollout trajectory `PMF` (continuation prob. $\gamma$), unbiasedness for `localQ`/`localValue`, `Alg2Sample`, `localizedAlg2SamplerPMF` | App. F (Alg. 2) |
| `Alg2UnbiasedMoment.lean` | Phase-2 advantage/gradient estimators ($h' \ge h$), `gradient_localizedLoss_eq`, unbiasedness, second-moment bound, Alg. 2 & Prop. 19 formalization note counterexamples | App. F (Alg. 2, Prop. 19) |
| `ProjectedGradientStat.lean` | Hilbert-space SPGD on `Metric.closedBall 0 W` (`Optimization.metricProj`), coordinate-support preservation, `spgd_convergence_closedBall`, Prop. 19 (`spgd_localizedLoss_stat_bound`) | App. F (Prop. 19) |
| `ErrorDecomposition.lean` | Truncated score locality along Alg. 1 iterates and App. E.2 three-term decomposition (`npgErrTerm_eq_three_terms`, Terms 1–3) | Sec. 4; App. E.2 |
| `DecentralizedConvergence.lean` | Amended Theorem 9 (`decentralized_npg_convergence`, `decentralized_npg_convergence_card_globalAction`, expectation forms) | Sec. 4 (Theorem 9, Eq. (9)) |
| `ConvergenceErratum.lean` | Counterexamples refuting Section 3 (Eq. (4) / Eq. (5)) and Theorem 9 (Eq. (9)) under unscaled step sizes | Sec. 3, 4, App. E.1 |
| `BiasAnalysis.lean` | Repaired Prop. 20 (`localized_bias_le_full_bias`, `localized_bias_le_full_bias_of_localPolicy`, `localized_bias_le_full_bias_of_hierarchicalSoftmax`) and missing-log counterexample | App. G (Prop. 20) |
| `CoupledMDPModel.lean` | Explicit coupled $2$-agent softmax MDP construction and verified Dobrushin, coupling, locality, smoothness, and Prop. 20 gradient properties | Full paper sanity check |
| `CoupledMDPWitness.lean` | Joint non-vacuity theorem (`coupled_mdp_joint_nonvacuity`) firing Prop. 6, Prop. 17, Thm. 9 (deterministic & SPGD expectation), and Prop. 20 | Full paper sanity check |

## Formalization Scope

Every compiled assumption, definition, algorithm, lemma, proposition, and theorem in
`arXiv:2109.11692v1` is formalized and proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero additional axioms or `sorry`s. No external
numerical plot data or empirical experiments exist in the source paper. Four mathematical
discrepancies in `arXiv:2109.11692v1`—Proposition 6, the unscaled step size in Section 3
(Eq. (3), Eq. (4), Eq. (5)) and Section 4 (Theorem 9, Eq. (9)), Algorithm 2 and Proposition 19
(Appendix F), and Proposition 20 missing $\log$—together with additional clarifications in
Appendix A, Appendix C (Lemma 15), and Appendix D, are refuted with explicit counterexamples and
proved in amended form; see `## Formalization Notes`.
