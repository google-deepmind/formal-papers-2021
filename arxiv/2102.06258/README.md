# Formalization of *Using Echo State Networks to Approximate Value Functions for Control* (`arXiv:2102.06258v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, algorithms, and theorems of
Allen G. Hart, Kevin R. Olding, A. M. G. Cox, Olga Isupova, and J. H. P. Dawes,
*Using Echo State Networks to Approximate Value Functions for Control*
([`arXiv:2102.06258v2`](https://arxiv.org/abs/2102.06258)), inside
`namespace Papers.arxiv_2102_06258`.

## Scope

- **Formalized mathematical content**: Covers all mathematical definitions, procedures/algorithms,
  analytic control derivations, and theorems in compiled `main.tex`
  (Sections 2–5), including Theorems 2.6, 3.3, 3.4, 3.5, 3.6, Lemma 3.7, Procedure 1,
  Algorithms 1–3, the Bee World Euler–Lagrange ODE derivation (Section 4), and the continuous- and
  discrete-time market making LQR solutions, $\epsilon \to 0^+$ limit, and invariant Gaussian
  measures (Section 5).
- **Repaired source discrepancies**: Five mathematical discrepancies in `arXiv:2102.06258v2`
  (Theorem 3.6 sample-TD conditional-variance bias, Definition 2.1 delayed vs. causal indexing,
  Theorem 3.5 all-Borel and missing-hypothesis CLT wording, the missing $\alpha$ factor in
  Section 5.1's continuous-time Riccati rate $h$, and $\pi^* = -p y$ vs. $\pi^* = -k^* y$ in
  Section 5.2) are documented under [`## Formalization Notes`](#formalization-notes) below,
  accompanied by compiling counterexamples on genuine domain objects in
  [`Counterexamples.lean`](Papers/arxiv_2102_06258/Counterexamples.lean) and
  [`CLTCounterexamples.lean`](Papers/arxiv_2102_06258/CLTCounterexamples.lean) and sharp repaired theorems across the
  modules.
- **Non-theorem empirical content**: Numerical simulations, training curves, and scatter/histogram
  plots in Figures 1–6 and Section 5.4 are empirical experiments rather than mathematical theorems;
  their underlying mathematical algorithms, regularized normal equations, ODEs, and analytic
  benchmarks are formalized in full.

## Module Map

| Module | Source section (`main.tex`) | Contents |
| :--- | :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2102_06258/Defs.lean) | Sections 2–3 (`L339-506`) | CTI filters/functionals and bijection (`ctiFilterEquivCausalFunctional`), `ReservoirSystem`, `ESNParams`, `HasCausalESP` / `HasDelayedESP` (Definition 2.3, Echo State Property, with `hasCausalESP_iff_hasDelayedESP`), admissibility, Procedure 1 matrices and `procWeightMeasure`, `pastSigmaAlgebra`, `IsStationaryProcess`, `IsErgodicProcess`. |
| [`ProcESN.lean`](Papers/arxiv_2102_06258/ProcESN.lean) | Section 2 (`L396-473`) | Procedure 1 delay-shift identities, closed-form states (`procHalfState`, `procFullState`), causal and delayed ESP (`procESN_hasCausalESP`, `esnFunctional_procESN_eq`), linear readout representations, and past-sequence factorization of causal functionals. |
| [`RandomESNApprox.lean`](Papers/arxiv_2102_06258/RandomESNApprox.lean) | Section 2 (`L478-489`) | Theorem 2.6 (`general_ESN_approximation_theorem`, Gonon–Grigoryeva–Ortega 2020) with explicit open high-probability event and measurable bounded readout selection. |
| [`ErgodicTikhonov.lean`](Papers/arxiv_2102_06258/ErgodicTikhonov.lean) | Section 3 (`L496-516`) | Theorem 3.3 (`ergodic_theorem_process`), Cesàro-mixing equivalence (`isErgodicProcess_iff_cesaro_mixing`), uniform Tikhonov least-squares convergence (`ae_tendsto_popLoss_empTikhonovMinimizer_uniform`), and Fubini–Tikhonov bridge (`fubini_tikhonov_bridge`). |
| [`OfflineTraining.lean`](Papers/arxiv_2102_06258/OfflineTraining.lean) | Section 3 (`L520-798`) | Bellman operator `bellmanOperator`, `valueFunctional` fixed point, Pythagorean TD–Bellman decomposition (`td_loss_eq_bellman_residual_add_condVar`), Theorem 3.4 (`generalised_training_theorem`), and repaired/generalized Theorem 3.6 (`offline_q_learning_deterministic`, `offline_q_learning_td_loss_optimal`, `offline_q_learning_bellman_residual`). |
| [`DependentCLTHelpers.lean`](Papers/arxiv_2102_06258/DependentCLTHelpers.lean) | Section 3 (`L608-618`) | Internal bridging lemmas connecting `IsStationaryProcess` on `(ℝ^d)^ℤ` to `PaperLib`'s multivariate `m`-dependent and Billingsley `α`-mixing Central Limit Theorems. |
| [`OnlineLearning.lean`](Papers/arxiv_2102_06258/OnlineLearning.lean) | Section 3 (`L608-618, 806-938`) | Lemma 3.7 (`online_ode_exp_conv`, `esn_online_ode_exp_conv`, sharpened `online_ode_exp_conv_strong` for all `0 ≤ τ < 1`), projected Bellman fixed point, explicit Euler contraction (`contractingWith_onlineEulerStep`), Algorithm 1 (`onlineAlgorithmRun`), and repaired Theorem 3.5 in i.i.d. `L²` (`stationary_iid_multivariate_clt`), `m`-dependent `L²` (`stationary_mDependent_multivariate_clt`), and `α`-mixing `L¹²` (`alphaMixingCovMatrix`, `posSemidef_alphaMixingCovMatrix`, `stationary_alphaMixing_multivariate_clt`) regimes. |
| [`BeeWorld.lean`](Papers/arxiv_2102_06258/BeeWorld.lean) | Section 4 (`L940-1127`) | Nectar density `beeNectar`, Tikhonov TD normal equations (`bee_lsq_unique_minimizer`), Algorithm 2 (`beeOneStepAlgorithm_spec`), barrier penalty `beePenalty`, and exact Euler–Lagrange / 3D ODE equivalence (`bee_eulerLagrange_iff_ode`, `hasDerivAt_beeODEField_iff_eulerLagrange`). |
| [`MarketMaking.lean`](Papers/arxiv_2102_06258/MarketMaking.lean) | Section 5 (`L1129-1328`) | Continuous-time HJB and Ornstein–Uhlenbeck invariance (`mmCont_hjb_eq_iff`, `mmCont_invariant_ornsteinUhlenbeckKernel`), discrete-time Bellman optimality (`mmDisc_bellman_eq_iff`), `ε → 0⁺` convergence (`tendsto_mmDiscValue_nhdsWithin_zero`), transition operator and invariant Gaussian density (`mmDisc_transitionOp_stationaryDensity`), Tikhonov TD solver, and Algorithm 3 (`mmOneStepAlgorithm_spec`). |
| [`Counterexamples.lean`](Papers/arxiv_2102_06258/Counterexamples.lean) | `Formalization Notes` | Intended-domain benchmark processes (`rademacherSeqMeasure`, `alternatingSeqMeasure`) and compiling counterexamples for all five entries in `## Formalization Notes`. |
| [`CLTCounterexamples.lean`](Papers/arxiv_2102_06258/CLTCounterexamples.lean) | `Formalization Notes` (§3) | Convergence-in-distribution (`TendstoInDistribution`) counterexamples to Theorem 3.5: compactly supported stationary ergodic Liouville circle rotation without mixing, and stationary ergodic i.i.d. integrable heavy-tailed process with infinite variance. |
| [`NonVacuity.lean`](Papers/arxiv_2102_06258/NonVacuity.lean) | Sections 2–5 | Joint intended-domain non-vacuity witnesses inhabiting all main theorems across Sections 2–5, including the non-i.i.d. stationary ergodic `MA(1)` Rademacher process `ma1SeqMeasure` (`nonvacuity_stationary_mDependent_clt`, `nonvacuity_stationary_alphaMixing_clt`). |

## Formalization Notes

During formalization of `arXiv:2102.06258v2` (`main.tex`), five
mathematical discrepancies were identified in compiled statements. Each entry below cites the
exact location in `main.tex`, records the compiling counterexample(s) proved under standard Lean
axioms in `Counterexamples.lean` and `CLTCounterexamples.lean`, and lists the repaired theorems
proved in the corresponding modules.

### 1. Theorem 3.6 (`main.tex:696-798`): Conditional-Variance Bias of Sample Temporal-Difference Regression

- **Compiled statement (`main.tex:701-708, 770-772, 793-794`)**:
  Theorem 3.6 asserts that for any admissible stationary ergodic process $\boldsymbol{Z}$ with
  invariant measure $\mu$, reward functional $\mathcal{R} \in L^2(\mu)$, and discount factor
  $\gamma \in [0, 1)$, minimizing the empirical regularized temporal-difference (TD) least-squares
  objective along a single trajectory yields an ESN readout $W^*_\ell$ whose population Bellman
  residual
  $$\mathbb{E}_\mu\!\left[\left\lVert H_{W^*_\ell}(\boldsymbol{Z}) - \Phi H_{W^*_\ell}(\boldsymbol{Z}) \right\rVert^2 \mid \boldsymbol{A}, \boldsymbol{C}, \boldsymbol{\zeta}\right]$$
  is strictly less than $\epsilon$ with probability at least $1 - \delta$. In the proof
  (`main.tex:770-772` and `main.tex:793-794`), the population Bellman residual is equated with the
  population sample-TD error
  $\mathbb{E}_\mu[(H_W(\boldsymbol{Z}) - \gamma H_W(T\boldsymbol{Z}) - \mathcal{R}(\boldsymbol{Z}))^2]$.
  (Additionally, the displayed objective at `main.tex:703` and `main.tex:763-764` prints
  $\mathcal{R}(z)$ in place of $\mathcal{R}(T^{-k} z)$, whereas the proof at `main.tex:739, 757, 782-789`
  uses the shifted reward $\mathcal{R}(T^{-k} z)$.)
- **Mathematical observation**:
  Because $\Phi H = \mathcal{R} + \gamma \mathbb{E}_\mu[H \circ T \mid \mathcal{F}_0]$ projects
  $H \circ T$ onto $L^2(\mathcal{F}_0, \mu)$, the Pythagorean identity
  (`Papers.arxiv_2102_06258.td_loss_eq_bellman_residual_add_condVar`,
  `Papers.arxiv_2102_06258.integral_td_error_sq_eq_bellman_add_condVar` in
  `OfflineTraining.lean`) yields
  $$\mathbb{E}_\mu\!\left[(H(\boldsymbol{Z}) - \gamma H(T\boldsymbol{Z}) - \mathcal{R}(\boldsymbol{Z}))^2\right] = \mathbb{E}_\mu\!\left[(H(\boldsymbol{Z}) - (\Phi H)(\boldsymbol{Z}))^2\right] + \gamma^2 \mathbb{E}_\mu\!\left[\left(H(T\boldsymbol{Z}) - \mathbb{E}_\mu[H(T\boldsymbol{Z}) \mid \mathcal{F}_0]\right)^2\right].$$
  For non-deterministic processes with $\gamma > 0$, minimizing the sample-TD objective penalizes
  the conditional variance of $H(T\boldsymbol{Z})$ given $\mathcal{F}_0$, creating a uniform bias
  away from the value functional $V$ (the classical residual-gradient / double-sampling bias).
- **Counterexamples (`Counterexamples.lean`)**:
  On the i.i.d. Rademacher process $\boldsymbol{Z}_k \in \{-1, 1\}$ (`rademacherSeqMeasure`,
  which is compactly supported, admissible, stationary, and ergodic) with reward
  $\mathcal{R}(z) = z_0$ and $\gamma = 1/2$, the true value functional is $V(z) = z_0$.
  - `Papers.arxiv_2102_06258.counterexample_td_bellman_identity_fails`: for every $(N, T_0)$
    and every random weight draw $(a, \zeta)$, there is a readout $W$ realizing $H_W(z) = z_0$
    whose true Bellman residual is $0$, while its population sample-TD objective is $1/4 \neq 0$.
  - `Papers.arxiv_2102_06258.counterexample_offline_q_learning_td_bias`: for every $(N, T_0)$,
    every weight draw $(a, \zeta)$, and every population minimizer $W^*$ of the sample-TD
    objective, the sample-TD loss is at most $1/5 < 1/4$ (achieved at $(4/5) z_0$), forcing both
    $\|H_{W^*} - V\|_{L^2(\mu)}^2 \ge \left(\frac{1/2 - \sqrt{1/5}}{3/2}\right)^2 > 0$ and a
    strictly positive Bellman residual
    $\|H_{W^*} - \Phi H_{W^*}\|_{L^2(\mu)}^2 \ge \left(\frac{1/2 - \sqrt{1/5}}{3}\right)^2 > 0$.
- **Repaired theorems (`OfflineTraining.lean`)**:
  1. `Papers.arxiv_2102_06258.offline_q_learning_deterministic` and
     `Papers.arxiv_2102_06258.offline_q_learning_deterministic_joint`: under the hypothesis
     $\gamma = 0 \lor \mathrm{IsDeterministicProcess}(\mu)$ (meaning $L^2(\mathcal{F}_0, \mu)$ is
     invariant under the forward shift $T$, so the conditional-variance term vanishes), the
     conclusion of Theorem 3.6 holds verbatim (and at $\gamma = 0$ directly yields Theorem 3.4,
     `Papers.arxiv_2102_06258.generalised_training_theorem`, for all stochastic processes).
  2. `Papers.arxiv_2102_06258.offline_q_learning_td_loss_optimal`: for all compactly supported
     stationary ergodic processes and all $\gamma \in [0, 1)$, the empirical Tikhonov TD minimizer
     converges to within $\epsilon$ of the global infimum
     $\inf_{H \in L^2(\mathcal{F}_0, \mu)} \|H - \gamma (H \circ T) - \mathcal{R}\|_{L^2(\mu)}^2$.
  3. `Papers.arxiv_2102_06258.offline_q_learning_bellman_residual`: replacing the unconditioned
     future state $H(Tz)$ in the feature vector by its conditional expectation
     $\mathbb{E}_\mu[H(T\boldsymbol{Z}) \mid \mathcal{F}_0]$ (`bellmanFeature`) recovers
     arbitrarily small Bellman residual for all compactly supported stationary ergodic processes
     and all $\gamma \in [0, 1)$.

### 2. Definition 2.1 (`main.tex:351`) vs. Procedure 1 and Theorems 2.6, 3.4, 3.6: Reservoir Indexing Convention

- **Compiled statement (`main.tex:351, 368-371, 401, 478-489, 964`)**:
  Definition 2.1 writes the state update as $x_{k+1} = F(x_k, z_k)$, and `main.tex:371` defines
  the reservoir functional by $H(z) = x_0$. Simultaneously, Procedure 1 (`main.tex:401`) indexes
  the input window as $(\boldsymbol{Z}_{-T_0}, \ldots, \boldsymbol{Z}_0)$, Theorem 2.6
  (`main.tex:478-489`, citing Gonon–Grigoryeva–Ortega 2020) asserts $L^2(\mu)$ approximation of
  arbitrary causal time-invariant functionals $\mathcal{R}$ depending on $(z_j)_{j \le 0}$, and
  Section 4 (`main.tex:964`) sets $\mathcal{R}(z) = r_0$ (a coordinate at time $0$).
- **Mathematical observation**:
  Under the delayed indexing $x_{k+1} = F(x_k, z_k)$, the state $x_0 = F(x_{-1}, z_{-1})$ is
  strictly causal: it depends only on $(z_j)_{j < 0}$ and cannot depend on $z_0$. Consequently,
  when $z_0$ is independent of the strict past $(z_j)_{j < 0}$, no ESN readout under delayed
  indexing can approximate $\mathcal{R}(z) = z_0$.
- **Counterexample (`Counterexamples.lean`)**:
  - `Papers.arxiv_2102_06258.counterexample_delayed_indexing_approx`: on `rademacherSeqMeasure`
    with causal target $\mathcal{R}(z) = z_0$, for every $(N, T_0)$, every weight draw $(a, \zeta)$,
    and every linear readout $W$, the delayed-indexing ESN functional (`HasDelayedESP`) incurs
    squared $L^2$ error at least $1$:
    $\int (W^\top x_0^{\mathrm{delayed}}(z) - z_0)^2 \, d\mu(z) \ge 1$.
- **Repaired formulation (`Defs.lean`, `ProcESN.lean`, `RandomESNApprox.lean`)**:
  Using the causal indexing $x_k = F(x_{k-1}, z_k)$ (`HasCausalESP`) of Gonon–Grigoryeva–Ortega
  (2020), `x_0` depends on $(z_j)_{j \le 0}$, Procedure 1's shift register recovers the window
  $(z_0, z_{-1}, \ldots, z_{-T_0})$ (`esnFunctional_procESN_eq`), and Theorems 2.6, 3.4, and 3.6
  hold as stated. Both `HasCausalESP` and `HasDelayedESP` are defined in `Defs.lean` and proved
  equivalent (`Papers.arxiv_2102_06258.hasCausalESP_iff_hasDelayedESP`).

### 3. Theorem 3.5 (Central Limit Theorem, `main.tex:608-618`): Convergence over All Borel Sets and Missing Mixing / Finite-Variance Hypotheses

- **Compiled statement (`main.tex:608-618`)**:
  Theorem 3.5 states that for any stationary ergodic process $(\boldsymbol{Z}_k)_{k \in \mathbb{Z}}$,
  there exists a covariance matrix $\Sigma$ such that for every $i \in \mathbb{Z}$ and every Borel
  set $A$,
  $$\lim_{\ell \to \infty} \mathbb{P}\!\left(\frac{1}{\sqrt{\ell}} \sum_{k=0}^{\ell - 1} (\boldsymbol{Z}_{i+k} - \mathbb{E}_\mu[\boldsymbol{Z}_i]) \in A\right) = \mathbb{P}\!\left(\mathcal{N}(0, \Sigma) \in A\right)$$
  (with $\in A$ omitted in the displayed left-hand side at `main.tex:611`).
- **Mathematical observation**:
  First, convergence in distribution does not imply convergence of probabilities on arbitrary
  Borel sets $A$ (only on continuity sets whose boundary has zero limit measure, or equivalently
  on bounded continuous test functions). Even for an i.i.d. bounded stationary ergodic process,
  the all-Borel statement fails for every Gaussian limit $\mathcal{N}(0, v)$. Second, even for
  weak convergence (`TendstoInDistribution`), stationarity and ergodicity alone do not suffice
  for a Central Limit Theorem: without independence/mixing, bounded stationary ergodic processes
  need not converge in distribution; and without finite second moment (`MemLp 2`), even
  stationary ergodic i.i.d. integrable processes need not converge in distribution.
- **Counterexamples (`Counterexamples.lean`, `CLTCounterexamples.lean`)**:
  - `Papers.arxiv_2102_06258.counterexample_clt_all_borel_sets`: proves on
    `rademacherSeqMeasure` that no variance $v \in \mathbb{R}_{\ge 0}$ satisfies probability
    convergence to $\mathcal{N}(0, v)$ across all Borel sets $A \subseteq \mathbb{R}$.
  - `Papers.arxiv_2102_06258.counterexample_clt_ergodic_bounded_not_tendstoInDistribution` and
    `Papers.arxiv_2102_06258.counterexample_clt_ergodic_bounded_not_gaussian`: construct a
    compactly supported, admissible, stationary, ergodic, square-integrable process (an irrational
    Liouville rotation on $\mathbb{R}/\mathbb{Z}$ observed via the centered $\pm 1/2$ step
    function) whose $1/\sqrt{\ell}$-normalized partial sums fail to converge in distribution to
    any probability measure.
  - `Papers.arxiv_2102_06258.counterexample_clt_iid_infinite_variance_not_tendstoInDistribution`
    and `Papers.arxiv_2102_06258.counterexample_clt_iid_infinite_variance_not_gaussian`:
    construct a two-sided stationary ergodic i.i.d. integrable mean-zero heavy-tailed process
    outside $L^2$ whose $1/\sqrt{\ell}$-normalized partial sums escape to infinity with
    probability at least $1/4$ along $\ell = 8^m$ and fail to converge in distribution to any
    probability measure.
- **Repaired theorems (`OnlineLearning.lean`, `NonVacuity.lean`)**:
  1. `Papers.arxiv_2102_06258.stationary_iid_multivariate_clt` and
     `Papers.arxiv_2102_06258.exists_covMatrix_stationary_iid_multivariate_clt`: establish
     convergence in distribution (`TendstoInDistribution`) of the centered $1/\sqrt{\ell}$-normalized
     partial sums to a centered multivariate Gaussian $\mathcal{N}(0, \Sigma)$ for all stationary
     i.i.d. square-integrable processes on $(\mathbb{R}^d)^\mathbb{Z}$.
  2. `Papers.arxiv_2102_06258.stationary_mDependent_multivariate_clt` and
     `Papers.arxiv_2102_06258.exists_covMatrix_stationary_mDependent_multivariate_clt`: generalize
     Theorem 3.5 to all stationary $m$-dependent square-integrable processes on $(\mathbb{R}^d)^\mathbb{Z}$
     with truncated long-run covariance matrix $S_{a,b} = \sum_{r=-m}^m \mathrm{Cov}_\mu(Z_{r,a}, Z_{0,b})$.
  3. `Papers.arxiv_2102_06258.alphaMixingCovMatrix`,
     `Papers.arxiv_2102_06258.posSemidef_alphaMixingCovMatrix`,
     `Papers.arxiv_2102_06258.stationary_alphaMixing_multivariate_clt`, and
     `Papers.arxiv_2102_06258.exists_covMatrix_stationary_alphaMixing_multivariate_clt`: establish
     the full stationary strongly mixing ($\alpha$-mixing) multivariate CLT under $L^{12}(\mu)$
     marginals and polynomial mixing rate $\alpha(n) = O(n^{-5})$.
  4. `Papers.arxiv_2102_06258.ma1SeqMeasure`, `Papers.arxiv_2102_06258.nonvacuity_stationary_mDependent_clt`,
     and `Papers.arxiv_2102_06258.nonvacuity_stationary_alphaMixing_clt` (`NonVacuity.lean`):
     inhabit both dependent regimes on a non-i.i.d. (`1`-dependent, not `0`-dependent,
     compactly supported, stationary ergodic) `MA(1)` Rademacher process with nonzero asymptotic
     covariance $S = !![4]$.

### 4. Section 5.1 (`main.tex:1159`): Missing Factor $\alpha$ in the Continuous-Time Riccati Rate $h$

- **Compiled statement (`main.tex:1156-1160`)**:
  For the continuous-time linear-quadratic market making problem with running profit
  $r - \alpha \pi_t^2 - \beta Y_t^2$ and discount rate $\delta > 0$, the optimal value function
  and linear control are stated as
  $v(y) = -\alpha h y^2 + (r - \alpha h \sigma^2)/\delta$ and $\pi^*(y) = -h y$ with
  $$h := \frac{-\alpha \delta + \sqrt{\alpha^2 \delta^2 + 4 \beta}}{2 \alpha}.$$
- **Mathematical observation**:
  Substituting $v(y) = -\alpha h y^2 + C$ and $\pi^*(y) = -h y$ into the Hamilton–Jacobi–Bellman
  equation $\delta v(y) = \max_\pi \{r - \alpha \pi^2 - \beta y^2 + \pi v'(y) + \frac{1}{2}\sigma^2 v''(y)\}$
  yields the Riccati equation $\alpha h^2 + \alpha \delta h - \beta = 0$, whose unique positive
  root is
  $$h = \frac{-\alpha \delta + \sqrt{\alpha^2 \delta^2 + 4 \alpha \beta}}{2 \alpha}.$$
  The factor $\alpha$ inside $4 \alpha \beta$ is omitted in `main.tex:1159` (the two expressions
  coincide only when $\alpha = 1$).
- **Counterexample (`Counterexamples.lean`)**:
  - `Papers.arxiv_2102_06258.counterexample_mmContRate_source_formula`: at
    $\alpha = 2, \beta = 1, \delta = 1, \sigma = 1, r = 0, y = 1$, the printed expression gives
    $2 h_{\mathrm{src}}^2 + 2 h_{\mathrm{src}} - 1 = -1/2 \neq 0$ and fails the HJB equation.
- **Repaired theorems (`MarketMaking.lean`)**:
  `mmContRate` includes the factor $4 \alpha \beta$ and is proved to be the unique positive Riccati
  root (`mmContRate_riccati`, `mmContRate_unique_pos`), verifying the HJB optimality characterization
  (`mmCont_hjb_le`, `mmCont_hjb_eq_iff`) and Ornstein–Uhlenbeck invariance
  (`mmCont_invariant_ornsteinUhlenbeckKernel`).

### 5. Section 5.2 (`main.tex:1182-1183, 1194-1201`): Discrete-Time Optimal Control Gain $\pi^* = -k^* y$ vs. $\pi^* = -p y$

- **Compiled statement (`main.tex:1181-1201`)**:
  For the unit-timestep ($\epsilon = 1$) discrete-time market making problem with discount factor
  $\gamma = e^{-\delta} \in (0, 1)$, the value function is stated as
  $v(y) = -\alpha p y^2 + (r - \gamma \alpha p \sigma^2)/(1 - \gamma)$ with
  $$p := \frac{\alpha(\gamma - 1) + \gamma \beta + \sqrt{(\alpha(\gamma - 1) + \gamma \beta)^2 + 4 \alpha \beta \gamma}}{2 \gamma \alpha},$$
  followed by $\pi^* = -p y$ (`main.tex:1182`), transition kernel mean $(1 - p) x$ (printed as
  $1 - p x$ at `main.tex:1194`), and stationary distribution $\mathcal{N}(0, \sigma^2 / (p(2 - p)))$
  (`main.tex:1199-1201`).
- **Mathematical observation**:
  While the value-function coefficient $A = \alpha p$ is exact, maximizing
  $-\alpha \pi^2 - \gamma A (y + \pi)^2$ in the discrete Bellman equation gives the optimal
  feedback control $\pi^*(y) = -k^* y$ with gain
  $$k^* = \frac{\gamma p}{1 + \gamma p} = p - \frac{\beta}{\alpha} \in (0, 1),$$
  rather than $p$ itself (which exceeds $1$ whenever $\beta/\alpha \ge 1$ and exceeds $2$ when
  $\beta/\alpha$ is large, making $p(2 - p) < 0$). Notably, at the simulation parameters
  $\alpha = \beta = \sigma = 1$, $\gamma = e^{-1}$ used in Sections 5.3–5.4, the repaired gain
  gives $k^* = p - 1 \approx 0.3282$ and stationary variance
  $\sigma^2 / (k^*(2 - k^*)) \approx 1.8223$ (standard deviation $\approx 1.350$), matching the
  numerical values $\mathcal{N}(0, 1.82)$ (`main.tex:1308`) and $1.35$ (`main.tex:1332`) reported
  in the paper, whereas $\sigma^2 / (p(2 - p)) \approx 1.121$.
- **Counterexample (`Counterexamples.lean`)**:
  - `Papers.arxiv_2102_06258.counterexample_mmDiscControl_source_formula`: at
    $\alpha = 1, \beta = 1, \gamma = 1/2, \sigma = 1, r = 0, \epsilon = 1, y = 1$, proves
    $p = \sqrt{2} \neq k^* = \sqrt{2} - 1$ and shows that $\pi_{\mathrm{src}} = -p y$ achieves a
    strictly lower discrete Bellman value than $\pi^* = -k^* y$.
- **Repaired theorems (`MarketMaking.lean`)**:
  `mmDiscQuad`, `mmDiscGain`, `mmDiscValue`, and `mmDiscControl` formalize the exact solution for
  every timestep $\epsilon > 0$, verify discrete Bellman optimality (`mmDisc_bellman_le`,
  `mmDisc_bellman_eq_iff`), prove the $\epsilon \to 0^+$ limit to the continuous-time solution
  (`tendsto_mmDiscQuad_nhdsWithin_zero`, `tendsto_mmDiscGain_nhdsWithin_zero`,
  `tendsto_mmDiscValue_nhdsWithin_zero`), establish the unit-timestep identity
  $k_1 = p - \beta / \alpha \in (0, 1)$ (`mmDiscGain_one_eq_sub`, `mmDiscGain_one_mem_Ioo`), and
  prove exact measure and pointwise density invariance of $\mathcal{N}(0, \sigma^2 / (k^*(2 - k^*)))$
  (`mmDisc_gaussian_map_add_invariant`, `mmDisc_transitionOp_stationaryDensity`).

## Verification

Build and verify the formalization from the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2102_06258.OnlineLearning Papers.arxiv_2102_06258.NonVacuity
lake exe axioms --module Papers.arxiv_2102_06258.OnlineLearning
```

## Source & Attribution

- **Title**: *Using Echo State Networks to Approximate Value Functions for Control*
- **Author(s)**: Allen G. Hart, Kevin R. Olding, A. M. G. Cox, Olga Isupova, J. H. P. Dawes
- **Copyright**: Copyright © 2021 Allen G. Hart, Kevin R. Olding, A. M. G. Cox, Olga Isupova, J. H. P. Dawes (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2102.06258 (`arXiv:2102.06258v2`); arXiv math.DS (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
