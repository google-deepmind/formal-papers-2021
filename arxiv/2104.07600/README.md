# The Effect of Population Flow on Epidemic Spread: Analysis and Control

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Brooks Butler, Ciyuan Zhang, Ian Walter, Nishant Nair, Raphael Stern, and Philip E. Paré**, *"The Effect of Population Flow on Epidemic Spread: Analysis and Control"* (`arXiv:2104.07600v1`).

## Formalization Notes

The notes below record statement and proof discrepancies encountered while formalizing **Brooks Butler, Ciyuan Zhang, Ian Walter, Nishant Nair, Raphael Stern, and Philip E. Paré**, *"The Effect of Population Flow on Epidemic Spread: Analysis and Control"* (`arXiv:2104.07600v1`, `arXiv2021.tex`). Every substantive item below is paired with a compiling Lean 4 counterexample on the paper's discrete-time SEIR model (`seirFlowTraj`) together with the corresponding amended statement in `namespace Papers.arxiv_2104_07600`.

---

### 1. Assumption 2 (``) and Lemma 1 (``)

**Source location**: `arXiv2021.tex`, lines 607–647 (`arXiv:2104.07600v1`, Section II).

#### Note

Assumption 2 requires, for all $i \in [n]$ and $k \in \mathbb{Z}_{\ge 0}$,
$$\beta_i^k, \delta_i^k, \sigma_i^k > 0, \quad h\beta_i^k, h\delta_i^k, h\sigma_i^k \in (0, 1], \quad h(\beta_i^k + p_i^{T,k}) \le 1, \quad h(\sigma_i^k + p_i^{T,k}) \le 1, \quad h(\delta_i^k + p_i^{T,k}) \le 1,$$
and Lemma 1 states that under Assumptions 1–2, any initial condition in the nodal simplex ($s_i^0, e_i^0, x_i^0, r_i^0 \in [0, 1]$ with $s_i^0 + e_i^0 + x_i^0 + r_i^0 = 1$) remains in $[0, 1]^4$ with unit sum for all $k \ge 0$. Three conditions needed in the inductive step (lines 623–640) are omitted from Assumption 2:

1. **Infected Euler step bound $h(\delta_i^k + p_i^{x,k}) \le 1$**: In `\eqref{eq:flows_ind_node_disc}`, the infected compartment updates with coefficient $1 - h(\delta_i^k + p_i^{x,k})$ rather than $1 - h(\delta_i^k + p_i^{T,k})$. When $p_i^{x,k} > p_i^{T,k}$, $h(\delta_i^k + p_i^{T,k}) \le 1$ does not prevent $x_i^{k+1} < 0$.
2. **Non-negativity of non-infected travel probability ($p_i^{x,k} x_i^k \le \gamma_i^k$)**: From `\eqref{eq:p_i^T}`, $p_i^{T,k} = (\gamma_i^k - p_i^{x,k} x_i^k) / (s_i^k + e_i^k + r_i^k)$. If $p_i^{x,k} x_i^k > \gamma_i^k$, then $p_i^{T,k} < 0$; the upper bounds $h(\cdot + p_i^{T,k}) \le 1$ still hold easily, while the inflow terms in `\eqref{eq:nonneg}` become negative and can push $s_i^{k+1} < 0$.
3. **Boundary outflow balance when $s_i^k + e_i^k + r_i^k = 0$**: At a fully infected node ($x_i^k = 1$, $s_i^k + e_i^k + r_i^k = 0$), total outflow in `\eqref{eq:flows_ind_node_disc}` equals $p_i^{x,k} x_i^k = p_i^{x,k}$ rather than $\gamma_i^k$, so nodal mass conservation $s_i^{k+1} + e_i^{k+1} + x_i^{k+1} + r_i^{k+1} = 1$ requires $p_i^{x,k} x_i^k = \gamma_i^k$ whenever $s_i^k + e_i^k + r_i^k = 0$.

#### Lean counterexamples and amended statements

- **Literal predicate**: `IsPaperParamAssump` (`Model.lean`) encodes the literal inequalities of Assumption 2.
- **Counterexamples** (`WellDefined.lean`, all satisfying balanced flows, positive population sizes, and `IsPaperParamAssump`):
  - `counterexample_paperParamAssump_infected_outflow`: two-node balanced system with $x_0^1 = -1/40 < 0$.
  - `counterexample_paperParamAssump_travel_exceeds_outflow`: two-node balanced system with $p_0^{x,0} x_0^0 > \gamma_0^0$, yielding $s_1^1 = -21/100 < 0$.
  - `counterexample_paperParamAssump_depleted_noninfected`: two-node balanced system with $s_0^0 + e_0^0 + r_0^0 = 0$ and $p_0^{x,0} < \gamma_0^0$, yielding `nodeMass (z 1) 0 = 3 / 2 ≠ 1`.
- **Amended hypotheses and theorems**:
  - `IsWellPosedParams` and `isSimplexState_seirFlowTraj` (`Model.lean`): proves Lemma 1 for all $k \ge 0$ once $h(\delta_i^k + p_i^{x,k}) \le 1$, $p_i^{x,k} x_i^k \le \gamma_i^k$, and $s_i^k + e_i^k + r_i^k = 0 \implies p_i^{x,k} x_i^k = \gamma_i^k$ are included alongside explicit standing positivity/non-negativity bounds.
  - `isWellPosedParams_of_static_bound` and `isWellPosedParams_of_eq_outflowRate` (`WellDefined.lean`): purely static, trajectory-independent sufficient conditions on $(h, N, \beta, \sigma, \delta, F, p^x, z^0)$ guaranteeing `IsWellPosedParams` and simplex invariance.

---

### 2. Theorem 1 (``) and Summed Dynamics (`\eqref{eq:flows_ind_node_disc_sum_simplified}`)

**Source location**: `arXiv2021.tex`, lines 692–860 (`arXiv:2104.07600v1`, Section III).

#### Statement and proof discrepancies

Theorem 1 states that under Assumptions 1–3, given an active initial seed ($x_i^0 \in (0, 1]$ or $e_i^0 \in (0, 1]$ for some $i \in [n]$), there exists a set of asymptotically stable equilibria of the form $(\alpha \mathbf{1}, \mathbf{0}, \mathbf{0}, (1 - \alpha)\mathbf{1})$ with $\alpha \in [0, 1]$. Four refinements are needed for the proof steps and conclusions:

1. **Population-weighted vs. unweighted network sums in `\eqref{eq:flows_ind_node_disc_sum_simplified}`** (lines 718–726): Summing `\eqref{eq:flows_ind_node_disc}` unweighted across $i \in [n]$ leaves residual terms $\sum_{i=1}^n \sum_{j \ne i} ((N_j / N_i) w_{ij}^k p_j^{T,k} s_j^k - w_{ji}^k p_i^{T,k} s_i^k)$, which cancel under Assumption 1 for general $N_1, \dots, N_n$ only when weighted by $N_i$, i.e., $\mathbf{S}_N^k = \sum_{i=1}^n N_i s_i^k$ (reducing to the unweighted sum when all $N_i$ are equal).
2. **Uniform positive lower bounds on $h\sigma_i^k$ and $h\delta_i^k$** (lines 731–736): Pointwise positivity $h\sigma_i^k > 0$ and $h\delta_i^k > 0$ across time-varying rates does not force $e_i^k \to 0$ or $x_i^k \to 0$ from $\lim_{k \to \infty} h \sum_i N_i \sigma_i^k e_i^k = 0$ if $\sum_k h \sigma_i^k < \infty$; a uniform lower bound $h\sigma_i^k, h\delta_i^k \ge \mu > 0$ suffices.
3. **Uniform positive bounds on $1 - h\gamma_i^k$ and positive couplings $h F_{ij}^k / N_i$** (lines 818–859): Applying Lemma 2 (``) to $L^k = I + h(-\Gamma^k + N^{-1} W^k \Gamma^k N)$ requires a uniform constant $y > 0$ with $1 - h\gamma_i^k \ge y$ and $h F_{ij}^k / N_i \ge y$ whenever $F_{ij}^k > 0$, which is not implied solely by $K$-strong connectivity of the unweighted support graph when $F_{ij}^k \to 0$ rapidly, and also requires handling the additive perturbation term $(s^{k+1} - L^k s^k) \to 0$ while $x^k \to 0$ rather than setting $x_i^k = 0$ identically at finite $k$.
4. **Sub-threshold condition $\beta_i^k \le (1 - \eta)\delta_i^k$ for Lyapunov stability of healthy equilibria** (lines 692–697): While every trajectory converges to *some* point on the healthy equilibrium line $\{(\alpha \mathbf{1}, \mathbf{0}, \mathbf{0}, (1 - \alpha)\mathbf{1}) : \alpha \in [0, 1]\}$, individual healthy equilibria near $\alpha = 1$ (and the equilibrium set itself against small infected perturbations when measured by transient epidemic excursion) fail Lyapunov stability in the super-threshold regime $\beta > \delta$, where arbitrarily small initial infections trigger a macroscopic outbreak before burning out.

#### Lean counterexamples and amended statements

- **Counterexamples** (`EquilibriumCounterexamples.lean`, all on balanced, well-posed trajectories):
  - `counterexample_unweighted_susceptible_sum_step`: for $N = (100, 200)$ and balanced flows $F_{01} = F_{10} = 20$ with $x^0 = 0$, the unweighted sum $s_0^k + s_1^k$ changes from $1$ to $9/10$ in one step, whereas `weightedSusceptible N` remains $100$.
  - `counterexample_theorem1_vanishing_rates`: $1$-strongly connected balanced network with $\beta_i^k = \sigma_i^k = \delta_i^k = 1 / (k + 2)^2 > 0$ satisfying all standing assumptions and `IsWellPosedParams`, for which $e_0^k + e_1^k > 1$ for all $k$ and $e_0^k \not\to 0$.
  - `counterexample_theorem1_vanishing_coupling`: $1$-strongly connected balanced network with $F_{ij}^k = 1 / (8(k + 2)^2) > 0$ ($i \ne j$) and constant positive disease rates satisfying `IsWellPosedParams`, for which $s_0^k - s_1^k \ge 23/32$ for all $k$ (no consensus).
  - `counterexample_theorem1_superthreshold_instability`: $1$-strongly connected balanced network with constant rates $\beta = 3/4 > \delta = 1/8 = \sigma$ where perturbations of $(1, 1; 0, 0; 0, 0; 0, 0)$ of size $\eta \in (0, 1/2)$ satisfy `IsWellPosedParams` yet reach active infection $\max(e_0, e_1, x_0, x_1) > 1/36$.
- **Amended theorems**:
  - `weightedSusceptible_seirFlowStep`, `weightedExposed_seirFlowStep`, `weightedInfected_seirFlowStep`, and `weightedSusceptible_seirFlowStep_of_const_pop` (`WellDefined.lean`): exact population-weighted identities (recovering the unweighted display when $N_i$ is constant).
  - `theorem1_equilibrium_convergence` and `theorem1_equilibrium_convergence_with_active_seed` (`ConsensusAnalysis.lean`): global convergence $(s^k, e^k, x^k, r^k) \to (\alpha \mathbf{1}, \mathbf{0}, \mathbf{0}, (1 - \alpha)\mathbf{1})$ with $\alpha \in [0, 1]$ (and $\alpha \in [0, 1)$ under an active seed) via perturbed stochastic-chain consensus (`Matrix.tendsto_coord_of_mulVec_add_of_weighted_sum`).
  - `theorem1_subthreshold_stability` (`SubthresholdStability.lean`): proves both $\varepsilon$-$\delta_0$ Lyapunov stability of every healthy equilibrium $\alpha \in [0, 1]$ and global attractivity of the equilibrium manifold under $\beta_i^k \le (1 - \eta)\delta_i^k$ ($\eta > 0$), jointly inhabited on a heterogeneous network by `exists_subthreshold_wellPosed_stronglyConnected_network`.

---

### 3. Proposition 1 (``) under Proportional Flow Control

**Source location**: `arXiv2021.tex`, lines 951–987 (`arXiv:2104.07600v1`, Section IV).

#### Note

Proposition 1 states that $\widetilde{\eqref{eq:flows_ind_node_disc}}$ under Assumption 2 and $\theta^k \in [0, 1]$ preserves $s_i^k, e_i^k, x_i^k, r_i^k \in [0, 1]$ and $s_i^k + e_i^k + x_i^k + r_i^k = 1$ for all $k \ge 0$. Two points require care:

1. **Omitted flow-balance hypothesis (``)**: The proof of Proposition 1 (lines 968–970) writes $\tilde{F}^+ - \tilde{F}^- = \theta^k (F^+ - F^-) = 0$, invoking Assumption 1 (`IsFlowBalanced F`) implicitly even though Assumption 1 is not listed in the statement of Proposition 1.
2. **Proportional scaling of $p_i^{x,k}$ (`\tilde{p}_i^{x,k} = \theta^k p_i^{x,k}`)**: In lines 975–984 (immediately following Proposition 1), the authors specify that restricting $\gamma_i^k$ to $\tilde{\gamma}_i^k = \theta^k \gamma_i^k$ scales all conditional travel probabilities proportionally, $\tilde{p}_i^{q,k} = \theta^k p_i^{q,k}$ for $q \in \{s, e, x, r\}$. If $\gamma_i^k$ (equivalently $F^k$) is scaled by $\theta^k$ while $p_i^{x,k}$ is left unscaled, $\tilde{\gamma}_i^k - p_i^{x,k} x_i^k$ can become negative even when the uncontrolled system is well-posed on all simplex states.

#### Lean counterexamples and amended statements

- **Counterexamples** (`FeedbackControl.lean`):
  - `counterexample_proposition1_unbalanced_flow`: satisfies $\theta^k = 1/2 \in [0, 1]$ and `IsWellPosedParams` for both the uncontrolled and controlled systems without `IsFlowBalanced F`, producing $s_0^1 = 5/4 > 1$.
  - `counterexample_proposition1_unscaled_px`: balanced system satisfying `isWellPosedParams_of_eq_outflowRate` for every simplex initial state where scaling $F$ by $\theta^0 = 1 - (1/2)^{1/2}$ (`feedbackPenalty 2 z₀`) with unscaled $p^x$ yields $s_1^1 < 0$.
- **Amended theorems** (`FeedbackControl.lean`):
  - `proposition1_controlled_of_step_bounds`, `proposition1_controlled_eq_outflowRate`, `proposition1_feedback_eq_outflowRate`, `proposition1_controlled_static_bound`, and `proposition1_feedback_static_bound`: establish flow balance, `IsWellPosedParams`, and simplex invariance in both open-loop ($\theta^k \in [0, 1]$) and closed-loop ($\theta^k = 1 - (\bar{x}^k)^{1/\eta}$) settings under proportional scaling $\tilde{F}^k = \theta^k F^k$, $\tilde{p}^{x,k} = \theta^k p^{x,k}$.
  - `proposition1_unscaled_px_of_bounds`: characterizes simplex invariance when $F^k$ is scaled by $\theta^k$ with unscaled $p^{x,k}$ under $p_i^{x,k} \le \theta^k \gamma_i^k$ and $h(\delta_i^k + p_i^{x,k}) \le 1$.

---

### Standing Conventions and Minor Typographical Notes

- **Standing positivity and non-negativity**: Throughout Sections II–IV, $h > 0$, $N_i > 0$, $F_{ij}^k \ge 0$, $F_{ii}^k = 0$, and $p_i^{x,k} \in [0, 1]$ are used as standing physical conventions of the model prose (lines 398–493, 543) and are stated explicitly in Lean signatures.
- **Summation index notation**: In Assumption 1 (`arXiv2021.tex`, line 599), $\sum_{i \neq j} F_{ij}^k = \sum_{i \neq j} F_{ji}^k$ for fixed $i \in [n]$ intends summation over $j \neq i$ (as written explicitly in line 642); in `\eqref{eq:suseptible-x_i=0}` (line 813), the inflow summand $(N_j / N_i) w_{ij}^k \gamma_i^k s_j^k$ is a typographical slip for $(N_j / N_i) w_{ij}^k \gamma_j^k s_j^k$ (corrected immediately in the matrix form `\eqref{eq:suseptible-x_i=0-matrix}` and line 835).

## Source & Attribution

- **Title**: *The Effect of Population Flow on Epidemic Spread: Analysis and Control*
- **Author(s)**: Brooks Butler, Ciyuan Zhang, Ian Walter, Nishant Nair, Raphael Stern, Philip E. Paré
- **Copyright**: Copyright © 2021 Brooks Butler, Ciyuan Zhang, Ian Walter, Nishant Nair, Raphael Stern, Philip E. Paré (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.07600 (`arXiv:2104.07600v1`); arXiv eess.SY (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized version**: `arXiv:2104.07600v1` (the latest version on arXiv).
- **Coverage**: All mathematical definitions, assumptions, lemmas, propositions, theorems, and proof derivations in **Sections II–IV** of `arXiv:2104.07600v1` are formalized inside `namespace Papers.arxiv_2104_07600`, built on shared directed-graph connectivity (`PaperLib.Combinatorics.Digraph.Connectivity`) and time-inhomogeneous row-stochastic consensus (`PaperLib.LinearAlgebra.StochasticChain.PeriodicConsensus`) libraries. **Section V** (*Simulations*) presents numerical trajectories on a four-city flight network illustrating the results of Sections II–IV and contains no additional mathematical theorems or propositions.
- **Statement discrepancies**: Where literal parameter or equilibrium hypotheses in `arXiv:2104.07600v1` admit trajectories that leave the simplex, fail to reach consensus, or destabilize healthy equilibria, both explicit Lean counterexamples and amended statements are proved and documented in `## Formalization Notes`.

## Module Overview

| Source section (`arXiv:2104.07600v1`) | Lean module | Main formalized content |
|:--- |:--- |:--- |
| Background consensus theory (cited Blondel et al., 2005) | `PaperLib/LinearAlgebra/StochasticChain/PeriodicConsensus.lean` | Scrambling-column contraction, `Matrix.IsWindowStronglyConnected`, `K`-window consensus (`Matrix.tendsto_consensus_of_isWindowStronglyConnected`), and perturbed stochastic-chain consensus (`Matrix.tendsto_coord_of_mulVec_add_of_weighted_sum`) |
| Section II (``) | `Papers/arxiv_2104_07600/Model.lean` | Continuous-time and discrete-time networked SEIR flow models, Bayes' rule travel parameterization (`nonInfectedTravelProb`, `conditionalTravelProb`, `seirFlowContField_eq_conditional`), `IsFlowBalanced`, `IsPaperParamAssump`, `IsWellPosedParams`, Lemma 1 (`isSimplexState_seirFlowTraj`), and `IsKStronglyConnectedNetwork` |
| Sections II & III.1 (``, `\eqref{eq:flows_ind_node_disc_sum_simplified}`) | `Papers/arxiv_2104_07600/WellDefined.lean` | Population-weighted compartmental balances (`weightedSusceptible_seirFlowStep`, etc.), monotonicity and vanishing step decrements, static parameter sufficiency (`isWellPosedParams_of_static_bound`, `isWellPosedParams_of_eq_outflowRate`), and counterexamples to literal Assumption 2 |
| Section III (``, ``) | `Papers/arxiv_2104_07600/ConsensusAnalysis.lean` | Lemma 2 (`consensus_of_isWindowStronglyConnected_bounds`), healthy equilibrium fixed points, `susceptibleFlowMatrix`, and global convergence to homogeneous healthy equilibria (`theorem1_equilibrium_convergence`, `theorem1_equilibrium_convergence_with_active_seed`) |
| Section III (``) | `Papers/arxiv_2104_07600/SubthresholdStability.lean` | Uniform metric `equilibriumDist`, sub-threshold discrete Lyapunov inequality `weightedActiveInfection_step_le`, Lyapunov stability and global attractivity (`theorem1_subthreshold_stability`), and joint non-vacuity (`exists_subthreshold_wellPosed_stronglyConnected_network`) |
| Section III (``, `\eqref{eq:flows_ind_node_disc_sum_simplified}`) | `Papers/arxiv_2104_07600/EquilibriumCounterexamples.lean` | Counterexamples demonstrating super-threshold instability, non-convergence under summable time-varying rates or couplings, and non-conservation of unweighted sums for heterogeneous `N_i` |
| Section IV (``, ``) | `Papers/arxiv_2104_07600/FeedbackControl.lean` | Feedback penalty `feedbackPenalty` (`1 - \bar{x}^{1/\eta}`), proportionally scaled flow dynamics (`controlledSeirTraj`, `feedbackSeirTraj`), Proposition 1 (`proposition1_controlled_*`, `proposition1_feedback_*`), unbalanced-flow and unscaled-`p^x` counterexamples, closed-loop convergence (`theorem1_feedback_equilibrium_convergence`), and joint non-vacuity (`exists_feedbackControlled_subthreshold_network`) |
