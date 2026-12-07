# Distributed and Asynchronous Algorithms for N-block Convex Optimization with Coupling Constraints

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, algorithms, lemmas, propositions, theorems, and structural reformulations in Run Chen and Andrew L. Liu, *"Distributed and Asynchronous Algorithms for N-block Convex Optimization with Coupling Constraints"*, `arXiv:2103.13560v1`.

## Verification Scope

- **Mathematical coverage**:
  - **Sections 1 & 2.1–2.2 (`Foundations.lean`, `SynchronousPCPM.lean`)**: Finite-dimensional Euclidean block carriers, rectangular coupling operators, spectral-norm and Lipschitz maxima, nonnegative orthant projection, coupled feasible set, Lagrangian saddle points, strong duality under constraint qualification, synchronous $N$-block PCPM, and exact specialization to the 2-block linearly constrained PCPM scheme.
  - **Section 2.3 & Appendix A (`Foundations.lean`, `SynchronousPCPM.lean`, `ConvergenceRates.lean`, `LinearConvergence.lean`)**: Proximal minimization three-point inequality, dual proximal characterization of predictor and corrector updates, repaired one-step primal and dual distance inequalities and combined descent estimate, asymptotic convergence of synchronous $N$-block PCPM to a saddle point, and Q-linear convergence under local metric regularity of the inverse saddle-point mapping $\mathcal{S}^{-1}$ at the origin.
  - **Section 3 & Appendix B (`AsynchronousPCPM.lean`, `AsynchronousConvergence.lean`, `AsynchronousCounterexamples.lean`)**: Linearly coupled $N$-block problem, bounded, non-increasing, and periodic worker arrival schedules, asynchronous $N$-block PCPM main/worker iteration (reducing to synchronous PCPM when all workers are active), strongly convex proximal three-point inequality, repaired $O(1/K)$ ergodic convergence rate and Appendix B step-size specialization, and formal counterexamples documented in `## Formalization Notes`.
  - **Section 4 (`GraphOptimization.lean`, `HousingBenchmarks.lean`)**: Graph-regularized convex optimization, vertex decoupling at $\omega = 0$, consensus penalty vanishing as $\omega \to +\infty$, new-node spatial interpolation, Problem Reformulations 1 and 2 (copy-pair non-strong-convexity vs. edge-slack strong convexity and asynchronous convergence), housing regression individual vs. combined quadratic convexity (`housingVertexObj_strongConvexOn`), and concrete non-vacuous benchmark instantiations.
- **Empirical & numerical plot boundary**: Numerical solver values on the 20-variable benchmark in Section 2.4 (`133.723` / `133.687` from NEOS `filter`), empirical Sacramento real-estate dataset preprocessing, MSE curves, and simulated wall-clock plots in Sections 4.3–4.5 are non-theorem computational illustrations outside deductive formalization scope.
- **Formalization notes**: Source statement discrepancies in `arXiv:2103.13560v1` (omitted $-\mathbf{b}$ terms in Equations (16)–(17), the $A_{\max}$ vs. $A_{\max}^2$ exponent in Equation (28) plus time-varying delay resonance, and individual vs. combined convexity of $f_i$ and $r$ in Section 4.3) are documented with formal counterexamples and amended statements in `## Formalization Notes`.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2103_13560/Foundations.lean` | Euclidean block vectors, coupling operators, orthant projections, Lagrangian saddle points, Slater strong duality, and the convex proximal three-point inequality. |
| `Papers/arxiv_2103_13560/SynchronousPCPM.lean` | Algorithm 1 (`pcpmIter`), 2-block PCPM specialization, dual proximal characterization, amended one-step distance estimates, and $\mathbf{b} \neq \mathbf{0}$ counterexamples. |
| `Papers/arxiv_2103_13560/ConvergenceRates.lean` | Coupling continuity assumption, admissible step-size bounds, vector Young inequality, Lyapunov descent, vanishing residuals, and synchronous convergence. |
| `Papers/arxiv_2103_13560/LinearConvergence.lean` | Tilted saddle-point inverse mapping $\mathcal{S}^{-1}$, nonsmooth Fermat subdifferential bridge, and Q-linear convergence rate. |
| `Papers/arxiv_2103_13560/AsynchronousPCPM.lean` | Linearly coupled $N$-block problem, bounded/non-increasing/periodic worker schedules, Algorithms 2–3, ergodic averages, and strongly convex three-point inequality. |
| `Papers/arxiv_2103_13560/AsynchronousConvergence.lean` | Delay-window telescoping bounds and repaired $O(1/K)$ ergodic convergence of asynchronous $N$-block PCPM (`thm: sub-linear convergence` and Appendix B). |
| `Papers/arxiv_2103_13560/AsynchronousCounterexamples.lean` | Formal counterexamples to the printed Equation (28) $A_{\max}$ bound and to time-varying delay schedules without arrival monotonicity. |
| `Papers/arxiv_2103_13560/GraphOptimization.lean` | Section 4.1–4.2 graph optimization problem, $\omega = 0$ decoupling, $\omega \to +\infty$ consensus penalty limit, spatial interpolation, Problem Reformulations 1 & 2, and asynchronous convergence. |
| `Papers/arxiv_2103_13560/HousingBenchmarks.lean` | Section 4.3 housing regression loss/regularizer decomposition, individual vs. combined quadratic convexity (`housingVertexObj_strongConvexOn`), and non-vacuous benchmark instantiations. |

## Statement Correspondence

| Paper Statement | TeX Label & Source | Lean Declaration(s) | Module |
|:--- |:--- |:--- |:--- |
| Problem (1) / Problem (8) | `eq: GP`, `eq: GP again` (`main.tex:114-121,180-187`) | `coupledFeasibleSet`, `IsPrimalOptimal` | `Foundations.lean` |
| Assumption 2.1 (Slater's CQ) | `assp: N-PCPM Slater` (`main.tex:191-197`) | `HasSlaterCQ` | `Foundations.lean` |
| Equations (9)–(11) ($N$-PCPM Updates) | `eq: N-block PCPM predictor update`, `eq: N-block PCPM primal minimization` (`main.tex:199-222`) | `pcpmPredictorGam`, `pcpmPredictorNu`, `pcpmPrimalStep` | `SynchronousPCPM.lean` |
| Algorithm 1 ($N$-PCPM) | `alg: N-PCPM` (`main.tex:226-240`) | `PCPMState`, `pcpmStep`, `pcpmIter` | `SynchronousPCPM.lean` |
| Assumption 2.2 (Lipschitz Continuity) | Assumption 2.2 (`main.tex:245-247`) | `HasLipschitzCoupling` | `ConvergenceRates.lean` |
| Assumption 2.3 (Existence of a Saddle Point) & Eq. (12) | `assp: N-PCPM Saddle Point`, `eq: GP Lagrangian` (`main.tex:248-257`) | `lagrangian`, `IsSaddlePoint` | `Foundations.lean` |
| Lemma 2.1 (Proximal Minimization) | `lem: Proximal Minimization` (`main.tex:261-266`) | `prox_min_three_point_le` | `Foundations.lean` |
| Lemma 2.2 (Dual Proximal Equivalence) | `lem: Dual` (`main.tex:270-280`) | `isMinOn_dualProxObj_predictor_iff`, `isMinOn_dualProxObj_corrector_iff` | `SynchronousPCPM.lean` |
| Proposition 2.3 (Primal & Dual Distance Estimates) | `prop: distance`, `eq: N-PCPM Primal Distance`, `eq: N-PCPM Dual Distance` (`main.tex:282-299`) | `pcpm_primal_dist_le`, `pcpm_dual_dist_le` | `SynchronousPCPM.lean` |
| Theorem 2.4 (Global Convergence) & Eq. (18) | `thm: N-PCPM global convergence`, `eq: step size` (`main.tex:304-311`) | `IsAdmissibleStepSize`, `pcpm_global_convergence`, `pcpm_global_convergence_of_hasSlaterCQ` | `ConvergenceRates.lean` |
| Assumption 2.4 (Lipschitz Inverse Mapping) | `assp: lip_inverse_mapping` (`main.tex:317-333`) | `invSaddleMap`, `HasLipschitzInvSaddle` | `LinearConvergence.lean` |
| Theorem 2.5 (Linear Convergence Rate) | `thm: N-PCPM linear convergence` (`main.tex:344-353`) | `pcpm_linear_convergence` | `LinearConvergence.lean` |
| Equation (22) (Linearly Coupled $N$-Block Problem) | `eq: N-LCP` (`main.tex:438-444`) | `linearFeasibleSet`, `IsLinearPrimalOptimal`, `linearLagrangian` | `AsynchronousPCPM.lean` |
| Definition 3.1 (Bounded Delay) | `def: bounded delay` (`main.tex:469-471`) | `HasBoundedDelay` | `AsynchronousPCPM.lean` |
| Algorithm 2 (AN-PCPM Main Processor) | `alg:AN-PCPM-M` (`main.tex:473-513`) | `AsyncPCPMState`, `asyncPCPMInit`, `asyncPCPMStep`, `asyncPCPMIter` | `AsynchronousPCPM.lean` |
| Algorithm 3 (AN-PCPM Worker Processor) | `alg:AN-PCPM-W` (`main.tex:515-530`) | `asyncWorkerProxObj`, `asyncWorkerProxStep` | `AsynchronousPCPM.lean` |
| Assumption 3.1 (Strong Convexity) | `assp: strong convexity` (`main.tex:535-537`) | `HasStrongConvexObjectives` | `AsynchronousPCPM.lean` |
| Lemma 3.1 (Proximal Minimization with Strong Convexity) | `lem: Proximal Minimization Strong Convexity` (`main.tex:539-544`) | `prox_min_strongConvex_three_point_le` | `AsynchronousPCPM.lean` |
| Theorem 3.2 (Sub-linear Convergence Rate) | `thm: sub-linear convergence` (`main.tex:549-559`) | `asyncPCPM_sublinear_convergence`, `asyncPCPM_sublinear_convergence_appendix_stepSize`, `asyncPCPM_sublinear_convergence_of_hasLinearSlaterCQ` | `AsynchronousConvergence.lean` |
| Equation (31) (Graph Optimization Problem) | `eq: P_graph` (`main.tex:578-583`) | `graphObj`, `IsGraphOptimal` | `GraphOptimization.lean` |
| Equation (33) (Problem Reformulation 1) | `eq: Convex P_graph` (`main.tex:598-604`) | `graphRef1_feasible_iff`, `graphRef1_isLinearPrimalOptimal_iff` | `GraphOptimization.lean` |
| Equation (34) (Problem Reformulation 2) | `eq: Strongly Convex P_graph` (`main.tex:611-619`) | `graphRef2_feasible_iff`, `graphRef2_isLinearPrimalOptimal_iff`, `graphRef2_asyncPCPM_sublinear_convergence` | `GraphOptimization.lean` |

## Formalization Notes

**Source**: Run Chen, Andrew L. Liu, *"Distributed and Asynchronous Algorithms for N-block Convex Optimization with Coupling Constraints"*, `arXiv:2103.13560v1` (`math.OC`, submitted 24 March 2021), https://arxiv.org/abs/2103.13560.

During formalization in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), two statement discrepancies in numbered results and one prose inaccuracy in Section 4.3 of `arXiv:2103.13560v1` were identified, verified by explicit counterexamples satisfying the standing assumptions of the paper, and repaired in the formalized theorems.

---

### Item 1: Omitted inhomogeneous term $-\mathbf{b}$ in Proposition 2.3 (Equations (16)–(17))

- **Compiled location**: Section 2.3, `prop: distance` (`main.tex:282-299`, Equations (16)–(17)), derived from Appendix A.1 (`main.tex:736-766`).
- **Statement in `arXiv:2103.13560v1`**:
  - Equation (16) writes the equality-multiplier inner product on the right-hand side as $2\rho(\bm{\lambda}^* - \bm{\gamma}^{k+1})^T \sum_{i=1}^N A_i \mathbf{x}_i^{k+1}$ rather than $2\rho(\bm{\lambda}^* - \bm{\gamma}^{k+1})^T (\sum_{i=1}^N A_i \mathbf{x}_i^{k+1} - \mathbf{b})$.
  - Equation (17) writes $2\rho\big[(\bm{\gamma}^{k+1} - \bm{\lambda}^{k+1})^T \sum_{i=1}^N A_i \mathbf{x}_i^k + (\bm{\lambda}^{k+1} - \bm{\lambda}^*)^T \sum_{i=1}^N A_i \mathbf{x}_i^{k+1}\big]$ rather than $2\rho\big[(\bm{\gamma}^{k+1} - \bm{\lambda}^{k+1})^T (\sum_{i=1}^N A_i \mathbf{x}_i^k - \mathbf{b}) + (\bm{\lambda}^{k+1} - \bm{\lambda}^*)^T (\sum_{i=1}^N A_i \mathbf{x}_i^{k+1} - \mathbf{b})\big]$.
- **Mathematical explanation**: In Appendix A.1, subtracting the Lagrangian evaluations $\mathcal{L}(\mathbf{x}^{k+1}, \bm{\gamma}^{k+1}, \bm{\nu}^{k+1}) - \mathcal{L}(\mathbf{x}^{k+1}, \bm{\lambda}^*, \bm{\mu}^*)$ (and similarly for the dual proximal steps) produces inner products against the full affine coupling residual $\sum_{i=1}^N A_i \mathbf{x}_i - \mathbf{b}$. When $\mathbf{b} \neq \mathbf{0}$, dropping $-\mathbf{b}$ shifts Equation (16) by $2\rho \langle \bm{\lambda}^* - \bm{\gamma}^{k+1}, \mathbf{b} \rangle$ and shifts Equation (17) by the opposite amount $2\rho \langle \bm{\gamma}^{k+1} - \bm{\lambda}^*, \mathbf{b} \rangle$. When Equations (16) and (17) are added together in Appendix A.2 Equation (39) (`main.tex:772-777`), these two $-\mathbf{b}$ terms cancel identically, so the combined distance bound, global convergence, and linear convergence results hold unchanged for arbitrary $\mathbf{b} \in \mathbb{R}^m$.
- **Lean counterexamples** (`Papers/arxiv_2103_13560/SynchronousPCPM.lean`, disproving the literal `eq: N-PCPM Primal Distance` and `eq: N-PCPM Dual Distance` without $-\mathbf{b}$):
  - `Papers.arxiv_2103_13560.exists_counterexample_printed_primal_dist`: constructs a 1-block smooth strongly convex problem ($N = 1, m = 1, M = 1$, $\mathcal{X}_0 = \mathbb{R}$, $f_0(x) = \frac{1}{2} x^2$, $A_0 = I_1$, $b = 1$, $g_{0,0}(x) = -1$) satisfying the Slater constraint qualification, saddle-point existence, Lipschitz coupling, and admissible step size $\rho = 1/2$, on which printed Equation (16) reduces to $1/9 \le -2/3$.
  - `Papers.arxiv_2103_13560.exists_counterexample_printed_dual_dist`: constructs a 1-block convex problem with $b = -1$ satisfying all standing assumptions and admissible step size $\rho = 1/2$, on which printed Equation (17) reduces to $9/16 \le -7/16$.
- **Repaired Lean theorems** (`Papers/arxiv_2103_13560/SynchronousPCPM.lean`):
  - `Papers.arxiv_2103_13560.pcpm_primal_dist_le` and `Papers.arxiv_2103_13560.pcpm_dual_dist_le` (repaired `prop: distance` with explicit $-\mathbf{b}$ residuals),
  - `Papers.arxiv_2103_13560.pcpm_primal_dist_le_of_b_eq_zero` and `Papers.arxiv_2103_13560.pcpm_dual_dist_le_of_b_eq_zero` (exact printed `prop: distance` form when $\mathbf{b} = \mathbf{0}$),
  - `Papers.arxiv_2103_13560.pcpm_combined_dist_le` (Appendix A.2 `eq: substitution` for general $\mathbf{b}$).

---

### Item 2: Step-size exponent $A_{\max}$ vs. $A_{\max}^2$ and time-varying bounded delays in Theorem 3.2

- **Compiled location**: Section 3.2, `thm: sub-linear convergence` (`main.tex:549-559`, Equations (28)–(29)) and Appendix B (`main.tex:970-1142`; also `alg:AN-PCPM-M` line 10 at `main.tex:508`).
- **Statement in `arXiv:2103.13560v1`**:
  1. Equation (28) in `thm: sub-linear convergence` (`main.tex:551-553`) states the asynchronous step-size bound as $\rho \le \frac{\sigma_{\min}}{25 N (\tau - 1)^2 A_{\max}}$ (with first power $A_{\max}$ in the denominator), whereas Appendix B (`main.tex:1109`) derives $\rho \le \frac{\sigma_{\min}}{25 N (\tau - 1)^2 A_{\max}^2}$ (with $A_{\max}^2$, which is required by scaling invariance under $(A_i, \mathbf{b}) \mapsto (c A_i, c \mathbf{b})$). In addition, when $\tau = 1$ (which `def: bounded delay` includes as the synchronous case), $(\tau - 1)^2 = 0$ in the denominator.
  2. The printed convergence statement assumes arbitrary time-varying active sets $\mathcal{A}_k$ where every worker arrives at least once in every window of length $\tau$. In Appendix B (`main.tex:1034-1037`, Equation (71)), the proof bounds $(b) + (c) \ge 0$ step-by-step; however, $\lVert \mathbf{x}_i^{k+1} - \mathbf{x}_i^* \rVert_2^2 - \lVert \mathbf{x}_i^{\hat{k}_i + 1} - \mathbf{x}_i^* \rVert_2^2$ need not be nonnegative at a single step $k$, and summing over $k = 0, \dots, K - 1$ telescopes cleanly only when each worker's arrival multiplicities do not grow across consecutive intervals (such as under non-increasing inter-arrival delays, covering synchronous updates $\tau = 1$ and arbitrary periodic worker schedules). Under arbitrary time-varying bounded delays where a worker's delay alternates between $1$ and $\tau$, stale primal updates can be re-applied $\tau$ times before being overwritten, creating parametric resonance even when $\rho$ satisfies both Equation (28) and the Appendix B $A_{\max}^2$ bound.
  3. Minor algorithmic consistency note: `alg:AN-PCPM-M` line 10 (`main.tex:508`, unnumbered inline broadcast) prints the predictor broadcast as $\hat{\bm{\gamma}} = \bm{\lambda}^{k+1} + \rho \sum_{i=1}^N A_i \mathbf{x}_i^{k+1}$ without $-\mathbf{b}$, whereas line 5 (`main.tex:484`) and Appendix B Equation (65) (`main.tex:984-986`, $\hat{\bm{\gamma}} = \bm{\lambda}^{k+1} + \rho(\sum_{i=1}^N A_i \mathbf{x}_i^{k+1} - \mathbf{b}) = 2\bm{\lambda}^{k+1} - \bm{\lambda}^k$) include $-\mathbf{b}$. The formalization `asyncPCPMStep` uses the consistent inhomogeneous broadcast from Appendix B Equation (65).
- **Lean counterexamples** (`Papers/arxiv_2103_13560/AsynchronousCounterexamples.lean`, disproving the literal unamended `thm: sub-linear convergence`):
  - `Papers.arxiv_2103_13560.exists_counterexample_printed_async_stepSize` (`thm: sub-linear convergence`): constructs a 1-block strongly convex problem ($N = 1, \tau = 2$, $\mathcal{X}_0 = \mathbb{R}$, $f_0(x) = 50 x^2$, $\sigma_0 = 100$, $A_0 = 100 I_1$, $b = 0$) satisfying the Slater constraint qualification, saddle-point existence, quadratic coercivity, $\tau = 2$ delay, and the printed Equation (28) bound at $\rho = 1/25$, whose iterates diverge geometrically ($|\lambda^K| \ge 3^K$), violating every $C_1 / K$ bound on $\lVert A_0 \bar{\mathbf{x}}^K - \mathbf{b} \rVert_2$.
  - `Papers.arxiv_2103_13560.exists_counterexample_timeVarying_async_delays` (`thm: sub-linear convergence`): constructs a 2-block strongly convex problem ($N = 2, \tau = 4$, $\mathcal{X}_i = \mathbb{R}$) satisfying the Slater constraint qualification, saddle-point existence, quadratic coercivity, $\tau = 4$ delay, printed Equation (28), and the Appendix B $A_{\max}^2$ step-size bound $\rho \le \frac{\sigma_{\min}}{25 N (\tau - 1)^2 A_{\max}^2}$, together with an alternating arrival schedule so that the state grows by at least $(5/4)^m$ every $6144 m$ iterations and the ergodic residual $\lVert \sum_i A_i \bar{\mathbf{x}}^K - \mathbf{b} \rVert_2$ violates every $O(1/K)$ bound.
- **Repaired Lean theorems** (`Papers/arxiv_2103_13560/AsynchronousConvergence.lean`):
  - `Papers.arxiv_2103_13560.asyncPCPM_sublinear_convergence` (`thm: sub-linear convergence`): proves the $O(1/K)$ ergodic objective-gap and feasibility-residual bounds under non-increasing inter-arrival delays (`HasNonincreasingDelays τ active`, covering $\tau = 1$ and periodic worker schedules) and the scaling-consistent step-size condition $\max(3\tau - 2, 2)^2 N A_{\max}^2 \rho \le \sigma_{\min}$, with explicit nonnegative constants `asyncSublinearC1` and `asyncSublinearC2` accounting for the initial delay-window boundary terms.
  - `Papers.arxiv_2103_13560.asyncPCPM_sublinear_convergence_appendix_stepSize`: specializes `thm: sub-linear convergence` to the Appendix B step-size bound $25 N (\tau - 1)^2 A_{\max}^2 \rho \le \sigma_{\min}$ for all $\tau \ge 2$.
  - `Papers.arxiv_2103_13560.asyncPCPM_sublinear_convergence_of_hasLinearSlaterCQ`: derives existence of the optimal multiplier $\bm{\lambda}^*$ for `thm: sub-linear convergence` directly from primal optimality and Slater's constraint qualification.

---

### Item 3: Individual vs. combined strong convexity of $f_i$ and $r$ in Section 4.3 (`main.tex` lines 631–639)

- **Compiled location**: Section 4.3, Housing Price Prediction (`main.tex` lines 631–639).
- **Statement in `arXiv:2103.13560v1`**: For the 4-dimensional vertex parameter $\mathbf{x}_i = (x_{i0}, x_{i1}, x_{i2}, x_{i3}) \in \mathbb{R}^4$, the text states in prose that $f_i(\mathbf{x}_i) = (x_{i0} + x_{i1}\text{(num\_bed)}_i + x_{i2}\text{(num\_bath)}_i + x_{i3}\text{(num\_sq\_ft)}_i - \text{(price)}_i)^2$ is strongly convex, as well as the regularization function $r(\mathbf{x}_i) = \mu(x_{i1}^2 + x_{i2}^2 + x_{i3}^2)$ ($\mu > 0$).
- **Mathematical explanation**: On $\mathbb{R}^4$, the single-sample squared loss $f_i$ has rank-1 Hessian and is constant along a 3-dimensional hyperplane, while the slope regularizer $r$ leaves the intercept $x_{i0}$ unpenalized and vanishes along $\mathbb{R} \mathbf{e}_0$; thus neither $f_i$ nor $r$ is individually strongly convex on $\mathbb{R}^4$. However, in Problem (31) and Problem Reformulation 2 (Equation (34)), each vertex subproblem minimizes the combined objective $h_i(\mathbf{x}_i) = f_i(\mathbf{x}_i) + r(\mathbf{x}_i)$, which *is* strongly convex on $\mathbb{R}^4$ for every $\mu > 0$ because $r$ controls $(x_{i1}, x_{i2}, x_{i3})$ and $f_i$ controls $x_{i0}$ once the slopes are fixed.
- **Lean disproofs and amended theorem** (`Papers/arxiv_2103_13560/HousingBenchmarks.lean`):
  - `Papers.arxiv_2103_13560.not_strongConvexOn_housingLossObj` and `Papers.arxiv_2103_13560.not_strongConvexOn_housingRegObj`: prove that neither `housingLossObj` ($f_i$) nor `housingRegObj` ($r$) is $\sigma$-strongly convex on $\mathbb{R}^4$ for any $\sigma > 0$.
  - `Papers.arxiv_2103_13560.housingVertexObj_strongConvexOn` (with `housingVertexObj_eq_add`): proves that $f_i + r$ is $\sigma$-strongly convex on $\mathbb{R}^4$ for every $\mu > 0$ with explicit modulus $\sigma = \frac{2\mu}{1 + \mu + 2\lVert \mathbf{c}_i \rVert_2^2} > 0$.

## Source & Attribution

- **Title**: *Distributed and Asynchronous Algorithms for N-block Convex Optimization with Coupling Constraints*
- **Author(s)**: Run Chen, Andrew L. Liu
- **Copyright**: Copyright © 2021 Run Chen, Andrew L. Liu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.13560 (`arXiv:2103.13560v1`); arXiv math.OC (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
