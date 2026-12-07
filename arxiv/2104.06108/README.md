# Formalization of `arXiv:2104.06108v1` in Lean 4

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mathias Oster, Leon Sallandt, and Reinhold Schneider, *Approximating Optimal feedback Controllers of Finite Horizon Control Problems Using Hierarchical Tensor Formats* (`arXiv:2104.06108v1`, 2021 arXiv preprint; published in *SIAM J. Sci. Comput.*, 2022).

## Source & Attribution

- **Title**: *Approximating Optimal feedback Controllers of Finite Horizon Control Problems Using Hierarchical Tensor Formats*
- **Author(s)**: Mathias Oster, Leon Sallandt, Reinhold Schneider
- **Copyright**: Copyright © 2022 Mathias Oster, Leon Sallandt, Reinhold Schneider (2022 SISC publication copyright; 2021 arXiv preprint submission, retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.06108v1 (`arXiv:2104.06108v1`, submitted 2021); DOI: https://doi.org/10.1137/21m1412190; *SIAM Journal on Scientific Computing* (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled mathematical definitions, constructions, theorems, lemmas, algorithms, and Section 8 mathematical models from `main.tex` are formalized with zero `sorry` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Numerical Monte-Carlo simulation plots and tables in Section 8 (`s_*.pdf`, `a_*.pdf`, Tables 1–2) are computational benchmarks; the underlying continuous/discrete parabolic operators, Test 1 finite-time blow-up, Remark 9 parameter counts, Test 2 Allen–Cahn global dissipativity and $d = 32$ instantiation, and LQR CARE linearization are formalized in `ParabolicBenchmarks.lean`.

## Formalization Notes

### 1. Substantive Statement Discrepancies in Section 2 (`main.tex:410, 414`)

Two printed formulas in Theorem 2 (`main.tex:407–417`, `arXiv:2104.06108v1`) are refuted by concrete examples on `EuclideanSpace ℝ (Fin 2)` and repaired in `Papers/arxiv_2104_06108/ViscosityHJBNotes.lean`, `ViscosityHJB.lean`, `ViscosityHJBComparison.lean`, `GeneralViscosityHJB.lean`, `GeneralViscosityHJBExistence.lean`, and `GeneralViscosityHJBComparison.lean`:

1. **Sign of the time derivative in the terminal-value HJB PDE (`main.tex:414–416`)**: Theorem 2 prints $+\partial_t v^*(t, x) + \sup_{u \in \mathbb{R}^m}[-\nabla v^*(t, x)\cdot(f + g u) - \ell(t, x, u)] = 0$ paired with $v^*(T, \cdot) = c_T$. For a terminal-value minimization problem, dynamic programming yields the backward equation $-\partial_t v^* + H = 0$ (matching the paper's cited reference Bardi–Capuzzo-Dolcetta 1997).
   - **Formal refutation (`EuclideanSpace ℝ (Fin 2)`)**: Both the quadratic integrator (`Papers.arxiv_2104_06108.optimalValueFun_quadIntegrator_fin_two`, `Papers.arxiv_2104_06108.isTerminalHJBViscositySolution_quadIntegrator_fin_two`, `Papers.arxiv_2104_06108.not_isForwardSignPrintedHJBSolution_quadIntegrator_fin_two`) and the strictly coercive LQR witness satisfying the Section 2 standing assumptions at `main.tex:388` (`Papers.arxiv_2104_06108.optimalValueFun_coerciveLQR_fin_two`, `Papers.arxiv_2104_06108.isTerminalHJBViscositySolution_coerciveLQR_fin_two`, `Papers.arxiv_2104_06108.not_isForwardSignPrintedHJBSolution_coerciveLQR_fin_two`) refute `IsForwardSignPrintedHJBSolution`.
   - **Repair and full nonlinear generality**: `IsTerminalHJBViscositySolution` (`ViscosityHJB.lean`) and `IsGenTerminalHJBViscositySolution` (`GeneralViscosityHJB.lean`) use the repaired backward PDE $-\partial_t v + H(t, x, \nabla_x v) = 0$. `ViscosityHJB.lean` and `ViscosityHJBComparison.lean` establish Theorem 2 for the Section 2 control-affine quadratic-cost setting (`isTerminalHJBViscositySolution_optimalValueFun`, `terminalHJB_comparison`, `terminalHJB_uniqueness`, `eq_optimalValueFun_of_isTerminalHJBViscositySolution`). `GeneralViscosityHJB.lean`, `GeneralViscosityHJBExistence.lean`, and `GeneralViscosityHJBComparison.lean` establish Theorem 2 in full general nonlinear generality for arbitrary $(F(t, x, u), \ell(t, x, u))$ with arbitrary growth exponents $1 \le \sigma < \delta$ and comparison growth exponent $0 < k \le \delta / (2\sigma)$ (`genOptimalValueFun_eq_genLocalBellmanValue`, `isGenTerminalHJBViscositySolution_genOptimalValueFun`, `genTerminalHJB_comparison`, `genTerminalHJB_uniqueness`, `eq_genOptimalValueFun_of_isGenTerminalHJBViscositySolution`), together with a non-quadratic ($\sigma = 2, \delta = 4, k = 1$) witness on `EuclideanSpace ℝ (Fin 2)` (`exists_nonquadratic_genTerminalHJBViscositySolution_euclidean_fin_two`) and the control-affine specialization bridge (`isGenAdmissibleControlTrajOn_controlAffine_iff`, `genOptimalValueFun_controlAffine_eq_optimalValueFun`).

2. **Control-growth term in the Section 2 dynamics bound (`main.tex:410`)**: Theorem 2 prints $\|f(x, u)\| \le f_K(1 + \|x\|^\sigma)$ uniformly over $(x, u) \in K \times \mathbb{R}^m$ for the controlled drift `controlAffineRHS f g t x u = f(t, x) + g(t, x) u`, which forces $g(t, x) = 0$ on $K$.
   - **Formal refutation and sharp repair**: `Papers.arxiv_2104_06108.linear_control_bound_indep_of_control_implies_g_zero` proves that the control-independent bound forces $g(t, x) = 0$ on $K$; `Papers.arxiv_2104_06108.exists_euclidean_fin_two_counterexample_to_control_independent_growth` gives a concrete counterexample with $f = 0, g = \mathrm{id}$ on `EuclideanSpace ℝ (Fin 2)`; and `Papers.arxiv_2104_06108.repaired_controlAffineRHS_growth_dominated_by_coercivity` proves the sharp bound $\|f(t, x) + g(t, x) u\| \le f_K(1 + \|x\|^\sigma + \|u\|^\sigma)$ with $1 \le \sigma < \delta$.

### 2. Typographical and Notation Notes

The following localized notation slips in `main.tex` (`arXiv:2104.06108v1`) are resolved cleanly in the Lean formalization without altering mathematical content:

* `main.tex:411`: `|\ell(x, u)| \ge \ell_0 \|a\|^\delta` prints `a` for the control variable `u` (formalized with `‖u‖`).
* `main.tex:386`: `y(0) = x` inside $\mathcal{J}(t_0, x, u(\cdot))$ is formalized as $y(t_0) = x$ (matching `main.tex:404, 421`).
* `main.tex:392`: $g$ codomain written $\mathbb{R}^{n, m}$ for state space $\Omega \subset \mathbb{R}^d$ (formalized uniformly via `U →L[ℝ] E`).
* `main.tex:402, 449, 586, 647`: suppressed time argument in $\ell(y(t), u(t))$ is retained throughout (`quadControlRunningCost`).
* `main.tex:425`: the feedback cost equation (Section 2, `main.tex:425`) prints $\alpha(x(t))' R(t) \alpha(x((t))$ instead of $\alpha(t, y^\alpha(t))' R(t) \alpha(t, y^\alpha(t))$ (matching `main.tex:421–423`).
* `main.tex:437`: $\Phi_\tau^\alpha$ is formalized as `closedLoopFlow` sending `(t₀, x) ↦ (t₀ + τ, closedLoopStateFlow f g α t₀ x (t₀ + τ))`.
* `main.tex:455–456`: Pontryagin state equation prints $g(t, y) \lambda(t)$ in place of $g(t, y) u(t)$ and fixes endpoints $0, T$ on $[t_l, t_{l+1}]$; formalized on general $[t_0, t_1]$ (`pontryaginOptimalControl`, `pontryaginHamiltonian_unique_min_iff`).
* `main.tex:473, 616` vs. `main.tex:445`: Algorithms 1 and 3 print $0 = t_0 < \dots < t_L < T$ while setting $v^*(t_L, \cdot) = c_T$ and $\hat v_L = c_T$; formalized with $0 = t_0 < \dots < t_L = T$.
* `main.tex:509, 527, 534, 540, 640`: the local coupled HJB equation (Section 4, `main.tex:509`) evaluates $\Phi_\tau^\alpha(t_{l+1}, \cdot)$ instead of $\Phi_\tau^\alpha(t_l, \cdot)$; Algorithm 2 output header writes $\hat v(t_{l+1}, \cdot), \hat \alpha(t_{l+1}, \cdot)$ for the $t_l$-step output; line 540 writes $B(t)^{-1}$ for $R(t)^{-1}$; and line 640 places `dt` inside `|v(x_j) - \ell^\alpha dt - \hat v(...)|^2` outside the integral of line 534.
* `main.tex:625, 1003`: Algorithm 3 prints $\frac{1}{J} \sum_{j=1}^L$ for $\frac{1}{J} \sum_{j=1}^J$ (matching line 603), and the extended-horizon control regularizer (Section 7, `main.tex:1003`) reuses index `l` for samples alongside time index `l` and prints `t` for `t_l`.
* `main.tex:673`: the induction hypothesis in the proof of Theorem 6 (`main.tex:673`) prints strict `< l \delta` where lines 661 and 679 are non-strict `\le l \delta`.
* `main.tex:760–762`: Definition 7 defines $\mathbf{r} = (r_1, \dots, r_{d-1})$ and states the partial order on $\mathbb{N}^d$ instead of $\mathbb{N}^{d-1}$.
* `main.tex:863, 866`: the mixed-$H^2$ regularizer formula (Section 6.3, `main.tex:863`) writes unsquared $\delta \|v\|_{H^2_{\mathrm{mix}}(\Omega)}$, whereas line 866 implements it via Parseval's identity as the squared Frobenius norm of orthonormal cores (`mixedH2RegularizedLoss`).
* `main.tex:1028`: the numerical cost functional (Section 8, `main.tex:1028`) writes `+ c \|y(T)\|^2 dt` inside the time integral; formalized as the Bolza terminal penalty matching the Bolza cost functional (Section 2, `main.tex:390`) and Test 1.
* `main.tex:1066`: $h = 1 / (d + 1)$ printed on $[-1, 1]$ with $d$ interior points (`neumannLaplacianScaled` treats $h$ explicitly).
* `main.tex:1142, 1148`: Test 2 (Section 8.2, *Allen–Kahn equation*) retains a legacy Burgers TeX label (`subsec:burgers`) and self-reference in the source.

## Module Structure

Paper modules live under [`Papers/arxiv_2104_06108/`](Papers/arxiv_2104_06108/) (no umbrella `.lean`; all paper declarations live in `namespace Papers.arxiv_2104_06108`).

### Paper Modules (`Papers/arxiv_2104_06108/`)

| Module | Sections / Labels | Key Content |
| :--- | :--- | :--- |
| `ControlTrajectories.lean` | §2 (`eq:rhs`, `eq:cost`) | Control-affine RHS, quadratic running cost, Carathéodory admissible trajectories, splicing, chain-rule FTC, uniqueness |
| `TrajectoryExistence.lean` | §2, §8.2 (`eq:rhs`) | Grönwall stability, short-time radius bounds, $L^2$-control density, global Carathéodory existence (state-Lipschitz and dissipative) |
| `BellmanValue.lean` | §2–§5, App. A (`eq:cost`, `eq:bellman`, `algo:pol_it_cont`, `eq:linear_interpolation`, `lem:v_cont_wrt_final`) | Bolza stage cost, value function $v^*$, $L^2(0, T; U)$ cost bridge, Bellman DPP, continuous backward time-grid recursion, linear interpolation, $1$-Lipschitz terminal stability |
| `ViscosityHJB.lean` | §2 (Thm. 2, `main.tex:407–417`) | HJB Hamiltonian, quadratic closed form, terminal-value viscosity sub/supersolutions, $C^1$ consistency, Bellman viscosity existence |
| `ViscosityHJBComparison.lean` | §2 (Thm. 2, `main.tex:407–417`) | Bardi–Da Lio / Crandall–Lions comparison principle, bounded-cost uniqueness, `EuclideanSpace ℝ (Fin 2)` non-vacuity witness |
| `ViscosityHJBNotes.lean` | §2 (`main.tex:388, 407–417`) | Non-coercive and coercive LQR counterexamples to `+\partial_t v^*`, refutation of control-independent growth, sharp coercivity repair |
| `GeneralViscosityHJB.lean` | §2 (Thm. 2, `main.tex:407–417`) | General nonlinear HJB Hamiltonian ($1 \le \sigma < \delta$), $L^\delta$ Carathéodory trajectories, global existence, Bellman DPP, control-affine bridge |
| `GeneralViscosityHJBExistence.lean` | §2 (Thm. 2, `main.tex:407–417`) | Sub/supersolution verification, spatial local Lipschitz, $(1 - \sigma / \delta)$-Hölder time continuity, joint continuity, Bellman viscosity existence |
| `GeneralViscosityHJBComparison.lean` | §2 (Thm. 2, `main.tex:407–417`) | General nonlinear Bardi–Da Lio comparison ($1 \le \sigma < \delta$, $0 < k \le \delta / (2\sigma)$), uniqueness, value characterization, non-quadratic ($\sigma = 2, \delta = 4$) witness |
| `ClosedLoopControl.lean` | §2, §4 (`eq:closed_loop`, `eq:feedback_cost`) | Coercive Lax–Milgram operator inverse `clmInv`, closed-loop trajectories and semigroup flows $\Phi_\tau^\alpha$, policy cost $\mathcal{J}^\alpha$ |
| `FeedbackPolicyIteration.lean` | §2–§4, §7 (`thm:optimality_condition`, `algo:pol_it_local`, `main.tex:998–1000`) | Optimal feedback law $\alpha^*$, classical HJB verification, Pontryagin Maximum Principle bridge, local policy iteration, Howard improvement |
| `RegressionErrorPropagation.lean` | §5–§6 (`algo:pol_it_disc`, `thm:error_propagation`) | Empirical risk minimization, discrete backward Bellman regression, linear $L^\infty$ error propagation & sharpness, $L^2 \to L^\infty$ bridge |
| `ExtendedHorizonControl.lean` | §7 (`sect:compare`, `fig:horizon`, `eq:regularizer2`) | Macro-stride open-loop error bounds, extended-horizon hybrid policy iteration, PINN-style control-regularized regression |
| `TensorTrainAnsatz.lean` | §6.1–§6.2 (`def:tensor_train`, `eq:V c`, Figs. 1–2) | Internal $(d - 1)$-rank TT bridge, parameter counts, Functional Tensor Train ansatz, order-4 TT witness, $L^2 \to L^\infty$ propagation |
| `TensorTrainALS.lean` | §6.3 (`fig:ALS`, `eq:regularizer`) | Left/right orthogonal cores, mixed-canonical Parseval identity, mixed-$H^2$ regularized loss, monotone ALS sweeps |
| `TensorTrainFeedback.lean` | §6.3–§6.4, App. B (`TT:algo:gradient`) | Mixed-Sobolev $W^{1,\infty}$ control error bounds, fast bidirectional-sweep TT feedback gradient & complexity dominance |
| `ParabolicBenchmarks.lean` | §8 (`eq:num_cost`, Test 1, Rem. 9, Test 2) | 1D Neumann Laplacian, Test 1 reaction–diffusion blow-up, Remark 9 (`5395`, `32370`, `5^32`), Test 2 Allen–Cahn dissipativity & $d = 32$ instantiation, LQR CARE baseline |

### Supporting Reusable Library Modules (`PaperLib/`)

* `PaperLib/Analysis/Sobolev/MixedBox.lean`: Tensor-product mixed-$H^2$ Sobolev norm on $d$-dimensional boxes $[a, b]^d$, orthonormal basis Parseval identities, and 1D Sobolev constant.
* `PaperLib/Analysis/Sobolev/MixedBoxEmbedding.lean`: Sickel–Ullrich continuous mixed-$H^2([a, b]^d) \hookrightarrow W^{1,\infty}([a, b]^d)$ embedding and box $L^2 \to L^\infty$ finite-dimensional equivalence.
* `PaperLib/NumericalAnalysis/LinearAlgebra/TensorTrain/MinimalRank.lean`: Minimal tensor-train bond rank under pointwise ordering and storage complexity counts.
* `PaperLib/NumericalAnalysis/LinearAlgebra/TensorTrain/FastGradient.lean`: Bidirectional prefix/suffix contraction sweeps for Functional Tensor Train evaluation and gradients ($\mathcal{O}(d m r^2)$ vs. $\mathcal{O}(d^2 m r^2)$).
* `PaperLib/NumericalAnalysis/LinearAlgebra/TensorTrain/AlternatingLeastSquares.lean`: Mixed-canonical left/right QR-orthogonalization, single-core matricization Parseval identity, and ALS risk monotonicity.
* `PaperLib/NumericalAnalysis/LinearAlgebra/TensorTrain/MixedSobolev.lean`: Mixed-$H^2$ Parseval and $W^{1,\infty}$ error bounds specialized to Functional Tensor Trains.
