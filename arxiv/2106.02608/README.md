# Influence Estimation and Maximization via Neural Mean-Field Dynamics (`arXiv:2106.02608v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Influence Estimation and Maximization via Neural Mean-Field Dynamics* by Shushan He, Hongyuan Zha, and Xiaojing Ye (`arXiv:2106.02608v1`).

## Source & Attribution

- **Title**: *Influence Estimation and Maximization via Neural Mean-Field Dynamics*
- **Author(s)**: Shushan He, Hongyuan Zha, Xiaojing Ye
- **Copyright**: Copyright © 2021 Shushan He, Hongyuan Zha, Xiaojing Ye (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.02608 (`arXiv:2106.02608v1`); arXiv cs.LG (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Shared Foundations

All formalizations are proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero additional axioms.

- **Formalized mathematical sections**: All mathematical definitions, theorems, propositions, optimal-control gradient characterizations, algorithmic updates, and relaxation results in Sections 1–3 and Appendices A.1–A.5 of `nmf_arxiv.tex` (`arXiv:2106.02608v1`).
- **Source statement repairs**: Three local mathematical statement discrepancies in `arXiv:2106.02608v1` (`thm:z_ode`/`eq:F`, `prop:rnn`/`eq:xh_h` and multi-mode decay, and `thm:infmax-grad`/`eq:infmax-NMF`) are explicitly disproved by standard-Lean-axioms counterexamples and proved in repaired exact form (see [Formalization Notes](#formalization-notes)).
- **Non-theorem empirical & survey sections**: Sections 4–6 (`sec:experiment`, `sec:related`, `sec:conclusion`) report synthetic/real-world PyTorch and MATLAB numerical experiments, literature review, and concluding remarks with no mathematical theorem statements.
- **Shared mathematical foundations**: Reuses `Matrix.IsMarkovGenerator`, `Matrix.isMarkovGenerator_iff`, `Matrix.isStochasticMatrix_exp_smul`, `Matrix.isMetzler_iff`, `ProbabilityTheory.IsProbDist`, `ProbabilityTheory.isProbDist_iff`, `ODE.koopmanGenerator`, `Dynamics.pontryaginHamiltonian`, `Optimization.metricProj`, `Optimization.metricProj_mem`, `Optimization.eq_metricProj_iff`, `Optimization.lipschitzWith_one_metricProj`, `BoxProjection.uniformBoxSimplexSet`, `BoxProjection.boxSimplexSet`, `BoxProjection.boxSimplexProj`, and `BoxProjection` geometric permanence / uniqueness lemmas from `PaperLib`, alongside `Mathlib` finite-state matrix exponentials, operator calculus, interval integrals, inner product spaces, ODE uniqueness, and Hilbert-space convex projection theory.

## Module Structure

- [`Papers/arxiv_2106_02608/Defs.lean`](Papers/arxiv_2106_02608/Defs.lean) — Core definitions:
  - `IsTransmissionMatrix`: nonnegative off-diagonal, zero-diagonal rate matrix $A$ (`A i j = α_{ji}`).
  - `sourceIndicator`, `sourceConfig`, `initDist`: seed indicator $\chi_S$, configuration $\xi_S$, and Dirac initial distribution.
  - `nodeInfectionRate`, `cicGenerator`, `stateProb`: continuous-time independent cascade (CIC) Markov generator $Q$ and exact configuration distribution $p(t) = e^{t Q^\top} \delta_{\xi_S}$.
  - `subsetMoment`, `nodeProb`, `influence`, `prodMoment`, `residualMoment`, `reconstructedMoment`: moments $x_I(t)$, marginal probabilities $x_i(t)$ (`eq:x`), influence $\sigma(t; \chi_S)$, product approximation $y_I(t)$, and residuals $e_I(t) = x_I(t) - y_I(t)$ (`eq:xy`).
  - `meanFieldDrift`, `paperResidualDrift`, `exactResidualDrift`, `cicMomentResidualDrift`, `ResidualSubset`, `residualExtend`, `cicMomentResidualReducedDrift`: streaming drift $f(x; A)$ (`eq:f`), printed vs. exact residual vector fields (`eq:F`), `|I| ≤ 1` invariance/zero-drift lemmas (`exactResidualDrift_of_card_le_one`), combined exact drift $\bar{f}(x, e)$ (`eq:z_ode`), and its exact $(2^n - n - 1)$-dimensional reduced restriction.
  - `expSumKernel`, `nmfVectorField`: convolution kernel $K(t) = \sum_l B_l e^{-t C_l}$ and coupled NMF ODE field (`eq:g`).
- [`Papers/arxiv_2106_02608/JumpProcess.lean`](Papers/arxiv_2106_02608/JumpProcess.lean) — Section 1.3, Section 2.1, Appendix A.1:
  - `cicGenerator_sum_mul`, `cicGenerator_row_sum`, `cicGenerator_isMarkovGenerator`, `cic_conditional_intensity_hasDerivAt`: Markov generator properties and conditional intensity (`eq:lambda`, `eq:lambda_exp`) on `{0, 1}^V`.
  - `stateProb_hasDerivAt`, `stateProb_apply_hasDerivAt`, `isProbDist_stateProb`, `sum_stateProb_eq_one`: Kolmogorov forward ODE, total probability conservation, and bounds `nodeProb_nonneg`, `nodeProb_le_one`, `influence_nonneg`, `influence_le_card`.
  - `subsetMoment_zero`, `nodeProb_zero`, `residualMoment_zero`, `cicMomentResidual_zero`, `cicMomentResidualReduced_zero`: initial conditions $z(0) = [\chi_S; 0]$.
  - `subsetMoment_hasDerivAt`, `nodeProb_hasDerivAt`, `residualMoment_hasDerivAt`, `cicMomentResidual_hasDerivAt`, `card_residualSubset`, `cicMomentResidualReduced_hasDerivAt`: exact moment and combined state-residual ODEs (`thm:z_ode`, `eq:z_ode`, repaired `eq:F`) both on `Finset V → ℝ` and on the exact $(2^n - n - 1)$-dimensional space `ResidualSubset V → ℝ`.
  - `paper_eq_F_counterexample`, `paper_eq_F_counterexample_proper`, `jumpProcess_nonvacuity`: 2-node and proper-subset 3-node counterexamples to printed `eq:F` and 3-node non-vacuity witness.
- [`Papers/arxiv_2106_02608/MoriZwanzig.lean`](Papers/arxiv_2106_02608/MoriZwanzig.lean) — Section 2.2, Appendix A.2:
  - `dyson_identity_algebra`, `dyson_identity`: Duhamel/Dyson operator expansion (`eq:dyson`).
  - `functional_eval_exp_orthogonal_eq_zero`, `orthogonal_projection_exp_orthogonal_eq_zero`, `moriZwanzig_operator_gle`, `moriZwanzig_eval_gle`, `moriZwanzig_projected_ode`, `moriZwanzig_projected_ode_of_zero_residual`, `cicKoopman_dyson`, `cicKoopman_moriZwanzig_gle`, `nodeProb_moriZwanzig_gle`, `moriZwanzig_nonvacuity`: operator-level Dyson identity and linear Markov-Koopman generalized Langevin equations on configuration observables.
  - `truncProj`, `orthProj`, `mzMemoryKernel`, `orthDynamics_vanish_on_resolved`, `nonlinear_moriZwanzig_gle`, `nonlinear_moriZwanzig_gle_of_contDiff`, `thm_mz_cic`, `thm_mz_cic_of_contDiff`, `thm_mz_cic_reduced`, `thm_mz_cic_fin3_nonvacuity`: nonlinear phase-space Liouville/Mori-Zwanzig GLE (`thm:mz`, `eq:mz`, `eq:phi_ode`) built on canonical `ODE.koopmanGenerator`, specializing directly to `meanFieldDrift` + memory convolution for `nodeProb A S` (including `C¹` variants deriving memory-kernel interval integrability and the $(2^n - n - 1)$-dimensional reduced formulation), together with a zero-hypothesis 3-node correlated cascade witness (`0 → 1 → 2`) having strictly nonzero residual correlation and memory integral.
- [`Papers/arxiv_2106_02608/DelayReduction.lean`](Papers/arxiv_2106_02608/DelayReduction.lean) — Section 2.3, Appendix A.3:
  - `convIntegral_hasDerivAt`, `convIntegral_hasDerivAt_of_zero`, `prop_rnn_equiv_general`: Volterra Leibniz rule with repaired boundary term $K(t)\chi_S$ and exact DDE-to-coupled-system equivalence (`prop:rnn`, `eq:dde`, `eq:xh`).
  - `expKernel_hasDerivAt`, `expKernel_ode_iff`, `expSumKernel_mode_hasDerivAt`, `expSumKernel_hasDerivAt`, `nmf_dde_iff_ode`, `nmf_multimode_dde_iff_ode`: exact non-delay ODE reductions for commuting single-mode and multi-mode exponential kernels (`prop:rnn`, `eq:g`).
  - `prop_rnn_boundary_counterexample`, `prop_rnn_multimode_counterexample`, `delayReduction_nonvacuity`: counterexamples to literal `eq:xh_h` (at every $t \in \mathbb{R}$) and multi-mode `prop:rnn` (on a non-degenerate 2-node directed cascade), plus non-vacuity witness.
- [`Papers/arxiv_2106_02608/OptimalControl.lean`](Papers/arxiv_2106_02608/OptimalControl.lean) — Section 2.4, Appendix A.4:
  - `controlHamiltonian`, `controlHamiltonian_eq_pontryaginHamiltonian`, `hasGradientAt_controlHamiltonian`: control Hamiltonian (`eq:hamiltonian`) defined via canonical `Dynamics.pontryaginHamiltonian` and its parameter gradient.
  - `adjoint_ibp_smooth`, `adjoint_ibp_smooth_inner`, `flow_fderiv_integral_ode`, `sensitivity_ode_of_contDiffOn`, `pmp_gradient_of_sensitivity`, `pmp_gradient_smooth`, `backward_accumulator_eq_gradient`, `pmp_backward_accumulator_gradient`, `pmp_stationarity_of_isLocalMin`, `pmp_optimal_hamiltonian_integral_eq_zero`, `pmp_optimal_hamiltonian_eq_zero`: continuous-time Pontryagin/adjoint gradient, backward accumulator, and stationarity (`thm:pmp`, `eq:grad-P`, `eq:ode-p`, `eq:ode-ptheta`).
  - `piecewise_adjoint_ibp`, `piecewise_adjoint_gradient`, `piecewise_adjoint_gradient_with_init`, `piecewise_adjoint_gradient_smooth_flow`, `hasGradientAt_negLogCoord`: Dirac jump-time adjoint gradient updates (`eq:rl`, `eq:back_theta`, `eq:back_p`, `alg:nmf`), including sensitivity derived directly from `C¹` ODE flows.
  - `NMFState`, `nmfFieldHilbert`, `nmfTerminalCostate`, `nmfXCoord`, `nmf_pmp_gradient_jump`, `ceTransMatrix`, `nmf_pmp_fin2_nonvacuity`, `nmf_pmp_gradient_jump_nonvacuity`: Hilbert-space NMF optimal-control instantiation wired directly to ODE sensitivity and explicit `Fin 2` witnesses (both smooth and with an interior Dirac log-intensity jump).
- [`Papers/arxiv_2106_02608/InfluenceMaximization.lean`](Papers/arxiv_2106_02608/InfluenceMaximization.lean) — Sections 1.4 & 3, Appendix A.5:
  - `cappedSimplex`, `infmaxRegularizer`, `infmaxRegularizer_eq_zero_iff`, `sourceIndicator_mem_cappedSimplex`, `relaxedInfmaxLoss`, `discrete_infmax_le_neg_relaxed`, `hasGradientAt_infmaxRegularizer`: capped simplex $U$, binary regularizer, and continuous relaxation bound (`eq:im`, `eq:im_control`, `eq:im_relax`).
  - `cappedSimplex_convex`, `cappedSimplex_isClosed`, `cappedSimplex_isBounded`, `cappedSimplex_isCompact`, `cappedSimplex_nonempty_iff`, `exists_unique_cappedSimplex_proj`, `cappedSimplexProj`, `cappedSimplexProj_eq_boxSimplexProj`, `cappedSimplexProj_variational_iff`, `cappedSimplexProj_nonexpansive`, `infmaxPGDStep`, `infmaxPGDStep_fixedPoint_iff`: capped-simplex QP projection (`eq:im_qp`) via `Optimization.metricProj` and `BoxProjection.boxSimplexProj`, plus KKT fixed-point characterization (`alg:nmf_infmax`).
  - `thm_infmax_grad_counterexample`, `thm_infmax_grad_counterexample_nonvacuity`: counterexample to the literal forward ODE in `thm:infmax-grad` (`eq:infmax-NMF`).
  - `infmax_grad_repaired`, `infmax_grad_repaired_nonvacuity`, `infmax_grad_constant_decoupled_eq_forward`, `infmax_grad_constant_decoupled`: repaired full-state backward adjoint gradient (with 2-node witness) and the decoupled constant-Jacobian regime where forward propagation matches.

## Formalization Notes

### Source Statement Discrepancies and Repairs (`arXiv:2106.02608v1`)

This section records three local statement discrepancies observed while formalizing *Influence Estimation and Maximization via Neural Mean-Field Dynamics* (`arXiv:2106.02608v1`) against `nmf_arxiv.tex`, together with standard-Lean-axioms counterexamples and repaired formalizations in `Papers.arxiv_2106_02608`.

### 1. Subset residual ODE `f_I(x, e)` (`thm:z_ode`, `eq:F`)

- **Source location**: `nmf_arxiv.tex:256` (`eq:F` in `thm:z_ode`) and `nmf_arxiv.tex:1147-1156` (`subsec:pf_z_ode`, `eq:xI1`–`eq:xI2`).
- **Discrepancy**: For a node subset $I \subseteq V$ with $|I| \ge 2$, the derivative of the joint indicator product $\prod_{i \in I} X_i(t)$ receives transition contributions whenever a single healthy node $i \in I$ becomes infected from any infected neighbor $j \neq i$ (whether $j \in I \setminus \{i\}$ or $j \notin I$).
  1. When $j \in I \setminus \{i\}$ is already infected, infecting $i$ flips the indicator of $I$ from $0$ to $1$ with probability $x_{I \setminus \{i\}} - x_I$, contributing $\sum_{i \in I} \sum_{j \in I \setminus \{i\}} \alpha_{ji} (x_{I \setminus \{i\}} - x_I)$ — a term omitted in `eq:F` and `eq:xI1`.
  2. When $j \notin I$ infects $i \in I$, both $j$ and $I \setminus \{i\}$ must be infected while $i$ is not, giving probability $x_{(I \setminus \{i\}) \cup \{j\}} - x_{I \cup \{j\}}$ rather than $x_I - x_{I \cup \{j\}}$.
- **Counterexamples (`Papers.arxiv_2106_02608.paper_eq_F_counterexample` and `paper_eq_F_counterexample_proper`)**:
  - On `V = Fin 2` with single directed edge `0 → 1` (`A 1 0 = 1`), seed set `S = {0}`, and `I = Finset.univ` at `t = 0`, `exactResidualDrift` equals `0` whereas `paperResidualDrift` equals `-1`, yielding `¬ HasDerivAt (fun s ↦ residualMoment A S s I) (paperResidualDrift ...) 0`.
  - On `V = Fin 3` with single directed edge `2 → 1` (`A 1 2 = 1`), seed set `S = {0, 2}`, and proper subset `I = {0, 1} ⊊ Finset.univ` (no edges inside `I`), `exactResidualDrift` equals `0` whereas `paperResidualDrift` equals `-1`.
- **Repaired formalization**: `exactResidualDrift` and `cicMomentResidualDrift` in `Papers/arxiv_2106_02608/Defs.lean`, and `Papers.arxiv_2106_02608.residualMoment_hasDerivAt` / `cicMomentResidual_hasDerivAt` in `Papers/arxiv_2106_02608/JumpProcess.lean`.

### 2. Volterra convolution Leibniz term and multi-mode exponential-sum reduction (`prop:rnn`, `eq:xh_h`)

#### 2(a). Missing boundary term `K(t) χ_S` in `eq:xh_h`

- **Source location**: `nmf_arxiv.tex:327` (`eq:xh_h` in `prop:rnn`) and `nmf_arxiv.tex:1268-1281` (`subsec:pf_rnn`).
- **Discrepancy**: Defining $h(t) = \int_0^t K(t-s) x(s)\,ds$ with $x(0) = \chi_S$ and extending $x(t) = 0$ for $t < 0$ introduces a jump discontinuity of height $\chi_S$ at $t = 0$ whenever $S \neq \emptyset$. Under Leibniz differentiation,
  $$h'(t) = K(t) \chi_S + \int_0^t K(t-s) x'(s)\,ds,$$
  so the literal formula $h'(t) = \int_0^t K(t-s) x'(s)\,ds$ in `eq:xh_h` holds when $x(0) = 0$ (`convIntegral_hasDerivAt_of_zero`) but omits $K(t) \chi_S$ when $S \neq \emptyset$.
- **Counterexample (`Papers.arxiv_2106_02608.prop_rnn_boundary_counterexample`)**: On `V = Fin 2` with `A = !![0, 0; 1, 0]`, `S = {0}`, and constant identity kernel `K(t) = 1`, `x(0) = (1, 0)` gives `h'(t) ≠ ∫₀ᵗ K(t-s) f(x(s); A) ds` for every `t : ℝ` (including all interior times `t > 0`).
- **Repaired formalization**: `Papers.arxiv_2106_02608.convIntegral_hasDerivAt` and `Papers.arxiv_2106_02608.prop_rnn_equiv_general` in `Papers/arxiv_2106_02608/DelayReduction.lean`.

#### 2(b). Multi-mode exponential-sum kernel ODE (`prop:rnn`, $L \ge 2$)

- **Source location**: `nmf_arxiv.tex:331` (`prop:rnn`) and `nmf_arxiv.tex:1282` (`subsec:pf_rnn`).
- **Discrepancy**: For $K(t) = \sum_{l=1}^L B_l e^{-C_l t}$ with $B_l C_l = C_l B_l$ and $L \ge 2$, decomposing $h(t) = \sum_{l=1}^L h_l(t)$ with $h_l(t) = \int_0^t B_l e^{-(t-s)C_l} x(s)\,ds$ gives modewise ODEs $h_l'(t) = B_l x(t) - C_l h_l(t)$ and total derivative $h'(t) = \sum_{l=1}^L (B_l x(t) - C_l h_l(t))$, rather than $\sum_{l=1}^L (B_l x(t) - C_l h(t))$ using the summed variable $h(t)$. (Section 2.4 of the paper specializes to the single-mode case $L = 1$ at `nmf_arxiv.tex:336`, where `expKernel_hasDerivAt`, `expKernel_ode_iff`, and `nmf_dde_iff_ode` hold unconditionally even when $x(0) \neq 0$.)
- **Counterexample (`Papers.arxiv_2106_02608.prop_rnn_multimode_counterexample`)**: On `V = Fin 2` with `A = !![0, 0; 1, 0]`, `S = {0}`, `L = Fin 2`, `B 0 = B 1 = 1`, `C 0 = 0`, `C 1 = 1`, and `x t = ![1, 1 - exp (-t)]`, at `t = 1` the true derivative at coordinate `0` is `1 + exp (-1)` whereas $\sum_l (B_l x(1) - C_l h(1))$ evaluates to `exp (-1)`.
- **Repaired formalization**: `Papers.arxiv_2106_02608.expSumKernel_mode_hasDerivAt`, `expSumKernel_hasDerivAt`, and `nmf_multimode_dde_iff_ode` in `Papers/arxiv_2106_02608/DelayReduction.lean`.

### 3. Forward-ODE gradient formula for influence maximization (`thm:infmax-grad`, `eq:infmax-NMF`)

- **Source location**: `nmf_arxiv.tex:547-561` (`thm:infmax-grad`, `eq:infmax-NMF`) and `nmf_arxiv.tex:1355-1386` (`subsec:pf_infmax-grad`).
- **Discrepancy**: The theorem claims that solving the forward $n$-dimensional ODE $s'(t) = \nabla_x g_x(m(t); \theta)^\top s(t)$ with $s(0) = \mathbf{1}$ satisfies $\nabla_u L(u) = \nabla_u \mathcal{R}(u) - s(T)$. In general:
  1. Forward propagation of $M(t)^\top$ reverses the time-ordered matrix product relative to the backward adjoint ODE $p'(t) = -D_m g(m(t))^\dagger p(t)$ with terminal condition $p(T) = (\mathbf{1}, 0)$ (and the $h$-memory coordinate is coupled to $x$ when $B \neq 0$ or $\partial_h \varepsilon \neq 0$).
  2. The analytic formula $\exp(\int_0^T M(t)\,dt)$ used in `subsec:pf_infmax-grad` does not hold when the Jacobians $\{M(t)\}_{t \in [0, T]}$ fail to commute across times $t$.
- **Counterexample (`Papers.arxiv_2106_02608.thm_infmax_grad_counterexample` and `thm_infmax_grad_counterexample_nonvacuity`)**: On `V = Fin 2` with directed cascade `0 → 1` (`ceTransMatrix`), `eps = 0`, `B = C = 0`, `T = 2`, seed `u₀ = (1/2, 1/2) ∈ cappedSimplex (Fin 2) 1`, and `R = infmaxRegularizer` (or any differentiable `R`), the exact influence gradient is `(1 + exp (-1), exp (-1))` whereas every solution of the forward ODE gives `s(2) = (1 + (1 - exp (-2))/2, exp (-1))`, which differs strictly in the first coordinate since `exp (-1) < (1 - exp (-2))/2`.
- **Repaired formalization and valid regime**:
  - `Papers.arxiv_2106_02608.infmax_grad_repaired` and `infmax_grad_repaired_nonvacuity` prove the exact gradient `∇ R(u) - (p 0).fst` from the full-state backward adjoint ODE on `NMFState V` with terminal value `nmfTerminalCostate V = (1, 0)` and verify it on the 2-node witness.
  - `Papers.arxiv_2106_02608.infmax_grad_constant_decoupled_eq_forward` and `infmax_grad_constant_decoupled` prove that in the decoupled constant-Jacobian regime (`D_x g_x = M` constant), time reversal yields `p_x(0) = s(T)` and `HasGradientAt L (∇ R(u) - s(T)) u`.
