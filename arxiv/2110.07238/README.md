# On the Difficulty of Learning Chaotic Dynamics with RNNs (`arXiv:2110.07238v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, propositions, theorems, corollaries, and
proofs in Jonas M. Mikhaeil, Zahra Monfared, and Daniel Durstewitz, *On the difficulty of learning
chaotic dynamics with RNNs* (`arXiv:2110.07238v3`, NeurIPS 2022).

## Source & Attribution

- **Title**: *On the difficulty of learning chaotic dynamics with RNNs*
- **Author(s)**: Jonas M. Mikhaeil, Zahra Monfared, Daniel Durstewitz
- **Copyright**: Copyright © 2021 Jonas M. Mikhaeil, Zahra Monfared, Daniel Durstewitz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.07238 (`arXiv:2110.07238v3`); arXiv cs.LG (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (including `## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Coverage

- **Formalized mathematical scope**: Covers all mathematical definitions, intermediate lemmas,
  theorems, propositions, corollaries, and analytical derivations in Section 3, Section 4.1, and
  Appendices A.1--A.3 and A.7 of `neurips_2022.tex` (`arXiv:2110.07238v3`).
- **Statement repairs**: Five compiled claims/equations in `arXiv:2110.07238v3` (Theorem 1(i)/(iii)
  on switching hyperplanes, Theorem 2(ii) parameter/readout coupling, Theorem 4(ii) singular early
  Jacobians, Proposition 2 positive-bias unitary RNNs, and Appendix A.7 non-strict forcing index
  truncation) require explicit regularity or coupling hypotheses; each is paired with a compiling
  counterexample on genuine RNN carriers and a sharp repaired theorem under standard Lean axioms,
  documented under `## Formalization Notes` below.
- **Empirical benchmark & prose-remark boundary**: Sections 4.2--4.3 and Appendices A.4--A.6 report
  numerical training sweeps and empirical reconstruction plots on simulated ODE/DDE trajectories
  (Lorenz, Duffing, Rössler, Mackey--Glass) and observational weather/EEG datasets without
  mathematical theorems or proofs, and are outside the formal theorem inventory. A brief prose
  remark at the end of Section 3.2 (`neurips_2022.tex:478`) also notes that Theorem 2 of Schmidt et
  al. ("doubly bounded" gradients) extends similarly in Appendix A.2.1, where no corresponding
  theorem or proof appears in the compiled source.

## Module Map

All declarations live in `namespace Papers.arxiv_2110_07238` across the standalone modules under
[`Papers/arxiv_2110_07238/`](Papers/arxiv_2110_07238/):

| Module | Source Sections (`neurips_2022.tex`) | Principal Contents |
| :--- | :--- | :--- |
| [`Architectures.lean`](Papers/arxiv_2110_07238/Architectures.lean) | §3.1, App. A.1.1, A.1.3--A.1.6 | Autonomous lifting `liftNonAut`, `StandardRNN`, `PLRNN`, `lstmVecStep` (`NeuralNetwork.LstmCell`), `GRUCell`, unified `RNN`, `modReLU`, and `UnitaryRNN`, with $C^k$/Lipschitz regularity and $M = 2$ instantiations. |
| [`DynamicalSystems.lean`](Papers/arxiv_2110_07238/DynamicalSystems.lean) | §3.1, §4.1, App. A.1.2--A.1.4 | Ordered operator/matrix products (`clmProd`, `matProd`), trajectory chain rules, BPTT recursions and series expansions (`bpttTangent_eq_sum`, `hasFDerivAt_paramOrbit`, `hasFDerivAt_totalLoss`, `StandardRNN.hasFDerivAt_withBias`, `hasFDerivAt_lstmHiddenStepLoss`), `HasTopLyapunovExp`, `predictabilityTime`, and Furstenberg--Kesten bridge `ergodic_ae_hasTopLyapunovExpCLM`. |
| [`PeriodicProductDecay.lean`](Papers/arxiv_2110_07238/PeriodicProductDecay.lean) | App. A.2.1 | Spectral-radius operator-norm decay (`norm_pow_le_of_spectralRadius_lt_one`), periodic subproduct bounds, and perturbation stability (`norm_clmSubProd_le_of_tendsto`). |
| [`CyclesAndFixedPoints.lean`](Papers/arxiv_2110_07238/CyclesAndFixedPoints.lean) | §3.2, App. A.2.1 | Cyclic phase-locking (`cyclic_orbit_tendsto_phase`), Theorem 1(i) (`general_map_cycle_jacobian_decay`, `rnn_cycle_jacobian_decay`, Remark 1), and Theorem 1(ii) (`bpttTangent_periodic_block_sum_bound`, `bpttTangent_cycle_bounded`, `smooth_cycle_bptt_and_loss_bounded`, `StandardRNN.cycle_bptt_and_loss_bounded`, `GRUCell.cycle_bptt_and_loss_bounded`, `lstm_cycle_bptt_and_loss_bounded`). |
| [`CyclesAndQuasiPeriodicity.lean`](Papers/arxiv_2110_07238/CyclesAndQuasiPeriodicity.lean) | §3.2, §3.4, App. A.2.1, A.2.3 | Repaired Theorem 1(iii) (`plrnn_basin_eventually_same_region`, `plrnn_cycle_region_jacobian_and_bptt_bounded`, `plrnn_cycle_fderiv_le_of_differentiableAt`, `plrnn_cycle_jacobian_and_bptt_bounded`, `PLRNN.cycle_bptt_and_loss_bounded`), Remark 2 (`liftNonAut_cycle_jacobian_and_bptt`), and Theorem 3 (`quasiPeriodic_clmProd_bounds`, `rnn_quasiPeriodic_iterate_bounds`, `quasiPeriodic_ergodic_ae_bounds`). |
| [`ChaosAndGeneralCriteria.lean`](Papers/arxiv_2110_07238/ChaosAndGeneralCriteria.lean) | §3.3, App. A.1.4, A.1.6, A.2.2, A.3.1 | Theorem 2(i) & Remarks 3--5 (`rnn_tendsto_norm_fderiv_iterate_atTop`, `ergodic_ae_tendsto_norm_clmSubProd_atTop`), repaired Theorem 2(ii) deriving divergence directly from `HasTopLyapunovExpCLM` (`tendsto_norm_bpttVecTangent_and_loss_atTop_of_noncancellation`, `tendsto_norm_bpttTangent_and_loss_atTop_of_noncancellation`, `tendsto_bpttVecTangent_and_loss_real_of_hasTopLyapunovExpCLM`, `tendsto_norm_bpttTangent_and_loss_atTop_of_noncontracting`, `tendsto_norm_bpttVecTangent_nonnegMatrix_atTop`), Proposition 1 (`lstm_tendsto_root_fderiv_iterate_of_hasTopLyapunovExpCLM`, `lstm_ergodic_ae_tendsto_root`, `lstm_ergodic_ae_tendsto_root_nonvacuous`), repaired Proposition 2 (`UnitaryRNN.lyapunov_nonpos_of_nonpos_bias`), and Corollary 1 (`StandardRNN.one_lt_weight_mul_of_hasTopLyapunovExp`, `tanh`/`sigmoid` corollaries). |
| [`ChaosFullParamGradient.lean`](Papers/arxiv_2110_07238/ChaosFullParamGradient.lean) | §3.3, App. A.2.2 | Unconditional full-bias surjective Theorem 2(ii) (`StandardRNN.tendsto_fderiv_paramOrbit_bias_and_stepLoss_atTop`, `witnessSaddleRNN_full_bias_diverge`) and coordinate-wise weight-entry pigeonhole divergence (`StandardRNN.exists_weightEntry_forcing_unbounded_of_hasTopLyapunovExp`) derived directly from `HasTopLyapunovExp` (`0 < λ`). |
| [`GeneralGradientCriteria.lean`](Papers/arxiv_2110_07238/GeneralGradientCriteria.lean) | App. A.3.2 | Theorem 4(i)--(iii): summable-Jacobian bounds (`norm_bpttTangent_le_mul_exp_tsum`), repaired Wedderburn infinite-product invertibility (`wedderburn_converges_and_isUnit`, `StandardRNN.wedderburn_tanh`, `StandardRNN.wedderburn_sigmoid`), and log-norm divergence vanishing (`tendsto_clmProd_zero_of_sum_log_atBot`). |
| [`SparseForcing.lean`](Papers/arxiv_2110_07238/SparseForcing.lean) | §4.1, App. A.7 | Normal-equation pseudo-inverse (`normalEquationInverse`, `norm_sq_invertObservationVec_le`), sparse teacher forcing (`sparseForcedStep`, `mseStepLoss`), predictability-time calibration (`exp_predictabilityTime_mul`), and repaired BPTT truncation (`lastForcedStrict`, `hasFDerivAt_sparseForcedTotalLoss_truncated`, `norm_bpttTangent_le_of_predictabilityTime`, `norm_clmProd_le_two_mul_of_envelope_le_predictabilityTime`, `HasTopLyapunovExpCLM.exists_envelope_and_predictabilityTime_bound`, `norm_bpttTangent_le_of_predictabilityTime_blockBound`, `norm_bpttTangent_le_of_subproductEnvelope_predictabilityTime`). |
| [`ErrataCycleHyperplane.lean`](Papers/arxiv_2110_07238/ErrataCycleHyperplane.lean) | §3.2, App. A.2.1 | Counterexample `erratum1_plrnn_cycle_on_hyperplane` (`cePLRNNCycle : PLRNN 1 2`) for Theorem 1(i) & (iii) when the cycle meets a switching hyperplane. |
| [`ErrataCycleAndChaos.lean`](Papers/arxiv_2110_07238/ErrataCycleAndChaos.lean) | §3.3, App. A.2.2 | Irrational-seed (`erratum2_plrnn_chaos_irrational`) and 2D Lebesgue-a.e. (`erratum2_plrnn_chaos_ae`) counterexamples on `cePLRNNChaos : PLRNN 1 2` for Theorem 2(ii). |
| [`ErrataUnitaryAndTruncation.lean`](Papers/arxiv_2110_07238/ErrataUnitaryAndTruncation.lean) | App. A.1.6, A.3.2, A.7 | Counterexamples `erratum3_wedderburn_singular_step` (Theorem 4(ii)), `erratum4_unitaryRNN_positive_bias_chaos` (Proposition 2 for positive bias), and `erratum5_loss_truncation_nonstrict_mismatch` (Appendix A.7 non-strict `≤ t` truncation). |

## Formalization Notes

Five mathematical statement discrepancies in `neurips_2022.tex`
(`arXiv:2110.07238v3`) are paired below with compiling Lean 4 counterexamples on genuine
`PLRNN`, `UnitaryRNN`, and `StandardRNN` carriers and sharp repaired theorems proved under standard
Lean axioms.

### 1. Theorem 1(i) & (iii): Cycles Intersecting PLRNN Switching Hyperplanes

- **Compiled source location**: `neurips_2022.tex`, Section 3.2, Theorem 1 (lines 379--387) and
  Appendix A.2.1 (lines 1753--1767).
- **Source statement**: For an RNN $F_{\boldsymbol\theta} \in \mathcal{R}$ converging to a stable
  fixed point or $k$-cycle $\Gamma_k$ ($k \ge 1$) with basin of attraction $\mathcal{B}_{\Gamma_k}$,
  and every $\mathbf{z}_1 \in \mathcal{B}_{\Gamma_k}$, (i) $\frac{\partial \mathbf{z}_T}{\partial
  \mathbf{z}_1} \to 0$ exponentially as $T \to \infty$, and (iii) for the PLRNN, both
  $\lVert\frac{\partial \mathbf{z}_T}{\partial \theta}\rVert$ and
  $\lVert\frac{\partial \mathcal{L}_T}{\partial \boldsymbol\theta}\rVert$ remain bounded as
  $T \to \infty$. In Appendix A.2.1 (lines 1754--1755), the proof deduces from
  $\mathbf{z}_{t_{k\tilde n + s}} \to \mathbf{z}_{t^{*k}-s}$ that both points eventually lie in the
  same linear orthant sub-region, so $\mathbf{W}_{\Omega(t_{k\tilde n + s})} =
  \mathbf{W}_{\Omega(t^{*k}-s)}$.
- **Discrepancy**: The active indicator $d_m(z) = \mathbf{1}_{z_m > 0}$ (`neurips_2022.tex` line
  1150) is discontinuous along the switching hyperplanes $\{z_m = 0\}$. When $\Gamma_k$ intersects
  $\{z_m = 0\}$, an orbit in $\mathcal{B}_{\Gamma_k}$ can approach $\Gamma_k$ entirely from inside
  an open orthant $\{z_m > 0\}$ whose linear matrix $\mathbf{W}_\Omega$ has an unstable eigenvalue
  $> 1$ in a direction transverse to the converging trajectory, while $\mathbf{W}_\Omega$ evaluated
  at $\Gamma_k$ has spectral radius $< 1$. Furthermore, even when $\Gamma_k$ avoids $\{z_m = 0\}$,
  exact Fréchet differentiability of $F^T$ at $\mathbf{z}_1$ requires the transient orbit of
  $\mathbf{z}_1$ to avoid the switching hyperplanes $\{z_m = 0\}$ (`hoff_z₁`), since a transient hit
  creates a ReLU kink.
- **Lean counterexample**: `Papers.arxiv_2110_07238.cePLRNNCycle` and
  `Papers.arxiv_2110_07238.erratum1_plrnn_cycle_on_hyperplane` in
  [`ErrataCycleHyperplane.lean`](Papers/arxiv_2110_07238/ErrataCycleHyperplane.lean). On `cePLRNNCycle : PLRNN 1 2` with
  $\mathbf{A} = 0$, $\mathbf{W} = \begin{pmatrix} 7/8 & -3/8 \\ -3/8 & 7/8 \end{pmatrix}$,
  $\mathbf{C} = 0$, and $\mathbf{h} = 0$, the origin $\mathbf{0}$ is a globally attracting fixed
  point ($\mathcal{B}_{\{\mathbf{0}\}} = \mathbb{R}^2$) with `regionMatrix 0 = 0` (spectral radius
  $0 < 1$). Yet from $\mathbf{z}_1 = (1, 1) \in \mathcal{B}_{\{\mathbf{0}\}}$, the trajectory is
  $\mathbf{z}_{t+1} = (1/2)^t (1, 1) \in (0, \infty)^2$, where $\mathbf{W}$ has eigenvalues $1/2$
  and $5/4 > 1$, so $\lVert D(F^T)(\mathbf{z}_1)\rVert = (5/4)^T \to \infty$, and both the BPTT
  parameter tangent $\lVert\partial \mathbf{z}_T / \partial w_{00}\rVert$ and the full-rank MSE
  step-loss gradient $|\partial \mathcal{L}_T / \partial w_{00}|$ diverge to $\infty$.
- **Repaired Lean theorems**: Whenever every point of $\Gamma_k$ avoids the switching hyperplanes
  (`∀ i m, ((p.step s)^[i.1] z₀) m ≠ 0`),
  `Papers.arxiv_2110_07238.plrnn_basin_eventually_same_region`,
  `Papers.arxiv_2110_07238.plrnn_cycle_region_jacobian_and_bptt_bounded`, and
  `Papers.arxiv_2110_07238.plrnn_cycle_fderiv_le_of_differentiableAt` in
  [`CyclesAndQuasiPeriodicity.lean`](Papers/arxiv_2110_07238/CyclesAndQuasiPeriodicity.lean) prove exact eventual orthant
  locking, exponential region-matrix product decay, uniform region BPTT and loss-gradient bounds,
  and exponential `fderiv` decay whenever `(p.step s)^[T]` is differentiable at `z₁` (even when
  transient iterates hit $\{z_m = 0\}$); when the orbit of `z₁` also avoids switching hyperplanes
  (`hoff_z₁ : ∀ t m, ((p.step s)^[t] z₁) m ≠ 0`),
  `Papers.arxiv_2110_07238.plrnn_cycle_jacobian_and_bptt_bounded` and
  `Papers.arxiv_2110_07238.PLRNN.cycle_bptt_and_loss_bounded` additionally certify exact
  `HasFDerivAt` and `HasDerivAt` formulas and bounds for all `T` (jointly witnessed on `M = 2` by
  `Papers.arxiv_2110_07238.witnessStablePLRNN_cycle_witness`).

### 2. Theorem 2(ii): Parameter Tangents and Loss Gradients on Chaotic Attractors

- **Compiled source location**: `neurips_2022.tex`, Section 3.3, Theorem 2 (lines 513--521) and
  Appendix A.2.2 (lines 1776--1838).
- **Source statement**: If an RNN $F_{\boldsymbol\theta} \in \mathcal{R}$ has a chaotic attractor
  $\Gamma^*$ with basin $\mathcal{B}_{\Gamma^*}$, then for almost every $\mathbf{z}_1 \in
  \mathcal{B}_{\Gamma^*}$, (ii) the tangent vector $\frac{\partial \mathbf{z}_T}{\partial \theta}$
  and the loss gradient $\frac{\partial \mathcal{L}_T}{\partial \theta}$ diverge as $T \to \infty$.
  Appendix A.2.2 argues from $\lVert\mathbf{L}_T\rVert \to \infty$ that some matrix entry
  $l^{(T_n)}_{mk}$ diverges, asserts $\frac{\partial^+ \mathbf{z}^*_{N-1}}{\partial \theta} \ne 0$
  (line 1798), and concludes that the full BPTT sum $\sum_t (\prod \mathbf{J}^*) \partial^+
  \mathbf{z}^*_{T-t}/\partial \theta$ and $\frac{\partial \mathcal{L}_T}{\partial \theta}$ diverge.
- **Discrepancy**: Even when an orbit is bounded, smooth, non-asymptotically-periodic, and has a
  strictly positive top Lyapunov exponent $\lambda > 0$ on an open basin of positive Lebesgue
  measure, a specific scalar parameter $\theta$ can (a) act solely on a contracting subspace
  invariant under $\mathbf{J}_t$ (so $\partial^+ \mathbf{z}_t / \partial \theta \ne 0$ at every
  step while $\lVert\partial \mathbf{z}_T / \partial \theta\rVert$ stays uniformly bounded and the
  full-rank MSE gradient $\partial \mathcal{L}_T / \partial \theta \to 0$), (b) feed through an
  inactive ReLU coordinate ($\partial^+ \mathbf{z}_t / \partial \theta \equiv 0$), or (c) lie in
  the kernel of a rank-deficient observation readout $\partial \mathcal{L}_T / \partial
  \mathbf{z}_T$.
- **Lean counterexample**: `Papers.arxiv_2110_07238.cePLRNNChaos`,
  `Papers.arxiv_2110_07238.erratum2_plrnn_chaos_irrational`, and
  `Papers.arxiv_2110_07238.erratum2_plrnn_chaos_ae` in
  [`ErrataCycleAndChaos.lean`](Papers/arxiv_2110_07238/ErrataCycleAndChaos.lean). On `cePLRNNChaos : PLRNN 1 2` implementing
  $F(x, y) = (1 - \frac{3}{2}|x|, \frac{1}{2} y)$, the open set $(-2, 2) \times \mathbb{R}$ has
  positive 2D Lebesgue measure and converges to the bounded invariant set $\Gamma^* = [-1/2, 1]
  \times \{0\}$. For Lebesgue-almost every $(x_1, y_1) \in (-2, 2) \times \mathbb{R}$ (and
  explicitly at $(\sqrt{2}/3, \pm 1)$), the trajectory avoids $\{z_m = 0\}$, is bounded and not
  asymptotically periodic, and has top Lyapunov exponent $\ln(3/2) > 0$ with
  $\lVert D(F^T)(\mathbf{z}_1)\rVert = (3/2)^T \to \infty$. Nevertheless: for $\theta = h_2$,
  $\partial^+ \mathbf{z}_t / \partial h_2 = \mathbf{e}_2 \ne 0$ for all $t$, yet
  $\lVert\partial \mathbf{z}_T / \partial h_2\rVert < 2$ uniformly and the full-rank MSE gradient
  satisfies $|\partial \mathcal{L}_T / \partial h_2| \to 0$; for readout $\mathbf{B} = (0, 1)$,
  $\partial \mathcal{L}_T / \partial h_1 = 0$ for all $T$; and on $(-2, 2) \times (-\infty, 0)$,
  $\partial \mathbf{z}_T / \partial w_{01} = 0$ and $\partial \mathcal{L}_T / \partial w_{01} = 0$.
- **Repaired Lean theorems**: All repaired Theorem 2(ii) forms derive Jacobian/subproduct
  divergence directly from `HasTopLyapunovExp` / `HasTopLyapunovExpCLM` (`0 < λ`), without
  assuming `hdiv`:
  - Surjective step parameter Jacobian `Function.Surjective (Dθ r)` (no directional coupling
    hypothesis, proved via the Open Mapping Theorem `norm_le_mul_norm_comp_of_surjective`):
    `Papers.arxiv_2110_07238.tendsto_norm_bpttTangent_and_loss_atTop_of_noncancellation` in
    [`ChaosAndGeneralCriteria.lean`](Papers/arxiv_2110_07238/ChaosAndGeneralCriteria.lean) and full bias-vector `b ∈ ℝ^M`
    theorem `Papers.arxiv_2110_07238.StandardRNN.tendsto_fderiv_paramOrbit_bias_and_stepLoss_atTop`
    (witnessed on `M = 2` by `witnessSaddleRNN_full_bias_diverge`) in
    [`ChaosFullParamGradient.lean`](Papers/arxiv_2110_07238/ChaosFullParamGradient.lean).
  - Weight-entry coordinate pigeonhole (`∃ m k, ...` unbounded propagated forcing with zero `hdir`):
    `Papers.arxiv_2110_07238.StandardRNN.exists_weightEntry_forcing_unbounded_of_hasTopLyapunovExp`
    in [`ChaosFullParamGradient.lean`](Papers/arxiv_2110_07238/ChaosFullParamGradient.lean).
  - Scalar 1D (`E = ℝ`) without `hdir`: `Papers.arxiv_2110_07238.tendsto_bpttVecTangent_and_loss_real_of_hasTopLyapunovExpCLM`
    and `Papers.arxiv_2110_07238.tendsto_bpttVecTangent_real_atTop` in
    [`ChaosAndGeneralCriteria.lean`](Papers/arxiv_2110_07238/ChaosAndGeneralCriteria.lean).
  - Single scalar parameter in higher dimension (`M ≥ 2`) under sharp geometric non-contracting
    coupling (`hdir`), plus non-cancellation `hnc` and readout non-annihilation `hDL`:
    `Papers.arxiv_2110_07238.tendsto_norm_bpttVecTangent_and_loss_atTop_of_noncancellation`,
    `Papers.arxiv_2110_07238.tendsto_norm_bpttTangent_and_loss_atTop_of_noncontracting`,
    `Papers.arxiv_2110_07238.tendsto_norm_bpttVecTangent_nonnegMatrix_atTop`, and
    `Papers.arxiv_2110_07238.StandardRNN.tendsto_deriv_paramOrbit_and_stepLoss_atTop` in
    [`ChaosAndGeneralCriteria.lean`](Papers/arxiv_2110_07238/ChaosAndGeneralCriteria.lean).

### 3. Theorem 4(ii): Non-Vanishing Infinite Matrix Products with Singular Steps

- **Compiled source location**: `neurips_2022.tex`, Appendix A.3.2, Theorem 4(ii) (lines
  2046--2062 and 2139--2150).
- **Source statement**: For an RNN orbit with $\mathbf{P}_T := \mathbf{J}_T - \mathbf{I}$ ($T \ge
  2$), if $\sum_{T=2}^\infty \lVert\mathbf{P}_T\rVert < \infty$, then $\frac{\partial
  \mathbf{z}_T}{\partial \mathbf{z}_1}$ neither vanishes nor explodes as $T \to \infty$, citing
  Wedderburn (1964) to conclude $\prod_{T=2}^\infty (\mathbf{I} + \mathbf{P}_T) = \mathbf{K} \ne
  \mathbf{O}$ and $0 < \lim_{T\to\infty} \lVert\frac{\partial \mathbf{z}_T}{\partial
  \mathbf{z}_1}\rVert < \infty$.
- **Discrepancy**: Summability $\sum_{T=2}^\infty \lVert\mathbf{J}_T - \mathbf{I}\rVert < \infty$
  ensures $\lVert\mathbf{J}_T - \mathbf{I}\rVert < 1$ (hence invertibility of $\mathbf{J}_T$) only
  for sufficiently large $T$; a single singular factor $\mathbf{J}_{T_0} = \mathbf{O}$ at an early
  step leaves the series finite while annihilating every product $\prod_{t=2}^T \mathbf{J}_t$ for
  $T \ge T_0$.
- **Lean counterexample**: `Papers.arxiv_2110_07238.cePLRNNWedderburn` and
  `Papers.arxiv_2110_07238.erratum3_wedderburn_singular_step` in
  [`ErrataUnitaryAndTruncation.lean`](Papers/arxiv_2110_07238/ErrataUnitaryAndTruncation.lean). On `cePLRNNWedderburn :
  PLRNN 1 2` ($\mathbf{A} = 0$, $\mathbf{W} = \mathbf{I}_2$, $\mathbf{C} = 0$, $\mathbf{h} =
  (1, 1)$) from $\mathbf{z}_1 = (-1, -1)$, every state avoids $\{z_m = 0\}$, $\mathbf{J}_2 = 0$,
  and $\mathbf{J}_T = \mathbf{I}_2$ for all $T \ge 3$, so $\sum_{T=2}^\infty \lVert\mathbf{P}_T\rVert
  = 1 < \infty$, yet $\frac{\partial \mathbf{z}_T}{\partial \mathbf{z}_1} = \mathbf{O}$ for all
  $T \ge 2$.
- **Repaired Lean theorems**: `Papers.arxiv_2110_07238.wedderburn_converges_and_isUnit`,
  `Papers.arxiv_2110_07238.wedderburn_clmProd`, and
  `Papers.arxiv_2110_07238.wedderburn_matProd` in
  [`GeneralGradientCriteria.lean`](Papers/arxiv_2110_07238/GeneralGradientCriteria.lean) prove convergence to an invertible
  nonzero limit under `∀ k, IsUnit (J k)`, and `StandardRNN.wedderburn_tanh` and
  `StandardRNN.wedderburn_sigmoid` prove that for `tanh` and `sigmoid` standard RNNs,
  `Summable (fun k ↦ ‖J k - 1‖)` automatically implies `IsUnit rnn.weight` and `∀ k, IsUnit (J k)`
  with no extra hypothesis.

### 4. Proposition 2: Unitary Evolution RNNs with Positive `modReLU` Biases

- **Compiled source location**: `neurips_2022.tex`, Appendix A.1.6, Proposition 2 (lines
  1369--1418).
- **Source statement**: For any unitary evolution RNN $\mathbf{z}_t =
  \sigma_{\mathbf{b}}(\mathbf{W}\mathbf{z}_{t-1} + \mathbf{V}\mathbf{s}_t)$ with $\mathbf{W} \in
  U(M)$, $\mathbf{V} \in \mathbb{C}^{M \times N}$, and arbitrary real bias $\mathbf{b} \in
  \mathbb{R}^M$ (line 1375), the system cannot have any chaotic orbit because $\lVert\mathbf{D}_t\rVert
  = 1$ and therefore $\lambda_{\max} \le 0$ (lines 1408--1415).
- **Discrepancy**: Viewed as a map on $\mathbb{C} \cong \mathbb{R}^2$, the active branch
  $\sigma_b(w) = (|w| + b)\frac{w}{|w|} = w + b\frac{w}{|w|}$ ($w \ne 0$, $|w| + b > 0$) has radial
  derivative $1$ along $w$ and angular derivative $1 + b / |w|$ along $i w$. When $b_i \le 0$ (the
  dead-zone regime $1 + b_i / |w| \in (0, 1]$), $\sigma_{b_i}$ is indeed $1$-Lipschitz and
  $\lVert D\sigma_{b_i}(w)\rVert = 1$; however, when $b_i > 0$, angular perturbations expand by
  $1 + b_i / |w| > 1$, allowing bounded non-periodic orbits with $\lambda_{\max} > 0$.
- **Lean counterexample**: `Papers.arxiv_2110_07238.ceUnitaryRNN` and
  `Papers.arxiv_2110_07238.erratum4_unitaryRNN_positive_bias_chaos` in
  [`ErrataUnitaryAndTruncation.lean`](Papers/arxiv_2110_07238/ErrataUnitaryAndTruncation.lean). On `ceUnitaryRNN :
  UnitaryRNN 1 2` with $\mathbf{W} = \mathbf{I}_2 \in U(2)$, $\mathbf{b} = (1, 1)$, $\omega =
  (3 + 4i)/5$ ($|\omega| = 1$), $\mathbf{z}_0 = (2, 2)$, and bounded input $\mathbf{s}_k =
  \omega^{k+1} - 2\omega^k$ ($|\mathbf{s}_k| \le 3$), the trajectory $\mathbf{z}_k = (2\omega^k,
  2\omega^k)$ has constant norm $2\sqrt{2}$, is smooth everywhere with step operator norm
  $\lVert\mathbf{J}_k\rVert = 2 > 1$, is not asymptotically periodic ($\omega^p \ne 1$ for all
  $p \ge 1$), and has exact positive top Lyapunov exponent $\lambda_{\max} = \frac{1}{2}\ln 2 > 0$.
- **Repaired Lean theorems**: `Papers.arxiv_2110_07238.lipschitzWith_modReLU_of_nonpos`,
  `Papers.arxiv_2110_07238.UnitaryRNN.seqOrbit_dist_le_of_nonpos`, and
  `Papers.arxiv_2110_07238.UnitaryRNN.lyapunov_nonpos_of_nonpos_bias` in
  [`Architectures.lean`](Papers/arxiv_2110_07238/Architectures.lean) and
  [`ChaosAndGeneralCriteria.lean`](Papers/arxiv_2110_07238/ChaosAndGeneralCriteria.lean) establish global $1$-Lipschitz
  non-expansion, $\lVert\mathbf{J}_k\rVert \le 1$, and $\lambda_{\max} \le 0$ whenever
  `∀ i, u.bias i ≤ 0`.

### 5. Appendix A.7: Non-Strict Forcing Boundary in Truncated BPTT

- **Compiled source location**: `neurips_2022.tex`, Section 4.1 (lines 680--690) and Appendix A.7
  (lines 2469--2476).
- **Source statement**: Under sparse teacher forcing at times $\mathcal{T} =
  \{n\tau + 1\}_{n \in \mathbb{N}_0}$, where forcing is applied *after* computing $\mathcal{L}_t =
  \lVert\mathbf{x}_t - \mathbf{B}\mathbf{z}_t\rVert_2^2$ (line 690), Appendix A.7 defines
  $\widetilde{t} := \max\{t' \in \mathcal{T} : t' \le t\}$ and equates $\frac{\partial
  \mathcal{L}}{\partial \theta}$ to $\sum_{t=1}^T \frac{\partial \mathcal{L}_t}{\partial
  \mathbf{z}_t} \sum_{k=\widetilde{t}}^t \frac{\partial \mathbf{z}_t}{\partial \mathbf{z}_k}
  \frac{\partial^+ \mathbf{z}_k}{\partial \theta}$ (lines 2469--2476).
- **Discrepancy**: Because teacher forcing at $t \in \mathcal{T}$ replaces $\mathbf{z}_t$ by
  $\tilde{\mathbf{z}}_t$ only when computing $\mathbf{z}_{t+1}$ ($\mathbf{J}_{t+1} = 0$), the
  pre-forcing state $\mathbf{z}_t = \mathrm{RNN}(\mathbf{z}_{t-1})$ at a forced step $t \in
  \mathcal{T}$ ($t > 1$, $\tau \ge 2$) still depends on the unforced steps back to the *strictly
  preceding* forcing index $t' < t$. Using non-strict $t' \le t$ sets $\widetilde{t} = t$ whenever
  $t \in \mathcal{T}$, discarding all unforced terms $k < t$ in $\partial \mathcal{L}_t / \partial
  \theta$.
- **Lean counterexample**: `Papers.arxiv_2110_07238.ceTruncRNN` and
  `Papers.arxiv_2110_07238.erratum5_loss_truncation_nonstrict_mismatch` in
  [`ErrataUnitaryAndTruncation.lean`](Papers/arxiv_2110_07238/ErrataUnitaryAndTruncation.lean). On `ceTruncRNN :
  StandardRNN 1 2` ($\mathbf{W} = \mathrm{diag}(2, 1)$, $\mathrm{act} = \mathrm{id}$, $\tau = 2$,
  $\mathbf{B} = \mathbf{I}_2$, $\mathbf{x} = \mathbf{0}$, $\tilde{\mathbf{z}}_t = (1, 0)$) at the
  forced step corresponding to $t = 3 \in \{1, 3, \dots\}$ (`2 ∈ forcingSet 2`), the exact step-loss
  derivative $\partial \mathcal{L}_3 / \partial w_{00}$ and the strict-boundary formula both equal
  $32$, whereas the non-strict $t' \le t$ formula yields $16 \ne 32$ (and cumulative horizon-$3$
  loss derivative $36$ vs. $20$).
- **Repaired Lean theorems**: `Papers.arxiv_2110_07238.lastForcedStrict`,
  `Papers.arxiv_2110_07238.bpttTangent_eq_truncated_sum`,
  `Papers.arxiv_2110_07238.bpttTotalLossGrad_eq_truncated_sum`, and
  `Papers.arxiv_2110_07238.hasFDerivAt_sparseForcedTotalLoss_truncated` in
  [`SparseForcing.lean`](Papers/arxiv_2110_07238/SparseForcing.lean) prove exact equality of the full and truncated BPTT
  gradients using strict $t' < t$.
