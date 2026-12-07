# Finite Difference Nets: A Deep Recurrent Framework for Solving Evolution PDEs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of Cheng Chang, Liu Liu, and Tieyong Zeng, *Finite
Difference Nets: A Deep Recurrent Framework for Solving Evolution PDEs*
([`arXiv:2104.09625`](https://arxiv.org/abs/2104.09625), source file
`FD_Net_Final.tex`).

## Formalization Notes

Formalization notes for Cheng Chang, Liu Liu, and Tieyong Zeng, *Finite Difference Nets: A Deep
Recurrent Framework for Solving Evolution PDEs*
([`arXiv:2104.09625`](https://arxiv.org/abs/2104.09625),
`FD_Net_Final.tex`).

### Item 1: Convolution Formula Evaluating `I(x)` Instead of `I(y)` (Section 2.1, Eq. (2))

- **Source location**: `FD_Net_Final.tex`, lines 101–103 (Section
  2.1, Eq. (2) of `arXiv:2104.09625`).
- **Source statement**:
  $$\mathrm{Conv}(x, I; K) = \sum_{y \in N(x)} I(x)\, K(y - x).$$
- **Note**: Because the integrand multiplies `I(x)` rather than `I(y)` by `K(y - x)`,
  `I(x)` factors out of the sum over `y ∈ N(x)`, so the operator ignores neighboring values
  `I(y)` for `y ≠ x` and cannot realize standard finite-difference stencils (such as the forward
  difference `I(1) - I(0)` on `N(0) = {0, 1}`).
- **Lean counterexample**:
  - `Papers.arxiv_2104_09625.erratum_conv1DLiteral_cannot_realize_fd_stencil` in
    [Defs.lean](Papers/arxiv_2104_09625/Defs.lean) proves `¬ ∃ K : ℤ → ℝ, ∀ I : ℤ → ℝ, conv1DLiteral (fun x ↦ {x, x + 1}) I K 0 = I 1 - I 0`
    by testing `I y = if y = 1 then 1 else 0` (where `conv1DLiteral` evaluates to `0` while
    `I 1 - I 0 = 1`).
- **Amended formalization**:
  - `Papers.arxiv_2104_09625.conv1DSum` defines `∑ y ∈ N x, I y * K (y - x)`, which realizes
    arbitrary translation-invariant finite-difference stencils (`conv1DSum_eq_fdStencilStep`) and
    agrees with valid-mode 1D convolution (`conv1DSum_eq_conv1DLayer_validEval`).

### Item 2: Sign and Boundary Term in the Differential-Form Loss (Section 2.3.1, Eq. (6))

- **Source location**: `FD_Net_Final.tex`, lines 145–148 (Section
  2.3.1, Eq. (6) of `arXiv:2104.09625`).
- **Source statement**:
  $$\mathrm{Loss}(\mathcal{N}(u^{(n)})) = \int_{\Omega} \left| \frac{\partial u^{(n)}}{\partial t} - \frac{\partial}{\partial x} F(\mathcal{N}(u^{(n)})) \right|^2 dx + \int_{\partial \Omega} \left| u^{(n)}(x, t) - u_B(x, t) \right|^2 dS.$$
- **Discrepancies**:
  1. **Sign in the conservation residual**: The conservation law in Section 2.2, Eq. (3) is
     $\partial_t u + \partial_x F(u) = 0$ (with `+`, consistent with the integral form in Eqs.
     (16)–(17)). Subtracting the spatial flux derivative inside Eq. (6) gives nonzero loss even
     on exact smooth solutions of Eq. (3) and Eqs. (9)–(10).
  2. **Boundary term evaluated on input instead of network output**: Writing `u^{(n)}(x, t)` in
     the boundary penalty depends only on the previous time-step input `uCurr` rather than the
     predicted next time-step state $\mathcal{N}(u^{(n)})$, so minimizing Eq. (6) places no
     boundary constraint on $\mathcal{N}(u^{(n)})$ (Eq. (18) inherits the same cross-reference
     to Eq. (6) for $l_{\mathrm{BC}}$, whereas physically the Dirichlet condition Eq. (5) is
     enforced on the predicted state `uNext`).
- **Lean counterexamples**:
  - `Papers.arxiv_2104_09625.erratum_diffLossLiteral_pos_on_oneWayWave` in
    [DifferentialAndIntegral.lean](Papers/arxiv_2104_09625/DifferentialAndIntegral.lean) instantiates the literal Eq. (6)
    formula on the paper's own one-way wave flux `F(v) = -v` (`Ω = [0, 1]`) and the exact
    traveling-wave solution `u(x, t) = x + t` (which solves $\partial_t u - \partial_x u = 0$ and
    matches boundary values exactly): for every `dt ≠ 0` and `dx ≠ 0`, `diffLossLiteral = 4 > 0`.
  - `Papers.arxiv_2104_09625.erratum_diffLossLiteral_bdry_indep_of_next` proves that the
    boundary contribution to `diffLossLiteral` is invariant under arbitrary changes to `uNext`.
- **Amended formalization**:
  - `Papers.arxiv_2104_09625.diffResidual`, `Papers.arxiv_2104_09625.diffLoss`, and
    `Papers.arxiv_2104_09625.diffLossDiscrete` use `+ backwardSpaceDiff dx F uNext x` and penalize
    `uNext - uB` on the boundary, yielding `diffLoss_nonneg`, `diffLoss_eq_zero_iff`,
    `isMinOn_diffLossDiscrete_of_exact`, and first-order $O(\Delta t + \Delta x)$ consistency
    (`norm_diffResidual_le_of_isConservationSystemSolution`).

### Item 3: Input Dimension of the Multi-Network Euler Architecture (Section 3.3)

- **Source location**: `FD_Net_Final.tex`, line 414 (Section 3.3 of `arXiv:2104.09625`).
- **Source statement**: Uses $3$ independent networks for density, velocity, and pressure, each with
  one hidden layer of `1024` hidden units and output vector dimension `100` (replacing the `300`
  output dimension of the single-model network), without explicitly stating the input dimension of
  each subnetwork.
- **Formalization choice**:
  - `Papers.arxiv_2104_09625.EulerMultiNet inDim` in [Architectures.lean](Papers/arxiv_2104_09625/Architectures.lean)
    parameterizes the unspecified input dimension `inDim : ℕ` across the three independent
    `[inDim, 1024, 100]` subnetworks (with total parameter count
    `3 * (1024 * (inDim + 1) + 100 * 1025)` via `EulerMultiNet.paramCount_eq`), covering both
    natural interpretations non-vacuously:
    - uncoupled per-field `inDim = 100` (`eulerMultiNetExample : EulerMultiNet 100`,
      `eulerMultiNetExample_mem_eulerAdmissibleSet`, parameter count `617772`), and
    - coupled flattened three-field `inDim = 300` (`EulerMultiNet.realizePrimCoupled`,
      `EulerMultiNet.realizeConsCoupled`, `eulerMultiNetCoupledExample : EulerMultiNet 300`,
      `eulerMultiNetCoupledExample_mem_eulerAdmissibleSet`, parameter count `1232172`).

## Source & Attribution

- **Title**: *Finite Difference Nets: A Deep Recurrent Framework for Solving Evolution PDEs*
- **Author(s)**: Cheng Chang, Liu Liu, Tieyong Zeng
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2104.09625 (`arXiv:2104.09625v1`); arXiv math.NA (2021)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, mathematical equivalences, consistency bounds, conservation theorems, and benchmark
PDE/architecture instantiations in Sections 2 and 3 of `arXiv:2104.09625` are proved **under standard
Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero
imported megatheorems.

- Empirical neural-network optimization runs, loss-vs-epoch trajectories, and PyTorch plots in
  Section 3 (`result_trans/*.png`, `result_Euler/*.png`, `result-Multi_R_FC_Euler-integral/*.png`,
  `result-R_FC_Euler-grad/*.png`, `Rho*.png`) are experimental training benchmarks rather than
  deductive mathematical claims; the formalization captures the exact network architectures,
  initialization schemes, loss functions, truncation/conservation theorems, and PDE solutions.
- Discrepancies in two source formulas (Section 2.1 Eq. (2) evaluating $I(x)$ instead of $I(y)$,
  and Section 2.3.1 Eq. (6) using `-` instead of `+` and evaluating boundary loss on $u^{(n)}$
  instead of $\mathcal{N}(u^{(n)})$) are formalized with compiling counterexamples and repaired
  counterparts, and the parameterized subnetwork input dimension of `EulerMultiNet` (Section 3.3)
  is documented; see `## Formalization Notes`.

## Module Map

| Source Section | Module | Main Formalized Content |
|:--- |:--- |:--- |
| Sections 2.1–2.2 | [Defs.lean](Papers/arxiv_2104_09625/Defs.lean) | Stencil update `fdStencilStep`, literal vs. repaired convolution (`conv1DLiteral`, `erratum_conv1DLiteral_cannot_realize_fd_stencil`, `conv1DSum`), `PaperLib.NeuralNetwork.Conv1DLayer` bridge, `flattenSeq` / `convMatrix` / `convToAffineLayer` Toeplitz equivalence, conservation systems `IsConservationSystemSolution`, `IsConservationIBVP`, scalar bridge |
| Section 2.3 & Section 3.2 (Integral Form) | [DifferentialAndIntegral.lean](Papers/arxiv_2104_09625/DifferentialAndIntegral.lean) | `forwardTimeDiff`, `backwardSpaceDiff`, sharp $O(\Delta t)$ and $O(\Delta x)$ truncation bounds, literal Eq. (6) discrepancy witnesses (`diffLossLiteral`), repaired differential losses (`diffResidual`, `diffLoss`, `diffLossDiscrete`) and $O(\Delta t + \Delta x)$ consistency, Algorithm 1 `fdNetRollout` Grönwall bound, Eq. (16) `integralConservationResidual`, Eq. (17)–(18) `integralCellResidual` / `integralTotalLoss`, composite trapezoidal conservation, and $O(\Delta x^2 + \Delta t^2)$ consistency |
| Sections 3.1–3.2 | [Examples.lean](Papers/arxiv_2104_09625/Examples.lean) | One-way wave IBVP (`oneWayWaveFlux`, `oneWayWaveExact`, global $C^1$ regularity, `isConservationIBVP_oneWayWaveExact`, `oneWayWaveExact_integralConservation`, `oneWayWaveExact_traveling_left`), 1D compressible Euler (`eulerPressure`, `eulerStateFromPrim`, `eulerFlux1D`, `CompressibleEuler.eulerFlux` bridge), Sod data admissibility (`sodCons₀`), smooth Euler wave (`eulerSmoothWave`, integral conservation, cell-residual bound) |
| Sections 3.1–3.3 | [Architectures.lean](Papers/arxiv_2104_09625/Architectures.lean) | Neural network architectures (`oneWayWaveNet`, `eulerSingleNet`, `EulerMultiNet inDim`, `idMatrixNet`, `idReluNet`), identity initializations (`eulerSingleNetExample`, `eulerMultiNetExample`, `eulerMultiNetCoupledExample`), discrete loss optimality (`isMinOn_diffLossDiscrete_oneWayWaveNetExample`), rollout error bounds (`fdNetRollout_eulerSingleNetExample_id`, `norm_fdNetRollout_eulerSingleNetExample_sub_le`), and admissibility preservation (`EulerMultiNet.mem_eulerAdmissibleSet_realizeCons`, `EulerMultiNet.mem_eulerAdmissibleSet_realizeConsCoupled`) |
