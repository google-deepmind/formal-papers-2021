# Formalization of `arXiv:2103.15154v8`

> This formalization is of v8 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

This section documents mathematical adjustments, explicit side conditions, and scope clarifications
adopted while formalizing `arXiv:2103.15154v8` (`ActiveRIS-double.tex`, *Active RIS vs.
Passive RIS: Which Will Prevail in 6G?* by Zijian Zhang, Linglong Dai, Xibi Chen, Changhao Liu,
Fan Yang, Robert Schober, and H. Vincent Poor) inside `Papers.arxiv_2103_15154`.

---

### 1. Positivity guard in Lemma 4 (Eq. (8)) and exact Section III-C distance threshold

- **Compiled location**: `ActiveRIS-double.tex`, Section III-C, Lemma 4 (Eq. (8)), and the numerical
  example immediately following Lemma 4.
- **Statement in preprint**: Under the far-field path-loss model of Eq. (7)
  ($\varrho_g^2 = L_0 d_{\mathrm{t}}^{-\alpha}$, $\varrho_f^2 = L_0 d_{\mathrm{r}}^{-\beta}$) with
  $\sigma^2 = \sigma_v^2$, $P_{\mathrm{BS\text{-}P}}^{\max} = P^{\max}$, and
  $P_{\mathrm{BS\text{-}A}}^{\max} = P_{\mathrm{A}}^{\max} = P^{\max}/2$, Lemma 4 states that an
  active RIS outperforms a passive RIS when
  $$\frac{1}{d_{\mathrm{t}}^{-\alpha} + d_{\mathrm{r}}^{-\beta}} \ge \frac{2 N P^{\max} L_0}{P^{\max} - 4 N \sigma^2}.$$
  For $d_{\mathrm{t}} = 20\,\mathrm{m}$, $L_0 = -30\,\mathrm{dB}$, $\alpha = \beta = 2$,
  $P^{\max} = 2\,\mathrm{W}$, $\sigma^2 = -100\,\mathrm{dBm}$, and $N = 1024$, the text reports the
  threshold $d_{\mathrm{r}} \ge 1.43\,\mathrm{m}$.
- **Adjustment in formalization** ([`PerformanceComparison.lean`](Papers/arxiv_2103_15154/PerformanceComparison.lean)):
  - The forward direction (`asympActiveSNR_ge_asympPassiveSNR_imp`) proves that
    $\gamma_{\mathrm{active}} \ge \gamma_{\mathrm{passive}}$ implies both $4 N \sigma^2 < P^{\max}$
    and Eq. (8). For the converse direction (`asympActiveSNR_ge_asympPassiveSNR_iff`), the
    formalization adds the explicit positivity guard $4 N \sigma^2 < P^{\max}$: when
    $P^{\max} < 4 N \sigma^2$, the denominator $P^{\max} - 4 N \sigma^2$ is negative, so dividing by
    it flips the inequality sign and Eq. (8) can hold even while
    $\gamma_{\mathrm{active}} < \gamma_{\mathrm{passive}}$.
  - For the Section III-C numerical parameters, the exact far-field threshold is
    $d_{\mathrm{r}} \approx 1.4348\,\mathrm{m} \in (1.43, 1.44)$ rather than the printed rounded
    value $1.43\,\mathrm{m}$. `section3c_numerical_values` proves that the exact threshold lies in
    $(1.43, 1.44)$ and verifies active-RIS dominance for $d_{\mathrm{r}} \ge 1.44\,\mathrm{m}$.

---

### 2. Constrained `ρ_k` update in Eq. (14) (Section IV-B.1)

- **Compiled location**: `ActiveRIS-double.tex`, lines 411–418, Eq. (14), in the context of
  Lemma 5 (Eqs. (12)–(13), lines 389–404).
- **Statement in preprint**: After transforming the sum-rate maximization problem `(P_o)` into `(P_1)`
  with auxiliary variables `ρ = [ρ_1, ..., ρ_K] ∈ ℝ^K_+`, Section IV-B.1
  solves `∂R'_sum / ∂ρ_k = 0` unconditionally and writes
  $$\rho_k^{\mathrm{opt}} = \frac{\xi_k^2 + \xi_k \sqrt{\xi_k^2 + 4}}{2}, \qquad \xi_k = \Re\{\varpi_k^* \bar{\mathbf{h}}_k^{\mathrm{H}} \mathbf{w}_k\}.$$
- **Note**: While `ActiveRIS-double.tex` defines `ℝ_+` as positive reals, the formalization uses
  nonnegative reals `{ρ | ∀ k, 0 ≤ ρ k}` in Lemma 5 (`(P_1)`) so boundary points with zero SINR
  (`γ_k = 0`) and `rhoUpdateSharp` at `ξ_k ≤ 0` are included. Whenever $\xi_k < 0$, the formula
  in Eq. (14) evaluates to a strictly negative real number in $(-1, 0)$, violating both $\rho_k > 0$
  and $\rho_k \ge 0$.
  (Note that after any `ϖ`-update via Eq. (15), $\xi_k \ge 0$ holds automatically, as proved in
  `fpXi_varpiUpdate_nonneg`; thus the discrepancy arises whenever Eq. (14) is evaluated at an initial
  or intermediate tuple with $\Re\{\varpi_k^* \bar{\mathbf{h}}_k^{\mathrm{H}} \mathbf{w}_k\} < 0$.)
- **Formal witness** ([`FractionalReformulation.lean`](Papers/arxiv_2103_15154/FractionalReformulation.lean)):
  `Papers.arxiv_2103_15154.exists_rhoUpdatePaper_neg_counterexample` constructs a genuine diagonal
  feasible `ActiveRISSystem` (`Ψ.IsDiag`) with `M = N = K = 2` (`G = I_2`, `h = I_2`, `f = I_2`,
  `σ^2 = σ_v^2 = 1`, `P_BS^max = 1`, `P_A^max = 4`, `Ψ = I_2`, `w = (1/2) I_2`, `ϖ_k = -1`),
  proving `fpXi sys Ψ w varpi 0 = -1` and `rhoUpdatePaper sys Ψ w varpi 0 = (1 - √5) / 2 < 0`.
- **Verified repair**: Clip the closed-form stationary point at zero (`rhoUpdateSharp`, implemented via
  `Optimization.lagrangianDualRhoOpt`), i.e. $\rho_k^{\mathrm{opt}} = \max\!\big(0,\, (\xi_k^2 + \xi_k\sqrt{\xi_k^2+4})/2\big)$.
  `isMaxOn_Ici_fpSumRate_rho` proves global optimality over `{ρ | ∀ k, 0 ≤ ρ k}` for all `(Ψ, w, ϖ)`,
  and `rhoUpdateSharp_eq_paper_of_nonneg` proves exact agreement with Eq. (14) whenever `∀ k, 0 ≤ ξ_k`.

---

### 3. Reachability of exact saturation `P_A(τ) = P_A^max` in Eq. (32) (Section V-C)

- **Compiled location**: `ActiveRIS-double.tex`, lines 578–583, Eq. (32)
  and the concluding paragraph of Section V-C.
- **Statement in preprint**: Following Eq. (32) ($\mathbf{\Phi}^{\mathrm{opt}} = \tau\mathbf{\Phi}$,
  $\tau > 0$), Section V-C states that one substitutes
  $\mathbf{\Psi}(\tau) = (\mathbf{I}_N - \tau\mathbf{\Phi}\mathbf{H})^{-1}(\tau\mathbf{\Phi})$
  into the RIS power expression $P_A$ and performs a binary search to find $\tau > 0$ satisfying
  $P_A(\tau) = P_A^{\max}$.
- **Note**: Under active RIS self-interference $\mathbf{H}$, the closed-loop
  reflected power $P_A(\tau)$ need not attain $P_A^{\max}$ for any $\tau > 0$ (even when
  $\mathbf{I}_N - \tau\mathbf{\Phi}\mathbf{H}$ is invertible for all $\tau > 0$). Consequently,
  exact equality $P_A(\tau) = P_A^{\max}$ can have no solution $\tau > 0$.
- **Formal witness** ([`PowerScaling.lean`](Papers/arxiv_2103_15154/PowerScaling.lean)):
  `Papers.arxiv_2103_15154.exists_siPowerTau_lt_max_all_pos` constructs a non-degenerate
  `M = N = K = 2` system (`Φ = I_2`, `H = -(1/10) I_2`, `G = h = w = I_2`,
  `f_0 = (1, 1)`, `f_1 = (1, -1)` so `∀ k n, sys.f k n ≠ 0`, `σ^2 = σ_v^2 = 1`, `P_BS^max = 2`,
  `P_A^max = 500`, satisfying `bsPower sys w ≤ sys.pBsMax` and `sys.G ≠ 0`), proving
  `IsUnit (1 - (τ • Φ) * H)` for every `τ > 0`, while
  `siPowerTau sys Φ H w τ = 4 * (τ / (1 + τ/10))^2 < 400 < 500 = P_A^max` for all `τ > 0`.
- **Verified repair**: What constraint `(C_2)` actually requires is the inequality $P_A(\tau) \le P_A^{\max}$,
  which holds unconditionally for sufficiently small $\tau > 0$ (`exists_tau_pos_risPower_le`). Exact
  saturation $P_A(\tau) = P_A^{\max}$ holds by the intermediate value theorem whenever there exists
  $\tau_1 > 0$ such that $\mathbf{I}_N - \tau\mathbf{\Phi}\mathbf{H}$ is invertible on $[0, \tau_1]$
  and $P_A^{\max} \le P_A(\tau_1)$ (`exists_tau_pos_risPower_eq_of_ge`, specialized to zero
  self-interference when `H = 0` and `Φ ≠ 0` in `exists_tau_pos_risPower_eq_of_zero_si`).

---

### 4. Algorithm 1 convergence scope and non-local-optimum witness (Section VI-A, Eq. (33))

- **Compiled location**: `ActiveRIS-double.tex`, lines 588–594, Section VI-A, Eq. (33) and
  surrounding discussion of Algorithm 1 convergence.
- **Statement in preprint**: Section VI-A establishes the four-step monotonic ascent chain of Eq. (33)
  and notes that the objective is upper-bounded under the power constraints, concluding that
  Algorithm 1 converges to a locally optimal solution.
- **Scope clarification & formal counterexample** ([`Alg1Convergence.lean`](Papers/arxiv_2103_15154/Alg1Convergence.lean)):
  - The formalization verifies the analytical ascent-and-boundedness argument — feasibility
    preservation (`Alg1Trajectory.feasible`), the four-step monotonic ascent chain Eq. (33) using
    the clamped `rhoUpdateSharp` (`Alg1Trajectory.step_chain`, `Alg1Trajectory.monotone`), and
    uniform upper-boundedness under constraints `(C_1)` and `(C_2)` (`sumRate_le_sumRateUpperBound`,
    `Alg1Trajectory.obj_le_upperBound`) — to prove objective-value convergence to `⨆ t, traj.obj t`
    (`Alg1Trajectory.tendsto_ciSup`).
  - Monotone ascent and upper boundedness alone do not imply that the iterates converge to a
    local maximizer of `(P_o)`: `exists_alg1Trajectory_convergent_not_localOpt` constructs a
    non-degenerate `M = N = K = 2` system (`h = diag(1/2, 4)`, `f = G = I_2`,
    `σ^2 = 1/2`, `σ_v^2 = 1/4`, `P_BS^max = 1`, `P_A^max = 5/4`) and a valid constant
    `Alg1Trajectory` (`ψ₀ = (1, 0)`, `w₀ = ((1, 0), (0, 0))`, `ρ₀ = (3, 0)`, `ϖ₀ = (1, 0)`) with
    strictly positive multipliers (`λ₁ = 3/4`, `μ = 1/5`), strictly positive-definite `(P_2)` and
    `(P_3)` subproblem matrices, and `0 ≤ fpXi` at every step (so Eq. (14) requires no clamping)
    whose iterates converge to the diagonal feasible pair `(Ψ₀, w₀)` (`Ψ₀.IsDiag`), yet every
    neighborhood of `(Ψ₀, w₀)` contains a diagonal feasible point `(Ψ', w')` (`IsFeasible sys Ψ' w' ∧ Ψ'.IsDiag`,
    witnessed by `Ψ' = Ψ₀`) with strictly higher `sumRate`.

---

### 5. Algorithm 2 convergence scope, iterate-boundedness guard, and non-local-optimum witness (Section VI-A, Eq. (34))

- **Compiled location**: `ActiveRIS-double.tex`, lines 595–606, Section VI-A, Eq. (34) and
  surrounding discussion of Algorithm 2 convergence.
- **Statement in preprint**: Section VI-A combines fixed-`ζ` objective descent (Eq. (34)) with an
  increasing penalty parameter `ζ → ∞` and concludes that Algorithm 2 converges to a local optimal
  point of `(P_4)`.
- **Scope clarification, explicit guard & formal counterexample**
  ([`Alg2FixedZeta.lean`](Papers/arxiv_2103_15154/Alg2FixedZeta.lean),
  [`Convergence.lean`](Papers/arxiv_2103_15154/Convergence.lean)):
  - The formalization establishes both analytical ingredients of the paper's argument: (i) for any
    fixed `ζ > 0`, monotone descent of the penalized objective Eq. (34) and convergence to its
    infimum (`alg2FixedZeta_step_chain`, `alg2FixedZeta_tendsto_ciInf`), and (ii) asymptotic
    consensus (`φ' - φ → 0`, `ζ ‖φ' - φ‖² → 0`, and objective gap `q - f → 0`) as `ζ_t → ∞`
    (`alg2_bounded_consensus_of_tendsto`), under an explicit iterate-boundedness hypothesis
    `∃ R, ∀ t i, ‖φ t i‖ ≤ R`.
  - Fixed-penalty descent and penalty-driven consensus do not in general ensure convergence to a
    local minimizer of `(P_4)`: `exists_alg2_doubling_convergent_not_localOpt` constructs a
    non-degenerate `M = N = K = 2` system with non-zero self-interference (`H = I_2 ≠ 0`) and
    linearly independent RIS-user channels (`f_0 = (1, 1)`, `f_1 = (1, -1)`) under the doubling
    schedule `ζ_t = 10^{-3} · 2^t` (`alg2DoublingZeta`) starting at `φ⁰ = (φ')⁰ = ψ^{opt}`, whose
    iterates remain uniformly bounded and converge to a consensus limit `φ*` (with `φ' - φ → 0`,
    `ζ_t ‖φ' - φ‖² → 0`, and `q - f → 0`), yet `φ*` has strictly higher `(P_4)` objective than
    `-(1/2)` and every neighborhood of `φ*` contains a vector with strictly lower objective
    `siCostF`.

---

### 6. Section VI-B operational complexity model (`TimeM ℕ` and `Cslib.CostIsBigO`)

- **Compiled location**: `ActiveRIS-double.tex`, lines 608–612, Section VI-B.
- **Formalization scope** ([`ComplexityOps.lean`](Papers/arxiv_2103_15154/ComplexityOps.lean),
  [`Complexity.lean`](Papers/arxiv_2103_15154/Complexity.lean)):
  - Alongside the closed-form asymptotic bounds (`alg1TotalComplexity_isBigO_atTop`,
    `alg2TotalComplexity_isBigO_atTop`) and matrix-dimension checks (`algorithm_matrix_dimensions`),
    the formalization builds an executable `TimeM ℕ` cost model out of explicit loops over
    `Fin K`, `Fin M`, and `Fin N` (`finSumM`, `finTabulateM`, `vecAddM`, `matMulM`, `diagMulM`,
    `mulDiagM`, `outerStarM`, `kronIdM`, `matInvM`).
  - All Algorithm 1 substeps (`alg1RhoUpdateM_ret`, `alg1VarpiUpdateM_ret`, `alg1EquivChannelM_ret`,
    `alg1BuildP2M_ret`, `alg1BuildP3M_ret`, `alg1SolveP2M_ret`, `alg1SolveP3M_ret`), the threaded
    Algorithm 1 runner (`alg1IterM_ret`, `alg1RunM_ret`, `alg1RunM_ret_eq_traj`), and Algorithm 2
    (`alg2PhiUpdateM_ret`, `alg2PhiPrimeUpdateM_ret`, `alg2RunM_ret`) are proved functionally equal
    (`.ret`) to the paper's exact update maps and `Alg1Trajectory` / `alg2Phi` iterates, and their
    step-counts satisfy `alg1RunM_time_isBigO_atTop`, `alg2RunM_costIsBigO` (via
    `Cslib.CostIsBigO`), and `alg2RunM_time_isBigO_atTop`.
  - In line with Section VI-B's complexity accounting, `matInvM` models dense `n × n` matrix
    inversion as `2 * n^3` scalar operations; `alg1SolveP2M` / `alg1SolveP3M` compute the exact
    KKT updates `p2OptW` / `p3OptPsi` given multiplier schedules `(λ₁, λ₂, μ)` while charging
    `TimeM.tick (qcqpIpmOpCount ...)` for the outer interior-point QCQP multiplier search; and
    `alg2RunM` instantiates fixed-`ζ` iterations matching `Alg2FixedZeta.lean` (updating
    `ζ ← 2 * ζ` adds `O(1)` per iteration and leaves the `O(I_s K N^3)` bound unchanged).

## Source & Attribution

- **Title**: *Active RIS vs. Passive RIS: Which Will Prevail in 6G?*
- **Author(s)**: Zijian Zhang, Linglong Dai, Xibi Chen, Changhao Liu, Fan Yang, Robert Schober, H. Vincent Poor
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2103.15154 (`arXiv:2103.15154v8`); DOI: https://doi.org/10.1109/TCOMM.2022.3231893; arXiv cs.IT (2021)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and accompanying documentation are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Overview & Module Map

This formalization covers all analytical results, optimization subproblems, algorithms, convergence
theorems, and asymptotic complexity statements of `arXiv:2103.15154v8`
(`ActiveRIS-double.tex`), verified completely under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no additional axioms.

- **Reusable Prerequisite Theory**:
  - [`PaperLib/Optimization/Fractional/ComplexQuadraticTransform.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/Fractional/ComplexQuadraticTransform.lean):
    Complex quadratic transform (`Optimization.complexQuadraticTransformTerm`), Lagrangian dual
    log-ratio transform (`Optimization.lagrangianDualRhoOpt`), combined sum-rate fractional
    programming transform (`Optimization.fpSumRateTerm`), and KKT global optimality for quadratically
    constrained complex Hermitian quadratic maximization (`Optimization.hermitianQuadraticObj_le_of_kkt`).

- **Paper Formalization (`namespace Papers.arxiv_2103_15154`)**:
  - [`SystemModel.lean`](Papers/arxiv_2103_15154/SystemModel.lean) (Sections II & IV-A): Passive/active RIS diagonal
    reflection matrices (`passiveReflectionMatrix`, `activeReflectionMatrix`, `activeReflectVec`),
    diagonal matrix characterizations (`isDiag_iff_exists_diagonal_star`,
    `isDiag_iff_exists_activeReflectionMatrix`), Remark 1 LoS array-size threshold
    (`remark1LoSThreshold`, `remark1_numerical_values`), MU-MISO system carrier `ActiveRISSystem`,
    SINR (`userSINR`), sum-rate (`sumRate`), transmit/reflect power budgets (`bsPower`, `risPower`),
    feasibility (`IsFeasible`, covering both diagonal active RIS matrices `Ψ.IsDiag`/`diag(ψᴴ)` in
    `(P_o)–(P_3)` and general steady-state matrices `(I_N - Φ H)⁻¹ Φ` in Section V), and a
    non-degenerate `M = N = K = 2` witness (`exists_feasible_activeRISSystem_witness`).
  - [`PowerExpectations.lean`](Papers/arxiv_2103_15154/PowerExpectations.lean) (Sections IV-A & VII-A): Single-element
    power-domain decomposition (`scalar_activeRIS_power_eq`, Eq. (35)) and exact second-order
    expectation derivations (`integral_bsPower_eq`, `integral_risPower_eq`, Eqs. (10a)–(10b)) under
    uncorrelated unit-power symbols and independent proper complex Gaussian noise.
  - [`RayleighSISO.lean`](Papers/arxiv_2103_15154/RayleighSISO.lean) (Appendices A & B): Rayleigh channel first/second moments
    via `stdComplexGaussianMeasure` and `chiMeasure`, bridge to `ActiveRISSystem`
    (`sisoActiveSNR_eq_userSINR`), and exact finite-`N` SU-SISO SNR optimization (Eqs. (38)–(42a)).
  - [`AsymptoticSNR.lean`](Papers/arxiv_2103_15154/AsymptoticSNR.lean) (Section III-A & Appendix A): Strong-law proofs of
    **Lemma 1** (`tendsto_sisoPassiveSNR_div_sq_ae`, Eq. (4)) and **Lemma 2**
    (`tendsto_sisoActiveSNR_div_ae`, Eq. (5)) together with a concrete `Measure.infinitePi` joint
    witness (`infinitePi_rayleigh_joint_witness`), and **Remark 3** power-budget limits and strict
    upper bounds.
  - [`PerformanceComparison.lean`](Papers/arxiv_2103_15154/PerformanceComparison.lean) (Sections III-B/C & Appendix B):
    **Lemma 3** element-count crossover thresholds (`finitePassiveThresholdN`, `passiveThresholdN`,
    Eqs. (6), (42a)–(43)) and Section III-B numerical checks; **Lemma 4** far-field distance dominance
    condition (`farFieldPathLoss`, Eqs. (7)–(8)) and Section III-C numerical checks.
  - [`FractionalReformulation.lean`](Papers/arxiv_2103_15154/FractionalReformulation.lean) (Sections IV-B.1–2):
    Fractional-programming surrogate `fpSumRate` (Eqs. (12)–(13)), **Lemma 5** over arbitrary
    feasible subsets (`isMaxOn_sumRate_iff_isMaxOn_fpSumRate_on`), diagonal active RIS domains for
    `(P_o)` and `(P_3)` (`isMaxOn_sumRate_iff_isMaxOn_fpSumRate_diag`,
    `isMaxOn_sumRate_iff_isMaxOn_fpSumRate_diagVec`), and the full budget domain
    (`isMaxOn_sumRate_iff_isMaxOn_fpSumRate`), Algorithm 1 updates for `ρ` and `ϖ` (Eqs. (14)–(15)),
    nonnegativity of `fpXi` after `ϖ`-updates (`fpXi_varpiUpdate_nonneg`), and the Eq. (14) `M = N = K = 2`
    counterexample/repair (`exists_rhoUpdatePaper_neg_counterexample`, `rhoUpdateSharp`).
  - [`BeamformingSubproblem.lean`](Papers/arxiv_2103_15154/BeamformingSubproblem.lean) (Section IV-B.3): Stacked vector
    transforms (`stackVec`, `unstackVec`), transmit beamforming QCQP `(P_2)` (Eqs. (16a)–(18)),
    strict positive definiteness (`p2SystemMatrix_posDef`), and KKT global optimality
    (`p2OptW_kkt_optimal`).
  - [`JointBeamforming.lean`](Papers/arxiv_2103_15154/JointBeamforming.lean) (Sections IV-B.4 & VI-A): Vectorized RIS
    precoding QCQP `(P_3)` (Eqs. (19)–(22)), strict positive definiteness (`p3SystemMatrix_posDef`),
    KKT global optimality (`p3OptPsi_kkt_optimal`), one-cycle Algorithm 1 monotone ascent
    (`algorithm1_cycle_monotone`, Eq. (33)), and an `M = N = K = 2` KKT witness
    (`exists_p2_p3_kkt_feasible_witness`).
  - [`SelfInterferenceModel.lean`](Papers/arxiv_2103_15154/SelfInterferenceModel.lean) (Sections V-A–C): Steady-state
    feedback model `siEquivPrecoding` (Eqs. (23)–(24)), Neumann remainder and first-order Taylor
    channel approximation with `siMatrixHk` (Eqs. (25)–(26)), and MSE problems `(P_4)`/`(P_5)`
    (Eqs. (27)–(29)).
  - [`SelfInterference.lean`](Papers/arxiv_2103_15154/SelfInterference.lean) (Section V-C): Closed-form alternating quadratic
    updates `siPhiUpdate` and `siPhiPrimeUpdate` (Eqs. (30)–(31)), strict positive definiteness,
    quadratic error identities, unique global optimality, and one-step descent
    (`si_alternating_update_mono`).
  - [`PowerScaling.lean`](Papers/arxiv_2103_15154/PowerScaling.lean) (Section V-C): Power scaling `τ > 0` (`siPowerTau`,
    Eq. (32)) with unconditional `C₂` feasibility (`exists_tau_pos_risPower_le`), IVT saturation under
    upper reachability (`exists_tau_pos_risPower_eq_of_ge`, `exists_tau_pos_risPower_eq_of_zero_si`),
    and an `M = N = K = 2` saturation counterexample (`exists_siPowerTau_lt_max_all_pos`).
  - [`Alg1Convergence.lean`](Papers/arxiv_2103_15154/Alg1Convergence.lean) (Section VI-A): Power-constraint uniform SINR and
    sum-rate upper bounds (`userSINR_le_of_isFeasible`, `sumRate_le_sumRateUpperBound`), Algorithm 1
    trajectory structure `Alg1Trajectory` with monotonic ascent chain (Eq. (33)), convergence to
    `⨆ t, traj.obj t` (`Alg1Trajectory.tendsto_ciSup`), `M = N = K = 2` feasible witness
    (`exists_alg1Trajectory_witness`), and non-local-optimum witness
    (`exists_alg1Trajectory_convergent_not_localOpt`).
  - [`Alg2FixedZeta.lean`](Papers/arxiv_2103_15154/Alg2FixedZeta.lean) (Section VI-A): Algorithm 2 fixed-`ζ` descent chain
    (Eq. (34), `alg2FixedZeta_tendsto_ciInf`), `O(1/ζ^2)` consensus residual bounds, and large-`ζ`
    collapse (`tendsto_siPhiUpdate_atTop`, `tendsto_siPhiPrimeUpdate_atTop`).
  - [`Convergence.lean`](Papers/arxiv_2103_15154/Convergence.lean) (Section VI-A): Sequential consensus along bounded
    Algorithm 2 trajectories with `ζ_t → ∞` (`alg2_bounded_consensus_of_tendsto`), doubling schedule
    (`alg2DoublingZeta`), `M = N = K = 2` consensus witness (`exists_alg2_bounded_consensus_witness`),
    and non-local-optimum witness (`exists_alg2_doubling_convergent_not_localOpt`).
  - [`ComplexityOps.lean`](Papers/arxiv_2103_15154/ComplexityOps.lean) (Section VI-B): Loop-based `TimeM ℕ`
    vector and matrix primitives (`finSumM`, `finTabulateM`, `vecAddM`, `matMulM`, `diagMulM`,
    `mulDiagM`, `outerStarM`, `kronIdM`, `matInvM`) with exact `.ret` and `.time` lemmas.
  - [`Complexity.lean`](Papers/arxiv_2103_15154/Complexity.lean) (Section VI-B): Matrix-dimension verification
    (`algorithm_matrix_dimensions`), stepwise operation counts for Algorithms 1 and 2, pointwise
    dominance bounds (`alg1TotalComplexity_le`, `alg2TotalComplexity_le`), algebraic
    `Asymptotics.IsBigO` reductions, and the operational `TimeM ℕ` execution model (`alg1IterM`,
    `alg1RunM`, `alg2StepM`, `alg2RunM`) with `.ret` soundness (`alg1IterM_ret`, `alg1RunM_ret`,
    `alg1RunM_ret_eq_traj`, `alg2RunM_ret`), `alg1RunM_time_isBigO_atTop`, `alg2RunM_costIsBigO`
    (`Cslib.CostIsBigO`), and `alg2RunM_time_isBigO_atTop`.

---

## Scope, Minor Notation Corrections

- **Axioms**: Standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`).
- **Minor printed notation typos**:
  - In Eq. (16a) (`ActiveRIS-double.tex`, line 431), the printed stacked vector ends with `b_N^T`
    rather than `b_K^T`; `p2VecB` stacks over `Fin sys.K × Fin sys.M`.
  - In Appendix B Eq. (43) (`ActiveRIS-double.tex`, line 831), the inner `P_BS^max` in the denominator
    refers to `P_BS-A^max` (matching Eq. (42b) and Eq. (6)); `finitePassiveThresholdN` uses `P_bs_a`.
- **Formalization notes**: Mathematical adjustments, explicit side conditions, convergence-scope
  counterexamples, and the operational complexity model (covering Lemma 4 / Section III-C, Eq. (14),
  Eq. (32), Section VI-A Algorithms 1 and 2, and Section VI-B) are documented in
  [Formalization Notes](#formalization-notes).
- **Experimental and simulation plots (Section VII)**: Section VII reports hardware vector-network-analyzer
  measurements and Monte Carlo numerical figures rather than mathematical theorems; the paper's
  analytical single-element power-gain equation (`scalar_activeRIS_power_eq`) and numerical threshold
  calculations (`remark1_numerical_values`, `section3b_numerical_values`, `section3c_numerical_values`)
  are formalized explicitly.
