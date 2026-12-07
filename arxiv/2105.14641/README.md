# On the Secrecy Rate under Statistical QoS Provisioning for RIS-Assisted MISO Wiretap Channel (`arXiv:2105.14641v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical model, closed-form block coordinate ascent updates,
convergence and stationarity analysis, and Woodbury complexity analysis from
`arXiv:2105.14641v1`, verified under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Formalization Notes

The notes below record mathematical statement discrepancies and substantive formalization
adjustments encountered while formalizing Vaibhav Kumar, Mark F. Flanagan, Derrick Wing Kwan Ng,
and Le-Nam Tran, *"On the Secrecy Rate under Statistical QoS Provisioning for RIS-Assisted MISO
Wiretap Channel"*, `arXiv:2105.14641v1` (`Draft_Vaibhav_v5.tex`).

### 1. Single-Antenna ($N = 1$) Boundary Case in Optimal Beamforming and BCAM Step 0 (Sections III.A & III.C)

- **Source location**: `Draft_Vaibhav_v5.tex`, Section II (line 257: $N \ge 1$),
  Section III.A, Eqs. (7)–(8) (lines 364–377), and Section III.C (lines 553–571,
  `arXiv:2105.14641v1`).
- **Source statement**: For $N \ge 1$ transmit antennas and power budget $P > 0$, Eq. (8)
  states that $\mathbf{w}_{\mathrm{opt}} = \sqrt{P}\mathbf{u}_{\max}$ maximizes
  $\frac{1 + \mathbf{w}^\dagger \mathbf{Z}_b(\boldsymbol{\theta})\mathbf{w}}{1 + \mathbf{w}^\dagger \mathbf{Z}_e(\boldsymbol{\theta})\mathbf{w}}$
  over the power ball $\mathcal{S}_w = \{\mathbf{w} \mid \lVert\mathbf{w}\rVert^2 \le P\}$, and
  Section III.C states that Algorithm 1 generates a non-decreasing sequence
  $f(\mathbf{w}_{n+1}, \boldsymbol{\theta}_{n+1}) \ge f(\mathbf{w}_{n+1}, \boldsymbol{\theta}_n) \ge f(\mathbf{w}_n, \boldsymbol{\theta}_n)$
  converging to a stationary point on $\mathcal{S}_w \times \mathcal{S}_\theta$.
- **Note**: Maximizing over the sphere $\lVert\mathbf{w}\rVert^2 = P$ is
  equivalent to maximizing over the ball $\mathcal{S}_w$ if and only if the maximum generalized
  eigenvalue $\lambda_{\max}$ of
  $(P\mathbf{Z}_e(\boldsymbol{\theta}) + \mathbf{I})^{-1}(P\mathbf{Z}_b(\boldsymbol{\theta}) + \mathbf{I})$
  satisfies $\lambda_{\max} \ge 1$ (since $\mathbf{w} = \mathbf{0} \in \mathcal{S}_w$ achieves
  $f(\mathbf{0}, \boldsymbol{\theta}) = 1$). When $N \ge 2$, the rank-1 eavesdropper channel
  $\mathbf{z}_e(\boldsymbol{\theta})$ always has a nontrivial nullspace, so $\lambda_{\max} \ge 1$
  holds unconditionally (`one_le_maxGeneralizedEigenvalue_of_two_le`). However, when $N = 1$ and
  $\lvert z_b(\boldsymbol{\theta})\rvert < \lvert z_e(\boldsymbol{\theta})\rvert$, every vector with
  $\lVert\mathbf{w}\rVert^2 = P$ yields
  $\lambda_{\max} = \frac{1 + P\lvert z_b(\boldsymbol{\theta})\rvert^2}{1 + P\lvert z_e(\boldsymbol{\theta})\rvert^2} < 1 = f(\mathbf{0}, \boldsymbol{\theta})$.
  Consequently, at $N = 1$ in that degraded regime, $\mathbf{w}_{\mathrm{opt}} = \sqrt{P}\mathbf{u}_{\max}$
  is strictly suboptimal on $\mathcal{S}_w$, step $0 \to 1$ of Algorithm 1 strictly decreases $f$
  when initialized at $\mathbf{w}_0 = \mathbf{0}$, and subsequential limit points (which satisfy
  $\lVert\mathbf{w}_\ast\rVert^2 = P$) do not maximize $f(\cdot, \boldsymbol{\theta}_\ast)$ over
  $\mathcal{S}_w$ (though objective monotonicity and convergence still hold unconditionally from
  iteration $n = 1$ onward because $\lVert\mathbf{w}_n\rVert^2 = P$ for all $n \ge 1$).
- **Formalized counterexamples and adjusted formulations**:
  - Counterexamples on genuine carriers ($N = 1, N_{\mathrm{ris}} = 1, P = 1$):
    `Papers.arxiv_2105_14641.exists_fin_one_optimalBeamformer_not_globalMax` in
    `Papers/arxiv_2105_14641/BeamformingOpt.lean` and
    `Papers.arxiv_2105_14641.exists_fin_one_bcam_step_zero_drop_and_not_stationary` in
    `Papers/arxiv_2105_14641/Convergence.lean`.
  - Adjusted formulations:
    - Sphere optimality for all $N \ge 1$: `sinrRatio_le_optimalBeamformer_of_norm_sq_eq`.
    - Full-ball optimality for all $N \ge 1$ via `repairedOptimalBeamformer` (selecting $\mathbf{0}$
      when $\lambda_{\max} < 1$ and $\sqrt{P}\mathbf{u}_{\max}$ when $\lambda_{\max} \ge 1$,
      agreeing identically with `optimalBeamformer` whenever $N \ge 2$):
      `sinrRatio_le_repairedOptimalBeamformer` and
      `repairedOptimalBeamformer_eq_optimalBeamformer_of_two_le` in
      `Papers/arxiv_2105_14641/BeamformingOpt.lean`.
    - Unconditional multi-antenna ($N \ge 2$) monotonicity, convergence, and block-coordinate /
      first-order stationarity (under Bertsekas's unique single-coordinate maximizer condition
      `HasUniquePhaseCoordMax` for $N_{\mathrm{ris}} \ge 2$, and with no uniqueness hypothesis for
      $N_{\mathrm{ris}} = 1$), plus unconditional tail convergence from $n = 1$ for all $N \ge 1$:
      `bcamIterates_tail_objective_converges`, `bcamIterates_objective_converges`,
      `isBlockCoordinateMaximizer_of_subseq_limit_fin_one`, and
      `isBlockCoordinateMaximizer_of_unique_coord_max` in
      `Papers/arxiv_2105_14641/Convergence.lean`.

### 2. Principal-Branch $\arctan$ Quadrant Shift in the Phase-Shift Auxiliary Angle $\varphi_l$ (Section III.B, line 490)

- **Source location**: `Draft_Vaibhav_v5.tex`, Section III.B, unnumbered display equations
  on lines 485–491 and Eqs. (17)–(20) (lines 494–516, `arXiv:2105.14641v1`).
- **Source statement**: To rewrite the numerator term
  $r_{bl}\beta_{el}\sin(\phi_l - \phi_{bl}) - r_{el}\beta_{bl}\sin(\phi_l - \phi_{el})$ as
  $r_l\sin(\phi_l + \varphi_l)$, line 490 defines
  $$\varphi_l = \arctan\!\left[\frac{-r_{bl}\beta_{el}\sin(\phi_{bl}) + r_{el}\beta_{bl}\sin(\phi_{el})}{r_{bl}\beta_{el}\cos(\phi_{bl}) - r_{el}\beta_{bl}\cos(\phi_{el})}\right].$$
- **Note**: Expanding $\sin(\phi_l + \varphi_l)$ requires
  $(r_l \cos\varphi_l, r_l \sin\varphi_l) = (X, Y)$ where
  $X = r_{bl}\beta_{el}\cos\phi_{bl} - r_{el}\beta_{bl}\cos\phi_{el}$ and
  $Y = -r_{bl}\beta_{el}\sin\phi_{bl} + r_{el}\beta_{bl}\sin\phi_{el}$. Because principal
  $\arctan : \mathbb{R} \to (-\pi/2, \pi/2)$ always has positive cosine, whenever $X < 0$ the
  literal quotient $\arctan(Y / X)$ differs from the true four-quadrant angle by $\pm\pi$, flipping
  the sign of $r_l\sin(\phi_l + \varphi_l)$ on line 485 and yielding strictly suboptimal candidate
  angles in Eqs. (18)–(20) (and dividing by $0$ when $X = 0, Y \neq 0$).
- **Formalized counterexample and adjusted formulation**:
  - Counterexample on genuine carriers ($N = 2, N_{\mathrm{ris}} = 1, P = 1$, $X = -6 < 0$)
    disproving both the line-485 harmonic identity and single-coordinate optimality under literal
    `Real.arctan (Y / X)`:
    `Papers.arxiv_2105_14641.exists_literalArctan_harmonic_and_opt_counterexample` in
    `Papers/arxiv_2105_14641/PhaseShiftOpt.lean`.
  - Adjusted formulation using the four-quadrant complex argument `Complex.arg (quadratureVec ...)`
    ($\mathrm{atan2}(Y, X)$), under which `hasDerivAt_phaseTrigRatio` and global unit-circle
    optimality `sinrRatio_update_le_optimalPhaseShift` hold universally:
    `Papers.arxiv_2105_14641.quadraturePhase` and
    `Papers.arxiv_2105_14641.sinrRatio_update_le_optimalPhaseShift` in
    `Papers/arxiv_2105_14641/PhaseShiftOpt.lean`.

### 3. Omitted Linear Term in the Woodbury Pencil Expansion (Section III.D, line 593)

- **Source location**: `Draft_Vaibhav_v5.tex`, Section III.D (*Efficient Implementation
  and Complexity Analysis*), unnumbered display equation on lines 591–594 (`arXiv:2105.14641v1`).
- **Source statement**: After applying the rank-1 Woodbury matrix identity on line 589 to obtain
  $$\bigl(P\mathbf{Z}_e(\boldsymbol{\theta}) + \mathbf{I}\bigr)^{-1}
    = \mathbf{I} - \frac{P\mathbf{z}_e(\boldsymbol{\theta})^\dagger \mathbf{z}_e(\boldsymbol{\theta})}{1 + P\mathbf{z}_e(\boldsymbol{\theta})\mathbf{z}_e(\boldsymbol{\theta})^\dagger},$$
  lines 591–594 write the product with $P\mathbf{Z}_b(\boldsymbol{\theta}) + \mathbf{I}$ as
  $$\bigl(P\mathbf{Z}_e(\boldsymbol{\theta}) + \mathbf{I}\bigr)^{-1}
    \bigl(P\mathbf{Z}_b(\boldsymbol{\theta}) + \mathbf{I}\bigr)
    = \mathbf{I} + P\mathbf{Z}_b(\boldsymbol{\theta})
      - \frac{P^2\mathbf{z}_e(\boldsymbol{\theta})^\dagger\mathbf{z}_e(\boldsymbol{\theta})\mathbf{z}_b(\boldsymbol{\theta})^\dagger\mathbf{z}_b(\boldsymbol{\theta})}{1 + P\mathbf{z}_e(\boldsymbol{\theta})\mathbf{z}_e(\boldsymbol{\theta})^\dagger}.$$
- **Note**: Distributing
  $-\frac{P\mathbf{Z}_e(\boldsymbol{\theta})}{1 + P\mathbf{z}_e(\boldsymbol{\theta})\mathbf{z}_e(\boldsymbol{\theta})^\dagger}$
  across $P\mathbf{Z}_b(\boldsymbol{\theta}) + \mathbf{I}$ produces an additional linear term
  $-\frac{P\mathbf{Z}_e(\boldsymbol{\theta})}{1 + P\mathbf{z}_e(\boldsymbol{\theta})\mathbf{z}_e(\boldsymbol{\theta})^\dagger}$
  from multiplication against $\mathbf{I}$, which is omitted in line 593. Restoring this term
  requires $\mathcal{O}(N^2)$ operations to form $\mathbf{Z}_e(\boldsymbol{\theta})$, so the
  $\mathcal{O}(N^2)$ pencil-formation complexity on lines 600–601 remains valid.
- **Formalized counterexample and adjusted formulation**:
  - Counterexample on genuine carriers ($N = 2, N_{\mathrm{ris}} = 1, P = 1$):
    `Papers.arxiv_2105_14641.exists_woodbury_pencil_omitted_term_counterexample` in
    `Papers/arxiv_2105_14641/WoodburyAndComplexity.lean`.
  - Exact amended identities and counted complexity model:
    `Papers.arxiv_2105_14641.rayleighPencilMatrix_eq_woodbury_gram`,
    `Papers.arxiv_2105_14641.rayleighPencilMatrix_eq_woodbury`, and
    `Papers.arxiv_2105_14641.countedWoodburyPencil` / `wUpdateMulCount` (explicitly
    accounting for $\mathbf{z}_e(\boldsymbol{\theta})$ and $\mathbf{Z}_e(\boldsymbol{\theta})$
    formation within $\mathcal{O}(N^3 + N N_{\mathrm{ris}})$) in
    `Papers/arxiv_2105_14641/WoodburyAndComplexity.lean`.

### 4. Effective Secrecy Rate Argument Binding and Small-Delay Limit (Section II, Eq. (3) and lines 315–330, 731–732)

- **Source location**: `Draft_Vaibhav_v5.tex`, Section II, Eq. (3) (lines 315–318), lines
  329–330, and Section IV, lines 731–732 (`arXiv:2105.14641v1`).
- **Source statement**: Eq. (3) writes
  $E_s(\mathbf{w}, \boldsymbol{\theta}) \triangleq \frac{-1}{\vartheta T \mathcal{B}} \ln\!\left(\mathbb{E}\left\{\exp\!\left(-\vartheta T \mathcal{B} \max_{\mathbf{w} \in \mathcal{S}_w, \boldsymbol{\theta} \in \mathcal{S}_\theta} R_s(\mathbf{w}, \boldsymbol{\theta})\right)\right\}\right)$,
  binding $\mathbf{w}, \boldsymbol{\theta}$ inside the maximization on the right-hand side while
  retaining $(\mathbf{w}, \boldsymbol{\theta})$ as arguments on the left-hand side. In addition,
  lines 329–330 and 731–732 state that as $\vartheta \to 0^+$, the ESR is identical to the ASR
  rather than the ergodic expectation $\mathbb{E}[R]$.
- **Formalized adjustment**: In `Papers/arxiv_2105_14641/SystemModel.lean`,
  `Papers.arxiv_2105_14641.effectiveSecrecyRate` models $E_s$ cleanly as a functional on a
  probability space (`MeasureTheory.IsProbabilityMeasure`) taking a random rate function and
  $\vartheta, T, \mathcal{B} > 0$. Under explicit integrability and local exponential
  integrability hypotheses (covering unbounded Rayleigh fading channels, alongside corollaries
  `tendsto_effectiveSecrecyRate_nhdsGT_zero_of_exp_abs_integrable` for two-sided local
  exponential integrability and `tendsto_effectiveSecrecyRate_nhdsGT_zero_of_nonneg` for
  non-negative integrable rates),
  `Papers.arxiv_2105_14641.tendsto_effectiveSecrecyRate_nhdsGT_zero` proves that
  $\lim_{\vartheta \to 0^+} E_s = \mathbb{E}[R]$ (the ergodic expectation), alongside pointwise
  SINR-to-ESR reduction (`effectiveSecrecyRate_le_of_pointwise_sinrRatio_le`) and antitone
  monotonicity in $\vartheta$ (`effectiveSecrecyRate_antitone_theta`).

### 5. Vacuity of the Monotonic Phase-Shift Branch and Explicit Denominator Margins (Section III.B, lines 496–500)

- **Source location**: `Draft_Vaibhav_v5.tex`, Section III.B, lines 496–500 (`arXiv:2105.14641v1`).
- **Source statement**: Following Eq. (17), lines 496–500 consider the branch
  $\lvert r_{bl} r_{el} \sin(\phi_{bl} - \phi_{el})\rvert > r_l$, in which $g'(\phi_l)$ would have
  no zeros on $[0, 2\pi)$ and $g(\phi_l)$ would be maximized at $\phi_l = 0$; additionally, the
  trigonometric ratio in Eq. (15) assumes positivity of the denominator
  $r_{el}\cos(\phi_l - \phi_{el}) + \beta_{el}$ without an explicit lower-bound proof.
- **Formalized adjustment**: In `Papers/arxiv_2105_14641/PhaseShiftOpt.lean`, we prove
  unconditionally that $1 \le \beta_{bl} - \lvert \alpha_{bl} \rvert$
  (`Papers.arxiv_2105_14641.one_le_coordRealConstBob_sub_norm`) and
  $1 \le \beta_{el} - \lvert \alpha_{el} \rvert$
  (`Papers.arxiv_2105_14641.one_le_coordRealConstEve_sub_norm`), ensuring strict positivity of
  both the numerator and denominator for all $\phi_l \in \mathbb{R}$. Using these margins,
  `Papers.arxiv_2105_14641.abs_cross_sin_le_amplitude` proves unconditionally that
  $\lvert r_{bl} r_{el} \sin(\phi_{bl} - \phi_{el})\rvert \le r_l$ for all feasible parameters,
  showing that the monotonic branch $\lvert r_{bl} r_{el} \sin(\phi_{bl} - \phi_{el})\rvert > r_l$
  is mathematically vacuous and critical points always exist.

### 6. Sublevel-Set Compactness and Bertsekas's Unique Single-Coordinate Maximizer Hypothesis (Section III.C, lines 561–571)

- **Source location**: `Draft_Vaibhav_v5.tex`, Section III.C, lines 561–571 (`arXiv:2105.14641v1`).
- **Source statement**: Lines 561–564 define
  $\mathcal{S} = \{(\mathbf{w}, \boldsymbol{\theta}) \mid f(\mathbf{w}, \boldsymbol{\theta}) \le f_\ast\}$
  without explicitly intersecting with $\mathcal{S}_w \times \mathcal{S}_\theta$, and lines
  566–571 invoke Bertsekas's block-coordinate ascent stationarity theorem without stating the
  unique single-coordinate maximizer hypothesis required when alternating over $N_{\mathrm{ris}} \ge 2$
  phase-shift coordinates.
- **Formalized adjustment**: In `Papers/arxiv_2105_14641/Convergence.lean`,
  `Papers.arxiv_2105_14641.sublevelFeasibleSet` explicitly intersects the sublevel condition
  $f(\mathbf{w}, \boldsymbol{\theta}) \le f_\ast$ with $\mathcal{S}_w \times \mathcal{S}_\theta$,
  yielding compactness (`isCompact_sublevelFeasibleSet`) and a convergent subsequence achieving
  $f_\ast$ (`bcamIterates_exists_convergent_subsequence`). Limit-point block-coordinate maximality
  is proved unconditionally for 2-block alternation ($N_{\mathrm{ris}} = 1, N \ge 2$) in
  `isBlockCoordinateMaximizer_of_subseq_limit_fin_one`, and for general $N_{\mathrm{ris}} \ge 2$ in
  `isBlockCoordinateMaximizer_of_unique_coord_max` under Bertsekas's unique single-coordinate
  maximizer hypothesis `Papers.arxiv_2105_14641.HasUniquePhaseCoordMax` (shown to be inhabited on
  a concrete witness in `exists_hasUniquePhaseCoordMax_witness`).

## Source & Attribution

- **Title**: *On the Secrecy Rate under Statistical QoS Provisioning for RIS-Assisted MISO Wiretap Channel*
- **Author(s)**: Vaibhav Kumar, Mark F. Flanagan, Derrick Wing Kwan Ng, Le-Nam Tran
- **Copyright**: Copyright © 2021 Vaibhav Kumar, Mark F. Flanagan, Derrick Wing Kwan Ng, Le-Nam Tran (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.14641 (`arXiv:2105.14641v1`); arXiv cs.IT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized mathematical content**:
  1. **Section II (System Model and Problem Formulation)**: Noise-normalized channels, end-to-end
     effective channels $\mathbf{z}_b(\boldsymbol{\theta})$ and $\mathbf{z}_e(\boldsymbol{\theta})$,
     rank-1 Hermitian Gram matrices $\mathbf{Z}_b(\boldsymbol{\theta})$ and
     $\mathbf{Z}_e(\boldsymbol{\theta})$, compact feasible sets $\mathcal{S}_w$ and
     $\mathcal{S}_\theta$, secrecy SINR ratio $f(\mathbf{w}, \boldsymbol{\theta})$, achievable
     secrecy rate $R_s(\mathbf{w}, \boldsymbol{\theta})$, statistical-QoS effective secrecy rate
     $E_s$, reduction of $E_s$ maximization to per-realization $f(\mathbf{w}, \boldsymbol{\theta})$
     maximization (`effectiveSecrecyRate_le_of_pointwise_sinrRatio_le`), small-delay limit
     $\lim_{\vartheta \to 0^+} E_s = \mathbb{E}[R]$ (`tendsto_effectiveSecrecyRate_nhdsGT_zero`),
     and monotonicity of $E_s$ with respect to the delay QoS exponent $\vartheta > 0$.
  2. **Section III.A (Optimal Transmit Beamforming)**: Positive-definite matrix square-root and
     inverse-square-root spectral calculus, generalized Rayleigh pencil
     $(P\mathbf{Z}_e(\boldsymbol{\theta}) + \mathbf{I})^{-1}(P\mathbf{Z}_b(\boldsymbol{\theta}) + \mathbf{I})$,
     closed-form beamformer $\mathbf{w}_{\mathrm{opt}} = \sqrt{P}\mathbf{u}_{\max}$ (Eq. (8)),
     sphere optimality for all $N \ge 1$, global ball optimality over $\mathcal{S}_w$ whenever
     $\lambda_{\max} \ge 1$ (holding unconditionally for all $N \ge 2$), and sharp $N \ge 1$
     power-ball optimality via `repairedOptimalBeamformer` alongside the $N = 1$ boundary
     counterexample (see `## Formalization Notes`).
  3. **Section III.B (Optimal RIS Phase Shifts)**: Hermitian quadratic expansion in
     $\boldsymbol{\theta}$ (Eqs. (9)–(13)), single-element coordinate
     isolation (Eq. (14)), positive denominator/numerator margins
     $1 \le \beta_{bl} - |\alpha_{bl}|$ and $1 \le \beta_{el} - |\alpha_{el}|$, exact derivative
     of the trigonometric ratio $g(\phi_l)$ (Eqs. (16)–(17)), unconditional critical
     bound $|r_{bl} r_{el} \sin(\phi_{bl} - \phi_{el})| \le r_l$, four-quadrant auxiliary angle
     repair and principal-$\arctan$ counterexample (see `## Formalization Notes`), global coordinate optimality
     of $\theta_{l,\mathrm{opt}} = \exp(j\phi_{l,\mathrm{opt}})$ (Eqs. (19)–(20)),
     and vanishing coordinate phase derivative at maximizers.
  4. **Section III.C (Algorithm 1 & Convergence Analysis)**: Sequential RIS sweep and full BCAM
     iterates (Algorithm 1), feasibility preservation, unconditional tail monotonicity and convergence
     from $n = 1$ for all $N \ge 1$, full monotonicity and convergence
     $\lim_{n \to \infty} f(\mathbf{w}_n, \boldsymbol{\theta}_n) = f_\ast$ for $N \ge 2$ (plus
     $N = 1$ step-0 counterexample), compactness of the sublevel set $\mathcal{S} \cap (\mathcal{S}_w \times \mathcal{S}_\theta)$, existence of a
     convergent subsequence achieving $f_\ast$, and block-coordinate + first-order directional
     stationarity of limit points (unconditionally for 2-block alternation
     $N_{\mathrm{ris}} = 1, N \ge 2$, and under Bertsekas's unique coordinate-maximizer condition
     `HasUniquePhaseCoordMax` for general $N_{\mathrm{ris}}$).
  5. **Section III.D (Woodbury Simplification & Complexity Analysis)**: Rank-1 Woodbury inverse of
     $P\mathbf{Z}_e(\boldsymbol{\theta}) + \mathbf{I}$, repaired Woodbury expansion of the
     generalized Rayleigh pencil and counterexample to the literal line-593 omission (see
     `## Formalization Notes`), multiplication-counted operational model (`MulCounted`) of
     Algorithm 1's Woodbury pencil (explicitly including $\mathbf{z}_e$/$\mathbf{Z}_e$ formation)
     and coordinate-wise phase-shift updates, extracted multiplication counts (`*_mulCount`), and
     asymptotic $\mathcal{O}(N^3 + N N_{\mathrm{ris}} + N_{\mathrm{ris}}^2)$ per-iteration
     complexity bounds.
  6. **Section IV (Path-Loss Model & Non-Vacuity)**: Path-loss equations, benchmark geometry, and
     concrete non-degenerate MISO-RIS witnesses ($N = 2, N_{\mathrm{ris}} = 2, P = 1$).
- **Empirical boundary**: Section IV Monte-Carlo simulation plots (`Fig. 2`–`Fig. 5`, averaging
  50 to $10^3$ random Rayleigh fading realizations) are numerical experiments rather than
  analytical theorems; the underlying path-loss equations, benchmark geometry, small-delay limit,
  and analytic monotonicity in $\vartheta$ are formalized in `SystemModel.lean`.

## Module Structure

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2105_14641/SystemModel.lean` | Section II channel model, ASR, ESR, $\vartheta \to 0^+$ limit, monotonicity in $\vartheta$, compactness, and Section IV path-loss model |
| `Papers/arxiv_2105_14641/BeamformingOpt.lean` | Section III.A closed-form beamforming vector $\mathbf{w}_{\mathrm{opt}}$, generalized Rayleigh optimality, and $N \ge 1$ power-ball repair |
| `Papers/arxiv_2105_14641/PhaseShiftOpt.lean` | Section III.B quadratic expansion in $\boldsymbol{\theta}$, closed-form coordinate phase update $\theta_{l,\mathrm{opt}}$, and first-order stationarity |
| `Papers/arxiv_2105_14641/Convergence.lean` | Algorithm 1 (BCAM) and Section III.C objective convergence, subsequential limits, and block-coordinate plus directional stationarity |
| `Papers/arxiv_2105_14641/WoodburyAndComplexity.lean` | Section III.D rank-1 Woodbury pencil decomposition, big-O multiplication complexity, and non-vacuity witnesses |
