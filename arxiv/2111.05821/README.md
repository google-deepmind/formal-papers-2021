# Formalization of `arxiv-2111.05821`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Hamid Emadi, Harshvardhan Uppaluru,
Hashem Ashrafiuon, and Hossein Rastgoftar, *Collision-Free Continuum Deformation Coordination of a
Multi-Quadcopter System Using Cooperative Localization*, staged at
`mainECC.tex`.

**Modules**: `Papers.arxiv_2111_05821.*` ([`Papers/arxiv_2111_05821/`](Papers/arxiv_2111_05821/)).
**Namespace**: `Papers.arxiv_2111_05821`.

## Formalization Notes

Informal source: Hamid Emadi, Harshvardhan Uppaluru, Hashem Ashrafiuon, and Hossein Rastgoftar,
*Collision-Free Continuum Deformation Coordination of a Multi-Quadcopter System Using Cooperative
Localization*, `arXiv:2111.05821v1` (2021-11-10, staged at
`mainECC.tex`).

---

### Note

#### Note 1: Column Dimension of `B_SYS`

1. **Exact source location**: `mainECC.tex`, Section 3
   (Collective Dynamics of MQS, network state-space equations, lines
   269–273 and 279–309):
   > Line 279: "$\mathbf{A}_{SYS}\in \mathbb{R}^{12N\times 12N},
   > \mathbf{B}_{SYS}\in \mathbb{R}^{12N\times 12N}$"
   > Lines 289–303: $\mathbf{B}_{SYS}$ has four bottom blocks $K_r \mathbf{I}_3 \otimes
   > \mathbf{L}_0$ with $\mathbf{L}_0 \in \mathbb{R}^{N \times 3}$, multiplying the
   > leader trajectory jet $[\mathbf{S}_L^T, \dot{\mathbf{S}}_L^T, \ddot{\mathbf{S}}_L^T,
   > \dddot{\mathbf{S}}_L^T]^T$ where $\mathbf{S}_L \in \mathbb{R}^9$.
2. **Note**: Because $\mathbf{L}_0 \in \mathbb{R}^{N \times 3}$ and
   $\mathbf{S}_L \in \mathbb{R}^9$, each block $K_r(\mathbf{I}_3 \otimes \mathbf{L}_0)$ has
   size $3N \times 9$, so the four-block-column input matrix $\mathbf{B}_{SYS}$ has $12N$ rows
   and $36$ columns rather than $12N$ columns. Whenever there is at least one follower
   ($N = 3 + m \ge 4$, $m \ge 1$), $12(3 + m) \neq 36$ (e.g., $96 \neq 36$ for $N = 8$).
3. **Compiling Lean counterexample**: In [`CollectiveDynamics.lean`](Papers/arxiv_2111_05821/CollectiveDynamics.lean):
   - `Papers.arxiv_2111_05821.erratum_collectiveSysB_dim_mismatch`
4. **Amended formalization**: `Papers.arxiv_2111_05821.collectiveSysB` in
   [`CollectiveDynamics.lean`](Papers/arxiv_2111_05821/CollectiveDynamics.lean) has matrix type
   `Matrix (Fin 4 × (Fin 3 × AgentIdx m)) (Fin 4 × (Fin 3 × Fin 3)) ℝ` (dimensions
   `12(3 + m) × 36`).

---

#### Note 2: Error Vector Definition `E(t)` and Forcing Term `(I₃ ⊗ Hᵀ)` in Error Dynamics

1. **Exact source location**: `mainECC.tex`, Section 3
   (lines 329–349, Eq. (20)) and Section 5 (lines 383–396, Eq. (29)):
   > Line 329: "by defining $\mathbf{E}(t) = \mathbf{Y}(t) - \mathbf{Y}_d(t)$"
   > Lines 347 & 394: bottom block $+(\mathbf{I}_3 \otimes \mathbf{H}^T)\ddddot{\mathbf{S}}_L$
2. **Note**:
   - **Dimension of $\mathbf{E}(t)$**: In line 279, the output vector $\mathbf{Y}(t)$ has
     dimension $36(N - 2)$, whereas $\mathbf{Y}_d(t) = (\mathbf{I}_3 \otimes \mathbf{H})
     \mathbf{S}_L$ has dimension $3N$ (lines 321–327). For every $N \ge 1$,
     $36(N - 2) \neq 3N$; the tracking error vector is the position deviation
     $\mathbf{X}(t) - \mathbf{Y}_d(t) \in \mathbb{R}^{3N}$.
   - **Forcing block dimension and sign**: Since $\mathbf{H} = -\mathbf{L}^{-1}\mathbf{L}_0 \in
     \mathbb{R}^{N \times 3}$, its transpose $\mathbf{H}^T \in \mathbb{R}^{3 \times N}$ yields
     $9$ rows in $\mathbf{I}_3 \otimes \mathbf{H}^T$, which never equals $3(3 + m)$ when
     $m \ge 1$. Moreover, differentiating $\mathbf{E} = \mathbf{X} - (\mathbf{I}_3 \otimes
     \mathbf{H})\mathbf{S}_L$ four times via $\mathbf{L}\mathbf{H} = -\mathbf{L}_0$ produces the
     forcing term $-(\mathbf{I}_3 \otimes \mathbf{H})\ddddot{\mathbf{S}}_L$; thus even when
     $m = 0$ ($N = 3$, $\mathbf{H} = \mathbf{I}_3$), the printed $+(\mathbf{I}_3 \otimes
     \mathbf{H}^T)\ddddot{\mathbf{S}}_L$ has the opposite sign for every nonzero
     $\ddddot{\mathbf{S}}_L$. (Eq. (29) also omits the homogeneous
     term $\exp((t - t_0)\mathbf{A}_{SYS})\mathbf{E}_{\text{jet}}(t_0)$ when
     $\mathbf{E}_{\text{jet}}(t_0) \neq 0$.)
3. **Compiling Lean counterexamples**: In [`CollectiveDynamics.lean`](Papers/arxiv_2111_05821/CollectiveDynamics.lean):
   - `Papers.arxiv_2111_05821.erratum_errorVec_dim_mismatch`
   - `Papers.arxiv_2111_05821.erratum_errorDynamics_HT_dim_and_sign`
4. **Amended formalization**: `Papers.arxiv_2111_05821.errorForcingVec` and
   `Papers.arxiv_2111_05821.hasDerivAt_collectiveError` in [`CollectiveDynamics.lean`](Papers/arxiv_2111_05821/CollectiveDynamics.lean),
   together with `Papers.arxiv_2111_05821.collectiveError_eq_variationOfConstants` and
   `Papers.arxiv_2111_05821.collectiveError_eq_variationOfConstants_zero_init` in
   [`WaypointPlanning.lean`](Papers/arxiv_2111_05821/WaypointPlanning.lean).

---

#### Note 3: Discrete-Time Kalman Measurement Epoch and Notation

1. **Exact source location**: `mainECC.tex`, Section 4
   (State Estimation of MQS, discrete network state space, Eqs. (21)–(22),
   lines 363–375):
   > Line 365: "$\mathbf{y}_{[k+1]} = \mathbf{C}_{SYS}\mathbf{x}_{[k]} + \mathbf{\nu}_{[k]}$"
   > Line 372: "$\mathbf{x}^+_{[k+1]} = \mathbf{x}^-_{[k+1]} + \mathbf{K}_{[k+1]}
   > (\mathbf{y}_{[k+1]} - \mathbf{C}\mathbf{x}^-_{[k+1]})$"
2. **Note**: Line 372 forms the innovation against the epoch-$(k+1)$ prior
   estimate $\hat{\mathbf{x}}^-_{[k+1]}$, which matches the measurement model
   $\mathbf{y}_{[k+1]} = \mathbf{C}_{SYS}\mathbf{x}_{[k+1]} + \mathbf{\nu}_{[k]}$. Evaluating
   line 365 literally with $\mathbf{x}_{[k]}$ rather than $\mathbf{x}_{[k+1]}$ shifts the
   innovation expectation away from $0$ under nonzero control input (e.g., for `witnessLeaders`,
   `witnessFollowers`, `K = (10, 35, 50, 35)`, `Δt = 0.01`, `Q = R = P₀ = 0.01 • 1`, and
   `u = 1`, the step-`0` innovation mean has entry `-1.3 ≠ 0` and variance `0.02` rather than
   `≥ 0.03`). In addition, line 369 prints `A` for `A_{SYS}` and `Q_{[]k]}`, line 372 prints `C`
   for `C_{SYS}`, and line 375 reverses the prose labels "prior" and "posterior" for `$^+$` and
   `$^-$.`
3. **Compiling Lean counterexamples**: In [`KalmanEstimation.lean`](Papers/arxiv_2111_05821/KalmanEstimation.lean):
   - `Papers.arxiv_2111_05821.literalMeasurementSeq`
   - `Papers.arxiv_2111_05821.literalInnovation_biased_of_isSecondOrderRealization`
   - `Papers.arxiv_2111_05821.erratum_literalMeasEq_biased_innovation`
4. **Amended formalization**: `Papers.arxiv_2111_05821.mqsMeasurementSeq` measures
   `measMatrixC nbr *ᵥ mqsStateTrajectory ... (k + 1) ω + ν k ω`, giving exact zero-mean
   innovations (`Papers.arxiv_2111_05821.vecMean_mqsSeqInnovation_eq_zero`) and exact innovation
   covariance tracking (`Papers.arxiv_2111_05821.vecCov_mqsSeqInnovation_eq_mqsInnovCov`).

---

#### Note 4: Literal Entrywise Indexing and Arc Orientation of `C₀`

1. **Exact source location**: `mainECC.tex`, Section 3
   (lines 311–319):
   > $\mathbf{C}_0 \in \mathbb{R}^{3(N-2) \times N}$ defined by ${C_0}_{i,j} = 1$ for
   > ($i = j, j \in \mathcal{V}_L$) or ($(j,i) \in \mathcal{E}, j \in \mathcal{V}_F$),
   > $-1$ for ($i = j, j \in \mathcal{V}_F$), and $0$ otherwise.
2. **Note**: The matrix $\mathbf{C}_0$ has $3(N - 2) = 3(m + 1)$ rows ($3$
   leader absolute coordinates and $3m$ follower relative-measurement edges), yet the piecewise
   formula compares row index $i \in \{1, \dots, 3(N - 2)\}$ directly against vertex index
   $j \in \{1, \dots, N\}$ and checks $(j, i) \in \mathcal{E}$ with $j \in \mathcal{V}_F$. As a
   result, for every $m \ge 1$ ($N = 3 + m \ge 4$), every row $r$ with $N \le r < 3(N - 2)$ is
   identically zero, losing the follower relative-position rows.
3. **Compiling Lean counterexamples**: In [`CollectiveDynamics.lean`](Papers/arxiv_2111_05821/CollectiveDynamics.lean):
   - `Papers.arxiv_2111_05821.paperLiteralC₀`
   - `Papers.arxiv_2111_05821.erratum_literalC₀_rows_zero`
4. **Amended formalization**: `Papers.arxiv_2111_05821.measMatrixC₀` indexes rows by
   `MeasRowIdx m := Fin 3 ⊕ (Fin m × Fin 3)` (encoding `v (nbr i k) - v (Sum.inr i)` on each
   follower measurement row), yielding injective output maps `measMatrixC₀_mulVec_injective` and
   `measMatrixC_mulVec_injective` under `IsLeaderReachableByNbr`.

---

#### Note 5: 3-2-1 Euler Matrix Product Order and Intermediate Axis Frame Transformation

1. **Exact source location**: `mainECC.tex`, Appendix A
   (Eqs. 30–31 at lines 494–501, and lines 581–587):
   > Line 495: $\boldsymbol{R}(\phi,\theta,\psi) = \boldsymbol{R}(\phi,0,0)
   > \boldsymbol{R}(0,\theta,0)\boldsymbol{R}(0,0,\psi)$
   > Line 581: $\hat{\boldsymbol{j}}_2 = \boldsymbol{R}(\phi,0,0)\hat{\boldsymbol{j}}_b$ and
   > $\hat{\boldsymbol{k}}_1 = \boldsymbol{R}(\phi,\theta,0)\hat{\boldsymbol{k}}_b$
2. **Note**:
   - **Euler product order**: Multiplying left-to-right $\boldsymbol{R}_x(\phi)\boldsymbol{R}_y(\theta)\boldsymbol{R}_z(\psi)$
     disagrees with the explicit intrinsic 3-2-1 body-to-inertial matrix printed in lines 496–500,
     which equals $\boldsymbol{R}_z(\psi)\boldsymbol{R}_y(\theta)\boldsymbol{R}_x(\phi)$ (for
     example at $\phi = \pi/2, \theta = \pi/2, \psi = 0$).
   - **Body-frame intermediate unit vectors**: Representing $\hat{\boldsymbol{j}}_2$ and
     $\hat{\boldsymbol{k}}_1$ in body-fixed coordinates to obtain $\boldsymbol{\Gamma}(\phi,\theta)$
     requires the transpose rotations $\boldsymbol{R}_x(\phi)^T \hat{\boldsymbol{j}}_b$ and
     $(\boldsymbol{R}_y(\theta)\boldsymbol{R}_x(\phi))^T \hat{\boldsymbol{k}}_b$; the forward
     rotations $\boldsymbol{R}_x(\phi)\hat{\boldsymbol{j}}_b$ and
     $\boldsymbol{R}(\phi,\theta,0)\hat{\boldsymbol{k}}_b$ differ from columns `1` and `2` of
     $\boldsymbol{\Gamma}(\phi,\theta)$ (e.g., at $\phi = \pi/2, \theta = 0$).
3. **Compiling Lean counterexamples**: In [`QuadcopterDynamics.lean`](Papers/arxiv_2111_05821/QuadcopterDynamics.lean):
   - `Papers.arxiv_2111_05821.erratum_eulerRotMatrix_literal_product_ne`
   - `Papers.arxiv_2111_05821.erratum_bodyFrame_axis_inversion`
4. **Amended formalization**: `Papers.arxiv_2111_05821.eulerRotMatrix_eq_rotZ_mul_rotY_mul_rotX` and
   `Papers.arxiv_2111_05821.hasDerivAt_eulerRotMatrix_mulVec_const` in
   [`QuadcopterDynamics.lean`](Papers/arxiv_2111_05821/QuadcopterDynamics.lean).

---

#### Note 6: Feedback Linearization Yaw Decoupling, Internal Yaw Dynamics, `O₃`, and `O₄`

1. **Exact source location**: `mainECC.tex`, Appendix B
   (lines 657–669, 688–691, and 726–738):
   - **(a) Yaw torque Lie derivative (line 659)**: states
     $L_{\tilde{\boldsymbol{g}}_i} L_{\tilde{\boldsymbol{f}}}^3 q \neq 0$ for all $i = 1,\dots,4$.
     Under Assumption 1 (diagonal $\boldsymbol{J}$), the fourth column $\tilde{\boldsymbol{g}}_4$
     acts only on $\dot{\omega}_z$, whose cross product with $\hat{\boldsymbol{k}}_b = [0,0,1]^T$
     vanishes identically, so $L_{\tilde{\boldsymbol{g}}_4} L_{\tilde{\boldsymbol{f}}}^3 q = 0$
     everywhere (`erratum_lieDeriv_yawTorque_eq_zero`). Only the 3×3 decoupling block
     `decoupling3x3` for $(u_p, \tau_\phi, \tau_\theta)$ is invertible when $\cos\theta \neq 0$ and
     $p \neq 0$.
   - **(b) Internal yaw matrix (Eq. 50, lines 662–669, 688–691)**: writes
     $\dot{\boldsymbol{\zeta}} = \begin{bmatrix}0 & 0\\ 0 & 1\end{bmatrix}\boldsymbol{\zeta} +
     \begin{bmatrix}0\\ 1\end{bmatrix} u_\psi$ for $\boldsymbol{\zeta} = [\psi, \dot{\psi}]^T$.
     With $u_\psi = -K_1 \dot{\psi} - K_2 \psi$, the resulting closed-loop matrix
     $\begin{bmatrix}0 & 0\\ -K_2 & 1 - K_1\end{bmatrix}$ has characteristic eigenvalue $0$ for
     all $(K_1, K_2)$ and leaves $\psi(t) = \psi(0) \neq 0$ constant rather than converging to $0$
     (`erratum_internalYawMatrix_not_convergent`); the double-integrator dynamics
     $\begin{bmatrix}0 & 1\\ 0 & 0\end{bmatrix}$ yield `repairedInternalYawClosedLoop`, which is
     Hurwitz iff $K_1 > 0$ and $K_2 > 0$ (`isHurwitzStable_repairedInternalYawMatrix_iff`).
   - **(c) Order and zero-block dimensions of $\boldsymbol{O}_3$ (Eq. 62, lines 728–732)**:
     prints $(\boldsymbol{J}\tilde{\boldsymbol{B}}_1)^{-1}$ in reversed order as
     $\boldsymbol{J}^{-1}\tilde{\boldsymbol{B}}_1^{-1}$ (together with a $1 \times 3$ zero label in
     the lower-left block). At $\phi = 0, \theta = \pi/4$ with Table 1 parameters,
     $\boldsymbol{O}_1\boldsymbol{O}_3^{\text{lit}}$ has nonzero column `3` whereas
     $\boldsymbol{O}_1(\tilde{\boldsymbol{B}}_1^{-1}\boldsymbol{J}^{-1})$ cancels the yaw torque
     column identically (`erratum_O3_order_mismatch`).
   - **(d) Omitted $\tilde{\boldsymbol{B}}_1^{-1}$ factor in $\boldsymbol{O}_4$ (Eq. 63, lines 733–738)**:
     prints $-\tilde{\boldsymbol{B}}_1^{-1}\tilde{\boldsymbol{B}}_2 - \boldsymbol{J}^{-1}
     [\boldsymbol{\omega}\times(\boldsymbol{J}\boldsymbol{\omega})]$ instead of
     $-\tilde{\boldsymbol{B}}_1^{-1}(\tilde{\boldsymbol{B}}_2 + \boldsymbol{J}^{-1}
     [\boldsymbol{\omega}\times(\boldsymbol{J}\boldsymbol{\omega})])$. Whenever $I_z \neq I_x$
     and $\tilde{\boldsymbol{B}}_1^{-1} \neq \boldsymbol{I}_3$ (e.g., at $\phi = \pi/2,
     \theta = 0$ on `standardQuadcopter`), the literal $\boldsymbol{O}_4$ fails to invert
     Eq. (45) (`erratum_O4_omitted_inv_gamma`).
3. **Compiling Lean counterexamples**: In [`QuadcopterDynamics.lean`](Papers/arxiv_2111_05821/QuadcopterDynamics.lean):
   - `Papers.arxiv_2111_05821.erratum_lieDeriv_yawTorque_eq_zero`
   - `Papers.arxiv_2111_05821.erratum_internalYawMatrix_not_convergent`
   - `Papers.arxiv_2111_05821.erratum_O3_order_mismatch`
   - `Papers.arxiv_2111_05821.erratum_O4_omitted_inv_gamma`
4. **Amended formalization**: `Papers.arxiv_2111_05821.decoupling3x3`,
   `Papers.arxiv_2111_05821.isUnit_decoupling3x3`, `Papers.arxiv_2111_05821.repairedInternalYawClosedLoop`,
   `Papers.arxiv_2111_05821.isHurwitzStable_repairedInternalYawMatrix_iff`,
   `Papers.arxiv_2111_05821.matrixO3Repaired`, `Papers.arxiv_2111_05821.vecO4Repaired`,
   `Papers.arxiv_2111_05821.thetaVec_eq_O3Repaired_mulVec_add_O4Repaired`, and
   `Papers.arxiv_2111_05821.feedforward_linearization_eq` in
   [`QuadcopterDynamics.lean`](Papers/arxiv_2111_05821/QuadcopterDynamics.lean).

## Source & Attribution

- **Title**: *Collision-Free Continuum Deformation Coordination of a Multi-Quadcopter System Using Cooperative Localization*
- **Authors / Creators**: Hamid Emadi, Harshvardhan Uppaluru, Hashem Ashrafiuon, and Hossein Rastgoftar
- **Source**: [`https://arxiv.org/abs/2111.05821`](https://arxiv.org/abs/2111.05821) (`arXiv:2111.05821v1`, staged TeX `mainECC.tex`, publication date 2021-11-10)
- **Public-Domain Dedication & Copyright Notice**: Dedicated to the public domain by the authors under Creative Commons Zero (`CC0 1.0 Universal`); no copyright is asserted on the source preprint.
- **License**: CC0 1.0 Universal (`CC0 1.0`) — [`https://creativecommons.org/publicdomain/zero/1.0/`](https://creativecommons.org/publicdomain/zero/1.0/) ([legalcode](https://creativecommons.org/publicdomain/zero/1.0/legalcode))
- **Disclaimer of Warranties**: The source work and this formalization are provided as-is without warranties of any kind (see Section 4(b) of the CC0 1.0 legalcode).
- **Modification / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2111_05821/`, `formalization.yaml`, and `README.md`) is an AI-generated adaptation of the source preprint into Lean 4.
- **Non-Endorsement Notice**: Neither the original authors nor any affiliated institutions endorse this formalization.

## Scope

All results are verified in Lean under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
without custom axioms or external axiomatic pillars.

- **Compiled-TeX scope**: Covers all definitions, collective dynamics, observability, Kalman
  filtering, path planning, coupled closed-loop tracking and rotor-speed safety, and physical
  modeling results from compiled Sections 2–6 and Appendices A–B of `mainECC.tex` up to
  `\end{document}` (excluding `%`-commented draft lines 746–803).
- **External figures (`plots/*.png`)**: Section 6 presents the initial agent coordinates,
  digraph, waypoints, and obstacles only graphically in `plots/*.png` without printed numerical
  tables in `mainECC.tex`. Accordingly, [`SimulationWitness.lean`](Papers/arxiv_2111_05821/SimulationWitness.lean)
  uses explicit non-degenerate eight-quadcopter reference coordinates (`simLeaders`, `simFollowers`),
  a cooperative localization digraph (`simDigraph`, `simNbr` with agent `4` observing agents
  `1, 5, 7`), teamwide obstacle-free corridor `simCorridorSet = [0, 22]^2 × ℝ`, disjoint obstacle
  `simObstacleBox = {r | 23 ≤ r 0}` (margin `1 > δ = 0.5`), and translation waypoints
  (`simDisplWaypoints`) together with every numerical parameter printed in `mainECC.tex` (Table 1
  quadcopter parameters, `K = (10, 35, 50, 35)`, `Δt = 0.01`, `σ = 0.1`, `δ = 0.5`,
  `ω_r^max = 750`, and Section 6's reported travel time `T* = 640`).
- **Shortest-path search**: Section 5's `A*` waypoint search is formalized in terms of shortest
  simple walks on finite Euclidean-weighted quivers (`exists_shortest_waypoint_walk`).

## Module Architecture

| Module | LOC | Mathematical Scope | Source Sections / Lines |
|---|---:|---|---|
| [`FormationGeometry.lean`](Papers/arxiv_2111_05821/FormationGeometry.lean) | 803 | `AgentIdx`, `IsCooperativeLocalizationGraph`, `IsFollowerInNeighborMap`, `barycentricRefMatrix` determinant & `AffineIndependent` equivalence, `barycentricWeights` & `AffineBasis.coord`, `homogeneousDeform`, `followerDesiredPos` & convex-hull containment, `SatisfiesRotorSpeedSafety`, `SatisfiesTrackingSafety`, `collisionFree_of_homogeneousDeform`, benchmarks | Sec. 2 (Problem Statement, L119–209) |
| [`QuadcopterDynamics.lean`](Papers/arxiv_2111_05821/QuadcopterDynamics.lean) | 1,497 | `RigidQuadcopter`, Table 1 `standardQuadcopter` & hover rotor speed `< 750`, `SO(3)` 3-2-1 Euler rotations, `rotorMixingMatrix`, `eulerRateMatrix`, angular-acceleration kinematics, 12D/14D dynamics & compatibility (`extQuadDrift_eq_quadDrift_add_thrustCol`, `hasDerivAt_comp_extQuadDynamics`), `Dynamics.iteratedLieDeriv` up to order 4, `decoupling3x3`, yaw internal loop, `O₁..O₄` feedback linearization, Notes 5 & 6 | Table 1 (L405–420), Sec. 6 (L468), App. A–B (L481–742) |
| [`QuadcopterFlatness.lean`](Papers/arxiv_2111_05821/QuadcopterFlatness.lean) | 1,047 | Differential flatness inversion (`flatRot`, `flatBodyRates`, `flatThrust`, `flatOmega`, `flatState14`, `flatControl4`), exact 14D ODE and rotor-mixing realization (`hasDerivAt_flatState14`), and `C²`/continuity bounds around hover (`continuousAt_flatTau_zero`, `exists_hover_flat_margin`) | Sec. 2 (L191–198), Sec. 5 (L400), App. A–B |
| [`CollectiveDynamics.lean`](Papers/arxiv_2111_05821/CollectiveDynamics.lean) | 950 | `barycentricWeightSubmatrix` (`W₀`), nilpotent `weightMatrix` (`W`), invertible `collectiveLaplacian` (`L`), `followerExtensionMatrix` (`H`), Kronecker vectorization `desiredConcatVec`, `collectiveSysA`, `collectiveSysB`, charpoly & quartic Routh–Hurwitz criterion, `measMatrixC₀`, `measMatrixC` injectivity under reachability, error ODE, Notes 1, 2, 4 | Sec. 3 (Collective Dynamics of MQS, L212–350) |
| [`KalmanEstimation.lean`](Papers/arxiv_2111_05821/KalmanEstimation.lean) | 1,421 | Euler discretization (`discreteSysF`, `discreteSysG`), continuous & discrete observability rank `12 * (3 + m)` + isolated-follower counterexample, `L²(P)` error moments, unbiasedness, covariance tracking, `PosDef` & Joseph/precision updates, universe-polymorphic `[Nontrivial]` Gaussian realization existence, Note 3 | Sec. 4 (State Estimation of MQS, L358–376) |
| [`WaypointPlanning.lean`](Papers/arxiv_2111_05821/WaypointPlanning.lean) | 1,052 | Euclidean quiver shortest walks, `linearSegmentTime`, Hermite uniqueness of `quinticBlend`, convex segment safety, variation-of-constants integral, Hurwitz ISS `O(T_j⁻⁴)` error decay (`exists_trackingError_decay_quintic`) | Sec. 5 (Path Planning, L377–397) |
| [`RotorSafety.lean`](Papers/arxiv_2111_05821/RotorSafety.lean) | 1,366 | `duhamelCutoffSol`, `exists_rotorSpeedSafety_near_hover`, `clampedQuinticDesiredPos`, `IsQuadcopterRealization`, coupled closed-loop rotor-speed safety (`IsQuinticRotorSafeAt`), `O(T_j⁻²)` flatness rotor-safety threshold (`exists_safeTime_rotorSafety`), and small-`T` rotor saturation violation (`exists_unsafeTime_rotorSafety`) | Sec. 2 (L191–198), Sec. 5 (L400) |
| [`WaypointSafety.lean`](Papers/arxiv_2111_05821/WaypointSafety.lean) | 906 | `clampedQuinticDesiredPos_eq_homogeneousDeform`, `clampedQuinticDesiredPos_dist_ge`, `IsQuinticTrackingSafeAt`, `exists_safeTime_trackingSafety`, `exists_collisionFree_of_sufficient_time`, `exists_unsafeTime_trackingSafety`, `Optimization.bisectionIter` convergence (`tendsto_bisectionIter_eq_sInf`), coupled `IsFormalTimeSafe` (`IsQuinticTrackingSafeAt` & `IsQuinticRotorSafeAt` over `T' ≥ T`) and `exists_bisection_formalTimeSafe`, `witness_waypoint_planning` | Sec. 2 (L191–198), Sec. 5 (Path Planning, L397–400) |
| [`SimulationWitness.lean`](Papers/arxiv_2111_05821/SimulationWitness.lean) | 762 | Section 6 eight-quadcopter instantiation (`N = 8`, `m = 5`, agent `4` observing `{1, 5, 7}`), Table 1 parameters, `K = (10, 35, 50, 35)`, `Δt = 0.01`, `Q = R = 0.01 • 1`, `δ = 0.5`, `ω_r^max = 750`, rank `96` observability, Gaussian Kalman filter, teamwide corridor/obstacle avoidance (`simDesiredPos_traj_safe`, `simDesiredPos_actual_avoid_obstacle`) at `simOptTime = 640`, coupled `clampedQuinticDesiredPos` Duhamel witness, and `Optimization.bisectionIter` convergence on `IsFormalTimeSafe` | Sec. 6 (Simulation, L402–469) |

Supporting reusable `PaperLib` modules constructed alongside this formalization:
- [`PaperLib.Analysis.ODE.BlockCompanion4`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/ODE/BlockCompanion4.lean) (`621` LOC) — Fourth-order `4 × 4` block companion matrices (`Matrix.blockCompanion4`), exact characteristic polynomials via unimodular block elimination, block/pointwise lower-triangular coupling determinant reductions, quartic-power Hurwitz stability criteria (`Matrix.isHurwitzStable_iff_of_quartic_pow`), and positive and sharpness witnesses.
