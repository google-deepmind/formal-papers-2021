# Perceptive Mobile Network with Distributed Target Monitoring Terminals: Leaking Communication Energy for Sensing (`arXiv:2112.14391v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical system model, alternating optimization theory and
subproblem reformulations, linear transceiver designs, and proofs from `arXiv:2112.14391v2` under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Perceptive Mobile Network with Distributed Target Monitoring Terminals: Leaking Communication Energy for Sensing*
- **Author(s)**: Lei Xie, Peilan Wang, S. H. Song, Khaled B. Letaief
- **Copyright**: Copyright © 2021 Lei Xie, Peilan Wang, S. H. Song, Khaled B. Letaief (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.14391 (`arXiv:2112.14391v2`); arXiv cs.IT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all mathematical definitions, lemmas, propositions, subproblem
reformulations, algorithm steps, second-moment expectation identities, and appendix proofs of
`arXiv:2112.14391v2` under standard Lean axioms, with zero external axioms or unproved hypotheses.
Empirical Monte-Carlo numerical simulation plots in Section V (and CVX/MATLAB solver runs) are
represented via their analytical transmit and receive beam pattern metrics ($P_i(\phi)$,
$P(\phi)$, and $P_{\mathrm{rx}}(\phi)$), rank-one target power factorization, and PSD convexity
verification of the Section III.C QCQP matrices.

## Section-to-Module Mapping

| Paper Section | Lean Module | Contents |
| :--- | :--- | :--- |
| Section II (Eqs. 1–9), Section IV.B ($\mathbf{R}_{CN}$), & Section V.B | `Papers/arxiv_2112_14391/SystemModel.lean` | Hermitian vector/matrix primitives with `EuclideanSpace` (`WithLp 2`) and `Matrix.vecMulVec` bridges, positive-definite Gram and clutter-plus-noise covariance matrices (`clutterNoiseCov`, `clutterNoiseCov_posDef`), ULA steering vector (`ulaSteering`, `isUnitSteering_ulaSteering`), joint symbol vector $\mathbf{s}$, Saleh-Valenzuela channel model (`svChannel`), downlink communication signal decomposition and user SINR (`ueSINR`), bistatic response matrices $\mathbf{A}_R, \mathbf{A}_{c,l}$, binary-hypothesis radar echoes $\mathcal{H}_0, \mathcal{H}_1$, hybrid analog-digital combiner output $x_o$, Bochner second-moment expectation bridges and probability-space witness (`IsUncorrelatedCov`, `exists_isUncorrelatedCov_probability_witness`, `integral_normSq_targetBasebandSignal`, `integral_radarSignalPower_eq`, `integral_radarClutterPlusNoisePower_eq`), target signal power $\mathcal{P}_S$, clutter-plus-noise power $\mathcal{P}_Q$, radar $\mathrm{SCNR}$ (`radarSCNR`), and transmit/receive beam patterns (`streamBeamPattern`, `overallBeamPattern`, `receiveBeamPattern`). |
| Section III (Eqs. 10–16, Proposition 1) & Appendix A (Eqs. 55–57) | `Papers/arxiv_2112_14391/AlternatingOptimization.lean` | Joint objective $\mathcal{L}(\mathbf{w}, \mathbf{W}_{RF}, \mathbf{F})$ and feasibility constraints (`IsUnitNormVec`, `IsPowerConstrained`, `IsUnitModulusMatrix`), quadratic-transform surrogate objectives $\mathcal{F}_R, \mathcal{F}_k, \mathcal{F}$ bridged to `Optimization.FractionalProgramming.quadTransformTerm` (`surrogateCommObj_eq_quadTransformTerm`, `surrogateRadarObj_eq_quadTransformTerm`), closed-form auxiliary updates $\mathbf{u}_r^{(t+1)}, u_k^{(t+1)}, \zeta^{(t+1)}$, Appendix A completion-of-squares identities, argmax bridge (`IsAOStep.of_argmax`), unconditional boundedness, Proposition 1 monotone convergence (`ao_jointObjective_monotone`, `ao_jointObjective_tendsto`) and compact convergent-subsequence limit-iterate attainment (`ao_feasible_exists_subseq_tendsto`, `continuousAt_jointObjective`, `ao_jointObjective_tendsto_limit_iterate`), and active-clutter witnesses (`exists_nondegenerate_ao_sequence`, `exists_strictly_improving_ao_sequence`). |
| Subsections III.A–III.C (Eqs. 17–30) & Algorithm 1 | `Papers/arxiv_2112_14391/AOSubproblems.lean` | Subsection III.A digital combiner quadratic reformulation, Lagrangian KKT stationary point and constrained global optimality (`wStationaryPoint_kkt`, `wLagrangian_stationary_le`, `surrogateRadarObj_le_wStationaryPoint_of_kkt`), spectral norm-squared identity (`vecNormSq_wStationaryPoint_eq_spectral`), and Eqs. (20)–(21) counterexample (`paperPrintedEq20_normSq_counterexample`); Subsection III.B complex circle manifold tangent space, PSD quadratic matrix (`wRfQuadMat_posSemidef`), Fréchet/Euclidean gradient verification (`hasFDerivAt_neg_wRfQuadratic`, `hasGradientAt_neg_wRfQuadratic_toLp`), Riemannian gradient and manifold-gradient bridge (`riemannianGradCCM_mem_tangentSpace`, `mvfderiv_coe_mgradient_wRfQuadratic_eq_riemannianGradCCM`), retraction (`ccmRetraction_mem_ccm`), Algorithm 1 step (`ccmGradientStep_mem_ccm`), canonical `PaperLib` oblique-manifold and sphere-retraction bridges (`isComplexCircleVec_iff_mem_obliqueManifold`, `inCCMTangentSpace_iff_mem_obliqueTangentSubmodule`, `riemannianGradCCM_eq_ofLp_obliqueTangentProj`, `ccmRetraction_eq_sphereNormalizeRetraction`), and Eqs. (24)–(25) counterexample (`paperPrintedCCMTangent_counterexample`); Subsection III.C vectorized convex QCQP reformulations (`surrogateRadarObj_eq_F_quadratic`, `fRadarQuadMat_posSemidef`, `surrogateCommObj_eq_F_quadratic`, `fCommQuadMat_posSemidef`) bridged to `Matrix.quadFracTransform` (`surrogateRadarObj_eq_F_quadFracTransform`, `surrogateCommObj_eq_F_quadFracTransform`) and Eq. (30) counterexample (`paperPrintedBFk_counterexample`). |
| Subsection IV.A.1 (Eqs. 31–41, Lemma 1) & Appendix B (Eqs. 58–60) | `Papers/arxiv_2112_14391/ZFTransmitter.lean` | Zero-Forcing precoder $\mathbf{F}_{\mathrm{ZF}}$, geometric coefficients $C_b \in [0, 1]$ and $C_a$, augmented ISAC channel $\mathbf{H}_e(\lambda_a)$, Appendix B Schur-complement block Gram inverse (`gramMatrix_isacChannel_inv_eq`), Lemma 1 closed-form scale $\mu_a(\lambda_a)$ (`zfIsacScale_eq_simplified`), non-circular ZF-ISAC precoder $\mathbf{F}_{\mathrm{ZF\text{-}ISAC}}$, optimal weight $\lambda_a^\star$, and target power $P_{\mathrm{ZF,tgt}}$ (`overallBeamPattern_zfIsac_optimalLambda_eq_zfTargetPower`). |
| Subsections IV.A.2, IV.B (Eqs. 42–51, 52–53, Propositions 2–3, Remarks 3–4) & Appendix C (Eqs. 61–68) | `Papers/arxiv_2112_14391/LinearTransceiver.lean` | Null-space vector $\mathbf{f}_\perp$, Beam Synthesis (B-syn) precoder, Proposition 2 global optimality and uniqueness (`bsynTargetPower_le_bsynMaxTargetPower`, `bsynTargetPower_optimalBeta_eq`, `bsynTargetPower_eq_bsynMaxTargetPower_iff`), zero dedicated sensing stream (`NsR = 0`) optimality (`bsynTargetPower_zero_sensing_streams_eq_max`), second-moment expectation bridges (`integral_normSq_targetBasebandSignal_bsyn`, `integral_normSq_targetBasebandSignal_zfIsac`), Eq. (48) counterexample (`paperPrintedBeta_suboptimal_counterexample`), Proposition 3 and Remark 3 target-power gain of B-syn over ZF-ISAC (`bsynMaxTargetPower_sub_zfTargetPower`, `zfTargetPower_le_bsynMaxTargetPower`, `bsynMaxTargetPower_eq_zfTargetPower_iff_Hc`), Subsection IV.B MVDR receive beamformer optimality and uniqueness on `clutterNoiseCov` (`mvdrReceiver_min_variance`, `mvdrReceiver_min_variance_eq_iff`, `effectiveSCNR_le_mvdrReceiver`, `effectiveSCNR_eq_mvdrReceiver_iff`, `radarSCNR_le_mvdr_clutterNoiseCov`), and joint non-vacuity witness (`intended_domain_linear_transceiver_nonvacuity`). |
| Umbrella | `Papers/arxiv_2112_14391.lean` | Top-level re-export of all paper modules. |

## Formalization Notes

Five mathematical and notation discrepancies in `ISAC_PMN_test2.tex` (`arXiv:2112.14391v2`) were
identified during formalization, with four formula/notation repairs paired with
standard-Lean-axioms counterexample theorems and one optimization-claim weakening in Proposition 1:

### 1. Penalty Scaling and $1 / \|\mathbf{u}_r\|^4$ Prefactor in Eqs. (20)–(21)

- **Source Location**: `ISAC_PMN_test2.tex:403` (Eq. 20) and `ISAC_PMN_test2.tex:411` (Eq. 21),
  `arXiv:2112.14391v2`.
- **Discussion**: From $L_w^{(t)}(\mathbf{w}) = -\mathcal{F}_R(\mathbf{w}) +
  \gamma_w(\mathbf{w}^\mathrm{H}\mathbf{w} - 1)$ (Eq. 19), setting
  $\nabla_{\mathbf{w}^*} L_w^{(t)}(\mathbf{w}) = -\kappa_r \mathbf{a}_w + (\kappa_r
  \|\mathbf{u}_r\|^2 \mathbf{B}_w + \gamma_w \mathbf{I})\mathbf{w} = \mathbf{0}$ yields
  $\mathbf{w}^{(t,\star)} = \frac{1}{\|\mathbf{u}_r\|^2}(\mathbf{B}_w + \tilde{\gamma}_w
  \mathbf{I})^{-1}\mathbf{a}_w$ with rescaled penalty $\tilde{\gamma}_w = \gamma_w / (\kappa_r
  \|\mathbf{u}_r\|^2)$. Consequently, $\|\mathbf{w}^{(t,\star)}\|^2$ retains the prefactor
  $1 / \|\mathbf{u}_r\|^4$ (and the middle matrix term in Eq. 21 uses $\tilde{\gamma}_w$ rather
  than $\lambda_{w,1}$):
  $$\|\mathbf{w}^{(t,\star)}\|^2 = \frac{1}{\|\mathbf{u}_r\|^4} \sum_{i=1}^{N_{RF}^r} \frac{|\mathbf{v}_{w,i}^\mathrm{H}\mathbf{a}_w|^2}{(\lambda_{w,i} + \tilde{\gamma}_w)^2}.$$
- **Formal Counterexample & Repair**: `Papers.arxiv_2112_14391.paperPrintedEq20_normSq_counterexample`
  constructs a 1-dimensional instance ($\mathbf{u}_r = [2]^\mathrm{T}$, $\mathbf{B}_w =
  \mathbf{I}_1$, $\mathbf{a}_w = [2]^\mathrm{T}$, $\gamma_w = 0$) where $\|\mathbf{w}^\star\|^2 =
  1/4$ while the unscaled Eq. (21) sum equals $4$. Repaired identities and KKT optimality are
  proved in `wStationaryPoint_kkt`, `wLagrangian_stationary_le`,
  `surrogateRadarObj_le_wStationaryPoint_of_kkt`, `vecNormSq_wStationaryPoint_eq_spectral`, and
  `spectralNormSqSum_antitoneOn` (`Papers/arxiv_2112_14391/AOSubproblems.lean`).

### 2. Missing Complex Conjugate $\mathbf{w}_{RF}^*$ in Eqs. (24)–(25)

- **Source Location**: `ISAC_PMN_test2.tex:441` (Eq. 24) and `ISAC_PMN_test2.tex:447` (Eq. 25),
  `arXiv:2112.14391v2`.
- **Discussion**: Differentiating $|w_{RF,i}|^2 = w_{RF,i}^* w_{RF,i} = 1$ gives
  $2\Re(\delta w_{RF,i} \cdot w_{RF,i}^*) = 0$, so both the complex circle manifold tangent space
  and orthogonal projection require the elementwise conjugate $\mathbf{w}_{RF}^*$:
  $\mathcal{T}_{\mathbf{w}_{RF}}\mathcal{M} = \{\mathbf{x} \mid \Re(\mathbf{x} \circ
  \mathbf{w}_{RF}^*) = \mathbf{0}\}$ and $\mathrm{grad}\,\mathcal{G}_w(\mathbf{w}_{RF}) =
  \nabla\mathcal{G}_w(\mathbf{w}_{RF}) - \Re(\nabla\mathcal{G}_w(\mathbf{w}_{RF}) \circ
  \mathbf{w}_{RF}^*) \circ \mathbf{w}_{RF}$.
- **Formal Counterexample & Repair**: `Papers.arxiv_2112_14391.paperPrintedCCMTangent_counterexample`
  evaluates the printed un-conjugated projection at $\mathbf{w}_{RF} = \mathrm{i}\mathbf{1} \in
  \mathcal{M}$ and proves it violates `InCCMTangentSpace`. The repaired tangent space, Fréchet
  derivative, manifold gradient, and retraction are proved in `riemannianGradCCM_mem_tangentSpace`,
  `mvfderiv_coe_mgradient_wRfQuadratic_eq_riemannianGradCCM`, `ccmRetraction_mem_ccm`, and
  `ccmGradientStep_mem_ccm` (`Papers/arxiv_2112_14391/AOSubproblems.lean`).

### 3. Diagonal vs. Rank-One Indicator Matrix in Eq. (30) (accompanying Eq. 29)

- **Source Location**: `ISAC_PMN_test2.tex:517` (Eq. 30, defining $\mathbf{B}_{F_k}$ in Eq. 29),
  `arXiv:2112.14391v2`.
- **Discussion**: In Eq. (14), the interference quadratic term is $\kappa_c |u_k|^2 \sum_{j \neq k}
  |\mathbf{h}_{c,k}^\mathrm{H}\mathbf{f}_j|^2$, which sums squared magnitudes diagonally across
  interfering columns $j \neq k$. Printing $(\mathbf{1} - \mathbf{e}_k)(\mathbf{1} -
  \mathbf{e}_k)^\mathrm{T}$ introduces spurious off-diagonal cross-terms for distinct $j_1, j_2
  \neq k$; the exact matrix is $\mathbf{B}_{F_k} = |u_k|^2 \mathrm{diag}(\mathbf{1} -
  \mathbf{e}_k) \otimes \mathbf{h}_{c,k}\mathbf{h}_{c,k}^\mathrm{H}$.
- **Formal Counterexample & Repair**: `Papers.arxiv_2112_14391.paperPrintedBFk_counterexample`
  exhibits an $N_t = 1, K = 2, N_{s,R} = 1$ precoder where $\mathcal{F}_0(\mathbf{F}, u_0) = -3$
  while the rank-one matrix yields $-1$. The repaired identity and PSD verification are proved in
  `surrogateCommObj_eq_F_quadratic` and `fCommQuadMat_posSemidef`
  (`Papers/arxiv_2112_14391/AOSubproblems.lean`).

### 4. Complex Conjugate Orientation in Proposition 2 (Eq. 48) and Appendix C (Eq. 65)

- **Source Location**: `ISAC_PMN_test2.tex:717` (Proposition 2, Eq. 48) and
  `ISAC_PMN_test2.tex:1274` (Appendix C, Eq. 65), `arXiv:2112.14391v2`.
- **Discussion**: In Eq. (43) (line 671), $\mathbf{f}_{\mathrm{B\text{-}syn}, c, i} =
  \alpha_\star \mathbf{f}_{\mathrm{ZF}, i} + \beta_i \mathbf{f}_\perp$ gives target-direction
  cross-term $2\alpha_\star \sum_{i=1}^K \Re(\beta_i^* \mathbf{a}_T^\mathrm{H}(\phi_t)
  \mathbf{f}_{\mathrm{ZF}, i})$ in Appendix C, Eq. (61) (line 1236). Attaining the
  Cauchy–Schwarz maximum $P_{\mathrm{B\text{-}syn,tgt}}^\star = 2\alpha_\star\sqrt{P_q}
  \|\mathbf{a}_{\mathrm{tgt}}\| + C_{\mathrm{tgt}}$ (Eq. 49, line 725) requires
  $\beta_i^\star$ to be phase-aligned with $\mathbf{a}_T^\mathrm{H}(\phi_t)\mathbf{f}_{\mathrm{ZF},
  i} = (\mathbf{f}_{\mathrm{ZF}, i}^\mathrm{H}\mathbf{a}_T(\phi_t))^*$ with denominator
  $\|\mathbf{F}_{\mathrm{ZF}}^\mathrm{H}\mathbf{a}_T(\phi_t)\|$ (matching Proposition 3, Eq. 51,
  line 759, and Section V.B, line 902).
- **Formal Counterexample & Repair**:
  `Papers.arxiv_2112_14391.paperPrintedBeta_suboptimal_counterexample` proves that
  `paperPrintedBeta` yields target power $0$ on a non-degenerate complex channel, strictly less
  than $P_{\mathrm{B\text{-}syn,tgt}}^\star = 2$. Global optimality and uniqueness of `optimalBeta`
  are proved in `bsynTargetPower_le_bsynMaxTargetPower`, `bsynTargetPower_optimalBeta_eq`, and
  `bsynTargetPower_eq_bsynMaxTargetPower_iff` (`Papers/arxiv_2112_14391/LinearTransceiver.lean`).

### 5. Stationarity Claim Omitted in Proposition 1 (Eqs. 10 and 15)

- **Source Location**: `ISAC_PMN_test2.tex:371` (Proposition 1) and `ISAC_PMN_test2.tex:355`
  (Eq. 15c), `arXiv:2112.14391v2`.
- **Discussion**: Proposition 1 literally claims that the alternating-optimization iteration in
  Eqs. (15a)–(15f) converges to a stationary point of Eq. (10). As written, however, Eq. (15c)
  maximizes only $\mathcal{F}_R(\mathbf{F} \mid \mathbf{w}^{(t+1)}, \mathbf{W}_{RF}^{(t+1)},
  \mathbf{u}_r^{(t)})$ subject to $\mathcal{F}_k(\mathbf{F} \mid u_k^{(t)}) \ge \zeta^{(t)}$
  and $\|\mathbf{F}\|_F^2 \le P$, which can stall at non-stationary points of $\mathcal{L}$ (for
  example, with $N_t = 2, K = 1, N_{s,R} = 0, L = 0, \mathbf{h}_c = \mathbf{e}_1, \mathbf{a}_T =
  \mathbf{e}_2, \kappa_r = 1/4, \kappa_c = 3/4, P = 1$, starting at $\mathbf{f}^{(0)} =
  (1/\sqrt{2}, 1/\sqrt{2})$ yields unique exact argmax iterates fixed at $\mathbf{f}^{(0)}$,
  which is non-stationary for $\mathcal{L}$). Appendix A itself proves only monotone convergence
  of the objective sequence $\mathcal{L}^{(t)}$.
- **Formalization**: The Lean formalization omits the stationarity claim and proves what Appendix A
  establishes: exact surrogate matching (`surrogateJointObj_optimal_eq_jointObjective`), argmax
  bridge (`IsAOStep.of_argmax`), monotone convergence (`ao_jointObjective_monotone`,
  `ao_jointObjective_tendsto`), and compact subsequential convergence to a feasible limit iterate
  `itStar` attaining $\mathcal{L}(\text{itStar}) = \mathcal{L}^\star$
  (`ao_jointObjective_tendsto_limit_iterate`, `Papers/arxiv_2112_14391/AlternatingOptimization.lean`)
  under the non-degeneracy guard `itStar.WRF *ᵥ itStar.w ≠ 0`.
