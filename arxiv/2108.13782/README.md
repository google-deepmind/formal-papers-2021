# Formalization of arXiv:2108.13782v1 — *Robust Symbol-Level Precoding and Passive Beamforming for IRS-Aided Communications*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The following two minor, repairable mathematical discrepancies in Guangyang Zhang, Chao Shen, Bo Ai,
and Zhangdui Zhong, *"Robust Symbol-Level Precoding and Passive Beamforming for IRS-Aided
Communications"* (`arXiv:2108.13782v1`, compiled source
`mainRIS_Trans_arxiv.tex`) are formally witnessed with counterexamples
and paired with exact repairs in `namespace Papers.arxiv_2108_13782`.

### Note 1: Structured vs. Unstructured Frobenius-Ball Infimum (Eq. (19) and Eq. (60))

- **Location**: `mainRIS_Trans_arxiv.tex`, Section II.C–II.D, line 280
  and Eq. (19) (line 307); similarly Section IV.B, lines 735–739 (Eqs. (59)–(60)).
- **Note**: Line 280 defines $\bar{\bm{\Delta}}_k \triangleq \mathcal{T}(\bm{\Delta}_k)$ with
  $\|\bm{\Delta}_k\|_F \le \frac{\sqrt{2}}{2}\delta_k$ (Eq. (8), line 199), so
  $\|\bar{\bm{\Delta}}_k\|_F = \sqrt{2}\|\bm{\Delta}_k\|_F \le \delta_k$. Eq. (19) (line 307) then
  evaluates the worst-case infimum over $\|\bar{\bm{\Delta}}_k\|_F \le \delta_k$ as
  $$-\delta_k \|\tilde{\mathbf{x}}\|_2 \|\tilde{\bm{\theta}}^T \mathbf{D}_{k,i}\|_2.$$
  Over **unstructured** real matrices $\bar{\bm{\Delta}}_k \in \mathbb{R}^{2N \times 2M}$ satisfying
  $\|\bar{\bm{\Delta}}_k\|_F \le \delta_k$, this value is exact and attained by the rank-1 matrix
  $\bar{\bm{\Delta}}_k^\star = -\delta_k \frac{(\tilde{\bm{\theta}}^T \mathbf{D}_{k,i})^T
  \tilde{\mathbf{x}}^T}{\|\tilde{\bm{\theta}}^T \mathbf{D}_{k,i}\|_2 \|\tilde{\mathbf{x}}\|_2}$.
  However, restricted to **structured** realified complex matrices
  $\bar{\bm{\Delta}}_k = \mathcal{T}(\bm{\Delta}_k)$ with $\|\mathcal{T}(\bm{\Delta}_k)\|_F \le
  \delta_k$ (a strictly smaller subspace, since $\mathcal{T}(\bm{\Delta}_k)$ is never rank-1 when
  nonzero), the exact infimum is
  $$-\frac{\sqrt{2}}{2}\delta_k \|\tilde{\mathbf{x}}\|_2 \|\tilde{\bm{\theta}}^T
  \mathbf{D}_{k,i}\|_2,$$
  which is strictly greater than $-\delta_k \|\tilde{\mathbf{x}}\|_2 \|\tilde{\bm{\theta}}^T
  \mathbf{D}_{k,i}\|_2$ whenever $\delta_k > 0$, $\tilde{\bm{\theta}}^T \mathbf{D}_{k,i} \ne 0$, and
  $\tilde{\mathbf{x}} \ne 0$. Consequently, the SOCP reformulation Problem (21) is an exact
  reformulation of Problem (16) over unstructured real perturbations $\|\bar{\bm{\Delta}}_k\|_F \le
  \delta_k$, and a strictly conservative (by a factor of $\sqrt{2}$ in the uncertainty radius)
  sufficient condition for the original complex channel uncertainty model Eq. (8). The identical
  phenomenon occurs in Section IV.B Eqs. (59)–(60).
- **Counterexample & Sharp Characterization**:
  - `Papers.arxiv_2108_13782.isLeast_bilinearForm_structuredFrobBall` and
    `Papers.arxiv_2108_13782.sInf_bilinearForm_structuredFrobBall_eq`
    (`Papers/arxiv_2108_13782/RobustReformulation.lean`): prove the sharp structured infimum
    $-\frac{\sqrt{2}}{2}\delta \|\mathbf{v}\|_2 \|\mathbf{u}\|_2$.
  - `Papers.arxiv_2108_13782.erratum1_structured_inf_gt_unstructured` and
    `Papers.arxiv_2108_13782.erratum1_counterexample_unit`
    (`Papers/arxiv_2108_13782/RobustReformulation.lean`): prove strict inequality for all nonzero
    $\mathbf{u}, \mathbf{v}$ and $\delta > 0$, and exhibit the concrete $1 \times 1$ witness
    $N = M = \mathrm{Unit}$, $\delta = 1$, $\mathbf{u} = \mathbf{v} = [1, 0]^T$ where the
    structured infimum is $-\frac{\sqrt{2}}{2} \ne -1$.
- **Repair & Downstream Compatibility**:
  - `Papers.arxiv_2108_13782.isRobustFeasible_iff_isSOCPReformulatedFeasible` and
    `Papers.arxiv_2108_13782.sInf_robustObjective_eq_sInf_socpObjective` prove exact equivalence of
    Problems (16) and (21) over unstructured real Frobenius balls $\|\bar{\bm{\Delta}}_k\|_F \le
    \delta_k$.
  - `Papers.arxiv_2108_13782.isComplexRobustFeasible_of_isSOCPReformulatedFeasible` (and
    `isComplexDirectLinkRobustFeasible_of_socp` in `DirectLinksAndScaling.lean`) prove that every
    feasible solution of Problem (21) (resp. Problem (61)) satisfies the original complex channel
    robustness constraints Eq. (8) (resp. Eqs. (56)–(57)).

### Note 2: Missing Conjugation in Realified Phase Update (Section III.B and Algorithm 1 Step 6)

- **Location**: `mainRIS_Trans_arxiv.tex`, Section III.B, line 516, and
  Algorithm 1 step 6, line 527.
- **Note**: Section II.C (line 254) defines
  $$\tilde{\bm{\theta}} \triangleq [\Re(\bm{\theta}^H), \Im(\bm{\theta}^H)]^T = [\Re(\bm{\theta})^T,
  -\Im(\bm{\theta})^T]^T,$$
  under which Eq. (12) ($\mathbf{a}^T \mathcal{T}(\bm{\theta}^H) = \tilde{\bm{\theta}}^T \mathbf{D}$)
  and Eq. (35) ($\tilde{\bm{\theta}}^T \mathbf{D} \bar{\mathbf{H}} \tilde{\mathbf{x}} =
  2\Re(\bm{\theta}^H \hat{\mathbf{H}} \mathbf{x})$) hold. After deriving the closed-form optimal
  complex phase $\theta_n^* = e^{j\angle[\hat{\mathbf{H}}\mathbf{x}]_n}$ in Eq. (39), line 516 and
  Algorithm 1 step 6 (line 527) write $\tilde{\bm{\theta}}^* = [\Re(\bm{\theta}^*)^T,
  \Im(\bm{\theta}^*)^T]^T$, dropping the conjugate transpose $^H$. This negates the imaginary
  components of $\tilde{\bm{\theta}}^*$ relative to line 254 and can strictly reduce (even negate)
  the Problem (34) objective $\tilde{\bm{\theta}}^T \mathbf{D} \bar{\mathbf{H}} \tilde{\mathbf{x}}$
  instead of maximizing it.
- **Counterexample**:
  - `Papers.arxiv_2108_13782.erratum2_unconjugated_tildeTheta_counterexample`
    (`Papers/arxiv_2108_13782/SingleUserAO.lean`): for $N = M = 1$, $\hat{\mathbf{H}} = 1$, and
    $\mathbf{x} = [j]^T$, Eq. (39) gives $\bm{\theta}^* = [j]^T$. The unconjugated vector
    $[\Re(\bm{\theta}^*)^T, \Im(\bm{\theta}^*)^T]^T = [0, 1]^T$ yields objective value $-2$, whereas
    the consistent conjugated vector $\tilde{\bm{\theta}}^* = [\Re((\bm{\theta}^*)^H),
    \Im((\bm{\theta}^*)^H)]^T = [0, -1]^T$ achieves the global maximum $+2$.
- **Formalization**:
  - Using the consistent line 254 mapping `tildeTheta (optimalPhaseShift H_hat x)` restores Eq. (35),
    global optimality for Problem (34) (`dotProduct_bpskEffectiveChannel_le_optimalPhaseShift`), and
    monotonic convergence of Algorithm 1 (`ao_step_effectiveChannel_monotone`,
    `ao_step_power_antitone`, `aoIterPower_antitone`, `aoIterPower_tendsto`).

## Source & Attribution

- **Title**: *Robust Symbol-Level Precoding and Passive Beamforming for IRS-Aided Communications*
- **Authors**: Guangyang Zhang, Chao Shen, Bo Ai, Zhangdui Zhong
- **Copyright**: Copyright © 2021 Guangyang Zhang, Chao Shen, Bo Ai, and Zhangdui Zhong (retained under CC BY 4.0; no explicit copyright notice was supplied in the source `.tex` file)
- **Source**: [`https://arxiv.org/abs/2108.13782`](https://arxiv.org/abs/2108.13782) (`arXiv:2108.13782v1`, `cs.IT` / `eess.SP` / `math.IT`, submitted 2021-08-31; compiled source `mainRIS_Trans_arxiv.tex`, with `latest_version = v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — canonical URL [`https://creativecommons.org/licenses/by/4.0/`](https://creativecommons.org/licenses/by/4.0/) and legalcode [`https://creativecommons.org/licenses/by/4.0/legalcode`](https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The source work is provided "as is" without warranties or representations of any kind (see Section 5 of CC BY 4.0, [`https://creativecommons.org/licenses/by/4.0/legalcode`](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (the modules under `Papers/arxiv_2108_13782/` and `Papers/arxiv_2108_13782.lean`), together with `README.md`, is an AI-generated formalization adapted from the source preprint by translating and formalizing its mathematical definitions, problem reformulations, lemma and proposition statements, and proofs in Lean 4.
- **Non-Endorsement Notice**: No endorsement by, or affiliation with, the original authors or copyright holders is implied.

## Scope & Verification

- **Formalization basis**: Lean 4 (`v4.36.0`, `module` system) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`, zero custom axioms, and zero external-pillar axioms.
- **Library dependencies**: `Mathlib` (canonical carriers: `WithLp.toLp 2` / `EuclideanSpace` Euclidean norms, `Matrix.Norms.Frobenius` Frobenius norms, `Matrix.PosSemidef`, `Matrix.rank`, `Matrix.vecMulVec`, `Matrix.kronecker`, `Matrix.IsHermitian.spectral_theorem`, `Convex`, `ConcaveOn`, `StrictConcaveOn`, `HasFDerivAt`, `EReal`, `convexHull`, and `Filter.Tendsto`).
- **Namespace & umbrella**: All declarations reside in `namespace Papers.arxiv_2108_13782`, re-exported via `Papers/arxiv_2108_13782.lean` (`Papers.arxiv_2108_13782`).
- **Scope notes**:
  - Covers every mathematical definition, signal model identity, pilot channel estimation identity, worst-case robust optimization reformulation, convexity/compactness/stationarity claim, lemma, proposition, remark, and analytical proof across Sections II–V and Appendix A of `arXiv:2108.13782v1`.
  - Empirical Monte Carlo simulation plots in Section V (Figs. 3 and 5–10, generated via numerical CVX solver runs over random Rician/Rayleigh channel realizations) and asymptotic complexity remarks in Section III.C are outside formal proof scope; the analytical homogeneous SNR optimal-power scaling law stated in Section V (line 870) is formalized in full (`sInf_socpObjective_smul_eq`, `sInf_robustObjective_smul_eq`, `sInf_directLinkObjective_smul_eq`).
  - Minor typographical slips in the source TeX (codomain $\mathbb{C}$ vs. $\mathbb{R}$ on lines 180 and 280; omitted $j$ in $e^{\angle\cdot}$ on lines 505 and 514; omitted $^H$ on $\bm{\delta}_{\mathrm{d}k}, \hat{\mathbf{h}}_{\mathrm{d}k}$ on line 737; $\mathbf{B}_n \mathbf{B}_n^T$ vs. $\mathbf{B}_n^T \mathbf{B}_n$ on line 965) are silently aligned with the intended definitions; two substantive minor discrepancies are witnessed and repaired in `## Formalization Notes`.

## Mathematical Overview

1. **Signal model, pilot channel estimation, and CIR polyhedra (`Defs.lean`)**:
   - Defines complex-to-real vector and block-matrix maps `realVec`, `complexOfRealVec`, and `realMat` ($\mathcal{T}$, Eqs. (2)–(3)), proving multiplicativity, matrix-vector compatibility, Euclidean norm invariance (`norm_toLp_realVec`), and Frobenius scaling $\|\mathcal{T}(\mathbf{U})\|_F = \sqrt{2}\|\mathbf{U}\|_F$ (`frobenius_norm_realMat`, `frobenius_norm_le_sqrt_two_div_two_iff`).
   - Formalizes the downlink IRS signal model (Eqs. (1) and (4): `concatChannel`, `receivedSignal`, `receivedSignal_eq_concatChannel`, `thetaRealMat`, `realVec_receivedSignal_eq`), orthogonal-pilot channel estimation (Eqs. (5)–(8): `pilotReceived`, `IsOrthonormalPilots`, `pilotMatchedFilter_eq`, `estimatedConcatChannel_eq`, `channelEstError`), CIR polyhedra and Remark 1 QPSK region (Eqs. (9)–(11): `cirConstraint`, `qpskCIR`, `qpskSecondQuadPoint_mem_qpskCIR`), Kronecker CIR matrix $\mathbf{D}_{k,i}$ (Eqs. (12)–(14): `cirMat`, `cirMat_eq_kronecker`, `vecMul_thetaRealMat_eq_tildeTheta_cirMat`, `norm_vecMul_cirMat`), and unit-modulus selector $\mathbf{B}_n$ (Eq. (15): `modulusSelector`, `norm_modulusSelector_tildeTheta_eq_one_iff`, `norm_eq_sqrt_card_of_modulusSelector`).
2. **Worst-case robust reformulation and Note 1 (`RobustReformulation.lean`)**:
   - Proves the exact Frobenius-ball infimum Eq. (19) (`isLeast_bilinearForm_frobBall`, `sInf_bilinearForm_frobBall_eq`) and the exact equivalence between Problem (16) and SOCP Problem (21) over unstructured real Frobenius balls (`worstCase_cir_iff_socp`, `isRobustFeasible_iff_isSOCPReformulatedFeasible`, `sInf_robustObjective_eq_sInf_socpObjective`).
   - Proves sufficiency of Problem (21) for the original complex channel uncertainty Eq. (8) (`isComplexRobustFeasible_of_isSOCPReformulatedFeasible`) and establishes the exact structured-perturbation infimum $-\frac{\sqrt{2}}{2}\delta\|\mathbf{v}\|_2\|\mathbf{u}\|_2$ together with the Note 1 strict-gap witness (`sInf_bilinearForm_structuredFrobBall_eq`, `erratum1_structured_inf_gt_unstructured`, `erratum1_counterexample_unit`).
3. **Single-user BPSK SDR and unconditional Lemma 1 (`SingleUserSDR.lean`)**:
   - Specializes Problem (21) to single-user BPSK (`bpskD_eq_kronecker`, `norm_vecMul_bpskD`, `isSingleUserBPSKFeasible_iff_socp`, `isSingleUserBPSKFeasible_iff_simplified`), proves MRT optimality and guarded closed-form power Eq. (25) (`mrtBeamformer`, `mrtOptimalPower`, `mrtOptimalPower_constraint_eq`, `mrtOptimalPower_antitone_norm_sq`), and establishes Problem (26) ↔ Problem (27) (`Matrix.PosSemidef` + `Matrix.rank = 1`: `isRankOneSDRFeasible_vecMulVec`, `exists_vecMulVec_of_isRankOneSDRFeasible`).
   - Formalizes Appendix A (Eqs. (64)–(69)): block structure `sdrWeightMat_realMat_eq_fromBlocks`, symplectic rotation `symplecticRot`, linear independence `linearIndependent_pair_symplecticRot`, trace invariance `trace_sdrWeightMat_vecMulVec_symplecticRot`, compactness of the SDR feasible set `isCompact_isSDRFeasible`, existence of an SDR optimum `exists_isSDROptimal`, **unconditional Lemma 1 Part 1** (`lemma1_infinite_optimal_sdr`), **faithful Lemma 1 Part 2** with exact `Matrix.rank` reduction (`lemma1_sdr_rank_reduction`), and rank-2 → rank-1 recovery (`lemma1_rank_two_recovery`).
4. **Single-user BPSK AO, Lemma 2, Note 2, and Algorithm 1 (`SingleUserAO.lean`)**:
   - Formalizes Problem (31) and the real-to-complex phase objective identity Eq. (35) (`dotProduct_bpskEffectiveChannel_eq_two_re_complexSignalInner`).
   - Proves **Lemma 2** (`lemma2_optimal_phase_real_and_eq_max`) via Eq. (38) (`complexSignalInner_phaseRotatedTheta`), proves global optimality of Eq. (39) (`optimalPhaseShift`, `dotProduct_bpskEffectiveChannel_le_optimalPhaseShift`), witnesses Note 2 (`erratum2_unconjugated_tildeTheta_counterexample`), and proves monotonicity, boundedness, and convergence of Algorithm 1 (`aoIterChannelNorm_monotone`, `aoIterPower_antitone`, `aoIterPower_tendsto`, `singleUserAO_nondegenerate_witness`).
5. **Multiuser AO–PGD, PGD stationarity, Proposition 1, and Remark 2 (`MultiUserPGD.lean`)**:
   - Proves convexity, closedness, minimizer existence, and active-constraint tightness of the transmit SOCP subproblem (40) (`convex_txSubproblemFeasibleSet`, `exists_min_txSubproblem`, `exists_tight_constraint_of_optimal_ne_zero`, `exists_tight_constraint_of_optimal`).
   - Proves concavity of `phaseMarginObj`, penalty identity Eq. (44) (`envelopePenalty_eq`), Fréchet gradient Eq. (46) (`hasFDerivAt_envelopePenalty`), convexity and compactness of `pgdFeasibleSet`, strict concavity and unique maximizer of proximal Problem (49) (`strictConcaveOn_pgdProximalObj`, `existsUnique_pgdProximal_maximizer`), and full PGD convergence and variational stationarity (line 649: `pgd_sufficient_ascent`, `pgd_obj_tendsto`, `pgd_step_tendsto_zero`, `pgd_exists_clusterPoint`, `pgd_clusterPoint_proximal_fixedPoint`, `pgd_clusterPoint_stationary`).
   - Proves **Proposition 1** via the `EReal` indicator Eq. (50) (`alg2IndicatorObj_step_le`, `proposition1_alg2_power_antitone`, `proposition1_alg2_power_tendsto`) together with trace existence (`exists_isAlg2Trace`), and formalizes **Remark 2** (`discretePhaseSet`, `convex_isFiniteResRelaxedFeasible`, `isRelaxedEnvelope_of_isFiniteResRelaxedFeasible`).
6. **Direct links, homogeneous SNR scaling, and non-degenerate witnesses (`DirectLinksAndScaling.lean`)**:
   - Formalizes Section IV.B (Eqs. (53)–(61)): direct-link signal model (`receivedSignalDirect`, `realVec_receivedSignalDirect_eq`), joint worst-case infimum (`isLeast_jointDirectLink_bilinearForm`), exact SOCP equivalence (`isDirectLinkRobustFeasible_iff_socp`, `sInf_directLinkRobustObjective_eq_sInf_socpObjective`), and complex-channel sufficiency (`isComplexDirectLinkRobustFeasible_of_socp`).
   - Proves the exact Section V homogeneous SNR optimal-power scaling law (`sInf_socpObjective_smul_eq`, `sInf_robustObjective_smul_eq`, `sInf_directLinkObjective_smul_eq`) and constructs non-degenerate multiuser QPSK ($K = N = M = 2$) feasibility, direct-link, PGD-trace, and Algorithm-2-trace witnesses.

## Source-to-Module Mapping

All Lean identifiers below live in `namespace Papers.arxiv_2108_13782`.

| Paper Item (`mainRIS_Trans_arxiv.tex`) | Lean Module | Key Declarations / Role |
|:--- |:--- |:--- |
| Sec. II.A–C, Eqs. (1)–(15) & Remark 1 (lines 150–279) | `Defs.lean` | `realVec`, `realMat`, `norm_toLp_realVec`, `frobenius_norm_realMat`, `receivedSignal_eq_concatChannel`, `realVec_receivedSignal_eq`, `pilotMatchedFilter_eq`, `estimatedConcatChannel_eq`, `qpskCIR`, `cirMat_eq_kronecker`, `vecMul_thetaRealMat_eq_tildeTheta_cirMat`, `norm_modulusSelector_tildeTheta_eq_one_iff` |
| Sec. II.C–D, Eqs. (16)–(21) & Note 1 (lines 280–323) | `RobustReformulation.lean` | `isLeast_bilinearForm_frobBall`, `sInf_bilinearForm_frobBall_eq`, `worstCase_cir_iff_socp`, `isRobustFeasible_iff_isSOCPReformulatedFeasible`, `sInf_robustObjective_eq_sInf_socpObjective`, `isComplexRobustFeasible_of_isSOCPReformulatedFeasible`, `sInf_bilinearForm_structuredFrobBall_eq`, `erratum1_structured_inf_gt_unstructured`, `erratum1_counterexample_unit` |
| Sec. III.A & App. A, Eqs. (22)–(30), (64)–(69), Lemma 1 (lines 331–425, 915–970) | `SingleUserSDR.lean` | `bpskD_eq_kronecker`, `isSingleUserBPSKFeasible_iff_socp`, `isSingleUserBPSKFeasible_iff_simplified`, `mrtOptimalPower_constraint_eq`, `mrtOptimalPower_antitone_norm_sq`, `IsSDRFeasible`, `IsRankOneSDRFeasible`, `exists_vecMulVec_of_isRankOneSDRFeasible`, `isCompact_isSDRFeasible`, `exists_isSDROptimal`, `lemma1_infinite_optimal_sdr`, `lemma1_sdr_rank_reduction`, `lemma1_rank_two_recovery` |
| Sec. III.B, Eqs. (31)–(39), Lemma 2, Alg. 1 & Note 2 (lines 427–531) | `SingleUserAO.lean` | `IsAONormalizedFeasible`, `dotProduct_bpskEffectiveChannel_eq_two_re_complexSignalInner`, `complexSignalInner_phaseRotatedTheta`, `lemma2_optimal_phase_real_and_eq_max`, `optimalPhaseShift`, `dotProduct_bpskEffectiveChannel_le_optimalPhaseShift`, `erratum2_unconjugated_tildeTheta_counterexample`, `aoIterPower_antitone`, `aoIterPower_tendsto`, `singleUserAO_nondegenerate_witness` |
| Sec. IV.A, Eqs. (40)–(52), PGD convergence, Prop. 1, Alg. 2 & Remark 2 (lines 568–701) | `MultiUserPGD.lean` | `convex_txSubproblemFeasibleSet`, `exists_min_txSubproblem`, `exists_tight_constraint_of_optimal`, `concaveOn_phaseMarginObj`, `envelopePenalty_eq`, `hasFDerivAt_envelopePenalty`, `convex_pgdFeasibleSet`, `isCompact_pgdFeasibleSet`, `existsUnique_pgdProximal_maximizer`, `pgd_sufficient_ascent`, `pgd_step_tendsto_zero`, `pgd_clusterPoint_stationary`, `alg2IndicatorObj_step_le`, `proposition1_alg2_power_antitone`, `proposition1_alg2_power_tendsto`, `exists_isAlg2Trace`, `convex_isFiniteResRelaxedFeasible` |
| Sec. IV.B, Eqs. (53)–(61) & Sec. V SNR scaling (lines 704–752, 870) | `DirectLinksAndScaling.lean` | `realVec_receivedSignalDirect_eq`, `directChannelErrorNorm_iff`, `isLeast_jointDirectLink_bilinearForm`, `isDirectLinkRobustFeasible_iff_socp`, `sInf_directLinkRobustObjective_eq_sInf_socpObjective`, `isComplexDirectLinkRobustFeasible_of_socp`, `sInf_socpObjective_smul_eq`, `sInf_directLinkObjective_smul_eq`, `nondegenerate_multiuser_qpsk_feasible`, `nondegenerate_multiuser_qpsk_exists_alg2Trace` |

## Module Layout

| Module | Role |
|:--- |:--- |
| `Papers/arxiv_2108_13782/Defs.lean` | Complex-to-real maps, canonical Euclidean/Frobenius norm identities, downlink IRS signal model, orthogonal-pilot channel estimation, CIR polyhedra, $\mathbf{D}_{k,i}$ Kronecker structure, and selector $\mathbf{B}_n$ |
| `Papers/arxiv_2108_13782/RobustReformulation.lean` | Frobenius-ball infimum Eq. (19), Problems (16)↔(21) equivalence, complex-channel sufficiency, and Note 1 structured-perturbation analysis |
| `Papers/arxiv_2108_13782/SingleUserSDR.lean` | Single-user BPSK specialization, MRT optimal power, canonical `Matrix.PosSemidef`/`Matrix.rank` SDR lifting, compactness, and unconditional Lemma 1 (Parts 1 & 2) |
| `Papers/arxiv_2108_13782/SingleUserAO.lean` | Normalized AO formulation, Lemma 2, closed-form phase update Eq. (39), Note 2 counterexample, and Algorithm 1 iterative convergence |
| `Papers/arxiv_2108_13782/MultiUserPGD.lean` | Multiuser SOCP convexity & tightness, PGD proximal subproblem uniqueness, sufficient ascent, convergence & variational stationarity, Proposition 1 (`EReal` indicator + trace existence), and Remark 2 finite-resolution convexity |
| `Papers/arxiv_2108_13782/DirectLinksAndScaling.lean` | Direct-link signal model and joint SOCP equivalence, Section V homogeneous SNR optimal-value scaling, and non-degenerate multiuser QPSK / direct-link / PGD / Algorithm 2 witnesses |
| `Papers/arxiv_2108_13782.lean` | Umbrella module re-exporting all six submodules |
