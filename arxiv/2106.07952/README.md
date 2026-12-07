# Enforcing Statistical Orthogonality in Massive MIMO Systems via Covariance Shaping (`arXiv:2106.07952v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Placido Mursia, Italo Atzeni, Laura Cottatellucci, and David Gesbert, *"Enforcing Statistical Orthogonality in Massive MIMO Systems via Covariance Shaping"* (`arXiv:2106.07952v2`).

## Scope

- **Mathematical scope**: All compiled analytical definitions, covariance derivations, uplink LMMSE estimation properties, downlink use-and-then-forget (UatF) SINR derivations, Appendix A Gaussian fourth-moment calculations, UatF mutual-information achievability (Proposition 1, both imperfect and perfect CSIT), statistical orthogonality and Kronecker invariance (Section IV), two-UE and multi-UE generalized-Rayleigh optimization problems (`(P1)`, `(P2)`), alternating/block-coordinate algorithms (`Algorithm 1`, `Algorithm 2` at `α = 1`), convergence/stationarity results (Propositions 2 and 3), and the discrete physical ULA/UPA Ricean covariance model (Section V) from `main.tex` are formalized inside `namespace Papers.arxiv_2106_07952`. Five minor statement discrepancies in `arXiv:2106.07952v2` are paired with explicit Lean counterexample theorems and sharp repairs in [Formalization Notes](#formalization-notes).
- **Non-theorem content**: Prose introduction/conclusion sections (Sections I and VI) and empirical Monte Carlo plots/simulation runs (Section V figures and Table I numerical instantiations) contain no mathematical claims beyond the ULA/UPA channel model and NMSE metrics already formalized in `SystemModel.lean`.

## Source & Attribution

- **Title**: *Enforcing Statistical Orthogonality in Massive MIMO Systems via Covariance Shaping*
- **Author(s)**: Placido Mursia, Italo Atzeni, Laura Cottatellucci, David Gesbert
- **Copyright**: Copyright © 2021 Placido Mursia, Italo Atzeni, Laura Cottatellucci, David Gesbert (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.07952 (`arXiv:2106.07952v2`, submitted 2021-06-15, revised 2022-03-30); arXiv cs.IT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Architecture

### Reusable Library Modules (`PaperLib/`)

- `PaperLib.Analysis.Matrix.GeneralizedRayleigh`: Positive-semidefinite trace reality/Cauchy–Schwarz/zero-product theorems (`Matrix.PosSemidef.ofReal_re_trace_mul`, `re_trace_mul_le_trace_mul_trace`, `trace_eq_zero_iff_mul_eq_zero`), canonical unit minimum eigenvector `Matrix.IsHermitian.minEigenvector`, and generalized Hermitian Rayleigh quotient minimization via whitening (`Matrix.euclideanGenRayleigh`, `Matrix.IsHermitian.minGenRayleigh`, `minGenRayleighVec`, `isMinOn_sphere_minGenRayleighVec`, `isMinOn_puncturedBall_minGenRayleighVec`).
- `PaperLib.Optimization.FirstOrder.BlockGaussSeidel.Basic` & `PaperLib.Optimization.FirstOrder.BlockGaussSeidel.MultiBlock`: Two-block and sequential cyclic `K`-block nonlinear Gauss–Seidel sequences (`Optimization.IsTwoBlockGSSeq`, `Optimization.IsMultiBlockGSSeq`, `multiBlockGSSeq`), monotone sweep descent, compact cluster-point existence, Bertsekas coordinatewise optimality under unique slice minimizers, and `K = 2` equivalence (`isMultiBlockGSSeq_finTwo_iff_isTwoBlockGSSeq`).

### Paper Modules (`Papers.arxiv_2106_07952`)

| Module | File | Content & Key Declarations |
| :--- | :--- | :--- |
| Channel & estimation | [`SystemModel.lean`](Papers/arxiv_2106_07952/SystemModel.lean) | `vecColMajor`, `covBlock`, `ueCovariance`, `bsCovariance`, `effChannel`, `effCov`, `trace_effCov`, `hasLaw_effChannelHerm_properComplexGaussian`, `pilotNormCov`, `mmseEstMulti`, `mmseEstEff`, `mmseEstEff_lmmse_optimality`, `effChannelNMSE`, `multiChannelNMSE`, `ulaResponse`, `upaResponse`, `steeringResponse_literal_realExp_counterexample`, `discretePhysicalChannel`, `integral_discretePhysicalChannel_nlos_cov` |
| Downlink & UatF | [`Downlink.lean`](Papers/arxiv_2106_07952/Downlink.lean) | `downlinkSignalMulti`, `multiStreamSumRate`, `shapedDownlinkSignal`, `shapedSumRate`, `multiStreamSumRate_one_eq_shapedSumRate`, `uatfEffectiveNoise`, `integral_uatfEffectiveNoise_eq_zero`, `integral_uatfEffectiveNoise_mul_conj_symbol_eq_zero`, `integral_norm_uatfEffectiveNoise_sq`, `effectiveSINR`, `mrtEffectiveSINR`, `effectiveSINR_mrt_eq` |
| Appendix A moments | [`ErgodicRate.lean`](Papers/arxiv_2106_07952/ErgodicRate.lean) | `effChannelLaw`, `pilotNoiseLaw`, `jointChannelNoiseMeasure`, `integral_frobNormSq_effChannel`, `effChannelInnerEst`, `integral_effChannel_inner_mmseEst`, `variance_effChannel_inner_mmseEst`, `integral_normSq_effChannel_inner_mmseEst` |
| Closed-form SINR | [`ClosedFormSINR.lean`](Papers/arxiv_2106_07952/ClosedFormSINR.lean) | `imperfectCSITSINR`, `imperfectCSITSINR_nonneg`, `liftChannel`, `mrtEffectiveSINR_eq_imperfectCSITSINR`, `mrtEffectiveSINR_eq_imperfectCSITSINR_of_hasLaw`, `im_trace_mul_inv_mul_eq_zero_of_two_ue_pilot`, `pilotContam_complex_trace_counterexample`, `pilotContam_complex_trace_re_ne_norm_sq`, `perfectCSITSINR`, `mrtEffectiveSINR_eq_perfectCSITSINR`, `mrtEffectiveSINR_eq_perfectCSITSINR_of_hasLaw`, `tendsto_imperfectCSITSINR_atTop`, `ergodicSumRateLB`, `ergodicSumRateLBImperfectCSIT`, `ergodicSumRateLBPerfectCSIT`, `tendsto_ergodicSumRateLB_imperfectCSIT_atTop` |
| UatF achievability | [`UatFAchievability.lean`](Papers/arxiv_2106_07952/UatFAchievability.lean) | `uatf_mutualInfo_lower_bound`, `hasLaw_shapingNoise_complexGaussian1D`, `uatf_mutualInfo_ne_top_and_bits_ge`, `sum_logb_effectiveSINR_le_sum_mutualInfo`, `ergodicSumRateLB_le_sum_mutualInfo_imperfectCSIT`, `ergodicSumRateLB_le_sum_mutualInfo_perfectCSIT` |
| Channel hardening | [`ChannelHardening.lean`](Papers/arxiv_2106_07952/ChannelHardening.lean) | `tendsto_ergodicSumRateLB_sub_expected_shapedSumRate`, `tendsto_rayleigh_iid_ergodicSumRateLB_sub_expected`, `prop1_rank1_los_counterexample` |
| Spatial correlation | [`SpatialCorrelation.lean`](Papers/arxiv_2106_07952/SpatialCorrelation.lean) | `interUEInterference`, `spatialCorrelation`, `integral_interUEInterference_prod_eq_zero`, `integral_norm_sq_interUEInterference_prod_eq_spatialCorrelation`, `spatialCorrelation_nonneg`, `spatialCorrelation_le_one`, `spatialCorrelation_eq_zero_iff`, `spatialCorrelation_eq_block_sum`, `kroneckerChannelCov`, `effCov_kroneckerChannelCov`, `spatialCorrelation_kronecker_eq` |
| Two-UE optimization | [`OptimizationTwoUE.lean`](Papers/arxiv_2106_07952/OptimizationTwoUE.lean) | `twoUEObjective`, `etaCoeff`, `twoUESliceNum`, `twoUEObjective_eq_euclideanGenRayleigh_left`, `twoUESliceMinVec`, `contDiffAt_twoUEObjective`, `twoUEObjective_discontinuous_at_zero_witness`, `algA1Step`, `algA1Seq`, `isTwoBlockGSSeq_algA1Seq_sphere`, `isTwoBlockGSSeq_algA1Seq_puncturedBall`, `prop_twoUE_algA1` |
| Multi-UE optimization | [`OptimizationMultiUE.lean`](Papers/arxiv_2106_07952/OptimizationMultiUE.lean) | `multiUEObjective`, `multiUESliceNum`, `multiUEObjective_update_eq_rayleigh`, `multiUESliceMinVec`, `algA2StepK`, `algA2Sweep`, `algA2Seq`, `isMultiBlockGSSeq_algA2Seq_sphere`, `prop_multiUE_algA2`, `prop_multiUE_algA2_finTwo`, `algA2DampedUpdate`, `algA2DampedUpdate_not_mem_sphere`, `algA2Damped_zero_collapse`, `algA2Damped_strict_ascent_witness` |

## Source-to-Lean Correspondence

| Paper Reference (`main.tex`) | Description | Lean Declaration(s) |
| :--- | :--- | :--- |
| Sec. II.A (Eq. (1), `R_k`, `T_k`) | Vectorized channel covariance and link-end covariances | `vecColMajor`, `covBlock`, `ueCovariance`, `bsCovariance` |
| Sec. II.B (Eqs. (2)–(3)) | Multi-antenna uplink pilot signal and LMMSE estimate | `uplinkPilotSignalMulti`, `mmseEstMulti`, `mmseEstMulti_eq_filter_mulVec` |
| Sec. II.C (Eqs. (4)–(5)) | Multi-stream downlink signal and perfect-UE-CSI sum rate | `downlinkSignalMulti`, `quadFormVec`, `multiStreamSumRate`, `multiStreamSumRate_nonneg` |
| Sec. III (Eqs. (6)–(7), trace identity) | Shaped effective channel `gBar_k` and covariance `PhiBar_k` | `effChannel`, `effCov`, `effCov_posSemidef`, `effCov_posDef`, `trace_effCov`, `hasLaw_effChannelHerm_properComplexGaussian` |
| Sec. III.A (Eqs. (8)–(9)) | Effective uplink pilot reception and LMMSE estimator | `pilotNormCov`, `pilotNormCov_posDef`, `uplinkPilotSignalEff`, `mmseEstEff`, `mmseEstEff_lmmse_optimality` |
| Sec. III.B (Eqs. (10)–(11)) | Single-stream shaped downlink signal and sum rate | `shapedDownlinkSignal`, `shapedSumRate`, `multiStreamSumRate_one_eq_shapedSumRate` |
| Sec. III.C (Eqs. (12)–(15)) | UatF effective noise, orthogonality, variance, and MRT SINR | `uatfEffectiveNoise`, `shapedDownlinkSignal_eq_mean_add_effNoise`, `integral_uatfEffectiveNoise_mul_conj_symbol_eq_zero`, `integral_norm_uatfEffectiveNoise_sq`, `effectiveSINR`, `mrtEffectiveSINR`, `effectiveSINR_mrt_eq` |
| Sec. III.C (Eqs. (16)–(17)) & App. A (Eqs. (41)–(54)) | Exact Appendix A moments, closed-form imperfect/perfect-CSIT SINR, complex-trace counterexample, and perfect-CSIT limit | `jointChannelNoiseMeasure`, `integral_frobNormSq_effChannel`, `integral_effChannel_inner_mmseEst`, `variance_effChannel_inner_mmseEst`, `integral_normSq_effChannel_inner_mmseEst`, `imperfectCSITSINR`, `mrtEffectiveSINR_eq_imperfectCSITSINR_of_hasLaw`, `im_trace_mul_inv_mul_eq_zero_of_two_ue_pilot`, `pilotContam_complex_trace_counterexample`, `pilotContam_complex_trace_re_ne_norm_sq`, `perfectCSITSINR`, `mrtEffectiveSINR_eq_perfectCSITSINR_of_hasLaw`, `tendsto_imperfectCSITSINR_atTop` (see [Formalization Notes](#formalization-notes) §1) |
| Sec. III.C, Proposition 1 (Eqs. (18)–(19)) | UatF mutual-information achievability bound (imperfect & perfect CSIT), asymptotic hardening (`L¹` & Rayleigh i.i.d.), and rank-1 LoS counterexample | `ergodicSumRateLB`, `ergodicSumRateLB_le_sum_mutualInfo_imperfectCSIT`, `ergodicSumRateLB_le_sum_mutualInfo_perfectCSIT`, `tendsto_ergodicSumRateLB_sub_expected_shapedSumRate`, `tendsto_rayleigh_iid_ergodicSumRateLB_sub_expected`, `prop1_rank1_los_counterexample` (see [Formalization Notes](#formalization-notes) §2) |
| Sec. IV (Eqs. (20)–(26), Kronecker model Eqs. (30)–(32)) | Inter-UE interference `Ω`, `Var[Ω] = δ`, statistical orthogonality, and Kronecker invariance | `interUEInterference`, `spatialCorrelation`, `integral_norm_sq_interUEInterference_prod_eq_spatialCorrelation`, `spatialCorrelation_eq_zero_iff`, `kroneckerChannelCov`, `effCov_kroneckerChannelCov`, `spatialCorrelation_kronecker_eq` |
| Sec. IV.A (Problem `(P1)`, Eqs. (27)–(29), Algorithm 1, Proposition 2) | Two-UE optimization, slice Rayleigh minimizer, `0`-singularity witness, Algorithm 1, and Proposition 2 | `twoUEObjective`, `etaCoeff`, `twoUESliceNum`, `twoUEObjective_eq_euclideanGenRayleigh_left`, `twoUESliceMinVec`, `twoUEObjective_discontinuous_at_zero_witness`, `algA1Seq`, `prop_twoUE_algA1` (see [Formalization Notes](#formalization-notes) §3) |
| Sec. IV.B (Problem `(P2)`, Eqs. (33)–(34), Algorithm 2, Proposition 3) | Multi-UE optimization, Algorithm 2 (`α = 1`), Proposition 3 via `v vᴴ` phase quotient, `K = 2` unconditional case, and damped `α ∈ (0, 1)` counterexamples | `multiUEObjective`, `multiUESliceNum`, `multiUEObjective_update_eq_rayleigh`, `multiUESliceMinVec`, `algA2Seq`, `prop_multiUE_algA2`, `prop_multiUE_algA2_finTwo`, `algA2DampedUpdate_not_mem_sphere`, `algA2Damped_zero_collapse`, `algA2Damped_strict_ascent_witness` (see [Formalization Notes](#formalization-notes) §4) |
| Sec. V (Eqs. (36)–(40): ULA/UPA steering, physical channel, NMSE) | Channel-estimation NMSE, ULA/UPA steering counterexample, and ULA/UPA discrete Ricean channel covariance identity | `effChannelNMSE`, `multiChannelNMSE`, `ulaResponse`, `upaResponse`, `upaResponse_one_zero_eq_ulaResponse`, `steeringResponse_literal_realExp_counterexample`, `discretePhysicalChannel`, `integral_discretePhysicalChannel_nlos_cov` (see [Formalization Notes](#formalization-notes) §5) |

## Verification

Verified on a frozen `HEAD` commit with:

```bash
lake build
lake exe runLinter --no-build \
  Papers.arxiv_2106_07952.SystemModel \
  Papers.arxiv_2106_07952.Downlink \
  Papers.arxiv_2106_07952.ErgodicRate \
  Papers.arxiv_2106_07952.ClosedFormSINR \
  Papers.arxiv_2106_07952.UatFAchievability \
  Papers.arxiv_2106_07952.ChannelHardening \
  Papers.arxiv_2106_07952.SpatialCorrelation \
  Papers.arxiv_2106_07952.OptimizationTwoUE \
  Papers.arxiv_2106_07952.OptimizationMultiUE
lake exe module-system \
  Papers.arxiv_2106_07952.SystemModel \
  Papers.arxiv_2106_07952.Downlink \
  Papers.arxiv_2106_07952.ErgodicRate \
  Papers.arxiv_2106_07952.ClosedFormSINR \
  Papers.arxiv_2106_07952.UatFAchievability \
  Papers.arxiv_2106_07952.ChannelHardening \
  Papers.arxiv_2106_07952.SpatialCorrelation \
  Papers.arxiv_2106_07952.OptimizationTwoUE \
  Papers.arxiv_2106_07952.OptimizationMultiUE
lake exe axioms \
  --module Papers.arxiv_2106_07952.ChannelHardening \
  --module Papers.arxiv_2106_07952.OptimizationMultiUE
python3 .lake/packages/PaperLib/scripts/pre_commit.py --repo-root .
```

All declarations depend strictly on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All notes below concern the compiled LaTeX source `main.tex` (`arXiv:2106.07952v2`). Each item is paired with a public, `sorry`-free Lean 4 counterexample theorem proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on genuine positive-semidefinite/positive-definite complex Gaussian channel covariances satisfying all standing hypotheses of the paper, together with the exact repaired formulation and downstream proofs.

---

### 1. Pilot-Contamination Cross-Term in Eq. (16) and Appendix A Eq. (54)

- **Compiled source location**: Eq. (16) (`main.tex:191`), prose following Eq. (15) (`main.tex:249`), and Appendix A Eqs. (52)–(54) (`main.tex:668–671`).
- **Discrepancy**: In the evaluation of $\mathbb{E}\big[|\bar{\mathbf{g}}_k \hat{\bar{\mathbf{g}}}_j^{\mathrm{H}}|^2\big]$ and the resulting imperfect-CSIT effective SINR $\gamma_k$, the pilot-contamination cross-term for $j \in \mathcal{S}_p \setminus \{k\}$ is written as $\mathrm{tr}(\bar{\mathbf{\Phi}}_k \mathbf{Q}_j^{-1} \bar{\mathbf{\Phi}}_j)^2$ rather than $|\mathrm{tr}(\bar{\mathbf{\Phi}}_k \mathbf{Q}_j^{-1} \bar{\mathbf{\Phi}}_j)|^2 = \|\mathrm{tr}(\bar{\mathbf{\Phi}}_k \mathbf{Q}_j^{-1} \bar{\mathbf{\Phi}}_j)\|^2$.
  - When $j = k$, or more generally whenever the pilot group $\mathcal{S}_p$ contains at most two UEs, $\bar{\mathbf{\Phi}}_k \mathbf{Q}_j^{-1} \bar{\mathbf{\Phi}}_j$ has real trace, so $\mathrm{tr}(\cdot)^2 = \|\mathrm{tr}(\cdot)\|^2$ (`Papers.arxiv_2106_07952.im_trace_mul_inv_mul_eq_zero_of_two_ue_pilot`).
  - When $|\mathcal{S}_p| \ge 3$ UEs share a pilot, the product of three non-commuting Hermitian positive-definite matrices need not have real trace, so $\mathrm{tr}(\bar{\mathbf{\Phi}}_k \mathbf{Q}_j^{-1} \bar{\mathbf{\Phi}}_j)^2$ is generally non-real (and even its real part differs from $\|\mathrm{tr}(\bar{\mathbf{\Phi}}_k \mathbf{Q}_j^{-1} \bar{\mathbf{\Phi}}_j)\|^2$, as `pilotContam_complex_trace_re_ne_norm_sq` confirms), diverging from the real squared modulus yielded by Wick's theorem for proper complex Gaussians.
- **Counterexample (`ClosedFormSINR.lean`)**: `Papers.arxiv_2106_07952.pilotContam_complex_trace_counterexample` constructs three non-commuting $2 \times 2$ Hermitian positive-definite covariances (`K = 3`, `P = 1`, `τ = 1`, `ϱ_UE = 1`) sharing a pilot and proves
  $$\mathrm{Im}\,\mathrm{tr}(\bar{\mathbf{\Phi}}_0 \mathbf{Q}_1^{-1} \bar{\mathbf{\Phi}}_1) = -\frac{1}{40} \neq 0, \qquad \mathrm{tr}(\bar{\mathbf{\Phi}}_0 \mathbf{Q}_1^{-1} \bar{\mathbf{\Phi}}_1)^2 \neq \|\mathrm{tr}(\bar{\mathbf{\Phi}}_0 \mathbf{Q}_1^{-1} \bar{\mathbf{\Phi}}_1)\|^2.$$
- **Repaired formalization**: `Papers.arxiv_2106_07952.integral_normSq_effChannel_inner_mmseEst` (`ErgodicRate.lean`) and `Papers.arxiv_2106_07952.imperfectCSITSINR` / `Papers.arxiv_2106_07952.mrtEffectiveSINR_eq_imperfectCSITSINR_of_hasLaw` (`ClosedFormSINR.lean`) formalize the exact modulus-squared cross-term `‖tr(Φ_k Q_j⁻¹ Φ_j)‖ ^ 2`, which reduces to `tr(...)^2` whenever `|S_p| ≤ 2`.

---

### 2. Asymptotic Limit $\lim_{M \to \infty} \bar{R}^{\mathrm{lb}} = \mathbb{E}[\bar{R}]$ in Proposition 1

- **Compiled source location**: Proposition 1, Eqs. (18)–(19) (`main.tex:255–265`, specifically Eq. (19) at `main.tex:260–264`).
- **Discrepancy**: Proposition 1 states $\lim_{M \to \infty} \bar{R}^{\mathrm{lb}} = \mathbb{E}[\bar{R}]$ under MRT precoding without imposing a channel-hardening or spatial-diversity assumption on the sequence of channel covariances $\{\bar{\mathbf{\Phi}}_{k,M}\}_{M \ge 1}$. If all spatial power concentrates on a fixed low-rank direction as $M \to \infty$, the effective scalar channel fails to harden around its mean and Jensen's strict gap separates $\bar{R}^{\mathrm{lb}}_M$ from $\mathbb{E}[\bar{R}_M]$ uniformly in $M$.
- **Counterexample (`ChannelHardening.lean`)**: `Papers.arxiv_2106_07952.prop1_rank1_los_counterexample` constructs a single-UE (`K = 1`, `τ = 1`, `ρ_UE = σ_BS^2 = 1`, `ϱ_BS = 2^{2000}`) sequence with fixed rank-1 unit-trace LoS covariance $\bar{\mathbf{\Phi}}_{0,M} = \mathbf{e}_0 \mathbf{e}_0^{\mathrm{H}}$ for every antenna count $M + 1 \ge 1$, proving:
  1. `(Φ M 0).PosSemidef ∧ (Φ M 0).trace = 1` for all `M`;
  2. `ergodicSumRateLBImperfectCSIT ... < 1` for all `M`;
  3. `1 < 𝔼[shapedSumRate ...]` (in fact `2 ≤ 𝔼[shapedSumRate ...]`) for all `M`;
  4. `¬ Tendsto (fun M ↦ RBar^{lb}_M - 𝔼[RBar_M]) atTop (𝓝 0)`.
- **Repaired formalization**:
  - Finite-`M` UatF achievability holds unconditionally (`Papers.arxiv_2106_07952.ergodicSumRateLB_le_sum_mutualInfo_imperfectCSIT` and `ergodicSumRateLB_le_sum_mutualInfo_perfectCSIT` in `UatFAchievability.lean`).
  - Asymptotic equivalence `RBar^{lb}_M - 𝔼[RBar_M] → 0` is proved in `ChannelHardening.lean` both under general $L^1$ signal-and-interference hardening with uniformly positive thermal noise floor (`Papers.arxiv_2106_07952.tendsto_ergodicSumRateLB_sub_expected_shapedSumRate`) and concretely for shared-pilot i.i.d. Rayleigh fading $\bar{\mathbf{\Phi}}_{k,M} = \mathbf{I}_{M+1}$ (`Papers.arxiv_2106_07952.tendsto_rayleigh_iid_ergodicSumRateLB_sub_expected`).

---

### 3. Relaxed Ball Domain Must Exclude $0$ in Proposition 2

- **Compiled source location**: Proof of Proposition 2 (`main.tex:349–351`).
- **Discrepancy**: The proof proposes relaxing the unit-sphere constraints $\|\mathbf{v}_k\|^2 = 1$ in `(P1)` to closed unit balls $\|\mathbf{v}_k\|^2 \le 1$ when invoking Corollary 2 of Grippo and Sciandrone (*Oper. Res. Lett.*, 2000), which requires continuity of the objective over the relaxed domain. Because $\delta(\mathbf{v}_k, \mathbf{v}_j)$ is a quotient of nonzero-homogeneous quadratic forms, it is inherently singular and discontinuous at the origin $\mathbf{v}_k = \mathbf{0}$ or $\mathbf{v}_j = \mathbf{0}$, regardless of any extension or totalized value assigned at $0$.
- **Counterexample (`OptimizationTwoUE.lean`)**: `Papers.arxiv_2106_07952.twoUEObjective_discontinuous_at_zero_witness` constructs a non-degenerate `M = 2, N = 2` positive-definite witness `Cov₁ = diag(10, 1, 1, 10)` and `Cov₂ = diag(1, 1, 2, 2)` (`PosDef`) with basis unit vectors `e₀ = ![1, 0]` and `e₁ = ![0, 1]`, proving `twoUEObjective Cov₁ Cov₂ (c • e₀, e₀) = 4 / 11` and `twoUEObjective Cov₁ Cov₂ (c • e₁, e₀) = 7 / 11` for all `c ≠ 0`. Consequently, `v₁ ↦ twoUEObjective Cov₁ Cov₂ (v₁, e₀)` has no limit in `𝓝[≠] 0`, and **no** function `f` agreeing with `twoUEObjective Cov₁ Cov₂` on `{v | 0 < ‖v‖ ∧ ‖v‖ ≤ 1} ×ˢ {v | 0 < ‖v‖ ∧ ‖v‖ ≤ 1}` can satisfy `ContinuousAt f (0, e₀)` or `ContinuousOn f (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1)`.
- **Repaired formalization**: Keeping the origin excluded — either on the compact unit-sphere product `Metric.sphere 0 1 ×ˢ Metric.sphere 0 1` or on the punctured unit-ball product `{v | 0 < ‖v‖ ∧ ‖v‖ ≤ 1} ×ˢ {v | 0 < ‖v‖ ∧ ‖v‖ ≤ 1}` where `δ` is continuous and scale-invariant (`continuousOn_twoUEObjective_sphere`, `continuousOn_twoUEObjective_puncturedBall`) — `Papers.arxiv_2106_07952.prop_twoUE_algA1` establishes every conclusion of Proposition 2 (`algA1Seq` admits cluster points on `S ×ˢ S`, objective convergence, blockwise global optimality on `S`, punctured ball, and `{v ≠ 0}`, vanishing real Fréchet derivative `fderiv ℝ (twoUEObjective Cov₁ Cov₂) vStar = 0`, Riemannian tangent-sphere stationarity, and the closed-ball variational inequality at `vStar`).

---

### 4. Damped Step $\alpha \in (0, 1)$ in Algorithm 2 and Phase-Quotient Uniqueness in Proposition 3

- **Compiled source location**: Section IV.B (`main.tex:426`), Proposition 3 (`main.tex:428–430`), Algorithm 2 Steps `S.1`–`S.3` (`main.tex:436–443`), and proof text (`main.tex:457–462`).
- **Discrepancy**:
  1. **Sphere infeasibility, $0$-collapse, and non-descent for $\alpha \in (0, 1)$**: Step `S.3` (`main.tex:442`) defines $\mathbf{v}_k^{(n)} = \alpha \mathbf{v}_k^{\star} + (1 - \alpha) \mathbf{v}_k^{(n-1)}$ with $\alpha \in (0, 1]$ without normalizing onto the unit sphere $\|\mathbf{v}_k\|^2 = 1$. Whenever $\alpha \in (0, 1)$ and $\mathbf{v}_k^{\star} \neq \mathbf{v}_k^{(n-1)}$, $\|\mathbf{v}_k^{(n)}\| < 1$ so the iterate leaves the feasible set of `(P2)`; at $\alpha = 1/2$ with $\mathbf{v}_k^{\star} = -\mathbf{v}_k^{(n-1)}$ (both $\pm\mathbf{v}_k^{\star}$ are optimal generalized eigenvectors of Eq. (34)), $\mathbf{v}_k^{(n)} = \mathbf{0}$; and even when $\mathrm{Re}\,\langle \mathbf{v}_k^{\star}, \mathbf{v}_k^{(n-1)} \rangle > 0$ and even after sphere renormalization, the convex combination can strictly *increase* the objective of `(P2)`.
  2. **Proof scope and $U(1)$-phase equivalence**: The proof text at `main.tex:457–462` verifies only monotone descent and objective convergence (and inadvertently refers to Algorithm 1 / Eq. (28) / $(\mathbf{v}_k^{(i)}, \mathbf{v}_j^{(i)})$ rather than Algorithm 2 / Eq. (33) / sequential cyclic multi-UE sweeps; note also `S.1` at `main.tex:440` mixes `v_j^{(n-1)}` and `v_j^{(n)}`). Moreover, for $K \ge 3$, deducing blockwise optimality at cluster points via Bertsekas's theorem requires uniqueness of coordinatewise minimizers up to unit-modulus complex phase $c \in U(1)$, since `δ` is invariant under $\mathbf{v}_k \mapsto c \mathbf{v}_k$.
- **Counterexamples (`OptimizationMultiUE.lean`)**:
  - `Papers.arxiv_2106_07952.algA2DampedUpdate_not_mem_sphere`: for every `α ∈ (0, 1)` and distinct unit vectors `u ≠ w`, `‖algA2DampedUpdate α u w‖ < 1` and `algA2DampedUpdate α u w ∉ sphere 0 1`.
  - `Papers.arxiv_2106_07952.algA2Damped_zero_collapse`: `algA2DampedUpdate (1 / 2) (-w) w = 0`.
  - `Papers.arxiv_2106_07952.algA2Damped_strict_ascent_witness`: an explicit `(M = 2, N = 2, K = 2)` positive-definite witness with `α = 1 / 2`, initial unit vectors `v₀ 0 = v₀ 1 = ![1, 0]`, global slice minimizer `vStar = ![3 / 5, 4 / 5]` having positive real inner product `(⟪vStar, v₀ 0⟫_ℂ).re = 3 / 5 > 0`, where `wDamped = ![4 / 5, 2 / 5]` has `‖wDamped‖^2 = 4 / 5 < 1` and `multiUEObjective` strictly increases from `31 / 22` at `v₀` to `647 / 440` at both `wDamped` and its unit-sphere normalization `wNorm`.
- **Repaired formalization**: For sequential cyclic sweeps (`algA2Seq`, `α = 1`), `Papers.arxiv_2106_07952.prop_multiUE_algA2` proves all-time sphere feasibility, monotone nonincreasing descent, convergence of the objective sequence, existence of limit points in $(S^{2N-1})^K$, convergence of the objective to `multiUEObjective Cov vStar`, and — via the projective quotient $\mathbf{v}_k \mapsto \mathbf{v}_k \mathbf{v}_k^{\mathrm{H}}$ under slice uniqueness up to unit-modulus phase — coordinatewise global optimality and `fderiv ℝ (multiUEObjective Cov) vStar = 0`. For `K = 2`, `Papers.arxiv_2106_07952.prop_multiUE_algA2_finTwo` establishes full blockwise optimality and stationarity unconditionally.

---

### 5. Missing Imaginary Unit $i = \sqrt{-1}$ in Section V ULA/UPA Steering Vectors (Eqs. (36)–(37))

- **Compiled source location**: Section V (`Numerical Results and Discussion`), Eq. (36) ($\mathbf{a}(\theta)$, `main.tex:486`) and Eq. (37) ($\mathbf{b}(\phi, \psi)$, `main.tex:490–493`).
- **Discrepancy**: Both the UE uniform linear array (ULA) response $\mathbf{a}(\theta)$ (`main.tex:486`) and the BS uniform planar array (UPA) response $\mathbf{b}(\phi, \psi)$ (`main.tex:490–493`) omit the imaginary unit $i$ (or $j$) in the phase exponents, writing real decaying exponentials $e^{-2\pi\delta n\cos(\theta)}$, $e^{-2\pi\delta m_x\cos(\phi)}$, and $e^{-2\pi\delta m_y\sin(\psi)}$ rather than complex phase factors $e^{-i 2\pi\delta n\cos(\theta)}$, $e^{-i 2\pi\delta m_x\cos(\phi)}$, and $e^{-i 2\pi\delta m_y\sin(\psi)}$. Without $i$, the steering vector entries are strictly positive and exponentially decaying instead of unit-modulus array responses.
- **Counterexample (`SystemModel.lean`)**: `Papers.arxiv_2106_07952.steeringResponse_literal_realExp_counterexample` evaluates the literal real-exponent formulas at $\delta = 1/2$, $\theta = 0$, $\phi = 0$, $\psi = \pi/2$ (`N = 2` for ULA and `Mx = 2, My = 2` for UPA), proving
  `aLit 1 = Real.exp (-Real.pi)` with `‖aLit 1‖ < 1` (`‖aLit 1‖ ≠ 1`) and `bLit (1, 1) = Real.exp (-2 * Real.pi)` with `‖bLit (1, 1)‖ < 1` (`‖bLit (1, 1)‖ ≠ 1`).
- **Repaired formalization**: `Papers.arxiv_2106_07952.ulaResponse` and `Papers.arxiv_2106_07952.upaResponse` (`SystemModel.lean`) restore the imaginary unit `* Complex.I` in the exponents, satisfying unit-modulus entries (`norm_ulaResponse`, `norm_upaResponse`), the Kronecker product factorization (`upaResponse_eq_kronecker`), the ULA specialization (`upaResponse_one_zero_eq_ulaResponse`), and the NLoS Ricean spatial covariance derivation (`integral_discretePhysicalChannel_nlos_cov`).
