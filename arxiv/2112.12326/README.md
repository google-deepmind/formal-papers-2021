# Age of Information in Energy Harvesting Aided Massive Multiple Access Networks

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Zhengru Fang, Jingjing Wang, Yong Ren, Zhu Han, H. Vincent Poor, and Lajos Hanzo, *"Age of Information in Energy Harvesting Aided Massive Multiple Access Networks"* ([arXiv:2112.12326v1](https://arxiv.org/abs/2112.12326)). All sound system models, analytical equations, Lemmas 1–3, Algorithms 1–2 (under repaired DC splits and stability bounds), Appendix A, and Section V-A results are formally proved under standard Lean axioms, while literally false claims in Lemma 4, literal $\mathbf{P}_2^{TM}$/`\mathbf{P}_2^{ST}`/Eq. (35), Appendix B, and Eq. (11) are formally refuted with counterexamples, standing-hypothesis non-vacuity witnesses, and sharp repairs (with zero conditional wrappers over the refuted premises; see `## Formalization Notes`).

## Source & Attribution

- **Title**: *Age of Information in Energy Harvesting Aided Massive Multiple Access Networks*
- **Author(s)**: Zhengru Fang, Jingjing Wang, Yong Ren, Zhu Han, H. Vincent Poor, Lajos Hanzo
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2112.12326 (`arXiv:2112.12326v1`); arXiv cs.IT (2021)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers the mathematical models, analytical equations, Lemmas 1–3, Algorithms 1–2 (via three sharp repairs where the literal DC split and linearized stability condition fail), and Appendix A in `arXiv:2112.12326v1` (`AoI_EH_mMTC.tex`), together with standard-Lean-axiom counterexamples, standing-hypothesis non-vacuity witnesses, and sharp repairs for the refuted literal statements in Eq. (11), Lemma 4, literal $\mathbf{P}_2^{TM}$ / $\mathbf{P}_2^{ST}$ / Eq. (35), and Appendix B, detailed under `## Formalization Notes` below:

- Section II energy harvesting, battery balance (including the integral slot energy bound), path-loss channel gains, TDMA/FDMA/PD-NOMA channel capacity bounds and power inversions (including the exact NOMA SIC/SINR sum-rate telescoping theorem and closed-form equal-rate power allocation), and Section V-A's sleep-scheduling average power reduction theorem (`eq:a-p-c`, Eq. (44));
- Section III and Appendix A AoI trajectory foundations (bridged to `PaperLib.Probability.AgeOfInformation.ContinuousAoI`), peak AoI identity, renewal-counting inter-generation limit (`L340`), per-packet AoI trapezoid, Lemma 1 ($M/D/1$ PGF, mean queue length, and Pollaczek–Khinchin delay equivalence), multiple-vacation (MV) $M/D/1$ Fuhrmann–Cooper PGF factorization and peak AoI, Lemma 2 ($M$-threshold start-up $M/D/1$ wakeup batch, transition matrix rows, equilibrium equations, PGF, and mean queue length), and FDMA/PD-NOMA closed-form peak AoI expressions;
- Section IV and Appendix B convexity and Difference-of-Convex (DC) optimization formulations across all six access-policy problems ($\mathbf{P}_1^{TM}, \mathbf{P}_1^{ST}, \mathbf{P}^{FM}, \mathbf{P}^{FS}, \mathbf{P}^{NM}, \mathbf{P}^{NS}$), fixed-$\lambda$ convexity (Lemma 3), Algorithm 1 (Exact Linear Search) $\lambda$-grid approximation, fixed-slice convergence, and full two-level bilevel convergence across all six access-policy feasible sets, Algorithm 2 (Concave-Convex Procedure) repaired surrogate majorization, safe stability linearization, and monotone descent, global log-variable convexity/DC (`LogConvexDC.lean`), and joint non-vacuous Section V-A feasibility across all six feasible sets;
- Formal counterexamples and sharp repairs for the statement discrepancies in Eq. (11) (`eq:per-packet AoI`) and Lemma 4 / `OP:ET-1-2` / `eq:CCP_taylor` / `OP:ET-2-2` / Appendix B, detailed under `## Formalization Notes` below.

Sections V-B and V-C report numerical simulation plots and empirical curves rather than standalone mathematical theorems; the simulation parameter regime and `eq:a-p-c` analytical savings theorem from Section V-A are formally verified in [`SystemModel.lean`](Papers/arxiv_2112_12326/SystemModel.lean), [`PeakAoI.lean`](Papers/arxiv_2112_12326/PeakAoI.lean), and [`OptimizationAlgorithms.lean`](Papers/arxiv_2112_12326/OptimizationAlgorithms.lean).

## Module Architecture

### Reusable Queueing & AoI Libraries (`PaperLib/Probability/`)

| Module | Mathematical Content |
|---|---|
| [`PaperLib/Probability/AgeOfInformation/ContinuousAoI.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/Queueing/AgeOfInformation/ContinuousAoI.lean) | Canonical continuous-time AoI trajectory `ProbabilityTheory.ageOfInformation` and piecewise-linear integral identities reused by `AoIFoundations.lean`. |
| [`PaperLib/Probability/Queueing/BatchWakeupMD1.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/Queueing/BatchWakeupMD1.lean) | Discrete-time embedded departure-epoch $M/D/1$ Markov chain with general initial batch-wakeup law $\nu$ supported on $\mathbb{N}_{\ge 1}$: Markov kernel, irreducibility, Foster drift positive recurrence, unique stationary measure `batchWakeupMD1Stationary`, closed-form PGF, and stationary mean queue length. |
| [`PaperLib/Probability/Queueing/VacationMD1.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/Queueing/VacationMD1.lean) | Specializations of `BatchWakeupMD1`: classical $M/D/1$ departure chain and Little's law bridge to `mg1StationaryWait`; $M$-threshold start-up $M/D/1$ kernel, PGF, and mean queue length; multiple-vacation $M/D/1$ (`mvMD1Stationary`) via `ztPoissonMeasure` (`MixedZTPoisson.Basic`), Fuhrmann–Cooper factorization, and mean queue length. |

### Paper Formalization (`Papers/arxiv_2112_12326/`)

| Module | Scope (`AoI_EH_mMTC.tex`) | Key Declarations |
|---|---|---|
| [`Papers/arxiv_2112_12326.lean`](Papers/arxiv_2112_12326/) | Root export | Re-exports all seven paper modules below. |
| [`SystemModel.lean`](Papers/arxiv_2112_12326/SystemModel.lean) | Sec. II (Eq. (1)–(8)), Sec. V-A (`eq:a-p-c`, Eq. (44)) | `ehReceivedPower`, `ehHarvestedEnergy`, `BatteryEnergyBalance`, `batteryEnergyBalance_integral_slot_le`, `tdmaCapacity_ge_frameReq_iff`, `fdmaCapacity_ge_frameReq_iff`, `SatisfiesNOMASIC`, `nomaSINR`, `sum_nomaCapacity`, `sum_nomaCapacity_ge_frameReq_iff`, `nomaEqualRatePower`, `nomaCapacity_nomaEqualRatePower`, `sum_nomaEqualRatePower_const`, `satisfiesNOMASIC_nomaEqualRatePower`, `avgPowerConsumption_lt_benchmark`, `section5a_parameter_feasibility` |
| [`AoIFoundations.lean`](Papers/arxiv_2112_12326/AoIFoundations.lean) | Sec. III (Eq. (9)–(11), Eq. (21), Eq. (25)) | `aoiProcess`, `aoiProcess_eq_ageOfInformation_on_Ico`, `intervalIntegral_ageOfInformation_eq_trapezoid`, `peakAoI`, `peakAoI_eq_genInterval_add_systemDelay`, `tendsto_div_arrivalCount_eq_meanGenInterval`, `aoiTrapezoidArea_eq`, `perPacketAoI_eq_half_add`, `eq11_middle_expr_ne_perPacketAoI`, `aoiSchedule_standing_nonvacuous`, `eq11_index_mismatch_example`, `eq11_literal_identity_false`, `peakAoIMV`, `peakAoIST`, `fdmaSubBandwidth` |
| [`PeakAoI.lean`](Papers/arxiv_2112_12326/PeakAoI.lean) | Sec. III-A–C, App. A (Lemmas 1–2, Eq. (12)–(30), (45)–(48)) | `tdmaSlotDuration`, `mvSleepSlotDuration`, `lemma1_md1_pgf`, `lemma1_md1_meanQueueLength`, `lemma1_md1_meanSystemDelay`, `mvDeparturePGF_eq`, `mvMeanQueueLength_eq`, `tdmaMVPeakAoI_eq`, `stWakeupPGF_eq`, `stWakeupMean_eq`, `stTransitionKernel_row_zero`, `stTransitionKernel_row_succ`, `lemma2_equilibrium_eq`, `lemma2_pgf_eq`, `lemma2_st_meanQueueLength`, `tdmaSTPeakAoI_eq`, `fdmaMVPeakAoI_eq`, `fdmaSTPeakAoI_eq`, `nomaMVAvgPeakAoI_const`, `nomaSTAvgPeakAoI_const`, `peakAoI_section5a_witness` |
| [`ConvexDC.lean`](Papers/arxiv_2112_12326/ConvexDC.lean) | Sec. IV-A, App. B (Lemmas 3–4, Eq. (49)–(50) `eq:proof-3-2`) | `strictConvexOn_slotPowerCost`, `convexOn_fixedLamPeakAoIMV`, `convexOn_fixedLamPeakAoIST`, `not_concaveOn_dcSplitF2MV`, `not_concaveOn_dcSplitF2ST`, `lemma4_dcSplitF2MV_not_concaveOn_stableDomain`, `lemma4_dcSplitF2ST_not_concaveOn_stableDomain`, `not_posSemidef_neg_paperEq32Matrix`, `appendixB_eq32_not_negSemidef`, `appendixB_eq32_leading_minor2_neg_witness`, `tdma_stable_domain_nonvacuous`, `dcSplitF2MVHessian_indefinite`, `linearized_stability_not_implies_lt_one`, `peakAoIMVHessian_posSemidef_of_le`, `repairedF1MV`, `convexOn_repairedF1MV`, `convexOn_repairedF1ST`, `not_convexOn_repairedF1ST_eighth`, `safeStabilityLinearization` |
| [`LogConvexDC.lean`](Papers/arxiv_2112_12326/LogConvexDC.lean) | Sec. IV-A (Log-variable convexity & DC repair) | `logPeakAoIMV`, `convexOn_logPeakAoIMV`, `logPeakAoIST`, `logSTConvex`, `logSTConcave`, `logPeakAoIST_eq_add`, `convexOn_logSTConvex`, `concaveOn_logSTConcave`, `convexOn_logPeakAoIST` |
| [`ProblemFormulations.lean`](Papers/arxiv_2112_12326/ProblemFormulations.lean) | Sec. IV-A–C (Eq. (31)–(33), (36), (38)–(43), 6 problems) | `tdmaEE_ge_iff`, `tdmaSTEE_ge_iff`, `fdmaMVEE_ge_iff`, `fdmaSTEE_ge_iff`, `nomaEE_ge_iff`, `IsFeasibleTM/ST/FM/FS/NM/NS`, `convex_fixedLam_feasibleTM/ST/FM/FS/NM/NS` |
| [`OptimizationAlgorithms.lean`](Papers/arxiv_2112_12326/OptimizationAlgorithms.lean) | Sec. IV-A (Alg. 1, Alg. 2, `OP:ET-1-2`/`OP:ET-2-2`/`eq:CCP_taylor`, Sec. V-A witness) | `elsGridPoint_mem_Icc`, `els_grid_approx`, `els_peakAoIMV_convergence`, `els_peakAoIST_convergence`, `els_feasibleTM/ST/FM/FS/NM/NS_convergence`, `ccpSurrogate_majorizes`, `ccpSurrogate_convexOn`, `ccp_descent`, `ccp_iterated_descent`, `ccp_descent_repairedMV/ST`, `IsSafeCCPFeasibleTM/ST`, `convex_safeCCPFeasibleTM/ST`, `literal_P2TM_unstable_counterexample`, `literal_P2ST_unstable_counterexample`, `literal_ccpSurrogateMV_not_majorizes`, `literal_eq35_fullTaylor_not_majorizes`, `section5_joint_feasibility_witness` |

## Formalization Notes

Two mathematical statement discrepancies were identified in `arXiv:2112.12326v1` (`AoI_EH_mMTC.tex`) and are formalized with explicit counterexamples, standing-hypothesis non-vacuity witnesses, and sharp repairs under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

**Summary of Statement Discrepancies (and Non-Formalized Literal Downstream Claims)**:

- **Eq. (11) (`AoI_EH_mMTC.tex:341-348`, `arXiv:2112.12326v1`)**: Literal chain of equalities negated by `Papers.arxiv_2112_12326.eq11_literal_identity_false`, `Papers.arxiv_2112_12326.eq11_middle_expr_ne_perPacketAoI`, and `Papers.arxiv_2112_12326.eq11_index_mismatch_example`; standing schedule hypotheses witnessed non-vacuous by `Papers.arxiv_2112_12326.aoiSchedule_standing_nonvacuous`; repaired by `Papers.arxiv_2112_12326.perPacketAoI_eq_half_add`.
- **Lemma 4 (`AoI_EH_mMTC.tex:636-650`, `arXiv:2112.12326v1`) & ST DC split (`AoI_EH_mMTC.tex:692`, `arXiv:2112.12326v1`)**: Non-concavity of $f_2^{TM}$ and $f_2^{ST}$ on the stability domains established by `Papers.arxiv_2112_12326.lemma4_dcSplitF2MV_not_concaveOn_stableDomain`, `Papers.arxiv_2112_12326.lemma4_dcSplitF2ST_not_concaveOn_stableDomain`, `Papers.arxiv_2112_12326.not_concaveOn_dcSplitF2MV`, `Papers.arxiv_2112_12326.not_concaveOn_dcSplitF2ST`, and `Papers.arxiv_2112_12326.dcSplitF2MVHessian_indefinite`; domain non-vacuity witnessed by `Papers.arxiv_2112_12326.tdma_stable_domain_nonvacuous`.
- **Appendix B (Eq. (50) , `AoI_EH_mMTC.tex:936-961`, `arXiv:2112.12326v1`)**: Negative-semidefiniteness and leading principal minor claims negated by `Papers.arxiv_2112_12326.appendixB_eq32_not_negSemidef`, `Papers.arxiv_2112_12326.not_posSemidef_neg_paperEq32Matrix`, and `Papers.arxiv_2112_12326.appendixB_eq32_leading_minor2_neg_witness`.
- **Literal $\mathbf{P}_2^{TM}$ (`AoI_EH_mMTC.tex:638-645`), Eq. (35) (`AoI_EH_mMTC.tex:670-675`), and $\mathbf{P}_2^{ST}$ (`AoI_EH_mMTC.tex:693-700`, `arXiv:2112.12326v1`)**: Unstable linearized stability constraints and Taylor majorization failure established by `Papers.arxiv_2112_12326.literal_P2TM_unstable_counterexample`, `Papers.arxiv_2112_12326.literal_P2ST_unstable_counterexample`, `Papers.arxiv_2112_12326.literal_ccpSurrogateMV_not_majorizes`, and `Papers.arxiv_2112_12326.literal_eq35_fullTaylor_not_majorizes`.

**Downstream claims dependent on the literal statements of Lemma 4 / `OP:ET-1-2` / `eq:CCP_taylor` / `OP:ET-2-2`**: Literal concavity of $f_2^{TM}$ and $f_2^{ST}$, literal majorization of `eq:CCP_taylor`, and literal Algorithm 2 iterates over the un-repaired subproblems $\mathbf{P}_2^{TM}$ and $\mathbf{P}_2^{ST}$ (and their FDMA/NOMA counterparts) fail stability preservation and monotone descent as literally stated, so no conditional wrappers assuming those literal premises are included; instead, all downstream CCP convexification, majorization, recursive feasibility, and monotone descent results are formally proved for the three sharp repairs (`peakAoIMVHessian_posSemidef_of_le`, bounded-box `repairedF1MV` / `repairedF1ST` + `safeStabilityLinearization` + `ccp_descent_repairedMV/ST`, and global `LogConvexDC`).

### 1. Per-Packet AoI Denominator Factor and Index Alignment (Section III, Eq. (11))

- **Source location**: `AoI_EH_mMTC.tex:341-348` (`arXiv:2112.12326v1`).
- **Compiled statement**:
  $$\overline{A}_n^{[i]} = \frac{Q^{[i]}}{\beta_n^{[i]} - \beta_n^{[i-1]}} = \frac{Q^{[i]}}{2\bigl(G_n^{[i+1]} + D_n^{[i+1]} - D_n^{[i]}\bigr)} = \frac{D_n + A_p}{2}.$$
- **Analysis**:
  1. For the trapezoid $Q^{[i]} = \int_{\beta_n^{[i]}}^{\beta_n^{[i+1]}} (t - \alpha_n^{[i]})\,dt = \frac{D_n^{[i]} + A_{p,n}^{[i+1]}}{2}(\beta_n^{[i+1]} - \beta_n^{[i]})$, the base width is $\beta_n^{[i+1]} - \beta_n^{[i]} = G_n^{[i+1]} + D_n^{[i+1]} - D_n^{[i]}$.
  2. The middle fraction inserts an extraneous factor of `2` in the denominator, simplifying to $(D_n^{[i]} + A_{p,n}^{[i+1]}) / 4$ rather than $(D_n^{[i]} + A_{p,n}^{[i+1]}) / 2$.
  3. The first fraction divides $Q^{[i]}$ by $\beta_n^{[i]} - \beta_n^{[i-1]}$ (width of the preceding interval) instead of $\beta_n^{[i+1]} - \beta_n^{[i]}$ (width of the interval supporting $Q^{[i]}$, as also shown in Fig. 2 `figure/peak_AoI.pdf`).
- **Lean counterexamples, non-vacuity witness & repair (`Papers/arxiv_2112_12326/AoIFoundations.lean`)**:
  - `Papers.arxiv_2112_12326.aoiSchedule_standing_nonvacuous` witnesses joint satisfiability of the standing arrival/delivery schedule hypotheses.
  - `Papers.arxiv_2112_12326.eq11MiddleExpr` defines the literal middle expression in Eq. (11), `Papers.arxiv_2112_12326.eq11_middle_expr_eq_quarter_add` proves it equals $(D_n^{[i]} + A_{p,n}^{[i+1]}) / 4$, and `Papers.arxiv_2112_12326.eq11_middle_expr_ne_perPacketAoI` refutes equality with both `perPacketAoI` and $(D_n^{[i]} + A_{p,n}^{[i+1]}) / 2$ for every valid schedule with $\alpha_i < \beta_i < \beta_{i+1}$.
  - `Papers.arxiv_2112_12326.eq11_index_mismatch_example` and `Papers.arxiv_2112_12326.eq11_literal_identity_false` construct an explicit schedule ($\alpha_k = k$, $\beta_0 = 1/2$, $\beta_1 = 3/2$, $\beta_k = k + 3/2$ for $k \ge 2$) satisfying all standing hypotheses where at $i = 1$ the three expressions take distinct values $3$, $3/4$, and $3/2$.
  - `Papers.arxiv_2112_12326.perPacketAoI`, `perPacketAoI_eq_div_gen_delay`, `perPacketAoI_eq_half_add`, `intervalIntegral_ageOfInformation_eq_trapezoid`, and `integral_perPacketAoI_eq` give the repaired identity using $\beta_n^{[i+1]} - \beta_n^{[i]}$ and removing the factor of `2`.

### 2. Non-Concavity of the Proposed DC Splits, Appendix B Hessian, and Unstable Linearized Constraint (Section IV-A & Appendix B, Lemma 4 / )

- **Source location**: `AoI_EH_mMTC.tex:636-650` (Lemma 4 / , problem  Eq. (34)), `AoI_EH_mMTC.tex:668-678` (Eq. (35) ), `AoI_EH_mMTC.tex:692-700` (ST DC problem  Eq. (37)), and `AoI_EH_mMTC.tex:936-961` (Appendix B , Eq. (50) ). *(Note:  precedes  in the source text, so compiled Lemma 3 corresponds to  and compiled Lemma 4 corresponds to .)*
- **Analysis**:
  1. **Non-concavity of $f_2^{TM}$ and $f_2^{ST}$**: Lemma 4 decomposes $A_p^{MV} = f_1^{TM} + f_2^{TM}$ with $f_1^{TM} = \frac{\tau_s}{2} + \frac{\tau_b}{2} + \frac{1}{\lambda}$ and $f_2^{TM}(\lambda, \tau_b) = \frac{\tau_b}{2(1 - \lambda\tau_b)}$, and Section IV-A(2) (`L692`) decomposes $A_p^{ST} = f_1^{ST} + f_2^{ST}$ with $f_2^{ST}(\lambda, \tau_b, M) = \frac{\lambda\tau_b^2}{2(1 - \lambda\tau_b)} + \frac{M}{2\lambda}$, claiming both $f_2^{TM}$ and $f_2^{ST}$ are concave. In reality, $f_2^{TM}$ is strictly convex in $\lambda$ and $\tau_b$ individually and has true $2 \times 2$ Hessian determinant $-\tau_b^2 / (1 - \lambda\tau_b)^5 < 0$ (strictly indefinite whenever $\lambda > 0, \tau_b > 0, \lambda\tau_b < 1$). Consequently, both the DC first-order Taylor surrogate and the literal full first-order Taylor expansion in Eq. (35) (`eq:CCP_taylor`) fail to majorize $A_p^{MV}$.
  2. **Appendix B matrix (Eq. (50), )**: Appendix B writes the $3 \times 3$ matrix `paperEq32Matrix` with $(0,0)$-entry $\frac{2}{\lambda^3} + \frac{\tau_b^3}{(1-\lambda\tau_b)^3}$ as $\nabla^2 f_2^{TM}$ and asserts $\nabla^2 f_2^{TM} \preceq 0$ and $D_2 \ge 0$ despite its own explicit note $D_1 > 0$. In fact, `paperEq32Matrix`'s upper-left $2 \times 2$ block is the Hessian of the full peak AoI $A_p^{MV}$ (`peakAoIMVHessian`), not of $f_2^{TM}$; its diagonal entries are strictly positive on $\lambda > 0, \tau_b \ge 0, \lambda\tau_b < 1$ (so `-paperEq32Matrix` is never positive semidefinite), and its leading $2 \times 2$ minor $D_2$ is strictly negative whenever $\lambda\tau_b > 2 - \sqrt{2}$.
  3. **Unsafe linearized stability constraint**: Both $\mathbf{P}_2^{TM}$ (`OP:ET-1-2`) and $\mathbf{P}_2^{ST}$ (`OP:ET-2-2`) linearize $\lambda\tau_b < 1$ around $(\lambda_k, \tau_k)$ as $\lambda\tau_k + \tau_b\lambda_k < 1 + \lambda_k\tau_k$. Because $\lambda\tau_b - (\lambda\tau_k + \tau_b\lambda_k - \lambda_k\tau_k) = (\lambda - \lambda_k)(\tau_b - \tau_k)$ can be positive, feasible iterates of literal $\mathbf{P}_2^{TM}$ / $\mathbf{P}_2^{ST}$ can violate queue stability $\lambda\tau_b < 1$.
- **Lean counterexamples & non-vacuity witness (`Papers/arxiv_2112_12326/{ConvexDC,OptimizationAlgorithms}.lean`)**:
  - `Papers.arxiv_2112_12326.tdma_stable_domain_nonvacuous`
  - `Papers.arxiv_2112_12326.dcSplitF2MV_strictConvexOn_lam`, `Papers.arxiv_2112_12326.dcSplitF2MV_strictConvexOn_tau_b`
  - `Papers.arxiv_2112_12326.not_concaveOn_dcSplitF2MV`, `Papers.arxiv_2112_12326.not_concaveOn_dcSplitF2ST`, `Papers.arxiv_2112_12326.lemma4_dcSplitF2MV_not_concaveOn_stableDomain`, `Papers.arxiv_2112_12326.lemma4_dcSplitF2ST_not_concaveOn_stableDomain`
  - `Papers.arxiv_2112_12326.paperEq32Matrix_submatrix_eq_peakAoIMVHessian`, `Papers.arxiv_2112_12326.paperEq32Matrix_diag_pos`, `Papers.arxiv_2112_12326.not_posSemidef_neg_paperEq32Matrix`, `Papers.arxiv_2112_12326.appendixB_eq32_not_negSemidef`, `Papers.arxiv_2112_12326.appendixB_eq32_leading_minor2_neg_witness`
  - `Papers.arxiv_2112_12326.dcSplitF2MVHessian_det`, `Papers.arxiv_2112_12326.dcSplitF2MVHessian_indefinite`
  - `Papers.arxiv_2112_12326.linearized_stability_not_implies_lt_one`, `Papers.arxiv_2112_12326.literal_P2TM_unstable_counterexample`, `Papers.arxiv_2112_12326.literal_P2ST_unstable_counterexample`, `Papers.arxiv_2112_12326.literal_ccpSurrogateMV_not_majorizes`, `Papers.arxiv_2112_12326.literal_eq35_fullTaylor_not_majorizes`
- **Three sharp repairs (`Papers/arxiv_2112_12326/{ConvexDC,LogConvexDC,OptimizationAlgorithms}.lean`)**:
  1. **Sharp restricted-domain convexity**: `peakAoIMVHessian` is positive semidefinite if and only if $\lambda\tau_b \le 2 - \sqrt{2}$ (`peakAoIMVHessian_posSemidef_of_le`, `peakAoIMVHessian_not_posSemidef_of_gt`).
  2. **Bounded-box quadratic-shift DC decomposition + inner convex stability constraint**:
     - `repairedF1MV`/`repairedF2MV` and `repairedF1ST`/`repairedF2ST` prove exact convexity of the first term and global concavity of the second on any parameter box $[\lambda_{\min}, \lambda_{\max}] \times [\tau_{\min}, \tau_{\max}] \times [M_{\min}, M_{\max}]$ with $\lambda_{\max}\tau_{\max} < 1$ (`convexOn_repairedF1MV`, `convexOn_repairedF1ST` for $M_{\min} \ge 1, \beta \ge (4\lambda_{\min})^{-1}$, `convexOn_repairedF1ST_of_three_le` for $M_{\min} \ge 3, \beta \ge (8\lambda_{\min})^{-1}$, plus sharpness counterexample `not_convexOn_repairedF1ST_eighth`).
     - `safeStabilityLinearization lam_k tau_k lam tau_b` globally convexly majorizes $\lambda\tau_b$ with tangency at $(\lambda_k, \tau_k)$ (`lam_mul_le_safeStabilityLinearization`, `safeStabilityLinearization_implies_lt_one`, `convexOn_safeStabilityLinearization`).
     - Repaired Algorithm 2 (`ccpSurrogate_repairedMV_majorizes_and_convex`, `ccpSurrogate_repairedST_majorizes_and_convex`, `ccp_descent_repairedMV`, `ccp_descent_repairedST`, `IsSafeCCPFeasibleTM`/`ST`, `safeCCPFeasibleTM_mem_feasibleTM`, `safeCCPFeasibleST_mem_feasibleST`, `convex_safeCCPFeasibleTM`/`ST`) is provably convex, recursively feasible, stability-preserving, and monotonically decreasing.
  3. **Global log-variable convexity and DC (`LogConvexDC.lean`)**: Substituting $(\lambda, \tau_b) = (e^u, e^v)$ (with $\tau_s$ linear for MV and $M = e^w$ for ST) on the stability half-space $\{u + v < 0\}$ makes `logPeakAoIMV` globally convex (`convexOn_logPeakAoIMV`) and yields both a global DC decomposition (`logSTConvex`, `logSTConcave`, `convexOn_logSTConvex`, `concaveOn_logSTConcave`) and global convexity of `logPeakAoIST` (`convexOn_logPeakAoIST`).

### Minor Typographical and Notational Notes

These minor slips do not affect mathematical soundness once read in context; each is handled directly in the Lean formalization:

1. **Label ordering (`AoI_EH_mMTC.tex:630, 636, 936`)**:  precedes , so compiled Lemma 3 is fixed-$\lambda$ convexity and compiled Lemma 4 is DC decomposition (with Appendix B  titled `Proof of Lemma 4`).
2. **Missing/misprinted symbols in Section III (`AoI_EH_mMTC.tex:465, 506, 566`)**: Line 465 prints `${A}_p^{MV}(_n, \tau_b, \tau_s)` with a missing `\lambda`; Lemma 2 (Line 506) prints `\rho = \lambda\tau_n` instead of `\lambda_n\tau_b`; Eq. (30) (`eq:paoi-6`, Line 566) writes `A_p^{NS}` on the right-hand side instead of `A_p^{ST}`.
3. **Appendix A Eq. (`eq:lemma-2-1`, Eq. (45), `AoI_EH_mMTC.tex:910-911`)**: The piecewise range guards print `0 \le k \le M - 2` and `k \ge M - 1` instead of `0 \le m \le M - 2` and `m \ge M - 1`, and the second branch writes `\theta_{m-M+1}` in integer indexing (`m + 1 - M` in $\mathbb{N}$ when `M - 1 ≤ m`, matching `thresholdMD1Trans`).
4. **Algorithm 1 (`AoI_EH_mMTC.tex:617, 622`)**: Line 6 prints `\max x_{(i)}` when minimizing peak AoI (formalized via `elsBestVal` infimum). Line 1 writes a closed interval upper endpoint `\min(\lambda_{n,\max}, 1/\tau_b^{TM})`; since strict queue stability requires $\lambda_n\tau_b < 1$, `els_peakAoIMV_convergence` and `els_peakAoIST_convergence` hold for every strict stable grid cap `\lambda_{hi}` with `\min(\lambda_{\max}, \lambda_{hi})\tau_b < 1`, and specialize directly to `\tau_b^{-1}` (and to all six full bilevel problems `els_feasibleTM/ST/FM/FS/NM/NS_convergence`) whenever `\lambda_{\max}\tau_{b,\max} < 1`.
5. **Energy efficiency factor $N$ in ST/FDMA (`AoI_EH_mMTC.tex:680, 711, 729`)**: `tdmaSTEE` (`L680`) and `fdmaMVEE` (`L711`) place $L$ in the numerator, whereas `tdmaEE` (Eq. (31), `eq:tdma-1-ee`), `fdmaSTEE` (`L729`), and `nomaEE` (Eq. (41), `OP:EN-1-ee`) place $N L$. The formalization defines each function literally as printed and proves `fdmaSTEE_eq_mul_fdmaMVEE` to record the explicit factor of $N$.
6. **Constraint typos in Section IV-B/C (`AoI_EH_mMTC.tex:735, 747, 759`)**: `OP:FST-1(b)` prints `\tau_{p,\min}^{FS} \le \tau_b^{FS}` while `OP:FST-1(a)` uses `\tau_p^{FS}` (both parameters are retained cleanly in `IsFeasibleFS`), and `OP:EN-1(f)` repeats the already-labeled Eq. (41) (`OP:EN-1-ee`).

## Verification

```bash
lake build \
  PaperLib.Probability.AgeOfInformation.ContinuousAoI \
  PaperLib.Probability.Queueing.BatchWakeupMD1 \
  PaperLib.Probability.Queueing.VacationMD1
lake exe runLinter --no-build \
  PaperLib.Probability.AgeOfInformation.ContinuousAoI \
  PaperLib.Probability.Queueing.BatchWakeupMD1 \
  PaperLib.Probability.Queueing.VacationMD1
lake env .lake/build/bin/module-system 'Papers.arxiv_2112_12326' \
  PaperLib.Probability.AgeOfInformation.ContinuousAoI \
  PaperLib.Probability.Queueing.BatchWakeupMD1 \
  PaperLib.Probability.Queueing.VacationMD1
```
