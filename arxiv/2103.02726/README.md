# Implicit Methods with Reduced Memory for Thermal Radiative Transfer (`arXiv:2103.02726v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of **Dmitriy Y. Anistratov and Joseph M. Coale, *"Implicit Methods with Reduced Memory for Thermal Radiative Transfer"*** (`arXiv:2103.02726v1`).

## Formalization Notes

Source: Dmitriy Y. Anistratov and Joseph M. Coale, *Implicit Methods with Reduced Memory for Thermal Radiative Transfer*, `arXiv:2103.02726v1` (*Proceedings of the International Conference on Mathematics and Computational Methods Applied to Nuclear Science and Engineering (M&C 2021)*).

- **Time-index notation in Eqs. (20) and (23) (Section 3.2)**: Although Section 3 omits group and time-level indices for brevity, Eq. (20) prints $I_{m,j}^n$ in the denominator of $f_j$ and Eq. (23) prints $f_j^n$. In `AngularQuadrature.lean` and `PODRemainder.lean`, all $P_2$ moments and discrete Eddington factors are consistently evaluated on the single-time-level intensity grid `I` (with an explicit nonzero discrete scalar flux hypothesis wherever division by $\tilde{\phi}_j$ occurs).
- **Reduced-SVD inner dimension in Eq. (17) (Section 3.1)**: Equation (17) writes $d = \min(J, M)$ for the inner dimension of the reduced SVD (referred to as the "full rank $d$" in Section 4). In general $d = \min(J, M)$ is an upper bound on $\mathrm{rank}(A_I)$ (attained when $A_I$ has full rank); `PODIntensity.lean` defines `podFullRank J M = min J M` and proves `(intensityMatrix I).rank ≤ podFullRank J M`, with equality for full-rank intensity matrices.
- **Indexing of vanishing remainder singular values on double-$S_4$ (Section 4)**: With the 1-based singular value indexing $\lambda_1' \ge \cdots \ge \lambda_8' \ge 0$ of Eq. (21) and the 8-direction double-$S_4$ quadrature ($M = 8$), the three-moment orthogonality bound $\mathrm{rank}(\Delta A_I) \le M - 3 = 5$ implies that the final three singular values vanish ($\lambda_6' = \lambda_7' = \lambda_8' = 0$, corresponding to 0-based indices `5, 6, 7` in `Fin 8`), yielding exact recovery for every rank $r \ge 5$; Section 4 informally writes $\ell = 5, 6, 7$ when noting that these trailing singular values are very small.

## Source & Attribution

- **Title**: *Implicit Methods with Reduced Memory for Thermal Radiative Transfer*
- **Authors**: Dmitriy Y. Anistratov, Joseph M. Coale (Department of Nuclear Engineering, North Carolina State University)
- **Source**: https://arxiv.org/abs/2103.02726 (`arXiv:2103.02726v1`, March 3, 2021); *Proceedings of the International Conference on Mathematics and Computational Methods Applied to Nuclear Science and Engineering (M&C 2021)*
- **Copyright**: Copyright © 2021 Dmitriy Y. Anistratov and Joseph M. Coale (retained under the Creative Commons license)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — https://creativecommons.org/licenses/by/4.0/ (full legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The source work is provided without warranties of any kind, as set out in Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2103_02726.lean`, `Papers/arxiv_2103_02726/*.lean`) and `README.md` are an AI-generated formalization adapted from the source preprint by translating and formalizing its mathematical definitions, discretizations, and properties in Lean 4 (formalization code licensed under Apache-2.0).
- **Non-Endorsement**: No endorsement by or affiliation with Dmitriy Y. Anistratov, Joseph M. Coale, or North Carolina State University is implied.

## Scope

Formalizes all mathematical definitions, continuous and discretized governing equations, proper orthogonal decomposition (POD) approximations of the intensity and its $P_2$ remainder, spectral 2-norm and Frobenius optimality, moment orthogonality and rank bounds, step characteristic transport sweeps, Fleck–Cummings constitutive laws, and between-step memory storage formulas across **Sections 1–5** of `IMRM-for-TRT-preprint-arXiv.tex` (`arXiv:2103.02726v1`). In Section 4, empirical floating-point simulation plots over the 300-step transient Fleck–Cummings run (Figures 1–7) are numerical benchmark curves rather than analytic theorem statements; we formalize their exact $\ell^\infty$ relative error and ratio functionals, prove single-step contraction error bounds in terms of discarded singular values, prove exact full-rank recovery ($r = d = 8$) and exact rank-$r \ge 5$ recovery for double-$S_4$ POD-RT, and verify all 14 percentage entries of Table 1 within $0.05$ percentage points.

## Axioms

All declarations in `Papers.arxiv_2103_02726` are verified with zero `sorry`s and depend only on the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no custom or external axioms.

## Module Mapping

| Module | Paper Coverage (`IMRM-for-TRT-preprint-arXiv.tex`) |
|:--- |:--- |
| [`Papers/arxiv_2103_02726.lean`](Papers/arxiv_2103_02726/) | Top-level module re-exporting all six formalization modules |
| [`ContinuousMLQD.lean`](Papers/arxiv_2103_02726/ContinuousMLQD.lean) | **Sections 1 & 2.1** (Eqs. 1–13): 1D slab continuous multigroup RTE, inflow boundary and initial conditions, MEB, angular moments and Eddington factor bounds, exact RTE-to-LOQD moment closure, spectrum-averaged grey LOQD and grey MEB reduction, continuous and backward Euler semi-discrete total energy conservation, and two-group radiative-equilibrium witness |
| [`StepCharacteristic.lean`](Papers/arxiv_2103_02726/StepCharacteristic.lean) | **Section 2.2** (Eqs. 14–15c): MBE semi-discrete RTE, step characteristic optical depth $\tau$ and weight $\gamma(\tau) = \tau^{-1} - (e^\tau - 1)^{-1}$ (reflection symmetry, $(0, 1/2)$ / $(1/2, 1)$ bounds, limits at $0$ and $\pm\infty$), exact ODE cell-average derivation, unique directional cell and $J$-cell slab sweeps, positivity preservation, $\ell^\infty$ contraction bounds, and global slab particle balance |
| [`PODIntensity.lean`](Papers/arxiv_2103_02726/PODIntensity.lean) | **Section 3.1** (Eqs. 16–18): $J \times M$ discrete intensity matrix $A_I$, reduced SVD and rank-$r$ POD truncation $\hat{A}_I^r$, Eckart–Young spectral 2-norm optimality and Mirsky Frobenius optimality, rank monotonicity, entrywise $\ell^\infty$ bounds, per-group storage $r(J + M + 1)$, and concrete $3 \times 2$ witness |
| [`AngularQuadrature.lean`](Papers/arxiv_2103_02726/AngularQuadrature.lean) | **Sections 3.2 & 4** (Eqs. 19–20, 23; double-$S_4$): discrete angular moments $(\tilde{\phi}, \tilde{F}, f)$, degree-$d$ quadrature exactness and discrete Legendre orthogonality, $P_2$ Legendre expansion and remainder vanishing of the first three angular moments, weighted Pythagorean identity, and 8-direction double-$S_4$ Gauss–Legendre quadrature |
| [`PODRemainder.lean`](Papers/arxiv_2103_02726/PODRemainder.lean) | **Sections 3.2 & 4** (Eqs. 19–23): matrix decomposition $A_I = A_{I,P_2} + \Delta A_I$, POD-RT reconstruction, affine Eckart–Young–Mirsky optimality, three-moment rank bound $\mathrm{rank}(\Delta A_I) \le M - 3$ (yielding $\mathrm{rank} \le 5$ and exact recovery for $r \ge 5$ on double-$S_4$), per-group storage $r(J + M + 1) + 2J$, and non-quadratic double-$S_4$ witness |
| [`MLQDSchemeAndStorage.lean`](Papers/arxiv_2103_02726/MLQDSchemeAndStorage.lean) | **Sections 2.1, 4 & 5** (Table 1): 1D finite-volume LOQD algebraic consistency and telescoping global energy conservation, coupled MBE-SC + POD-I / POD-RT sweep error bounds and full-rank / rank-5 exact recovery, $\ell^\infty$ relative error metrics, Fleck–Cummings constitutive laws, total MLQD storage ($D = 17218$), verification of all 14 Table 1 entries, and $(17, 100, 8)$ Fleck–Cummings witness |

## Paper-to-Lean Correspondence

All public declarations live inside `namespace Papers.arxiv_2103_02726`:

| Source Item | Lean Declaration(s) |
|:--- |:--- |
| Sec. 1, Eqs. (1)–(3): continuous 1D slab RTE, BCs/ICs, MEB | `SatisfiesRTEAt`, `SatisfiesRTEOnSlab`, `SatisfiesInflowLeftBC`, `SatisfiesInflowRightBC`, `SatisfiesRTEInitialCond`, `SatisfiesMEBAt` |
| Sec. 2.1, Eqs. (4)–(5c): multigroup LOQD equations, Eddington factor $f_g \in [0, 1]$, RTE closure | `groupEnergyDensity`, `groupFlux`, `eddingtonFactor`, `eddingtonFactor_mem_Icc`, `satisfiesMultigroupLOQDEnergyAt_of_satisfiesRTEAt`, `satisfiesMultigroupLOQDFluxAt_of_satisfiesRTEAt` |
| Sec. 2.1, Eqs. (6a)–(8): grey LOQD, consistency factor $\bar{\eta}$, grey MEB, total energy conservation | `spectrumAvg`, `greyConsistencyFactor`, `satisfiesGreyLOQDEnergyAt_of_multigroup`, `satisfiesGreyLOQDFluxAt_of_multigroup`, `satisfiesMEBAt_iff_satisfiesGreyMEBAt`, `totalEnergyConservation_of_grey` |
| Sec. 2.1, Eqs. (9)–(13) & FV consistency: BE semi-discrete and FV LOQD/MEB equations | `SatisfiesSemiDiscreteRTEAt`, `semiDiscreteTotalEnergyConservation_of_grey`, `satisfiesFVGreyLOQDEnergy_of_multigroup`, `fvGlobalTotalEnergyConservation_of_grey` |
| Sec. 2.2, Eqs. (14)–(15c): MBE-SC cell equations, weight $\gamma(\tau)$, exact ODE derivation, slab sweeps | `SatisfiesMBESemiDiscreteRTEAt`, `scOpticalDepth`, `scWeight`, `scWeight_mem_Ioo`, `satisfiesMBESCCell_cellAverage_scExactIntensity`, `scSlabSweepRight_contraction`, `scSlabSweepLeft_contraction` |
| Sec. 3.1, Eqs. (16)–(18): reduced SVD, rank-$r$ POD-I, 2-norm optimality, per-group storage $r(J+M+1)$ | `intensityMatrix`, `podFullRank`, `podRankTrunc`, `l2_opNorm_sub_podRankTrunc_le`, `frobenius_norm_sub_podRankTrunc_le`, `podIntensityGroupStorage` |
| Sec. 3.2, Eqs. (19)–(23): $P_2$ expansion, POD-RT, moment orthogonality, rank $\le M-3$, storage $r(J+M+1)+2J$ | `p2Expansion`, `p2Remainder`, `podRemainderApproxMatrix`, `l2_opNorm_sub_podRemainderApproxMatrix_le`, `rank_p2RemainderMatrix_le_sub_three`, `podRemainderGroupStorage` |
| Sec. 4 & Table 1: Fleck–Cummings laws, double-$S_4$, full-rank & rank-5 recovery, $D = 17218$, Table 1 percentages | `doubleS4_isExactAngularQuadrature`, `mbeSCSlabSweepAvg_podI_eq_of_ge`, `mbeSCSlabSweepAvg_podRT_doubleS4_eq_of_five_le`, `fleckCummingsOpacity`, `mlqdBESCStorage_fleckCummings`, `table1_fleckCummings_reduction_bounds` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2103_02726
lake exe axioms --module Papers.arxiv_2103_02726
```
