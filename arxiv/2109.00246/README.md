# Formalization of `arXiv:2109.00246v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *On Age of Information for Discrete Time Status Updating System With Ber/G/1/1 Queues*
- **Author(s)**: Jixiang Zhang, Yinfei Xu
- **Copyright**: Copyright © 2021 Jixiang Zhang, Yinfei Xu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.00246 (`arXiv:2109.00246v1`); arXiv cs.IT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

This formalization covers every compiled definition, theorem, corollary, and appendix derivation in
`ITW2021_Zhang.tex` (`arXiv:2109.00246v1`), together with formal
counterexamples and sharp repairs for the three repairable source discrepancies documented in
`## Formalization Notes`:

- **Section II (Discrete-Time AoI Sample Paths)**: Definition 1 (`HasLimitingTimeAverageAoI`,
  `limitingTimeAverageAoI`), finite-horizon level-set identities (`sum_aoi_eq_sum_aoiVisitCount`,
  `finiteHorizonAverageAoI_eq_sum_empiricalAoIFreq`, `finiteHorizonAverageAoI_eq_sum_maxAoIOnHorizon`,
  `finiteHorizonAverageAoI_eq_tsum`), and ergodic time-average bridges for both bounded
  (`hasLimitingTimeAverageAoI_stationaryMeanAoI`) and dominated unbounded AoI sample paths
  (`hasLimitingTimeAverageAoI_stationaryMeanAoI_of_dominated`).
- **Section III-A & Appendix A — Literal Equations & Physical `Ber/G/1/1` Repair**:
  - Literal paper system (`BalanceEquations.lean`, `GeneralStationary.lean`): geometric
    interarrival law (`interarrivalPMF`), service survival tail (`serviceTail`), conditional
    continuation/completion probabilities, `AgeState`, `berG11Kernel`, `berG11ProcessLaw`,
    Theorem 1 (`isStationaryDistribution_iff_balance_equations`), Theorem 2
    (`berG11Stationary_isStationaryDistribution`, `berG11Stationary_hasSum_one`,
    `berG11StationaryPMF_bind_berG11PMF`, `berG11ProcessLaw_map_eval_stationary`,
    `existsUnique_isStationaryDistribution`), and Corollary 1 (`berG11AoIPMF_eq`,
    `hasSum_berG11AoIPMF`, `berG11StationaryPMF_map_aoi`, `berG11ProcessLaw_map_aoi_stationary`,
    `berG11AoICDF_eq_sum`, `tendsto_berG11AoICDF`).
  - Physical `Ber/G/1/1` repair & counterexamples (`TrueBerG11.lean`, `TrueBerG11Process.lean`;
    see `## Formalization Notes`): `trueBerG11Transition` corrects the off-by-one busy-state
    conditioning in Equations (2)–(3), `berG11Transition_eq_trueBerG11Transition_shifted` proves the
    literal chain realizes the shifted service law `shiftedServiceProb q`, and
    `isTrueStationaryDistribution_iff_balance_equations`, `existsUnique_isTrueStationaryDistribution`,
    `trueBerG11AoIPMF_eq`, `hasSum_trueBerG11AoIPMF`, `tendsto_trueBerG11AoICDF`,
    `trueBerG11ProcessLaw_map_eval_stationary`, `trueBerG11ProcessLaw_map_aoi_stationary`, and the
    reachable-state chain `trueBerG11ReachableKernel` / `trueBerG11ReachableProcessLaw` establish
    the repaired Theorem 1, Theorem 2, and Corollary 1 for all finite-mean discrete service laws
    (without requiring `q 1 > 0` or everywhere-positive survival tails). Concrete counterexamples
    (`counterexample_halfHalf_paper_vs_true`, `counterexample_detTwo_q1_zero`,
    `counterexample_appendixC_second_moment_typo`) witness all three discrepancies under standard
    Lean axioms.
- **Three-Component Queue & Ergodic Sample-Path Bridge (`PhysicalQueueModel.lean`,
  `ErgodicAoI.lean`)**: `PhysicalQueueState` $(n, m, r)$ tracks remaining service slots directly
  without conditional tail division (`physicalQueueKernel`, `physicalQueueProcessLaw`,
  `physicalQueueStationaryPMF_bind`, `physicalQueueStationaryPMF_map_toAgeState`), `fig2SamplePath_trace`
  verifies the Figure 2 sample-path trajectory, `mm11ContinuousMeanAoI_sub_scaled_lt_two_mul`
  proves the uniform $2\delta$ discretization bound against `M/M/1/1`, and `ErgodicAoI.lean` proves
  irreducibility, positive recurrence, Harris recurrence, shift ergodicity, and almost-sure Cesàro
  convergence of empirical AoI frequencies and limiting time-average AoI to stationary mean AoI.
- **Section III-B & Appendices B–C (`Ber/Geo/1/1` Queue)**: memorylessness yields
  `shiftedServiceProb (geoServiceProb γ) = geoServiceProb γ` (`shiftedServiceProb_geoServiceProb`),
  so the literal and physical chains coincide identically (`trueBerG11Transition_geoServiceProb_eq`,
  `trueBerG11Stationary_geoServiceProb_eq`, `berGeo11Stationary_isTrueStationaryDistribution`,
  `trueBerG11AoIPMF_geoServiceProb_eq`, `trueBerG11AoICDF_geoServiceProb_eq`,
  `stationaryMeanAoI_trueBerG11AoIPMF_geoServiceProb`). Consequently, Theorem 3
  (`berGeo11Stationary`), Corollary 2 (`berGeo11AoIPMF_eq_sum_stationary`,
  `berGeo11AoICDF_eq_sum`, `tendsto_berGeo11AoICDF`), Equation (13) (`berGeo11MarginalPacketAge_eq`,
  `berGeo11_cond_packetAge_eq_geoServiceProb`, `trueBerG11StationaryPMF_geo_map_packetAge`), and
  Corollary 3 (`stationaryMeanAoI_berGeo11AoIPMF_of_le_one`, `stationaryMeanAoI_berGeo11AoIPMF`,
  `tendsto_berGeo11MeanAoIFormula_scaled`, `tendsto_berGeo11MeanAoIFormula_normalized`) hold
  verbatim for the physical `Ber/Geo/1/1` queue.
- **Section IV (Discrete vs. Continuous AoI & Numerical Benchmarks)**: strict comparison
  `berGeo11MeanAoIFormula_lt_mm11ContinuousMeanAoI`, fixed-ratio parameter monotonicity
  (`berGeo11AoIPMF_one_lt_of_fixed_ratio`, `berGeo11MeanAoIFormula_lt_of_fixed_ratio`), and exact
  rational evaluations for the Figure 3 parameter pairs `(p, γ) = (0.05, 0.1)` and `(0.075, 0.15)`
  (the Section IV plots in Figure 3 are visual simulations).

Two minor domain boundary conditions are made explicit in Section III-B:
1. Conditioning on a non-idle server in Equation (13) (`berGeo11_cond_packetAge_eq_geoServiceProb`)
   and writing `1 / (1 - γ)` in Equation (14) (`stationaryMeanAoI_berGeo11AoIPMF`) assume
   `0 < p < γ < 1`, whereas at the deterministic single-slot service boundary `γ = 1` the
   stationary mean discrete AoI equals `1 / p` (`stationaryMeanAoI_berGeo11AoIPMF_at_one`).
2. Comparing discrete slot counts against the continuous-time `M/M/1/1` mean AoI as slot duration
   `δ → 0+` (`p = λ δ`, `γ = μ δ`) rescales the discrete slot count by `δ`
   (`tendsto_berGeo11MeanAoIFormula_scaled`), matching the normalized dimensionless limit
   `tendsto_berGeo11MeanAoIFormula_normalized`.

## Formalization Notes

The following mathematical discrepancies in the compiled LaTeX source
`ITW2021_Zhang.tex` (`arXiv:2109.00246v1`) are repairable; concrete
counterexamples under all standing paper assumptions and sharp repaired theorems (together with all
downstream consequences) are formally proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Off-by-one busy-state indexing in Equations (2)–(3), Theorem 1, Theorem 2, and Corollary 1**
   (`ITW2021_Zhang.tex:576–585`, `610–621`, `658–672`, `695–707`, `1227–1324`):
   - From an idle state $(n, 0)$, an arriving packet enters the busy state $(n + 1, 1)$ only if it
     does not complete in its first time slot (probability $p \Pr\{B > 1\}$, line 605). Thus at any
     busy age-state $(n, m)$ with $n > m \ge 1$, the packet in service has already completed $m$
     slots without departing (so $B > m$), as also illustrated in Figure 2. Its one-step
     continuation and completion probabilities are $\Pr\{B > m + 1 \mid B > m\}$ and
     $\Pr\{B = m + 1 \mid B > m\}$, whereas Equations (2)–(3) write $\Pr\{B > m \mid B > m - 1\}$
     and $\Pr\{B = m \mid B > m - 1\}$. As proved in
     `Papers.arxiv_2109_00246.berG11Transition_eq_trueBerG11Transition_shifted` and
     `Papers.arxiv_2109_00246.paperPacketServiceLaw_eq`, the literal equations realize the
     shifted service law $\tilde{q}_1 = q_1$, $\tilde{q}_r = (1 - q_1) q_{r - 1}$ ($r \ge 2$).
   - **Counterexample**: `Papers.arxiv_2109_00246.counterexample_halfHalf_paper_vs_true`
     (`TrueBerG11Process.lean`) at $p = 1/2$, $q_1 = q_2 = 1/2$ (`halfHalfServiceProb`), showing
     all standing hypotheses hold while the physical completion probability from $(2, 1)$ to
     $(2, 0)$ is $1$ vs. $1/2$, the normalization denominator is $5/4$ vs. $11/8$, the unreachable
     state $(3, 2)$ has physical stationary mass $0$ vs. $1/44$, $\Pr\{\Delta^{\mathrm{phys}} = 1\}
     = 1/5$ vs. $2/11$, and `berG11Stationary` fails `IsTrueStationaryDistribution`.
   - **Repair**: `trueBerG11Transition`, `isTrueStationaryDistribution_iff_balance_equations`,
     `trueBerG11Stationary`, `existsUnique_isTrueStationaryDistribution`, `trueBerG11AoIPMF_eq`,
     `tendsto_trueBerG11AoICDF`, and the geometric-service coincidence theorems in
     `TrueBerG11Process.lean` (showing Theorem 3, Corollary 2, Equation (13), and Corollary 3 hold
     verbatim for the physical `Ber/Geo/1/1` queue).
2. **Implicit $q_1 > 0$ division-by-zero singularity in Theorem 2 / Equation (9)**
   (`ITW2021_Zhang.tex:661–670`, `1253–1280`, `1288–1321`):
   - Appendix A divides by $q_1 = \Pr\{B = 1\}$ in $\sum_{k=1}^{\infty} \pi_{(k, 0)} = \pi_{(1, 0)}
     / (p q_1)$ and $F(p, n)$. When $q_1 = 0$, $\pi_{(1, 0)} = 0$ and the literal closed-form
     formulas (7)–(8) vanish identically and fail to sum to $1$.
   - **Counterexample**: `Papers.arxiv_2109_00246.counterexample_detTwo_q1_zero`
     (`TrueBerG11Process.lean`) at $p = 1/2$ and $B \equiv 2$ (`detTwoServiceProb`, $q_1 = 0$,
     $q_2 = 1$).
   - **Repair**: Expressing idle-state weights via the convolution
     $C(p, q, n) = \sum_{j=0}^{n-1} (1 - p)^j q_{n-j}$ (`trueBerG11Conv`) avoids dividing by
     $q_1$ and establishes existence and uniqueness (`existsUnique_isTrueStationaryDistribution`)
     for every finite-mean discrete service distribution on $\mathbb{N}_{\ge 1}$, including $q_1 = 0$.
3. **Extraneous $p^2$ factor in an intermediate display of Appendix C** (`ITW2021_Zhang.tex:1381`):
   - Line 1381 substitutes $\frac{p^2 (1 - \gamma)(2 - \gamma)}{\gamma^3}$ for
     $\sum_{n=1}^{\infty} n^2 (1 - \gamma)^n$; the correct sum is
     $\frac{(1 - \gamma)(2 - \gamma)}{\gamma^3}$ (which line 1382 uses after cancelling
     $\gamma^2 / \gamma^3$).
   - **Counterexample**: `Papers.arxiv_2109_00246.counterexample_appendixC_second_moment_typo`
     (`TrueBerG11Process.lean`) at $(p, \gamma) = (1/4, 1/2)$ ($\sum_{n \ge 0} n^2 (1 - 1/2)^n = 6
     \ne 3/8$). Corollary 3's final Equation (14) is unaffected (`hasSum_mul_berGeo11AoIPMF`,
     `stationaryMeanAoI_berGeo11AoIPMF`).

## Module Map

| Module | Paper Sections | Key Declarations |
| :--- | :--- | :--- |
| `Papers/arxiv_2109_00246.lean` | Umbrella | Re-exports all eight modules for `arXiv:2109.00246v1` |
| `Papers/arxiv_2109_00246/SamplePathAoI.lean` | Section II (Def. 1, Eq. (1)) | `HasLimitingTimeAverageAoI`, `limitingTimeAverageAoI`, `finiteHorizonAverageAoI_eq_tsum`, `hasLimitingTimeAverageAoI_stationaryMeanAoI`, `hasLimitingTimeAverageAoI_stationaryMeanAoI_of_dominated` |
| `Papers/arxiv_2109_00246/BalanceEquations.lean` | Section III-A (Part 1, literal) | `interarrivalPMF`, `serviceTail`, `AgeState`, `berG11Kernel`, `berG11ProcessLaw`, `isStationaryDistribution_iff_balance_equations`, `berG11AuxF`, `berG11Stationary`, `berG11AoIPMF`, `berG11AoICDF` |
| `Papers/arxiv_2109_00246/GeneralStationary.lean` | Section III-A (Part 2) & Appendix A (literal) | `berG11AuxF_succ`, `hasSum_berG11AuxF`, `berG11Stationary_isStationaryDistribution`, `berG11ProcessLaw_map_eval_stationary`, `existsUnique_isStationaryDistribution`, `berG11AoIPMF_eq`, `berG11ProcessLaw_map_aoi_stationary`, `tendsto_berG11AoICDF` |
| `Papers/arxiv_2109_00246/GeometricService.lean` | Sections III-B, IV & Appendices B–C | `geoServiceProb`, `berGeo11Stationary`, `berGeo11AoIPMF`, `berGeo11AoICDF`, `berGeo11MarginalPacketAge_eq`, `berGeo11MeanAoIFormula`, `stationaryMeanAoI_berGeo11AoIPMF`, `tendsto_berGeo11MeanAoIFormula_scaled` |
| `Papers/arxiv_2109_00246/TrueBerG11.lean` | Section III-A physical repair (Thms. 1–2) | `trueBerG11Transition`, `shiftedServiceProb`, `berG11Transition_eq_trueBerG11Transition_shifted`, `truePacketServiceLaw_eq`, `paperPacketServiceLaw_eq`, `isTrueStationaryDistribution_iff_balance_equations`, `trueBerG11Conv`, `trueBerG11Stationary`, `existsUnique_isTrueStationaryDistribution` |
| `Papers/arxiv_2109_00246/TrueBerG11Process.lean` | Repaired Cor. 1, processes, `Ber/Geo/1/1` bridge & counterexamples | `trueBerG11AoIPMF_eq`, `trueBerG11ProcessLaw_map_aoi_stationary`, `ReachableAgeState`, `trueBerG11ReachableProcessLaw_map_aoi_stationary`, `shiftedServiceProb_geoServiceProb`, `trueBerG11Stationary_geoServiceProb_eq`, `counterexample_halfHalf_paper_vs_true`, `counterexample_detTwo_q1_zero`, `counterexample_appendixC_second_moment_typo` |
| `Papers/arxiv_2109_00246/PhysicalQueueModel.lean` | 3D physical `Ber/G/1/1` model, Fig. 2 trace & `M/M/1/1` bound | `PhysicalQueueState`, `physicalQueueKernel`, `physicalQueueProcessLaw`, `physicalQueueStationary`, `physicalQueueStationaryPMF_bind`, `physicalQueueStationaryPMF_map_toAgeState`, `fig2SamplePath_trace`, `mm11ContinuousMeanAoI_sub_scaled_lt_two_mul` |
| `Papers/arxiv_2109_00246/ErgodicAoI.lean` | Harris ergodicity & a.s. sample-path AoI convergence | `trueBerG11ReachableKernel_isPositiveRecurrent`, `trueBerG11ReachableKernel_isHarrisRecurrent`, `trueBerG11ReachableProcessLaw_ergodic`, `ae_hasAsymptoticAoIDistribution_trueBerG11`, `ae_hasLimitingTimeAverageAoI_trueBerG11`, `ae_hasLimitingTimeAverageAoI_berGeo11`, `ae_hasLimitingTimeAverageAoI_berGeo11_ageState` |
