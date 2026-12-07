# A Framework for Studying Transients in Marine Metapopulations

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Peter D. Harrington, Mark A. Lewis, and P. van den Driessche,
*"A framework for studying transients in marine metapopulations"* (`arXiv:2103.09747v1`).

## Source & Attribution

- **Title**: *A framework for studying transients in marine metapopulations*
- **Author(s)**: Peter D. Harrington, Mark A. Lewis, P. van den Driessche
- **Copyright**: Copyright © 2021 Peter D. Harrington, Mark A. Lewis, P. van den Driessche (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.09747 (`arXiv:2103.09747v1`); DOI: https://doi.org/10.1137/21M140451X; arXiv q-bio.PE (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized scope**: All mathematical definitions, lemmas, corollaries, asymptotic analyses,
  concrete $2 \times 2$ and $n$-patch witnesses, and Appendix A calculations from Sections 1–7 and
  Appendix A of `arXiv:2103.09747v1` (`Defs.lean` through `StageExamples.lean`). Numerical plots in
  Figures 1–5 are represented via the underlying explicit algebraic/analytic parameter families,
  exact trajectory formulas, monotonicity theorems, and concrete witnesses rather than raw plotting
  grid samples.

## Section-to-Module Mapping

| Paper Section / Topic | Lean Module | Key Declarations |
|---|---|---|
| §1–§2, §5–§6 core definitions | `Papers/arxiv_2103_09747/Defs.lean` | `metapopSolution`, `l1Reactivity`, `l1AmplificationEnvelope`, `l2Reactivity`, `nextGenMatrix`, `patchReprodNumber`, `stageMatrix`, `gReactivityL1` |
| §2.1 & §2.3 (Lemmas 2.1–2.4) | `Papers/arxiv_2103_09747/ReactivityStability.lean` | `l1Reactivity_eq_sup_patchInitialGrowthRate`, `l1Attenuation_eq_inf_patchInitialGrowthRate`, `attenuatesL1_of_isHurwitzStable`, `l2InitialGrowthRate_eq_rayleigh`, `attenuatesL2_of_isHurwitzStable` |
| §2.2 & §7 (Examples 1–2, discrete vs. continuous) | `Papers/arxiv_2103_09747/ReactivityExamples.lean` | `example1Matrix`, `example1PerturbedMatrix`, `example2Matrix`, `IsDiscreteL1Reactive`, `section7CounterexampleMatrix` |
| §3.1 (Eqs. (7)–(8), large transient growth) | `Papers/arxiv_2103_09747/TransientGrowth.lean` | `twoPatchBirthJumpMatrix`, `asympGrowthMatrix`, `metapopSolution_asympGrowthMatrix`, `tendsto_l1MaxAmplification_asympGrowthMatrix_nhdsGT_zero` |
| §3.2 (Eqs. (9)–(10), small transient decay) | `Papers/arxiv_2103_09747/TransientDecay.lean` | `symmDispersalMatrix`, `asympDecayMatrix`, `exists_asympDecayTotalApprox_error_bound_outer`, `tendsto_sInf_l1Norm_asympDecayMatrix_nhdsGT_zero` |
| §4 spectral theory (Eq. (11), Fig. 5) | `Papers/arxiv_2103_09747/AdvectiveSpectral.lean` | `advectiveMatrix`, `advectiveEigenvalue`, `advectiveEigenMatrix`, `exp_smul_advectiveMatrix`, `isHurwitzStable_advectiveMatrix_iff` |
| §4 pure-advection ($\epsilon = 0$) transients | `Papers/arxiv_2103_09747/AdvectiveTransients.lean` | `advectiveTotalPop`, `advectiveMaxPop`, `advectiveTotalTransientTime`, `exp_smul_advectiveMatrix_zero_apply`, `advectiveMaxPop_zero_eps_strictMono` |
| §4 small-$\epsilon > 0$ continuity transfer | `Papers/arxiv_2103_09747/AdvectiveContinuity.lean` | `exists_advective_l1AmplificationEnvelope_eq_totalPop_on_Icc`, `exists_advectiveMaxPop_eq_l1MaxAmplification`, `exists_small_eps_advectiveMaxPop_strictMono` |
| §5 (Lemma 5.1–5.2, Corollaries 5.3–5.5, Ex. 3) | `Papers/arxiv_2103_09747/SourceSink.lean` | `basicReprodNumber_eq_weighted_sum_patchReprodNumber`, `patchInitialGrowthRate_sub_fromBlocks_diagonal_eq`, `l1Reactivity_sub_diagonal_pos_iff_one_lt_sup_patchReprodNumber`, `example3BirthMatrix` |
| Appendix A (Eq. (18), migration counterexamples) | `Papers/arxiv_2103_09747/MigrationAppendix.lean` | `migrationBirthMatrix`, `migrationTransferMatrix`, `hasSum_migration_nextGenMatrix_zero_zero`, `tendsto_patchReprodNumber_migration_zero_atTop`, `exists_migration_splitting_source_sink_reversal` |
| §6.1–§6.2 (Lemma 6.1, $g$-reactivity) | `Papers/arxiv_2103_09747/StageStructure.lean` | `juvenileSurvivalProb_le_one`, `stagePatchWeightedGrowthRate_eq`, `stageScalingMatrix_mul_stageMatrix_mul_inv_of_diagonal`, `gReactivityL1_stageMatrix_eq` |
| §6 Examples 4 & 5 & larval-overproduction witness | `Papers/arxiv_2103_09747/StageExamples.lean` | `example4F12`, `example5F12`, `larvalOverproduction_separation_example4` |
| Top-level export | `Papers/arxiv_2103_09747.lean` | Re-exports all 12 paper modules (`Papers.arxiv_2103_09747`) |
| Formalization notes | `## Formalization Notes` | Clarifications for Corollary 5.5 and Section 6.2 $g$-reactivity |

## Formalization Notes

- **Corollary 5.5 attenuation threshold (`SourceSink.lean`)**: The attenuation clause in `l1Attenuation_sub_diagonal_lt_zero_iff_inf_patchReprodNumber_lt_one` formalizes the equivalence $\underline{\sigma} < 0 \iff \min_{1 \le j \le n} R_j < 1$, supplying the `< 1` threshold omitted in the LaTeX text of Corollary 5.5 (`TransientArxiv.tex:663`).
- **Section 6.2 $g$-reactivity formula (`StageStructure.lean`)**: In `gReactivityL1_stageMatrix_eq`, generalized reactivity over all nonnegative initial vectors $x_0 \ge 0$ with $C x_0 \neq 0$ equals $\max(0, \max_j \tilde{\lambda}_j^p)$ rather than $\max_j \tilde{\lambda}_j^p$, because every juvenile column of $C A C^{-1}$ sums identically to $0$ (so purely juvenile initial states have zero initial weighted growth rate). When all $\tilde{\lambda}_j^p < 0$ (as in `larvalOverproduction_separation_example4`), `gReactivityL1` equals `0`, while the reactivity positivity equivalence `0 < gReactivityL1 ↔ 0 < sup_j \tilde{\lambda}_j^p` (`gReactivityL1_stageMatrix_pos_iff`) is preserved.
