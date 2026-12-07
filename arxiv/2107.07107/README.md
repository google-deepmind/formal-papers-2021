# Formalization of `arXiv:2107.07107`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory from Peng Wang, Huikang Liu, and
Anthony Man-Cho So, *"Linear Convergence of a Proximal Alternating Minimization Method with
Extrapolation for $\ell_1$-Norm Principal Component Analysis"* (`arXiv:2107.07107`, submitted
`2021-07-15`), in `namespace Papers.arxiv_2107_07107`.

## Source & Attribution

- **Title**: *Linear Convergence of a Proximal Alternating Minimization Method with Extrapolation for $\ell_1$-Norm Principal Component Analysis*
- **Author(s)**: Peng Wang, Huikang Liu, Anthony Man-Cho So
- **Copyright**: Copyright © 2021 Peng Wang, Huikang Liu, Anthony Man-Cho So (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.07107 (`arXiv:2107.07107v1`); arXiv math.OC
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Theoretical coverage**: Covers all mathematical definitions, formulations, intermediate lemmas,
  propositions, and main theorems from Sections 1–4 and Appendix A of `Arxiv-L1-PCA.tex`.
- **Empirical section note**: Section 5 (`sec:num`, synthetic/LIBSVM numerical experiments, Tables
  1–4) and Figures 1–2 (`fval-*.eps`, `iter-*.eps`, MATLAB convergence plots) present numerical
  benchmarks and plots rather than mathematical claims and are outside the formalization scope.
- **Parameter & boundary notes**:
  - Theorem 2 (`thm:liner-conv`) is formalized both in general product form
    `2 * Matrix.spectralNorm X ^ 2 * γ k < α_star * β_star` (`pame_linear_convergence`, valid
    even when `X = 0` or `2 * ‖X‖^2 ≤ α_star * β_star`) and in verbatim quotient form
    `γ k < min 1 (α_star * β_star / (2 * Matrix.spectralNorm X ^ 2))` under `X ≠ 0`
    (`pame_linear_convergence_of_lt_min`).
  - Proposition 6(b) (`pamePotential_sufficient_decrease`) explicitly constructs a positive descent
    constant `κ₁ > 0` in both regimes `α_star * β_star < 2 * ‖X‖^2` and
    `2 * ‖X‖^2 ≤ α_star * β_star` (`γ^* = 1`).
  - The local error bound constant `ebKappa` (`minDeltaSq`) cleanly sets the inter-block term to `0`
    when `A` has only a single distinct positive singular value (`p = 1`).

## Canonical Carriers & Reused Infrastructure

- **Compact Stiefel manifold & variational analysis**: `Matrix.stiefelMatrixSet`,
  `Matrix.stiefelNormalSubspace`, `Matrix.innerLimitingNormalCone_stiefelMatrixSet`,
  `Matrix.infDist_zero_limitingSubdiff_linear_add_stiefel_eq_norm_mul_canonicalGrad`,
  `Matrix.stiefelCanonicalGrad`, `NormedSpace.metricProjSet`, `VariationalAnalysis.limitingSubdiff`,
  `VariationalAnalysis.HasTwoSidedLojasiewiczAt`,
  `VariationalAnalysis.hasTwoSidedLojasiewiczAt_iInf_of_forall_mem_active`, and
  `VariationalAnalysis.hasTwoSidedLojasiewiczAt_add_quad_comp_sub_at` from `Mathlib`, `TauCeti`,
  and `PaperLib`.
- **Linear-rate convergence framework**: `Optimization.ConvergesRLinearlyTo` and
  `Optimization.tendsto_and_convergesRLinearlyTo_of_proximal_twoSided_kl` from
  `PaperLib.Optimization.ProximalAlternating.LinearRate` and
  `PaperLib.Optimization.FirstOrder.DiscreteKLRate`.

## Module & Declaration Map

| Module | Source items | Key declarations (`Papers.arxiv_2107_07107.*`) |
|:--- |:--- |:--- |
| `Papers/arxiv_2107_07107.lean` | Root umbrella | Re-exports all 7 modules below |
| `Defs.lean` | §1–§3 defs: $\mathcal{B}(n, K)$, $\mathrm{sgn}$, $\ell$, $h$, $\Psi_\beta$, `(LO-OC)`, `(eq:weak-opt)`, `alg:PAMe` | `signMatrixSet`, `sgnScalar`, `sgnMatrix`, `l1PcaObj`, `l1PcaBlockObj`, `pamePotential`, `loocObj`, `IsCriticalL1PCA`, `pamePrevQ`, `pameState`, `IsPAMeSeq`, `IsPAMeVarSeq` |
| `LOOCBasic.lean` | §3.1: Prop 1 (`prop:subd-G`), SVD reduction, Prop 2 (`prop:crit-LP-OC`), Prop 3 (`prop:dist-Q`) | `loocObj_infDist_eq_norm_mul_canonicalGrad`, `loocObj_half_canonicalGrad_le_infDist`, `loocObj_infDist_le_canonicalGrad`, `zero_mem_limitingSubdiff_loocObj_iff`, `exists_fullSVD_blockDiagA`, `SingValPartition`, `critBlockSet`, `crit_looc_blockDiag_iff`, `critBlockSet_eq_or_disjoint_dist_ge_two` |
| `LOOCErrorBound.lean` | §3.1.2 & Appendix A: Prop 4 (`prop:blk2-4`), Lemma 1 (`prop:bound-R(Q)`), Prop 5 (`prop:blk1`), Thm 4 (`lem:EB`) | `minDeltaSq`, `ebKappa`, `lastVal_sq_mul_topRightBlock_sq_le`, `lastVal_sq_mul_botLeftBlock_sq_le`, `exists_stiefel_botRightBlock_dist_sq_le`, `bound_diag_subBlocks`, `bound_offDiag_subBlocks`, `exists_blkDiagonalBlock_dist_sq_le`, `looc_local_error_bound_blockDiag`, `looc_local_error_bound`, `infDist_looc_local_error_bound` |
| `PAMeProperties.lean` | `(closed-form-P)`/`(closed-form-Q)` ↔ `(update-P)`/`(update-Q)`, §3–§4 subdiffs, Prop 6 (`lem:algo`), Lemmas 2–3 (`lem:rela-H-Psi`, `lem:rela-PCA`) | `closedFormP_iff_varP`, `closedFormQ_imp_varQ`, `varQ_imp_closedFormQ`, `isPAMeSeq_iff_isPAMeVarSeq`, `mem_limitingSubdiff_l1PcaBlockObj_iff`, `zero_mem_limitingSubdiff_l1PcaBlockObj_iff`, `mem_limitingSubdiff_pamePotential_iff`, `zero_mem_limitingSubdiff_pamePotential_iff`, `pameState_isBounded`, `pamePotential_sufficient_decrease`, `pamePotential_relative_error`, `pamePotential_subseq_continuous`, `pamePotential_crit_eq_snd`, `zero_mem_limitingSubdiff_pamePotential_self_iff`, `mem_sgnMatrix_of_tendsto`, `mem_sgnMatrix_add_smul_of_mem_sgnMatrix` |
| `LOOCKLExponent.lean` | §3.1: Theorem 3 (`thm:KL-LO-OC`) | `limitingSubdiff_loocObj_nonempty`, `kl_loocObj`, `hasTwoSidedLojasiewiczAt_loocObj` |
| `KLExponent.lean` | §2 & §3.2: Theorem 1 (`thm:KL-L1-PCA`, `exponet-1`, `exponet-2`), KL exponent `1 / 2` for $\Psi_\beta$ | `limitingSubdiff_l1PcaObj_nonempty`, `limitingSubdiff_l1PcaBlockObj_nonempty`, `hasTwoSidedLojasiewiczAt_l1PcaObj`, `kl_l1PcaObj`, `kl_l1PcaObj_of_crit`, `hasTwoSidedLojasiewiczAt_l1PcaBlockObj`, `kl_l1PcaBlockObj_of_crit`, `hasTwoSidedLojasiewiczAt_pamePotential` |
| `Convergence.lean` | §2 & §4.2: Theorem 2 (`thm:liner-conv`, `eq:weak-fpt-incl`, `eq:alpha-range` + converse), non-vacuity | `SolvesWeakFptIncl`, `forall_ne_zero_lt_abs_of_lt_inf'`, `pame_linear_convergence`, `pame_linear_convergence_of_lt_min`, `critical_solvesWeakFptIncl`, `pame_linear_convergence_witness` |
