# Optimal Bounds on the Speed of Subspace Evolution (`arXiv:2111.05677v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

1. **Remark 3.4, Eq. (3.13) (`main.tex`, `arXiv:2111.05677v2`, lines 974–1000)**
   - **Source statement**: With $\mathfrak{Q}, \mathfrak{R}$ closed subspaces of a Hilbert space $\mathfrak{H}$, $\mathfrak{Q} \neq \{0\}$, and orthogonal projections $Q, R$ onto $\mathfrak{Q}, \mathfrak{R}$, Eq. (3.12) defines the relative maximal angle $\varphi(\mathfrak{Q}, \mathfrak{R}) \in [0, \pi / 2]$ by
     $$\sin \varphi(\mathfrak{Q}, \mathfrak{R}) = \sup_{x \in \mathfrak{Q},\, \|x\| = 1} \operatorname{dist}(x, \mathfrak{R}).$$
     The text then writes in Eq. (3.13) that Eq. (3.12) is equivalent to $\sin \varphi(\mathfrak{Q}, \mathfrak{R}) = \|Q^\perp R\|$.
   - **Note**: For every $x \in \mathfrak{Q}$, $\operatorname{dist}(x, \mathfrak{R}) = \|R^\perp x\| = \|R^\perp Q x\|$, and for $x \in \mathfrak{Q}^\perp$ one has $R^\perp Q x = 0$, so the unit-sphere supremum in Eq. (3.12) equals $\|R^\perp Q\|$ rather than $\|Q^\perp R\|$ (`MaximalAngle.sin_directedMaxPrincipalAngle` and `MaximalAngle.sin_directedMaxPrincipalAngle_eq_sSup_infDist`). By contrast, $\|Q^\perp R\| = \sin \varphi(\mathfrak{R}, \mathfrak{Q})$ is the reversed relative angle. Note that in Eq. (3.14) both $\|Q^\perp R\|$ and $\|R^\perp Q\|$ appear inside $\max\{\|Q^\perp R\|, \|R^\perp Q\|\}$, which is symmetric, and under the hypothesis $\|Q - R\| < 1$ of Eq. (3.15) we do have $\|Q^\perp R\| = \|R^\perp Q\| = \|Q - R\|$ (`MaximalAngle.directedMaxPrincipalAngle_eq_maxPrincipalAngle_of_projectionGap_lt_one`). When $\|Q - R\| = 1$, however, Eq. (3.13) fails even for strictly nontrivial proper closed subspaces $\{0\} \subsetneq \mathfrak{R} \subsetneq \mathfrak{Q} \subsetneq \mathfrak{H}$.
   - **Lean counterexample**: `Papers.arxiv_2111_05677.counterexample_directedMaxPrincipalAngle_eq_impr1` (`Papers/arxiv_2111_05677/SharpnessAndWitnesses.lean`) takes $\mathfrak{H} = \mathbb{C}^3$ (`EuclideanSpace ℂ (Fin 3)`), $\mathfrak{Q} = \mathrm{span}_{\mathbb{C}}\{e_0, e_1\}$, and $\mathfrak{R} = \mathrm{span}_{\mathbb{C}}\{e_0\}$ (proving $\mathfrak{Q} \neq \{0\}$, $\mathfrak{Q} \neq \mathfrak{H}$, $\mathfrak{R} \neq \{0\}$, and $\mathfrak{R} \neq \mathfrak{H}$), and proves
     $$\sup_{x \in \mathfrak{Q},\, \|x\| = 1} \operatorname{dist}(x, \mathfrak{R}) = 1 = \|R^\perp Q\| \neq 0 = \|Q^\perp R\|.$$
   - **Adjusted formulation in formalization**: `MaximalAngle.directedMaxPrincipalAngle` sets $\sin \varphi(\mathfrak{Q}, \mathfrak{R}) = \|R^\perp Q\|$ (`MaximalAngle.sin_directedMaxPrincipalAngle`), which agrees unconditionally with Eq. (3.12) (`MaximalAngle.sin_directedMaxPrincipalAngle_eq_sSup_infDist`) and reduces to `\|Q^\perp R\|` whenever `\|Q - R\| < 1` (`MaximalAngle.directedProjectionGap_eq_of_projectionGap_lt_one`).

## Source & Attribution

- **Title**: *Optimal bounds on the speed of subspace evolution*
- **Author(s)**: Sergio Albeverio, Alexander K. Motovilov
- **Copyright**: Copyright © 2021 Sergio Albeverio, Alexander K. Motovilov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.05677 (`arXiv:2111.05677v2`); DOI: https://doi.org/10.1088/1751-8121/ac6bcf; Journal of Physics A: Mathematical and Theoretical 55:23 (2022), 235203 [17 pages]
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a complete Lean 4 formalization of Sergio Albeverio and Alexander K. Motovilov, *Optimal bounds on the speed of subspace evolution*, `arXiv:2111.05677v2`, proven strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All mathematical objects are built directly on canonical Hilbert-space, unbounded self-adjoint operator, spectral projection-valued measure, and subspace maximal-angle structures:
- complex Hilbert spaces `[NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]`,
- unbounded self-adjoint operators `A : H →ₗ.[ℂ] H` (`LinearPMap.IsSelfAdjoint`), their spectral projection-valued measures `A.realSpectralPVM hA`, and unitary Schrödinger groups `U(t) = exp(-iAt)`,
- closed subspaces `Submodule ℂ H` with orthogonal projections `P₀.starProjection`, operator-norm projection gaps `Submodule.projectionGap`, directed angles, and symmetric maximal angles `Submodule.maxPrincipalAngle`.

Non-vacuity and sharpness are witnessed both on the finite-dimensional two-level quantum system (`EuclideanSpace ℂ (Fin 2)`) and on an infinite-dimensional Hilbert space (`lp (fun _ : ℕ ↦ ℂ) 2`, i.e., `ℓ²(ℕ; ℂ)`) with a genuinely unbounded diagonal self-adjoint Hamiltonian `(A f)_n = (n + 1) f_n`.

## Section-to-Module Mapping

| Source section / result | Lean module | Main declarations |
|:--- |:--- |:--- |
| §1: pure-state angle (Eq. (1.8)) & energy dispersion (Eqs. (1.4), (1.11)) | [`MaximalAngle.lean`](Papers/arxiv_2111_05677/MaximalAngle.lean), [`EnergyDispersion.lean`](Papers/arxiv_2111_05677/EnergyDispersion.lean) | `maxPrincipalAngle_span_singleton_eq_arccos`, `stateEnergyDispersion`, `subspaceEnergyDispersion` |
| §2: domain invariance (Eqs. (2.1)–(2.5)), block matrix (Eqs. (2.6)–(2.10)), unitary evolution & Cauchy uniqueness (Eqs. (1.1)–(1.2), (2.11)–(2.19)) | [`ProjectionPath.lean`](Papers/arxiv_2111_05677/ProjectionPath.lean) | `domain_invariant_starProjection_tfae`, `diagPartPMap`, `offDiagPartPMap`, `schrodingerUnitary`, `eq_schrodingerUnitary_apply_of_hasDerivWithinAt_Ici`, `eq_schrodingerUnitary_apply_of_hasDerivAt`, `subspacePath`, `projectionPath` |
| §2 Theorem 2.1 (Eqs. (2.20)–(2.21)), Remarks 2.2–2.4 (Eqs. (2.22)–(2.27)) | [`ProjectionPath.lean`](Papers/arxiv_2111_05677/ProjectionPath.lean), [`DispersionSpeedLimit.lean`](Papers/arxiv_2111_05677/DispersionSpeedLimit.lean) | `hasDerivAt_projectionPath_apply`, `schrodinger_projectionPath_evol_eq`, `pathCommutatorPMap_eq_offDiag`, `pathCommutatorPMap_eq_unitaryConj` |
| §3: Lemma 3.1 (Eqs. (3.2)–(3.7)), projection-gap bound (Eq. (3.4)) | [`CommutatorSpeedLimit.lean`](Papers/arxiv_2111_05677/CommutatorSpeedLimit.lean) | `IsBoundedCommutator`, `commutatorNorm`, `closure_pathCommutatorPMap`, `opNorm_pathCommutatorClosureCLM`, `opNorm_sub_projectionPath_le` |
| §3 Remarks 3.2–3.5 (Eqs. (3.10)–(3.15)), Brown's triangle inequality (Eqs. (3.9), (3.18)) | [`MaximalAngle.lean`](Papers/arxiv_2111_05677/MaximalAngle.lean) | `projectionGap_lt_maxPrincipalAngle_of_ne`, `sub_starProjection_sq_eq_add_comp`, `projectionGap_eq_max_opNorm_orthogonal_comp`, `directedMaxPrincipalAngle`, `maxPrincipalAngle_eq_max_directedMaxPrincipalAngle`, `cos_maxPrincipalAngle_sq_le_norm_starProjection_sq`, `maxPrincipalAngle_triangle` |
| §3 Theorem 3.6 (Eqs. (3.16)–(3.20)), Remarks 3.7–3.8 (Eqs. (3.21)–(3.22)), Corollary 3.9 (Eqs. (3.23)–(3.24), Footnote 2) | [`CommutatorSpeedLimit.lean`](Papers/arxiv_2111_05677/CommutatorSpeedLimit.lean), [`DispersionSpeedLimit.lean`](Papers/arxiv_2111_05677/DispersionSpeedLimit.lean) | `maxPrincipalAngle_subspacePath_le`, `opNorm_sub_projectionPath_lt_of_ne_of_pos`, `opNorm_offDiagSubToOrthClosureCLM`, `opNorm_offDiagOrthToSubClosureCLM`, `isReducing_iff_offDiagPartPMap_eq_zero`, `subspacePath_range_realSpectralPVM_proj`, `div_commutatorNorm_le_time_of_maxPrincipalAngle_eq` |
| §3 Example 3.10 (Eqs. (3.25)–(3.31)) | [`TwoLevelSystem.lean`](Papers/arxiv_2111_05677/TwoLevelSystem.lean) | `twoLevelHamiltonianCLM`, `twoLevelHamiltonianPMap`, `twoLevelInitialState`, `twoLevelSubspace`, `projectionPath_twoLevelSubspace`, `maxPrincipalAngle_subspacePath_twoLevelSubspace`, `maxPrincipalAngle_subspacePath_twoLevelBasis` |
| §3 Theorem 3.12 (Eqs. (3.32)–(3.39), Footnote 3), Remark 3.13 (Eqs. (1.3), (1.7)) | [`EnergyDispersion.lean`](Papers/arxiv_2111_05677/EnergyDispersion.lean), [`DispersionSpeedLimit.lean`](Papers/arxiv_2111_05677/DispersionSpeedLimit.lean) | `norm_starProjection_orthogonal_apply_le_stateEnergyDispersion`, `commutatorNorm_le_subspaceEnergyDispersion`, `maxPrincipalAngle_subspacePath_le_subspaceEnergyDispersion`, `div_subspaceEnergyDispersion_le_time_of_maxPrincipalAngle_eq`, `subspace_le_domain_and_exists_real_eigenvalue_of_subspaceEnergyDispersion_eq_zero`, `fleming_time_bound_of_span_singleton`, `mandelstam_tamm_orthogonalization_time` |
| §3 Proposition 3.15 (Eq. (3.40)), Lemma 3.16 (Eqs. (3.41)–(3.42)), Theorem 3.18 (Eqs. (3.44)–(3.46), Footnote 4) | [`EnergyDispersion.lean`](Papers/arxiv_2111_05677/EnergyDispersion.lean), [`DispersionSpeedLimit.lean`](Papers/arxiv_2111_05677/DispersionSpeedLimit.lean) | `stateEnergyDispersion_subScalar`, `norm_apply_sq_sub_re_inner_sq_bounds`, `subspaceEnergyDispersion_toPMap_top_le`, `maxPrincipalAngle_subspacePath_le_spectralWidth`, `div_spectralWidth_le_time_of_maxPrincipalAngle_eq`, `eq_smul_id_and_stationary_of_spectralWidth_eq_zero` |
| §3 Remarks 3.2, 3.4, 3.11, 3.14, 3.17 & infinite-dimensional unbounded witness | [`SharpnessAndWitnesses.lean`](Papers/arxiv_2111_05677/SharpnessAndWitnesses.lean) | `exists_projectionGap_lt_not_maxPrincipalAngle_lt`, `twoLevel_commutatorSpeedLimit_sharp`, `twoLevel_dispersionSpeedLimit_sharp`, `spectrum_twoLevelHamiltonianCLM`, `twoLevel_spectralWidth_sharp`, `counterexample_directedMaxPrincipalAngle_eq_impr1`, `exists_unbounded_infiniteDim_subspaceEvolution_witness` |

## Building & Verification

```bash
lake build
```
