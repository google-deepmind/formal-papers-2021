# Formalization of `arXiv:2104.11358v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

None.

All mathematical statements, formulas, and proofs in Giovanni Motta, *"Joint Mean-Vector and Var-Matrix estimation for Locally Stationary VAR(1) processes"* (`arXiv:2104.11358v1`), hold as stated under the paper's assumptions.

## Source & Attribution

- **Title**: *Joint Mean-Vector and Var-Matrix estimation for Locally Stationary VAR(1) processes*
- **Author(s)**: Giovanni Motta
- **Copyright**: Copyright © 2021 Giovanni Motta (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.11358 (`arXiv:2104.11358v1`); arXiv stat.ME (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a Lean 4 formalization of Giovanni Motta's paper *Joint Mean-Vector and Var-Matrix estimation for Locally Stationary VAR(1) processes* (`arXiv:2104.11358v1`). All declarations reside in the namespace `Papers.arxiv_2104_11358`.

The formalization covers:
1. **Partitioned Block-Matrix Inversion (Appendices A & B, Lemmas `` and ``)**: Nonsingularity and explicit `2 × 2` block-matrix inversion formulas via top-left and bottom-right Schur complements over arbitrary commutative rings, together with specialized block-extraction identities.
2. **Locally Stationary VAR(1) Models & Localized Yule–Walker Equations (Section 2, ``)**: Zero-mean and time-varying-mean `LS-VAR(1)` specifications (``, ``, ``, ``), uniform `1/T` grid approximation (`|⌊u₀ T⌋ / T - u₀| < 1 / T`), first- and second-order Taylor remainder bounds on `(0, 1)`, localized Yule–Walker moment/perturbation identities, and equivalence between the cross-product summation (``) and weighted design-matrix (``) forms of `\widehat{A}(u)`.
3. **Local-Constant Weighted Least Squares (Section 3, Proposition 1 `` & Appendix A ``)**: Trace equivalence (``), quadratic completion-of-squares, global optimality and uniqueness of `\widehat{B}(u) = (X_1ᵀ K_T(u) Z_0)(Z_0ᵀ K_T(u) Z_0)⁻¹`, centered and outer-product identities for `\widehat{G}(u, 0)` and `\widehat{G}(u, 1)` (``–``), and block decomposition `\widehat{B}(u) = [\widehat{m}(u) \mid \widehat{A}(u)]`.
4. **Local-Linear Weighted Least Squares (Section 3, Theorem 1 `` & Appendix B ``)**: Trace equivalence (``), global optimality and uniqueness of `\widetilde{B}_1(u) = (X_1ᵀ K_T(u) \widetilde{Z}_0)(\widetilde{Z}_0ᵀ K_T(u) \widetilde{Z}_0)⁻¹`, symmetry of the closed-form local-linear weight matrix `W_T(u; X)` (``), Schur complement reduction `\widetilde{Z}_0ᵀ K_T(u) \widetilde{Z}_0 \mapsto Z_0ᵀ W_T(u; X) Z_0`, extraction of the first `r + 1` columns as `\widetilde{B}(u)` (``), and block decomposition `\widetilde{B}(u) = [\widetilde{m}(u) \mid \widetilde{A}(u)]` (``).
5. **Simulation Curve Specifications, Ridge Extensions & Joint Non-Vacuity (Sections 3–4)**: Deterministic parameter curve definitions (``, ``, ``), WLS-Ridge and Generalized-Ridge objectives (``, ``), and an explicit `T = 4, r = 1` realization verifying all hypotheses of Proposition 1 and Theorem 1 simultaneously.

## Module Map

- `Papers/arxiv_2104_11358.lean`: Top-level umbrella module re-exporting all submodules.
- `Papers/arxiv_2104_11358/BlockInverse.lean`: `2 × 2` partitioned matrix inversion lemmas (``, ``).
- `Papers/arxiv_2104_11358/Defs.lean`: Core definitions (`LS-VAR(1)` processes, design matrices, kernel weights, WLS objectives, and closed-form estimators).
- `Papers/arxiv_2104_11358/LocalizedYuleWalker.lean`: Grid/Taylor remainder bounds and Section 2 localized Yule–Walker identities.
- `Papers/arxiv_2104_11358/LocalConstantWLS.lean`: Proposition 1 (``) and Appendix A proof.
- `Papers/arxiv_2104_11358/LocalLinearWLS.lean`: Theorem 1 (``), Appendix B proof, simulation curve specifications, ridge WLS losses, and joint non-vacuity witness.

## Scope

All mathematical definitions, lemmas, propositions, and theorems in `arXiv:2104.11358v1` are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Section 3 Monte Carlo simulation plots (`Figures 1–2`) are empirical visualizations rather than mathematical theorems; the deterministic time-varying parameter curves (``, ``, ``) generating those experiments are formalized in `LocalLinearWLS.lean`.
