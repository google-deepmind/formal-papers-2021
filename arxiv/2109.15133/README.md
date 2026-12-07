# Least-Squares Finite Element Method for Ordinary Differential Equations

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Matthias Chung, Justin Krueger, and Honghu Liu,
*Least-Squares Finite Element Method for Ordinary Differential Equations* (`arXiv:2109.15133v1`).

All mathematical definitions, lemmas, propositions, theorems, corollaries, analytical benchmarks,
and Kronecker-product linear normal equations from the paper are formalized and proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Figures 1–6 and the MATLAB
solver runtime and convergence tables in Section 4 present empirical numerical experiments; all
mathematical definitions, equations, analytical ODE benchmarks, and Kronecker-product normal
equations in Sections 1–4 and Appendices A–B are formalized.

## Source & Attribution

- **Title**: *Least-Squares Finite Element Method for Ordinary Differential Equations*
- **Author(s)**: Matthias Chung, Justin Krueger, Honghu Liu
- **Copyright**: Copyright © 2021 Matthias Chung, Justin Krueger, Honghu Liu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.15133v1 (`arXiv:2109.15133v1`); arXiv math.NA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

- **Proposition 3.2 (`prop_errest_part1`)**: The formalization follows the displayed estimate of
  Proposition 3.2 in the energy norm `‖·‖_X` (rather than the `L²` norm mentioned in the
  preceding introductory sentence of Section 3). In keeping with the proof of Lemma 3.4, the
  mesh-independent constant `C > 0` depends on `(F, y_*, r, T)` (and is independent of the mesh
  size `h`).
- **Theorem 2.1 (`lsfem_convergence_of_subspaces`, `lsfem_convergence_p1_mesh`)**: In Appendix A
  (Step 2), the localization of global minimizers to the neighborhood of `y_*` is completed via a
  Grönwall coercivity estimate (`exists_pos_lsfemObjective_lt_imp_mem_ball`).

## Module Overview

All modules live under the namespace `Papers.arxiv_2109_15133`:

- `Papers/arxiv_2109_15133/Formulation.lean`: Vector-valued energy Sobolev space
  `EnergySpace d T := H¹(0, T; ℝ^d)`, `H¹` norm equivalence (`exists_pos_norm_H1_equiv`), sharp
  embedding constants `embContConst` ($\mathfrak{C}$) and `embL2Const`
  ($\widetilde{\mathfrak{C}}$), Nemytskii composition `composeL2`, strong solutions
  `IsStrongSolution`, least-squares objective `lsfemObjective`, minimization problems
  `IsLsfemMinimizer` / `IsLocalLsfemMinimizer`, and non-autonomous to autonomous reduction
  (`nonautonomousLsfemObjective`, `nonautonomousLsfemObjective_eq_lsfemObjective_augTrajectory`)
  (Section 2.1).
- `Papers/arxiv_2109_15133/Variations.lean`: First- and second-order directional variations of
  `lsfemObjective`, second-variation lower bound (`secondOrderVariation_ge`), Grönwall coercivity
  around strong solutions (`exists_pos_lsfemObjective_lt_imp_mem_ball`), and the `F = 0` linear
  exact solution and orthogonal projection characterization (Section 3, Appendices A & B).
- `Papers/arxiv_2109_15133/OperatorForm.lean`: Product spaces `OpY`, `OpZ`, compact embedding
  `embZY`, continuous and discrete linear solution operators `opT` and `opTh = Π_h ∘ opT`,
  nonlinear operator `opG`, bilinear form `QForm`, and Lemma A.1 (Appendix A).
- `Papers/arxiv_2109_15133/OperatorSmoothness.lean`: Condition `(C2)` (`contDiff_two_opG`,
  `isBounded_fderiv2_opG_image`), explicit Fréchet derivative of `opG` at strong solutions, and
  Condition `(C3)` factorization through `OpZ` (`fderiv_opG_eq_embZY_comp`) (Appendix A).
- `Papers/arxiv_2109_15133/AuxiliaryEstimates.lean`: Smallness thresholds `smallnessThreshold` and
  `smallnessThresholdSq`, trajectory tube `tubeSet`, derivative suprema over bounded sets, linear
  `F = 0` error estimate (`linear_lsfem_error_estimate_of_ac`, Lemma 3.1), `P₁` projection bounds
  (`projection_linearFE_estimates`, Lemma 3.2), auxiliary linearized systems `auxSol` /
  `auxLsfemSol`, Jacobian Volterra operator `gammaOp`, and geometric orthogonality
  (`geometric_orthogonality_of_isLsfemMinimizer`, Lemma 3.3) (Section 3 & Appendix B).
- `Papers/arxiv_2109_15133/ErrorEstimates.lean`: `H²` regularity of `gammaOp`, Euler–Lagrange RHS
  estimate (`el_identity_rhs_estimate`, Lemma 3.4), LHS Neumann-series invertibility
  (`el_identity_lhs_existsUnique`, Lemma 3.5), auxiliary energy error bound (`prop_errest_part1`,
  Proposition 3.2), uniform `H²` bound (`secondWeakDeriv_auxSol_le`, Lemma 3.6), integral
  contraction (`norm_toL2L_sub_auxSol_le`), and optimal `O(h²)` `L²` error estimate
  (`optimal_lsfem_error_estimate_of_ball`, `optimal_lsfem_error_estimate_of_ac`, Theorem 3.1)
  (Section 3).
- `Papers/arxiv_2109_15133/Convergence.lean`: Condition `(C1)` nonsingularity estimates
  (`isInvertible_id_add_opT_comp_fderiv_opG`), Conditions `(C4)` and `(C5)`
  (`tendsto_opT_sub_opTh_apply`, `tendsto_opNorm_opT_sub_opTh_comp_embZY`), Step 2 second-variation
  coercivity and strict convexity on a ball, Theorem 2.1 (`lsfem_convergence_of_subspaces`,
  `lsfem_convergence_p1_mesh`, `tendsto_lsfem_p1_of_tendsto_mesh`), and unconditional combined
  Theorem 3.1 (`optimal_lsfem_error_estimate_combined`,
  `optimal_lsfem_error_estimate_of_ac_combined`) (Section 2.2, Section 3, Appendix A).
- `Papers/arxiv_2109_15133/LinearNormalEquations.lean`: Motivating unstable linear IVP and
  exponential perturbation amplification (Section 1), analytical ODE benchmarks (linear decay,
  logistic growth, Michaelis–Menten enzyme kinetics implicit solution `michaelisMentenSol`),
  discrete quadrature objective `discreteQuadratureObjective` (Algorithm 1), and Kronecker-product
  linear normal equations with positive definiteness and closed-form unique solution (Section 4).
- `Papers/arxiv_2109_15133/Witnesses.lean`: Genuinely coupled 2D nonlinear ODE intended-domain
  witness satisfying all hypotheses of Theorems 2.1 and 3.1 jointly
  (`witness_convergence_and_optimal_error`), and exact autonomous and non-autonomous
  variational-to-Kronecker equivalence bridges (`lsfemObjective_linearTrialEnergy_eq`,
  `isLsfemMinimizer_linearTrialSubmodule_iff_normalEq`,
  `isLsfemMinimizer_linearTrialSubmodule_iff_eq_inv_mulVec`,
  `nonautonomousLsfemObjective_linearTrialEnergy_eq`,
  `isNonautonomousLsfemMinimizer_linearTrialSubmodule_iff_normalEq`,
  `isNonautonomousLsfemMinimizer_linearTrialSubmodule_iff_eq_inv_mulVec`).

## Supporting Library Modules

- `PaperLib/NumericalAnalysis/FiniteElement/IntervalEnergy/Basic.lean`: Vector-valued interval
  energy Sobolev space `H¹(a, b; H)`, Volterra isometry, sharp continuous and `L²` embeddings,
  Rellich–Kondrachov compactness, `H²` regularity subspace, and `C¹` composition.
- `PaperLib/NumericalAnalysis/FiniteElement/IntervalEnergy/PiecewiseLinear.lean`: Vector-valued
  continuous piecewise linear (`P₁`) finite element subspace, nodal interpolation, `H¹`/`L²` error
  estimates, Aubin–Nitsche duality estimate, and strong energy-norm convergence as mesh size tends
  to zero.
- `PaperLib/NumericalAnalysis/FiniteElement/NonsingularApprox.lean`: Brezzi–Rappaz–Raviart /
  Girault–Raviart abstract Banach-space nonsingular approximation theory (`Theorem 3.3`, p. 307 of
  Girault–Raviart 1986).

## Main Paper Results Correspondence

| Paper Result (`arXiv:2109.15133v1`) | Lean 4 Declaration (`Papers.arxiv_2109_15133`) |
| --- | --- |
| Section 2.1 norm equivalence & non-autonomous reduction | `exists_pos_norm_H1_equiv`, `nonautonomous_equiv_autonomous`, `nonautonomousLsfemObjective_eq_lsfemObjective_augTrajectory` |
| Theorem 2.1 | `lsfem_convergence_of_subspaces`, `lsfem_convergence_p1_mesh`, `tendsto_lsfem_p1_of_tendsto_mesh` |
| Theorem 3.1 | `optimal_lsfem_error_estimate_combined`, `optimal_lsfem_error_estimate_of_ac_combined`, `optimal_lsfem_error_estimate_of_ball`, `optimal_lsfem_error_estimate_of_ac` |
| Lemma 3.1 | `linear_lsfem_error_estimate_of_ac`, `linear_lsfem_error_estimate_of_h1` |
| Proposition 3.2 | `prop_errest_part1` |
| Lemma 3.2 | `projection_linearFE_estimates` |
| Lemma 3.3 | `geometric_orthogonality_of_isLsfemMinimizer`, `geometric_orthogonality_rearranged` |
| Lemma 3.4 | `el_identity_rhs_estimate` |
| Lemma 3.5 | `el_identity_lhs_existsUnique` |
| Lemma 3.6 | `secondWeakDeriv_auxSol_le` |
| Lemma A.1 | `opT_opG_eq_zero_of_isStrongSolution`, `starProjection_opT_opG_eq_zero_of_isLsfemMinimizer` |
| Algorithm 1 (discrete quadrature objective) | `discreteQuadratureObjective`, `discreteQuadratureObjective_nonneg`, `discreteQuadratureObjective_eq_zero_iff` |
| Section 4 Kronecker normal equations | `forall_linearLsfemObjective_le_iff_normalEq`, `posDef_linearNormalMatrix`, `existsUnique_min_linearLsfemObjective`, `isLsfemMinimizer_linearTrialSubmodule_iff_eq_inv_mulVec`, `nonautonomousLsfemObjective_linearTrialEnergy_eq`, `isNonautonomousLsfemMinimizer_linearTrialSubmodule_iff_eq_inv_mulVec` |
| Section 4 Michaelis–Menten kinetics | `michaelisMenten_ivp_iff`, `michaelisMentenSol`, `hasDerivAt_michaelisMentenSol`, `michaelisMentenSol_unique` |
