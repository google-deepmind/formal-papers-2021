# Time-dependent Darboux transformation and supersymmetric hierarchy of Fokker-Planck equations

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Author:** Choon-Lin Ho
- **Reference:** *Chin. J. Phys.* **77** (2022) 1903 · DOI: [`10.1016/j.cjph.2021.12.028`](https://doi.org/10.1016/j.cjph.2021.12.028) · [`arXiv:2109.03854v2`](https://arxiv.org/abs/2109.03854)

## Formalization Notes

### 1. Normalization Factor in Appendix Eqs. (A14)–(A15)

* **Source location:** Choon-Lin Ho, *Time-dependent Darboux transformation and supersymmetric hierarchy of Fokker-Planck equations* (`arXiv:2109.03854v2`, *Chin. J. Phys.* **77** (2022) 1903), Appendix (*SUSY hierarchy of FPEs with stationary drifts*), Eq. (A12) and Eqs. (A14)–(A15) (immediately preceding Eq. (A16); note that Eqs. (A14)–(A15) are numbered in `revtex4`).
* **Statement discrepancy:**
  In the Appendix, the paper defines the ground state of the partner Hamiltonian $\bar{V}(x) = W_1'(x)^2 - W_1''(x)$ to be the $L^2$-normalized function $\bar{\phi}(x) = e^{-W_1(x)}$. In Eq. (A12), however, it introduces the eigenstates of $\bar{V}$ via
  $$\bar{\lambda}_n = \lambda_{n+1} - R(a_0), \qquad \bar{\phi}_n = A_0 \phi_{n+1} \quad (\text{unnormalized}), \qquad A_0 = \partial_x + W_0',$$
  where $\{\phi_n\}_{n \ge 0}$ are the orthonormal eigenstates of $V = W_0'^2 - W_0''$ with $\phi_0 = e^{-W_0}$ normalized ($\int_{\mathbb{R}} \phi_0(x)^2\,dx = 1$). Because $\|A_0 \phi_1\|_{L^2(\mathbb{R})} = \sqrt{\lambda_1} = \sqrt{R(a_0)}$, the unnormalized mode $\bar{\phi}_0 = A_0 \phi_1$ equals $\pm \sqrt{R(a_0)}\,\bar{\phi}$ rather than $\bar{\phi} = e^{-W_1}$.

  In Eq. (A14) and the first line of Eq. (A15), the text writes $\bar{\phi}_0$ in place of $\bar{\phi} = e^{-W_1}$:
  $$P_1(x,t) = \bar{\phi}_0 \sum_{n=0}^{\infty} c_{n+1} \bar{\phi}_n e^{-\bar{\lambda}_n t} = \bar{\phi}_0 e^{R_0 t} A_0\bigl(\phi_0^{-1} P_0(x,t)\bigr),$$
  before simplifying in the second line of Eq. (A15) to
  $$P_1(x,t) = e^{-(W_1 - R_0 t)} (\partial_x + W_0')(e^{W_0} P_0(x,t)).$$
  Because $\bar{\phi}_0 = \pm \sqrt{R(a_0)}\,e^{-W_1}$, the expressions in Eq. (A14) and the first line of Eq. (A15) differ from the second line of Eq. (A15) by the factor $\pm\sqrt{R(a_0)}$ whenever $R(a_0) \neq 1$. Notice that the second line of Eq. (A15) and Eq. (A16) use $e^{-(W_1 - R_0 t)}$ directly and hold identically.
* **Lean counterexample:**
  [`Papers.arxiv_2109_03854.appendix_eq570_counterexample`](Papers/arxiv_2109_03854/EigenfunctionSUSY.lean) instantiates the stationary Ornstein–Uhlenbeck system at $\gamma = 4$:
  - $W_0(x) = W_1(x) = x^2 - \frac{1}{4}\ln(2/\pi)$ with $a_0 = a_1 = 4$, $R_0 = 4$, and normalized ground state $\int_{\mathbb{R}} \phi_0(x)^2\,dx = 1$;
  - $P_0(x,t) = \sqrt{2/\pi}\,e^{-2(x - e^{-4t})^2}$, a strictly positive, globally smooth solution of the stationary Fokker–Planck equation on $\mathbb{R}^2$.

  On this system, $\bar{\phi}_0(x) = A_0 \phi_1(x) = 2\,e^{-W_1(x)}$, so the first line of Eq. (A15) equals $2$ times the second line of Eq. (A15) everywhere on $\mathbb{R}^2$, and at $(0, 0)$ the two expressions are strictly unequal.
* **Amended formulation:**
  Replacing $\bar{\phi}_0$ by $\bar{\phi} = e^{-W_1}$ in Eq. (A14) and the first line of Eq. (A15) makes both expressions identically equal to the second line of Eq. (A15) (`Papers.arxiv_2109_03854.stationaryForwardStep`). This amended identity is proved in generality in [`Papers.arxiv_2109_03854.stationaryForwardStep_eq_eigenExpansion`](Papers/arxiv_2109_03854/EigenfunctionSUSY.lean), and the iterated hierarchy Eq. (A16) is proved to solve the partner Fokker–Planck equations in [`Papers.arxiv_2109_03854.isFokkerPlanckSolOn_appendixForwardHierarchySol`](Papers/arxiv_2109_03854/EigenfunctionSUSY.lean).

## Source & Attribution

- **Title**: *Time-dependent Darboux transformation and supersymmetric hierarchy of Fokker-Planck equations*
- **Author(s)**: Choon-Lin Ho
- **Copyright**: Copyright © 2021 Choon-Lin Ho (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.03854 (`arXiv:2109.03854v2`); DOI: https://doi.org/10.1016/j.cjph.2021.12.028; Chin. J. Phys. 77 (2022) 1903
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes Sections II–V and the compiled Appendix of `arXiv:2109.03854v2` in Lean 4 using only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms.

Scope notes:
- **Sections I (Introduction) and VI (Summary)** contain historical background, literature references, and concluding discussion recapping the equations formalized in Sections II–V.
- **Section IV.B** mentions six parameter-shifting shape-invariant potentials in passing: the 1D oscillator, the 3D radial oscillator, the Morse potential, Scarf I, Scarf II, and the Pöschl–Teller potential. Concrete prepotential definitions, shape-invariance proofs, and time-dependent separation witnesses are formalized for the 1D harmonic/Ornstein–Uhlenbeck oscillator (`GeneralizedOU.lean`, `StationaryOU.lean`), the Morse potential (`morsePrepotential`, with an explicit parameter-shifting forward-hierarchy solution `morse_forward_nonvacuity_witness`), and the 3D radial oscillator (`radialOscPrepotential`); Scarf I, Scarf II, and Pöschl–Teller are encompassed by the general `IsShapeInvariant` and `IsPrepotentialTimeDerivInvOn` theorems rather than instantiated individually.
- **Appendix Eqs. (A14)–(A15)** exhibit a normalization-factor discrepancy between the unnormalized eigenstate $\bar{\phi}_0 = A_0 \phi_1$ (Eq. (A12)) and the ground state $\bar{\phi} = e^{-W_1}$; see `## Formalization Notes` for the formal counterexample and amended formulation.

## Section-to-Module Mapping

| Source Section / Equations | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section II, Eqs. (1)–(8) | [`Correspondence.lean`](Papers/arxiv_2109_03854/Correspondence.lean) | `fokkerPlanckOp`, `prepotentialDrift`, `IsFokkerPlanckSolOn`, `timeDepSchrodingerOp`, `IsTimeDepSchrodingerSolOn`, `isFokkerPlanckSolOn_stationary_exp_neg_two_mul_iff`, `not_stationary_exp_neg_solOn_of_partialSnd_ne_zero`, `darbouxPotentialTD`, `darbouxTransformTD`, `IsTimeDepSchrodingerSolOn.darboux`, `IsGenRiccatiOneOn`, `IsGenRiccatiTwoOn`, `darbouxPartnerFPE`, `isFokkerPlanckSolOn_darbouxPartnerFPE`, `heat_linearExp_partner_witness`, `nonstationary_exp_neg_not_sol_witness`, `complex_schrodinger_darboux_witness` |
| Section III, Eqs. (9)–(17); Section IV opening, Eq. (18); Section IV.C, Eqs. (27)–(28) | [`GeneralizedOU.lean`](Papers/arxiv_2109_03854/GeneralizedOU.lean) | `genOUPrepotential`, `genOUPotential`, `isFokkerPlanckSolOn_genOU_iff`, `solvableGamma`, `genOUP0`, `isFokkerPlanckSolOn_genOUP0`, `genOUAuxW`, `genOUP1Paper`, `darbouxPartnerFPE_genOU_eq_neg_paper`, `genOUHierarchyRec`, `genOUHierarchyPaper1`, `genOUHierarchyPaper2`, `genOUHierarchy_one_witness` |
| Sections IV.A–B, Eqs. (19)–(26); Sections V.A–B, Eqs. (29)–(34) | [`ShapeInvariance.lean`](Papers/arxiv_2109_03854/ShapeInvariance.lean) | `IsShapeInvariant`, `IsShapeInvariantChain`, `IsShapeInvariantTD`, `IsPrepotentialTimeDerivInvOn`, `hierarchyShiftInt`, `backwardHierarchySol`, `isFokkerPlanckSolOn_backwardHierarchySol`, `stationaryBackwardHierarchySol`, `IsSepGenRiccatiTwoOn`, `stationaryForwardStep`, `stationaryForwardHierarchySol`, `isFokkerPlanckSolOn_stationaryForwardHierarchySol`, `morsePrepotential`, `morse_forward_nonvacuity_witness`, `radialOscPrepotential` |
| Section V.C, Eqs. (35)–(37) | [`StationaryOU.lean`](Papers/arxiv_2109_03854/StationaryOU.lean) | `stationaryOUW`, `isShapeInvariant_stationaryOU`, `stationaryOUHierarchy`, `stationaryOUP0`, `integral_stationaryOUP0`, `tendsto_integral_stationaryOUP0_mul_nhdsGT_zero`, `stationaryOUP1Paper`, `stationaryOUP2Paper`, `stationaryOUM2Paper`, `hasSum_stationaryOUP0_hermite`, `stationaryOUHierarchy_one_eq_hermite_tsum`, `stationaryOUHierarchy_neg_one_eq_hermite_tsum`, `stationaryOU_one_witness` |
| Appendix, Eqs. (A1)–(A16) | [`EigenfunctionSUSY.lean`](Papers/arxiv_2109_03854/EigenfunctionSUSY.lean) | `stationaryDrift`, `stationaryPotential`, `groundStatePhi0`, `normalizedPrepotential`, `isFokkerPlanckSolOn_stationary_iff`, `isTimeDepSchrodingerSolOn_sep_iff`, `eigenExpansionSeries`, `isFokkerPlanckSolOn_eigenExpansionSeries`, `ouHilbertBasis`, `hasSum_ouEigenfunctionLp_expansion`, `isFokkerPlanckSolOn_ouEigenExpansion`, `susyAnnihilationOp`, `susy_factorization`, `stationaryForwardStep_eq_eigenExpansion`, `isFokkerPlanckSolOn_appendixForwardHierarchySol`, `appendix_eq570_counterexample` |

## Sign and Proportionality Conventions

In Sections III, IV.C, and V.C, the source writes $\sim$ or $\propto$ when displaying explicit partner solutions. Under the exact Darboux definitions in Eqs. (8), (25), (30), and (34), the formalization proves exact equalities with explicit nonzero proportionality factors:
- Section III: `darbouxPartnerFPE ... (genOUP0 C) p = -genOUP1Paper a p` (`darbouxPartnerFPE_genOU_eq_neg_paper`).
- Section IV.C: `genOUHierarchyRec C 1 p = -genOUHierarchyPaper1 C p` and `genOUHierarchyRec C 2 p = genOUHierarchyPaper2 C p` (`genOUHierarchyRec_one_eq`, `genOUHierarchyRec_two_eq`).
- Section V.C: `P₁ = P_{-1} = -stationaryOUP1Paper γ p`, `P₂ = stationaryOUP2Paper γ p`, and `P_{-2} = stationaryOUM2Paper γ p` (`stationaryOUHierarchy_one_eq_neg_paper`, `stationaryOUHierarchy_neg_one_eq_one`, `stationaryOUHierarchy_two_eq_paper`, `stationaryOUHierarchy_neg_two_eq_paper`).

## Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2109_03854
```
