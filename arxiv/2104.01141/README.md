# Multilevel Iteration Method for Binary Stochastic Transport Problems (`arXiv:2104.01141v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical model, low-order equation hierarchy, inner Level 1 Duhamel transport and contraction theory, multilevel $V$-cycle prolongation and fixed-point theorems, double-$S_N$ angular quadrature, and benchmark specifications from Dmitriy Y. Anistratov, *"Multilevel Iteration Method for Binary Stochastic Transport Problems"* (`arXiv:2104.01141v1`).

## Formalization Notes

All references below are to the compiled LaTeX source `Anistratov-MLIM-BST-problems-preprint-arXiv.tex` (`arXiv:2104.01141v1`). Where typographical slips in the printed formulas contradict the paper's stated closure relations, boundary matching conditions, or algebraic derivations, the Lean formalization establishes formal counterexamples on concrete mathematical objects satisfying the paper's assumptions and proves the corresponding amended statements.

### Note

#### 1. Material index in the numerator of $C_\ell^\pm$ (Eq. (8), lines 295–297)

- **Printed text**: The linear-fractional current closure factor is printed as
  $$C_\ell^\pm \stackrel{\Delta}{=} \frac{\int_0^{\pm 1} \mu \psi_{\ell'}\, d\mu}{\int_0^{\pm 1} \psi_\ell\, d\mu},$$
  with the complementary material index $\psi_{\ell'}$ in the numerator while the denominator uses $\psi_\ell$.
- **Note**: Eq. (9) (line 302) defines $J_\ell^\pm \stackrel{\Delta}{=} \pm\int_0^{\pm 1} \mu \psi_\ell\, d\mu$ and Eq. (10) (line 306) asserts $J_\ell^\pm = C_\ell^\pm \phi_\ell^\pm$. Whenever $\psi_1 \neq \psi_2$, evaluating the numerator with $\psi_{\ell'}$ violates Eq. (10) (note also that the accompanying factor $E_\ell^\pm$ in Eq. (8) uses $\psi_\ell$ in both numerator and denominator).
- **Lean counterexample**: `Papers.arxiv_2104_01141.eq9_cross_material_typo_counterexample` in [TransportModel.lean](Papers/arxiv_2104_01141/TransportModel.lean) exhibits $\psi_1(\mu) = 1$, $\psi_2(\mu) = 2$ on $[0, 1]$, where the cross-material formula yields $C_1^+ \phi_1^+ = 1 \neq 1/2 = J_1^+$. *(Note: the Lean lemma name uses `eq9`; the compiled equation number in the source `.tex` is Eq. (8).)*
- **Formalized statement**: `factorCPlus`, `factorCNeg`, and `LOYMClosureFactors.ofAngularFlux` in [TransportModel.lean](Papers/arxiv_2104_01141/TransportModel.lean) and [LowOrderHierarchy.lean](Papers/arxiv_2104_01141/LowOrderHierarchy.lean) integrate $\psi_\ell$ in both numerator and denominator, restoring `partialCurrentPos_eq_factorCPlus_mul`, `partialCurrentNeg_eq_factorCNeg_mul`, and `IsBSMTransportSolution.isLOYMSolution`.

#### 2. Incoming boundary flux and current definitions $\phi_\ell^{in,-}$ and $J_\ell^{in-}$ (Eq. (12), line 316, and Eq. (17), line 364)

- **Printed text**: Eq. (12) defines
  $$\phi_\ell^{in,\pm} \stackrel{\Delta}{=} \pm \int_0^{\pm 1} \psi_\ell^{in,+}\, d\mu,$$
  writing $\psi_\ell^{in,+}$ for both $\phi_\ell^{in,+}$ and $\phi_\ell^{in,-}$. Eq. (17) defines
  $$J_\ell^{in\pm} \stackrel{\Delta}{=} \int_0^{\pm 1} \mu \psi_\ell^{in\pm}\, d\mu,$$
  omitting the leading $\pm$ orientation sign present in Eq. (9) ($J_\ell^\pm \stackrel{\Delta}{=} \pm\int_0^{\pm 1} \mu \psi_\ell\, d\mu$).
- **Note**: Under Eq. (2), the outgoing/incoming boundary relation at $x = X$ for $\mu < 0$ is $\psi_\ell(X, \mu) = \psi_\ell^{in-}(\mu)$. Consequently, matching Eq. (11) ($\phi_\ell^-(X) = \phi_\ell^{in,-}$) requires $\psi_\ell^{in-}$ in $\phi_\ell^{in,-}$, and matching Eq. (9) at $x = X$ in the Gol'din boundary condition Eq. (14b) requires $-\int_0^{-1} \mu \psi_\ell^{in-}\, d\mu = \int_{-1}^0 \mu \psi_\ell^{in-}\, d\mu \le 0$.
- **Lean counterexample**: `Papers.arxiv_2104_01141.eq12_and_eq17b_sign_typo_counterexample` in [TransportModel.lean](Papers/arxiv_2104_01141/TransportModel.lean) sets $\psi_\ell^{in+} = 1$, $\psi_\ell^{in-} = 2$, and $\psi_\ell(X, \mu) = 2$ on $[-1, 0)$, proving both $-( \int_0^{-1} \psi_\ell^{in+}\, d\mu ) = 1 \neq 2 = \phi_\ell^-(X)$ and $\int_0^{-1} \mu \psi_\ell^{in-}\, d\mu = 1 \neq -1 = J_\ell^-(X)$.
- **Formalized statement**: `SlabBoundaryCond.phiInNeg` and `SlabBoundaryCond.jInNeg` integrate $\psi_\ell^{in-}$ over $[-1, 0]$, yielding `partialFluxNeg_eq_phiInNeg`, `partialCurrentNeg_eq_jInNeg`, and `IsBSMTransportSolution.isLOQDSolution`.

#### 3. Material-probability subscript inside the augmented first-moment LOYM sum (Eq. (18b), line 385)

- **Printed text**: The right-hand side of Eq. (18b) writes
  $$\frac{1}{\lambda_{\ell'}} \sum_{\ell''=1}^2 p_{\ell'}\big(E_{\ell''}^+ \phi_{\ell''}^+ - E_{\ell''}^- \phi_{\ell''}^-\big),$$
  with fixed probability index $p_{\ell'}$ inside the summation over $\ell''$.
- **Note**: Adding $\frac{p_\ell}{\lambda_{\ell'}}(E_\ell^+ \phi_\ell^+ - E_\ell^- \phi_\ell^-)$ to both sides of Eq. (7b) produces $\sum_{\ell''=1}^2 p_{\ell''}(E_{\ell''}^+ \phi_{\ell''}^+ - E_{\ell''}^- \phi_{\ell''}^-)$, matching the $p_{\ell''}$ index in Eq. (18a) (line 378) and Eq. (21) (line 400). Whenever $\lambda_1 \neq \lambda_2$, $p_1 \neq p_2$, and the printed $p_{\ell'}$ factor fails.
- **Lean counterexample**: `Papers.arxiv_2104_01141.eq18b_index_typo_counterexample` in [LowOrderHierarchy.lean](Papers/arxiv_2104_01141/LowOrderHierarchy.lean) evaluates Eq. (18b) at $\ell = 1$, $x = 1$ on the exact classical solution `linearAnisotropicWitness_isSolution` ($\lambda_1 = 1 \neq 3 = \lambda_2$, $p_1 = 1/4 \neq 3/4 = p_2$) and proves strict inequality between the LHS and printed RHS.
- **Formalized statement**: `loym1_iff_augmented1` in [LowOrderHierarchy.lean](Papers/arxiv_2104_01141/LowOrderHierarchy.lean) proves the exact equivalence between Eq. (7b) and the $p_{\ell''}$-indexed augmented equation.

#### 4. Superscript pairing in the Level 3 prolongation operators (Eq. (23), lines 422–426)

- **Printed text**: Eq. (23) prints the prolongation operators for $\langle\phi^\pm\rangle$ and $\langle J^\pm\rangle$ with matching signs on $\tilde C$:
  $$\langle\phi^\pm\rangle = \langle\!\langle\beta^\pm\rangle\!\rangle\big(\langle J\rangle - \langle\!\langle\tilde C^\pm\rangle\!\rangle \langle\phi\rangle\big), \qquad \langle J^\pm\rangle = \langle\!\langle\gamma^\pm\rangle\!\rangle\big(\langle J\rangle - \langle\!\langle\tilde C^\pm\rangle\!\rangle \langle\phi\rangle\big).$$
- **Note**: With $\langle\!\langle\tilde C^\pm\rangle\!\rangle$ defined via $C_\ell^\pm$ in Eq. (25) (lines 438–440) and $\langle\!\langle\beta^\pm\rangle\!\rangle, \langle\!\langle\gamma^\pm\rangle\!\rangle$ defined in Eq. (24) (lines 428–435), the algebraic identity $\langle J\rangle - \langle\!\langle\tilde C^\mp\rangle\!\rangle \langle\phi\rangle = \sum_{\ell=1}^2 (C_\ell^\pm - C_\ell^\mp) p_\ell \phi_\ell^\pm$ requires the opposite sign $\langle\!\langle\tilde C^\mp\rangle\!\rangle$ in order to cancel the denominators of $\langle\!\langle\beta^\pm\rangle\!\rangle$ and $\langle\!\langle\gamma^\pm\rangle\!\rangle$ and recover $\langle\phi^\pm\rangle$ and $\langle J^\pm\rangle$ on consistent fluxes. Pairing $\beta^+$ with $\tilde C^+$ subtracts $\langle\!\langle\tilde C^+\rangle\!\rangle \langle\phi\rangle$ from $\langle J\rangle$ and can make $\langle\phi^+\rangle < 0$ on strictly positive solutions.
- **Lean counterexample**: `Papers.arxiv_2104_01141.eq23_tildeC_superscript_typo_counterexample` in [LowOrderHierarchy.lean](Papers/arxiv_2104_01141/LowOrderHierarchy.lean) evaluates the printed same-sign formula for $\langle\phi^+\rangle$ at $x = 0$ on `linearAnisotropicWitness_isSolution`, proving it yields a negative value while $\langle\phi^+(0)\rangle > 0$.
- **Formalized statement**: `prolongPhiPos`, `prolongPhiNeg`, `prolongJPos`, and `prolongJNeg` in [LowOrderHierarchy.lean](Papers/arxiv_2104_01141/LowOrderHierarchy.lean) use the opposite-sign pairing (`effTildeCNeg` for `+`, `effTildeCPlus` for `-`), proved exact in `prolongPhiPos_consistent`, `prolongPhiNeg_consistent`, `prolongJPos_consistent`, `prolongJNeg_consistent`, and `IsBSMTransportSolution.prolong_recovery`.

### Minor Formalization Notes

- **Inner loop guard in Algorithm 1 (line 505)**: Initializing $n = 0$ followed by `while n ≤ n_max do n = n + 1 ...` literally executes $n_{\max} + 1$ inner Gauss–Seidel cycles, whereas the surrounding text ("The number of GS cycles equals $n_{\max}$", line 488), line 517 ($\psi_\ell^{(s+1/3)} \leftarrow \psi_\ell^{(n_{\max}, s+1/3)}$), and Section 4 ($n_{\max} = 1, 2$, line 621) specify $n_{\max}$ inner cycles. The Lean formalization parameterizes the inner sweep count directly by `nCycles : ℕ` (`IsLevel1GSCycles`, `level1GSCycles`, `IsVCycleTrace`).
- **Table 1 column 9 header (line 584)**: Column 9 prints `$q_1$` in place of `$q_2$`; all 12 benchmark rows specify unit distributed source `1` for both materials (`benchmarkSource`).

## Source & Attribution

- **Title**: *Multilevel Iteration Method for Binary Stochastic Transport Problems*
- **Author(s)**: Dmitriy Y. Anistratov
- **Copyright**: Copyright © 2021 Dmitriy Y. Anistratov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.01141 (`arXiv:2104.01141v1`); Proceedings of The International Conference on Mathematics and Computational Methods Applied to Nuclear Science and Engineering (M&C 2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **What is formalized**:
  - **Continuous 1D slab Levermore–Pomraning BSM model** (`TransportModel.lean`): binary stochastic Markov geometry, ensemble averaging, full- and half-range angular moments, linear-fractional closure factors $(C_\ell^\pm, E_\ell^\pm)$, Leibniz parametric differentiation under weighted angular integrals, classical $C^{1,0}$ solution predicate `IsBSMTransportSolution`, two distinct non-degenerate exact analytical solution families (`linearAnisotropicSolution_isSolution`, `heterogeneousAbsorberSolution_isSolution`), and compiling counterexamples for source typographical slips.
  - **Low-order hierarchy and prolongation** (`LowOrderHierarchy.lean`): coupled LOYM equations (`IsLOYMSolution`), coarse ensemble LOQD equations with Gol'din boundary conditions (`IsLOQDSolution`), augmented and decoupled modified LOYM reformulations (`IsModifiedLOYMSolution`), opposite-sign prolongation operators (`prolongPhiPos`, `prolongPhiNeg`, `prolongJPos`, `prolongJNeg`), exact projection and recovery proofs, joint non-vacuity on exact solutions, and compiling formalization notes counterexamples.
  - **Level 1 Duhamel solver and uniform $L^\infty$ contraction** (`Level1Transport.lean`, `Level1Contraction.lean`): closed-form characteristic solver `duhamelTransportSolve`, classical existence and Mean-Value-Theorem uniqueness (`IsSingleMaterialHighOrderSubproblem.unique`), inner Gauss–Seidel sweep operators (`IsLevel1GSCycles`, `level1GSCycles`), explicit uniform $L^\infty$ contraction factor $\kappa_{\mathrm{GS}}(M) = \frac{1}{(1 + \lambda_1\sigma_{t,1})(1 + \lambda_2\sigma_{t,2})} < 1$, Banach convergence to the coupled Level 1 fixed point (`level1GS_converges_to_coupledFixedPoint`), exact benchmark Group $A$–$D$ contraction evaluations, and the atomic-mix limit $\kappa_{\mathrm{GS}} \to 1$ as $\lambda_\ell \sigma_{t,\ell} \to 0$.
  - **Multilevel $V$-cycle and conservation laws** (`MultilevelIteration.lean`): downward Level 2 LOYM Gauss–Seidel step (`IsLevel2LOYMGSStep`), multiplicative prolongation back to material scalar, partial, and angular fluxes (`prolongMaterialScalarFlux`, `prolongMaterialPartialPos`, `prolongMaterialPartialNeg`, `prolongAngularFlux`), the complete 5-stage $V$-cycle transition (`IsVCycleTrace`, `IsVCycleStep`), exact pre-convergence ensemble conservation and half-range closure invariance (`IsVCycleTrace.ensemble_scalar_conservation`, `IsVCycleTrace.half_closures_invariant`), and bidirectional fixed-point equivalence (`isVCycleTrace_self_iff_isBSMTransportSolution`).
  - **Benchmarks, spatial mesh, and double-$S_N$ quadrature** (`Benchmarks.lean`): exact Table 1 parameters for all 12 Adams–Larsen–Pomraning problems ($A_1$–$D_3$), uniform 100-cell spatial partition of $[0, 100]$, symmetric half-range double-$S_N$ Gauss–Legendre quadrature rules (`doubleS4HalfRule`, `doubleS2HalfRule`) with piecewise-polynomial $|\mu|$-exactness and separation from full-range Gauss–Legendre (`fullRangeGL2_abs_moment_ne`), and $L^\infty$ convergence-rate / stopping-criterion functional calculus (`slabSupNorm`, `empiricalConvRate`, `meetsStoppingCriterion_eventually`).
- **Out-of-scope numerical implementation**: Linear discontinuous finite-element spatial matrix assembly, global fixed-point contraction of the full coupled nonlinear outer $V$-cycle, and numerical execution of the empirical spectral-radius experiments reported in Table 2 and Figures 1–5 are not formalized as executable PDE simulations.

## Section-to-Module Mapping

| Source Section / Equations (`Anistratov-MLIM-BST-problems-preprint-arXiv.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1 (Eqs. (1)–(2)), Section 2 closures (Eqs. (8)–(11), (26)–(27)) | [TransportModel.lean](Papers/arxiv_2104_01141/TransportModel.lean) | `BinaryMaterial`, `BinaryStochasticMedium`, `SlabBoundaryCond`, `factorCPlus`/`Neg`, `factorEPlus`/`Neg`, `transportOpL`, `IsBSMTransportSolution`, `bsm_te_iff_highOrder`, `hasDerivAt_weighted_intervalIntegral`, `linearAnisotropicWitness_isSolution`, `heterogeneousAbsorberWitness_isSolution` |
| Section 2 (Eqs. (7a)–(25)) | [LowOrderHierarchy.lean](Papers/arxiv_2104_01141/LowOrderHierarchy.lean) | `LOYMClosureFactors`, `PartialScalarFluxes`, `IsLOYMSolution`, `IsLOQDSolution`, `IsModifiedLOYMSolution`, `prolongPhiPos`/`Neg`, `prolongJPos`/`Neg`, `IsBSMTransportSolution.isLOYMSolution`, `IsBSMTransportSolution.isLOQDSolution`, `isLOYMSolution_iff_forall_isModifiedLOYMSolution`, `IsBSMTransportSolution.prolong_recovery` |
| Section 3 (Algorithm 1, Level 1 inner GS sweeps) | [Level1Transport.lean](Papers/arxiv_2104_01141/Level1Transport.lean) | `highOrderSource`, `effAttenuation`, `duhamelTransportSolve`, `IsSingleMaterialHighOrderSubproblem`, `IsSingleMaterialHighOrderSubproblem.unique`, `IsLevel1GSSweepStep`, `IsLevel1GSCycles`, `level1GSOp`, `level1GSCycles`, `IsBSMTransportSolution.level1GSCycles_eq_self` |
| Section 3 (Level 1 contraction), Section 4 (Groups $A$–$D$), Section 5 (atomic-mix limit) | [Level1Contraction.lean](Papers/arxiv_2104_01141/Level1Contraction.lean) | `materialSweepFactor`, `level1GSContractionFactor`, `slabSupNorm_duhamelTransportSolve_sub_le`, `slabSupNorm_level1GSCycles_mat2_sub_le`, `level1GS_converges_to_coupledFixedPoint`, `benchmarkMedium_level1GSContractionFactor`, `tendsto_scaleChords_level1GSContractionFactor` |
| Section 3 (Figure 1, Algorithm 1) | [MultilevelIteration.lean](Papers/arxiv_2104_01141/MultilevelIteration.lean) | `IsSingleMaterialLOYMStep`, `IsLevel2LOYMGSStep`, `prolongMaterialScalarFlux`, `prolongMaterialPartialPos`/`Neg`, `prolongAngularFlux`, `IsVCycleTrace`, `IsVCycleStep`, `IsVCycleTrace.ensemble_scalar_conservation`, `IsVCycleTrace.half_closures_invariant`, `IsBSMTransportSolution.isVCycleFixedPoint`, `isVCycleTrace_self_iff_isBSMTransportSolution` |
| Section 4 (Table 1, mesh & double-$S_4$, Eq. (28) $\rho^{(s)}$), Section 5 ($\lambda_\ell \sigma_{t,\ell} \to 0$) | [Benchmarks.lean](Papers/arxiv_2104_01141/Benchmarks.lean) | `BenchmarkGroup`, `ScatteringCase`, `benchmarkMedium`, `opticalChordThickness`, `uniformCellWidth`, `doubleS4HalfRule`, `doubleS2HalfRule`, `discreteAbsFirstMoment_eq_absFirstMoment_of_piecewise_poly`, `fullRangeGL2_abs_moment_ne`, `slabSupNorm`, `empiricalConvRate`, `meetsStoppingCriterion_eventually`, `BinaryStochasticMedium.scaleChords` |

See `## Formalization Notes` for compiled-source typographical discrepancies witnessed by formal counterexamples.
