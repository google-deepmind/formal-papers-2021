# A posteriori error analysis for a space-time parallel discretization of parabolic partial differential equations (`arXiv:2111.00606v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The following two equations in the compiled LaTeX source of `arXiv:2111.00606v2` (`Parareal_PDE.tex`) do not hold as stated under the paper's standing assumptions; formal counterexamples and amended formulations are provided in `namespace Papers.arxiv_2111_00606`:

1. **Coarse-grid jump index in Algorithm 1 (`Parareal_PDE.tex`, line 411)**
   - **Compiled statement**: In the variational Parareal algorithm (`VPAR`, Algorithm 1), the serial coarse update sets
     $$\widehat{U}^{p,\{k_t\}}(x, t) = \widehat{G}^p\big[\widehat{U}^{p-1,\{k_t\}}(x, T_{p-1}) + C^{p,\{k_t-1\}}(x)\big](t) \quad \text{for } p = 1, \dots, P_t.$$
   - **Details**: Adding $C^{p,\{k_t-1\}}(x) = U^{p,\{k_t-1\}}(x, T_p) - \widehat{G}^p[\widehat{U}^{p,\{k_t-1\}}(x, T_{p-1})](T_p)$ (the correction at the right endpoint $T_p$) to the left-endpoint value $\widehat{U}^{p-1,\{k_t\}}(x, T_{p-1})$ shifts the correction by one subdomain. This breaks equivalence with standard Parareal (Theorem 4 / Algorithm 3 in Appendix B, lines 1707–1756) as well as the coarse-scale error representation in Theorem 5 (Appendix C, Eq. (64), lines 1760–1773), both of which require the left-endpoint jump $C^{p-1,\{k_t-1\}}(x)$ at $T_{p-1}$. By contrast, Theorem 1's telescopic error decomposition (`pararealState_error_decomp` / `parareal_error_decomp`) depends only on $U^{p,\{k_t\}}(T_{p-1}) = \widehat{U}^{p,\{k_t\}}(T_{p-1})$ and therefore still holds for `vparIterLiteral`.
   - **Counterexample and formalization**:
     - Counterexample: [`exists_vparIterLiteral_ne_stdParIter`](Papers/arxiv_2111_00606/AppendixAndExamples.lean) constructs an explicit two-subdomain scalar system ($P_t = 2$, $T_0 = 0, T_1 = 1, T_2 = 2$) where the literal update (`vparIterLiteral` in [`Defs.lean`](Papers/arxiv_2111_00606/Defs.lean)) disagrees with standard Parareal (`stdParIter`) at $k_t = 2$.
     - Repair: [`vparStep`](Papers/arxiv_2111_00606/Defs.lean) and [`vparIter`](Papers/arxiv_2111_00606/Defs.lean) use $+ C^{p-1,\{k_t-1\}}$, for which [`vpar_equiv_stdPar`](Papers/arxiv_2111_00606/AppendixAndExamples.lean) proves exact equivalence with [`stdParIter`](Papers/arxiv_2111_00606/Defs.lean) for all $k_t \ge 0$ and $p \in \{0, \dots, P_t\}$, and [`coarse_error_rep`](Papers/arxiv_2111_00606/AppendixAndExamples.lean) proves Theorem 5 (Appendix C, Eq. (64)).

2. **Sign of the Dirichlet bilinear form in Section 6 (Eq. (58), `Parareal_PDE.tex`, line 1147)**
   - **Compiled statement**: For the test problem $u_t - \Delta u = f$ on $(0, 1)$, Eq. (58) defines the bilinear form as
     $$a(u, v) = -(\nabla u, \nabla v).$$
   - **Details**: Under the standing weak formulation $(\dot{u}, v) + a(u, v) = l(v)$ in Eq. (1) and the standing coercivity hypothesis $a(v, v) \ge \alpha \|v\|_V^2$ ($\alpha > 0$) in Section 1 (`Parareal_PDE.tex`, line 332), integrating $-\Delta u$ by parts on $V = H_0^1((0, 1))$ yields $a(u, v) = +(\nabla u, \nabla v)$. The negative form $-(\nabla u, \nabla v)$ is negative definite and therefore fails coercivity.
   - **Counterexample and formalization**:
     - Counterexample: [`not_isCoercive_neg_laplacian_interval`](Papers/arxiv_2111_00606/AppendixAndExamples.lean) proves on $V = H_0^1((0, 1))$ (`W1p0 volume unitIntervalDomain 2`) that `-unitIntervalDirichletForm hcoeff` is not coercive (`¬ IsCoercive`).
     - Repair: [`unitIntervalDirichletForm`](Papers/arxiv_2111_00606/AppendixAndExamples.lean) uses $+(\nabla u, \nabla v)$, which is proved coercive (via the private helper lemma `isCoercive_unitIntervalDirichletForm` and exposed as the first conjunct of [`not_isCoercive_neg_laplacian_interval`](Papers/arxiv_2111_00606/AppendixAndExamples.lean)) and is used in [`exists_nonvacuous_sobolev_parabolic_setup`](Papers/arxiv_2111_00606/AppendixAndExamples.lean).

### Minor Notational Typos

The compiled TeX also contains several localized display typos in intermediate derivations that do not affect the theorem statements:

- **Section 3.2 (Lemma 1, `Parareal_PDE.tex`, lines 621, 646, and 654)**: In Eq. (14) (line 621), the test-function symbol $v$ appears in place of the adjoint $\phi$ inside the space-time residual integrals and a closing parenthesis is omitted in $a(U_{CG}, v$ and $a(U_{DG}, v$. In the proof of Lemma 1, Eq. (15) (line 646) writes $e_{\mathrm{Var}}(T_{p-1}) = e_{\mathrm{Var}}^+(t_0^p)$ where the telescoping identity requires the left limit $e_{\mathrm{Var}}^-(t_0^p)$, and Eq. (18) (line 654) writes the jump index as $[U_{DG}]_{n,p}$ instead of $[U_{DG}]_{n-1,p}$ (alongside the same $v$-for-$\phi$ and missing-parenthesis typos).
- **Section 3.3 (dG(0) / implicit Euler equivalence, `Parareal_PDE.tex`, line 675)**: In Eq. (20), the left-hand jump is printed as $((U_{DG})_{n,p}^- - (U_{DG})_{n,p}^+, v_{n-1,p}^+)$ rather than $((U_{DG})_{n-1,p}^+ - (U_{DG})_{n-1,p}^-, v_{n-1,p}^+)$ (corresponding to $U_n - U_{n-1}$), and the minus sign before $a((U_{DG})_{n,p}^-, v_{n,p}^-)$ is omitted on the right-hand side (compare Eqs. (4) and (11)).
- **Section 5 (STPA error analysis and Theorem 3, `Parareal_PDE.tex`, lines 1008, 1024, 1053–1065, and 1100)**: In Eq. (43) (Section 5.2, line 1008) and Eqs. (49)–(50) (Section 5.4, lines 1053–1065), the adjoint on the right-hand side is evaluated at $t_n^p$ as $\phi^p(t_n^p)$ instead of $\phi^p(t_{n-1}^p)$ when paired with $u(t_{n-1}^p) - U_{n-1}^{p,\{k_t,K_s\}}$. In Eq. (45) (Section 5.3, line 1024), the superscript $n$ is omitted on $B_{ij}$ (standing for $B_{ij}^n$); `localSpatialAdjoint` in [`SpaceTimeError.lean`](Papers/arxiv_2111_00606/SpaceTimeError.lean) faithfully implements the literal Eq. (45) indexing. Finally, in Section 5.6 (line 1100, immediately preceding Theorem 3), the global error definition $e^{\{k_t,K_s\}} = u(T) - U^{p,\{k_t,K_s\}}(T)$ writes a free subdomain index $p$ instead of the terminal subdomain index $P_t$.

All formalized statements in [`VariationalMethods.lean`](Papers/arxiv_2111_00606/VariationalMethods.lean), [`TemporalError.lean`](Papers/arxiv_2111_00606/TemporalError.lean), and [`SpaceTimeError.lean`](Papers/arxiv_2111_00606/SpaceTimeError.lean) use the mathematically consistent indices and signs.

## Source & Attribution

- **Title**: *A posteriori error analysis for a space-time parallel discretization of parabolic partial differential equations*
- **Author(s)**: Jehanzeb Chaudhry, Donald Estep, Simon Tavener
- **Copyright**: Copyright © 2021 Jehanzeb Chaudhry, Donald Estep, Simon Tavener (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.00606 (`arXiv:2111.00606v2`, updated 2022-01-13); arXiv math.NA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory (`Papers/arxiv_2111_00606/`) contains a Lean 4 formalization of `arXiv:2111.00606v2` (`Parareal_PDE.tex`) inside `namespace Papers.arxiv_2111_00606`. All definitions, lemmas, theorems, counterexamples, and non-vacuous Sobolev PDE instantiations are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Module Map

| Module | Sections / Appendices | Main Declarations |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2111_00606/Defs.lean) | Sections 1–2.1 & Appendix B (Algorithm 1, Algorithm 3) | `ParabolicSystem`, `ParabolicSystem.qoi`, `IsWeakParabolicSolutionOn`, `IsWeakAdjointSolutionOn`, `TemporalPartition`, `SubgridPartition`, `SubdomainPropagator`, `PararealState`, `vparStep`, `vparIter`, `vparStepLiteral`, `vparIterLiteral`, `StdPararealState`, `stdParStep`, `stdParIter`, `globalFineEnd` |
| [`VariationalMethods.lean`](Papers/arxiv_2111_00606/VariationalMethods.lean) | Sections 3.1–3.3 (Lemma 1, implicit Euler / dG(0) equivalence) | `IsCGSolutionOn`, `IsDGSolutionOn`, `slabResidual`, `varResidualCG`, `varResidualDG`, `slab_error_accumulation`, `singleSubdomain_error_rep_dg`, `singleSubdomain_error_rep_cg`, `IsImplicitEulerStep`, `IsDG0RightRuleStep`, `implicitEuler_iff_dG0Step`, `implicitEulerResidualStep`, `implicitEulerResidualSub`, `implicitEuler_error_rep` |
| [`TemporalError.lean`](Papers/arxiv_2111_00606/TemporalError.lean) | Section 4 (Lemma 2, Theorem 1) | `IsCoarseAdjoint`, `IsFineAdjointSub`, `IsAuxAdjointSub`, `HasSubdomainErrorRep`, `temporalFineErr`, `temporalAuxErr`, `temporalCoarseJumpErr`, `temporalIterJumpErr`, `parareal_error_rep_without_aux` (Lemma 2), `parareal_aux_error_rep`, `parareal_error_decomp` (Theorem 1), `parareal_error_decomp_implicitEuler` |
| [`SpaceTimeError.lean`](Papers/arxiv_2111_00606/SpaceTimeError.lean) | Sections 2.2 & 5 (Algorithm 2, Theorem 2, Theorem 3) | `stepBilin`, `isCoercive_stepBilin`, `stepAnalyticalSol`, `stepGalerkinSol`, `SpatialDDSetup`, `asddLocalCorr`, `asddLocalSol`, `asddStep`, `asddIter`, `isSchwarzProjection_asdd`, `globalSpatialAdjoint`, `localSpatialAdjoint`, `ddDiscretizationErrStep`, `ddIterationErrStep`, `dd_error_decomp` (Theorem 2), `stpa_error_E1_one_step`, `stpa_computable_residual_step`, `stpa_residual_decomp_sub`, `stpaTemporalFineErr`, `stpaSpatialDiscErr`, `stpaSpatialIterErr`, `stpa_error_decomp` (Theorem 3), `stpa_error_decomp_asdd` |
| [`AppendixAndExamples.lean`](Papers/arxiv_2111_00606/AppendixAndExamples.lean) | Section 6 & Appendices B–C (Theorem 4, Theorem 5, counterexamples, Sobolev PDE witnesses) | `vpar_equiv_stdPar_zero`, `vpar_equiv_stdPar`, `stdParIter_succ_Utilde_eq_pararealIter`, `vparIter_eq_seqTraj_of_horizon`, `coarse_error_rep`, `exists_vparIterLiteral_ne_stdParIter`, `not_isCoercive_neg_laplacian_interval`, `exists_nonvacuous_sobolev_parabolic_setup`, `exists_nonvacuous_spatialDDSetup` |

## Scope Notes

- All mathematical definitions, lemmas, and theorems in Sections 1–6 and Appendices A–C of `arXiv:2111.00606v2` are formalized. Section 6 consists of numerical experiments (Figure 1 and Tables 1–15 / Appendix tables) illustrating the error estimators; its model PDE setup is analyzed in [`AppendixAndExamples.lean`](Papers/arxiv_2111_00606/AppendixAndExamples.lean) (`not_isCoercive_neg_laplacian_interval`, `exists_nonvacuous_sobolev_parabolic_setup`, `exists_nonvacuous_spatialDDSetup`), while the empirical simulation figures and tables themselves are non-theorem computational illustrations.
- Two index/sign typos in the typeset source are documented with formal counterexamples and amended statements in `## Formalization Notes`.
