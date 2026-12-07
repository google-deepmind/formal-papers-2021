# IFOSMONDI Co-simulation Algorithm with Jacobian-Free Methods in PETSc

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Yohan Eguillon, Bruno Lacabanne, and
Damien Tromeur-Dervout, *IFOSMONDI Co-simulation Algorithm with Jacobian-Free Methods in PETSc*
(`arXiv:2101.04485v1`).

## Source & Attribution

- **Title**: IFOSMONDI Co-simulation Algorithm with Jacobian-Free Methods in PETSc
- **Authors**: Yohan Eguillon, Bruno Lacabanne, Damien Tromeur-Dervout
- **Source**: [https://arxiv.org/abs/2101.04485](https://arxiv.org/abs/2101.04485) (`arXiv:2101.04485v1`,
  `EguillonLacabanneTromeurDervout_IFOSMONDI_JFM.tex`)
- **Dedication / Copyright**: Dedicated to the public domain by the authors under Creative Commons
  Zero v1.0 Universal (`CC0 1.0`).
- **Source Paper License**: Creative Commons Zero v1.0 Universal (`CC0 1.0`),
  [https://creativecommons.org/publicdomain/zero/1.0/](https://creativecommons.org/publicdomain/zero/1.0/)
  (legal code:
  [https://creativecommons.org/publicdomain/zero/1.0/legalcode](https://creativecommons.org/publicdomain/zero/1.0/legalcode)).
- **Disclaimer of Warranties**: Pursuant to Section 4(b) of the CC0 1.0 legal code
  ([https://creativecommons.org/publicdomain/zero/1.0/legalcode](https://creativecommons.org/publicdomain/zero/1.0/legalcode)),
  the source work is offered "as-is" with no representations or warranties of any kind.
- **Modifications / Adaptation Notice**: These Lean 4 formalization modules and `README.md`
  are an AI-generated adaptation translating and formalizing the mathematical definitions,
  constructions, and theorems of `arXiv:2101.04485v1` in Lean 4. No endorsement by or affiliation
  with the original authors is implied.

## Scope

This package formalizes all mathematical definitions, constructions, and analytical results of
`arXiv:2101.04485v1`:

- **Section 2 (Formalism and notations)**: Explicit ODE systems, global input/output
  concatenation, extractor matrices $E_k^u$, rearrangement operator $R^{\underline{y}}$,
  macro-step time-domain partitions, ideal and extended step functions $S_k$ and
  $\hat{\hat{S}}_k$, connection matrix $\Phi$, dispatching, and coupling condition.
- **Section 3 (IFOSMONDI-JFM method)**: Degree-$0$, degree-$2$, and cubic Hermite (degree-$3$)
  input interpolation polynomials; piecewise $C^1$ interface gluing; worker checkpoint/rollback
  semantics across Moving-on, Step-replay, and First-step calls; JFM callback $\gamma_\tau$ and
  fixed-point callback $\Psi_\tau$; Euclidean and componentwise convergence criteria; and adaptive
  macro-step size control.
- **Section 4.1 (Parallel $\gamma_\tau$ semantics)**: Subsystem-local extraction and parallel
  block evaluation structure of $\zeta_k$ inside `Papers.arxiv_2101_04485.jfmCallback` and
  `Papers.arxiv_2101_04485.fixedPointCallback`. (Sections 4.2–4.3 present illustrative
  C/MPI/PETSc `SNES` software snippets, and Appendix A tabulates PETSc command-line solver
  options.)
- **Section 5 (Mass-spring-damper benchmark)**: Smooth external bump force $f_L$ on $[0, 10]$,
  coupled and monolithic linear ODE well-posedness, algebraic-loop solvability, block-triangular
  instantaneous ($\delta t \to 0$) fixed-point Jacobian $J_{\Psi_\tau}$, exact eigenvalues and
  spectral radius $\varrho(J_{\Psi_\tau}) = \sqrt{D_{SD} / D_D}$, fixed-point convergence/divergence
  threshold at $D_D = D_{SD}$, analytical spectral radii for $D_D \in \{4, 1, 0.64, 0.01\}$
  referenced in Section 5.3 alongside the empirical Simcenter Amesim / PETSc plots, direct
  instantiation of `Papers.arxiv_2101_04485.ExplicitSystem`,
  `Papers.arxiv_2101_04485.ExplicitSystem.IsExtendedStep`,
  `Papers.arxiv_2101_04485.zetaEval`, and `Papers.arxiv_2101_04485.jfmCallback`, plus exact
  finite-step $(S_2)$ Hermite integral sensitivities and their $h \to 0$ limit.

## Module Overview & Source Correspondence

| Module | Source sections / equations | Main formalizations |
| :--- | :--- | :--- |
| [`Basic.lean`](Papers/arxiv_2101_04485/Basic.lean) | Sec. 2.2–2.4, 2.7, 5.2 (Eqs. (1)–(8), (14)–(17), (32)) | `Papers.arxiv_2101_04485.ExplicitSystem`, `Papers.arxiv_2101_04485.extractorMatrix`, `Papers.arxiv_2101_04485.rearrangementMatrix`, `Papers.arxiv_2101_04485.isUnit_rearrangementMatrix`, `Papers.arxiv_2101_04485.MacroStep`, `Papers.arxiv_2101_04485.TimePartition`, `Papers.arxiv_2101_04485.IsConnectionMatrix`, `Papers.arxiv_2101_04485.dispatch`, `Papers.arxiv_2101_04485.CouplingCondition`, `Papers.arxiv_2101_04485.testCasePhi` |
| [`Hermite.lean`](Papers/arxiv_2101_04485/Hermite.lean) | Sec. 3.1, 3.1.1–3.1.3 (Eqs. (18), (20), (22)) | `Papers.arxiv_2101_04485.movingOnPoly`, `Papers.arxiv_2101_04485.cubicHermitePoly`, `Papers.arxiv_2101_04485.firstStepInitPoly`, `Papers.arxiv_2101_04485.firstStepReplayPoly`, `Papers.arxiv_2101_04485.contDiff_one_piecewise_of_match`, `Papers.arxiv_2101_04485.contDiff_one_glue_cubicHermite_movingOn`, `Papers.arxiv_2101_04485.contDiff_one_glue_cubicHermite_cubicHermite` |
| [`Callback.lean`](Papers/arxiv_2101_04485/Callback.lean) | Sec. 2.5–2.6, 3.1–3.3, 4.1 (Eqs. (11)–(13), (18)–(26)) | `Papers.arxiv_2101_04485.ExplicitSystem.IsIdealStep`, `Papers.arxiv_2101_04485.ExplicitSystem.IsExtendedStep`, `Papers.arxiv_2101_04485.WorkerState`, `Papers.arxiv_2101_04485.classifyCall`, `Papers.arxiv_2101_04485.zetaEval`, `Papers.arxiv_2101_04485.zetaEval_replay_indep`, `Papers.arxiv_2101_04485.fixedPointCallback`, `Papers.arxiv_2101_04485.jfmCallback`, `Papers.arxiv_2101_04485.jfmCallback_eq_zero_iff_couplingCondition` |
| [`StepSize.lean`](Papers/arxiv_2101_04485/StepSize.lean) | Sec. 3.4 (Eqs. (27)–(28)) | `Papers.arxiv_2101_04485.ConvergenceCriterion`, `Papers.arxiv_2101_04485.ComponentwiseConvergenceCriterion`, `Papers.arxiv_2101_04485.convergenceCriterion_iff_sqrt`, `Papers.arxiv_2101_04485.convergenceCriterion_of_componentwise`, `Papers.arxiv_2101_04485.nextStepLiteral`, `Papers.arxiv_2101_04485.nextStep`, `Papers.arxiv_2101_04485.adaptiveTrajectory`, `Papers.arxiv_2101_04485.adaptiveTrajectory_invariants` |
| [`TestCase.lean`](Papers/arxiv_2101_04485/TestCase.lean) | Sec. 5.1–5.2 (Table 1, Eqs. (29)–(35)) | `Papers.arxiv_2101_04485.predefinedForce`, `Papers.arxiv_2101_04485.TestCaseParams`, `Papers.arxiv_2101_04485.existsUnique_monolithic_solution`, `Papers.arxiv_2101_04485.fixedPointJacobian`, `Papers.arxiv_2101_04485.spectrum_fixedPointJacobian`, `Papers.arxiv_2101_04485.spectralRadius_fixedPointJacobian`, `Papers.arxiv_2101_04485.forall_tendsto_fixedPoint_iterate_iff` |
| [`BenchmarkBridge.lean`](Papers/arxiv_2101_04485/BenchmarkBridge.lean) | Sec. 5.1–5.3 (Eqs. (30)–(33)) | `Papers.arxiv_2101_04485.spectralRadius_defaultParams_four`, `Papers.arxiv_2101_04485.spectralRadius_defaultParams_one`, `Papers.arxiv_2101_04485.spectralRadius_defaultParams_noncontractant`, `Papers.arxiv_2101_04485.spectralRadius_defaultParams_extreme`, `Papers.arxiv_2101_04485.sys1ExtendedStep`, `Papers.arxiv_2101_04485.sys2ExtendedStep`, `Papers.arxiv_2101_04485.isExtendedStep_sys1`, `Papers.arxiv_2101_04485.isExtendedStep_sys2`, `Papers.arxiv_2101_04485.jfmCallback_testCaseInstantZeta_eq_zero_iff`, `Papers.arxiv_2101_04485.hasFDerivAt_testCaseFixedPoint_outCoords` |
| [`FiniteStep.lean`](Papers/arxiv_2101_04485/FiniteStep.lean) | Sec. 5.2 (Eqs. (30)–(33)) | `Papers.arxiv_2101_04485.testCaseStepZeta`, `Papers.arxiv_2101_04485.testCaseStepZeta_replay_eq_instant`, `Papers.arxiv_2101_04485.jfmCallback_testCaseStepZeta_eq_zero_iff`, `Papers.arxiv_2101_04485.sys2ExtendedStep_cubicHermiteVec_out_one`, `Papers.arxiv_2101_04485.fixedPointCallback_testCaseStepZeta_xC_eq`, `Papers.arxiv_2101_04485.hasFDerivAt_testCaseStepZeta_xC`, `Papers.arxiv_2101_04485.erratum_finiteStep_jacobian_ne_fixedPointJacobian`, `Papers.arxiv_2101_04485.tendsto_finiteStep_xC_sensitivities_zero` |

## Formalization Notes

Three minor statement discrepancies were noted in the compiled LaTeX source
`EguillonLacabanneTromeurDervout_IFOSMONDI_JFM.tex` (`arXiv:2101.04485v1`); each is paired with
a compiling Lean counterexample under standard Lean axioms and the repaired or asymptotic
formulation proved across the downstream modules:

1. **Dimension of the rearrangement matrix $R^{\underline{y}}$**
   (Section 2.3, `EguillonLacabanneTromeurDervout_IFOSMONDI_JFM.tex:186`, `arXiv:2101.04485v1`):
   Line 186 states $R^{\underline{y}} \in M_{n_{\mathrm{out,tot}}, n_{\mathrm{out,tot}}}(\{0, 1\})$,
   whereas the block definition Eq. (4) (lines 189–200) and the identity Eq. (5) (lines 205–250)
   construct $R^{\underline{y}}$ as a $2 n_{\mathrm{sys}} \times 2 n_{\mathrm{sys}}$ block matrix
   of total size $2 n_{\mathrm{out,tot}} \times 2 n_{\mathrm{out,tot}}$ acting on interleaved output
   and output-derivative vectors.
   `Papers.arxiv_2101_04485.erratum_rearrangement_dim_ne_totalDim` witnesses
   `totalDim dims + totalDim dims ≠ totalDim dims` whenever `0 < totalDim dims`, and
   `Papers.arxiv_2101_04485.rearrangementMatrix` uses the block size
   `(totalDim dims + totalDim dims) × (totalDim dims + totalDim dims)` with all algebraic
   identities proved (`Papers.arxiv_2101_04485.rearrangementMatrix_mulVec_interleaveVec`,
   `Papers.arxiv_2101_04485.rearrangementMatrix_mul_transpose`,
   `Papers.arxiv_2101_04485.rearrangementMatrix_transpose_mul`,
   `Papers.arxiv_2101_04485.isUnit_rearrangementMatrix`).
2. **`max` vs. `min` in the converged branch of the step-size update**
   (Section 3.4, Eq. (28),
   `EguillonLacabanneTromeurDervout_IFOSMONDI_JFM.tex:761`, `arXiv:2101.04485v1`):
   Line 761 displays $\max\{\delta t_{\mathrm{ref}}, 1.3\,(\sup(\tau_{\mathrm{old}}) -
   \inf(\tau_{\mathrm{old}}))\}$ in the converged branch, whereas the prose specification
   (lines 710 and 752) states that $\delta t_{\mathrm{ref}}$ is the maximum step size and that a
   converged step increases its size by $30\%$ without exceeding $\delta t_{\mathrm{ref}}$.
   `Papers.arxiv_2101_04485.erratum_nextStepLiteral_exceeds_dtRef`,
   `Papers.arxiv_2101_04485.erratum_nextStepLiteral_paper_witness` (at $t^{\mathrm{init}} = 0$,
   $t^{\mathrm{end}} = 10$, $\delta t_{\mathrm{ref}} = 10^{-2}$), and
   `Papers.arxiv_2101_04485.erratum_nextStepLiteral_halved_jumps_to_dtRef` show that the literal
   `max` expression (`Papers.arxiv_2101_04485.nextStepLiteral`) exceeds $\delta t_{\mathrm{ref}}$
   from a full-size step and jumps immediately to $\delta t_{\mathrm{ref}}$ from a halved step.
   `Papers.arxiv_2101_04485.nextStep` uses `min`, satisfying all step-size bounds and trajectory
   invariants (`Papers.arxiv_2101_04485.nextStep_converged_size_le_dtRef`,
   `Papers.arxiv_2101_04485.nextStep_converged_size_eq_growth`,
   `Papers.arxiv_2101_04485.nextStep_preserves_invariants`,
   `Papers.arxiv_2101_04485.adaptiveTrajectory_invariants`).
3. **Finite-step vs. instantaneous Jacobian of the fixed-point callback $\Psi_\tau$**
   (Section 5.2, Eq. (33),
   `EguillonLacabanneTromeurDervout_IFOSMONDI_JFM.tex:1074-1097`, `arXiv:2101.04485v1`,
   together with the spectral deductions Eqs. (34)–(35) at lines 1101–1116 when applied to
   finite-step $\Psi_\tau$):
   The displayed $6 \times 6$ matrix $J_{\Psi_\tau}$
   (`Papers.arxiv_2101_04485.fixedPointJacobian`) is the exact Fréchet derivative of the
   instantaneous ($\delta t \to 0$, frozen-state) feedthrough map
   `Papers.arxiv_2101_04485.testCaseInstantZeta`
   (`Papers.arxiv_2101_04485.hasFDerivAt_testCaseFixedPoint_outCoords`). For the finite-step
   operator $\Psi_\tau$ (`Papers.arxiv_2101_04485.testCaseStepZeta`, backed by `zetaEval`,
   `sys1ExtendedStep`, and `sys2ExtendedStep`, with zero-set characterization
   `Papers.arxiv_2101_04485.jfmCallback_testCaseStepZeta_eq_zero_iff`) on any replay macro-step
   $\tau$ of length $h = t_{\mathrm{stop}} - t_{\mathrm{start}} > 0$, integrating
   $\dot{x}_D = f_C / D_D$ in $(S_2)$ along the cubic Hermite input produces nonzero sensitivities
   $\partial x_C / \partial f_C = h / (2 D_D)$ and
   $\partial x_C / \partial \dot{f}_C = -h^2 / (12 D_D)$, proved in
   `Papers.arxiv_2101_04485.sys2ExtendedStep_cubicHermiteVec_out_one`,
   `Papers.arxiv_2101_04485.fixedPointCallback_testCaseStepZeta_xC_eq`,
   `Papers.arxiv_2101_04485.hasFDerivAt_testCaseStepZeta_xC`,
   `Papers.arxiv_2101_04485.erratum_finiteStep_xC_sensitivity_ne`,
   `Papers.arxiv_2101_04485.erratum_finiteStep_jacobian_ne_fixedPointJacobian`, and
   `Papers.arxiv_2101_04485.erratum_finiteStep_defaultParams_witness` (giving $1/4$ and $-1/48$
   at `defaultParams 1` on $\tau = [1/2, 1]$), which vanish as $h \to 0$
   (`Papers.arxiv_2101_04485.tendsto_finiteStep_xC_sensitivities_zero`).

## Verification

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system 'Papers.arxiv_2101_04485'
```
