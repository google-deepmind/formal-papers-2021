# Parallel-in-Time High-Order Multiderivative IMEX Solvers (`arXiv:2101.07846v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jochen Schütz, David C. Seal, and Jonas Zeifang,
*"Parallel-in-time high-order multiderivative IMEX solvers"*, `arXiv:2101.07846v1`
([https://arxiv.org/abs/2101.07846](https://arxiv.org/abs/2101.07846),
*Journal of Scientific Computing*, 2021,
DOI: [10.1007/s10915-021-01733-3](https://doi.org/10.1007/s10915-021-01733-3)).

## Scope & Verification

- **Mathematical coverage**: All definitions, algorithms, Butcher tableaus, matrix identities,
  lemmas, theorems, parallel schedules, speedup limits, analytical test-problem ODEs, nonlinear
  residual equations, and convergence proofs across Sections 1–6 of `arXiv:2101.07846v1` are
  formalized inside `namespace Papers.arxiv_2101_07846` on canonical Banach-space, matrix, ODE
  flow, and two-derivative Runge–Kutta / Hermite–Birkhoff collocation carriers. Three source
  statement discrepancies identified in `arXiv:2101.07846v1` are documented with compiling
  counterexamples and sharp repaired theorems in [Formalization Notes](#formalization-notes) and `Errata.lean`.
- **Empirical plots & floating-point timings**: Empirical ODE convergence log-log plots (Figures
  2–6), wall-clock speedup semilog plots (Figure 7), per-processor Newton iteration count plots
  (Figure 8), and 2D Arenstorf planar orbit plots (Figures 9–10) are numerical benchmark
  illustrations rather than mathematical theorems; the underlying analytical test ODEs, exact
  solutions, stiff initial-data asymptotics, adaptive iteration criteria, Newton residuals, Jacobi
  integral conservation, and parallel speedup laws are formalized in `TestProblems.lean`,
  `ModifiedAlg.lean`, and `ModifiedConvergence.lean`.

## Module Map

### Shared `PaperLib` Prerequisites

| Module | Contents |
| :--- | :--- |
| `PaperLib/NumericalAnalysis/TimeIntegration/TwoDerivativeRungeKutta/Basic.lean` | Two-derivative Runge–Kutta Butcher tableaus (`TwoDerivativeButcherTableau`), stage and quadrature order conditions (`HasStageOrder`, `HasQuadratureOrder`), global stiff accuracy (`IsGloballyStifflyAccurate`), `quadRule`, row-sum norms, Banach fixed-point stage solvability (`existsUnique_isStageSolution`, `norm_stages_sub_le`, `norm_tdrkStep_sub_le`), and explicit/Lobatto-4 order witnesses |
| `PaperLib/NumericalAnalysis/TimeIntegration/TwoDerivativeRungeKutta/HermiteBirkhoff.lean` | Constructive `2s`-order Hermite–Birkhoff collocation tableau (`TwoDerivativeButcherTableau.hermiteBirkhoff`) via doubled-node Hermite interpolation (`HermiteBirkhoff.basisValue`, `HermiteBirkhoff.basisDeriv`), stage/quadrature order `2s` and uniqueness proofs, global stiff accuracy, and explicit Banach-space Taylor-remainder quadrature bounds (`norm_integral_sub_quadOut_le`, `norm_integral_sub_quadRule_le`) |

### Paper Modules (`namespace Papers.arxiv_2101_07846`)

| Module | Source Section(s) | Main Formalized Content |
| :--- | :--- | :--- |
| `Papers/arxiv_2101_07846.lean` | All | Top-level umbrella re-exporting all 11 paper modules |
| `Papers/arxiv_2101_07846/Defs.lean` | Sec. 1–2 | `SplitODE` (`\eqref{eq:ode}`), `dPhii`, `dPhie`, `dotPhi`, `IsSmoothLipschitz` (``), global flow `SplitODE.exactSol` via `TauCeti.flowOfLipschitz`, limiting TDRK step (``), `rkQuad`, and Hermite–Birkhoff sub-interval quadrature bound `norm_integral_sub_rkQuad_hermiteBirkhoff` |
| `Papers/arxiv_2101_07846/Tableaus.lean` | Sec. 2 | Concrete tableaus `hbTableau4`, `hbTableau6`, `hbTableau8` (``, `\eqref{eq:butcher4}`–`\eqref{eq:butcher8}`), identification with `hermiteBirkhoff (equidistantUnitNodes M)`, and order/stiff-accuracy verification |
| `Papers/arxiv_2101_07846/Algorithm.lean` | Sec. 2 | Algorithm 1 (``), `hbpcPredictMap` (`\eqref{eq:predict}`), `hbpcCorrectMap` (`\eqref{eq:correct}`), `hbpcPrevIdx`, Banach fixed-point stage/trajectory solvers (`hbpcStepSol`, `hbpcTraj`, `hbpcApprox`, `existsUnique_isHBPCTrajectory`), and `kmax = 0` serial equivalence (`IsSerialHBPCStep`, `isHBPCStep_zero_iff_isSerialHBPCStep`) |
| `Papers/arxiv_2101_07846/MatrixForm.lean` | Sec. 3 | Block-matrix operators `matA`, `matAInf`, `matBE`, `matBI`, `matTildeBE`, `matTildeBI`, equivalence `isHBPCStep_iff_matrix_eq`, operator-norm bounds `norm_matA_pow_le` and `exists_norm_matA_pow_mul_matB_le` (`\eqref{eq:A}`, ``), and stabilization `matA_pow_eq_matAInf` for `j ≥ max 1 (kmax - 1)` |
| `Papers/arxiv_2101_07846/Convergence.lean` | Sec. 3.1 | Local truncation error `localError` (`\eqref{eq:zn}`, `exists_localError_block_bound`, ``), trajectory step identity (`solVec_succ_eq_of_isHBPCTrajectory`), telescoping error identity (`error_eq_sum`, `\eqref{eq:znexact}`), discrete Grönwall lemma (`gronwall_sum_bound`, ``, `\eqref{eq:recursion}`, `\eqref{eq:analytics}`), and Theorem 1 global $O(\Delta t^2)$ convergence (`exists_global_error_second_order`, `hbpcApprox_second_order`, ``) |
| `Papers/arxiv_2101_07846/HighOrder.lean` | Sec. 3.2 | Sweep-wise block error recurrence (`exists_blockError_recurrence_bounds`, ``, `\eqref{eq:epsnk}`, `\eqref{eq:epsnkmax}`), Proposition 1 high-order convergence $O(\Delta t^{\min(2 + k, 2(M + 1))})$ (`exists_highOrder_convergence`, ``), saturation at `kmax = q - 1`, specializations to `hbTableau{4,6,8}`, and nonlinear witness `sinCosSplitODE` |
| `Papers/arxiv_2101_07846/Parallel.lean` | Sec. 4 | Task DAGs `HODep`, `SerialDep`, `LODep`, paired processor map `hoProc`, causal schedule `hoSchedule` (`2n + k`) and Figure 1 1-indexed schedule `fig1_ho_schedule`, critical-path makespan lower bounds, speedup limits `tendsto_hoSpeedup` (`\eqref{eq:alg1-scaling}`) and `tendsto_loSpeedupExact` / `tendsto_loSpeedupPaper`, `LO-Parallel` (`\eqref{eq:lo-parallel}`) global $O(\Delta t^2)$ convergence (`exists_loParallel_second_order`), and second-order barrier at the final readout (`loParallel_not_third_order`, `loParallel_approx_not_third_order`) |
| `Papers/arxiv_2101_07846/TestProblems.lean` | Sec. 5.1–5.3, 6.3 | Scalar convergence test ODE (`convTestSplitODE`, `convTestPaperODE`, `\eqref{eq:ODE_conv}`) and exact solution; stiff Pareschi–Russo system (`pareschiRussoSplitODE`, `\eqref{eq:PR_problem}`) with global `C^∞` flow and slow-manifold equilibrium; Van der Pol stiff IVP (`vanDerPolSplitODE`, `\eqref{eq:Vdp}`) with `O(1)` well-prepared initial derivatives and adaptive criteria (`ShouldDoubleKmax`, `AdaptiveIterStop`); Arenstorf restricted three-body orbit (`arenstorfSplitODE`, `arenstorfPaperODE`, `arenstorfJacobi_conserved`, and Lagrange-point `L_4` non-vacuity witness `isSplitODESolution_arenstorfL4`) |
| `Papers/arxiv_2101_07846/ModifiedAlg.lean` | Sec. 6 | Algorithm 2 (``, `\eqref{eq:predictmod}`, `\eqref{eq:correctmod}`), single-array in-place Gauss–Seidel stage buffer (`gsSweepBuffer`, `isModHBPCCorrect_gsSweepBuffer`), Banach well-posedness (`modTraj`, `modApprox`), Newton residuals (`predictResidual`, `modCorrectResidual`, `NewtonConverged`), and `ModHODep` parallel schedule |
| `Papers/arxiv_2101_07846/ModifiedConvergence.lean` | Sec. 6 | Global $O(\Delta t^3)$ predictor accuracy (`exists_modHBPC_third_order`), sweep-wise high-order convergence $O(\Delta t^{\min(3 + k, 2(M + 1))})$ (`k < kmax`) and $O(\Delta t^{\min(2 + kmax, 2(M + 1))})$ (`exists_modHBPC_highOrder_convergence`), `hbTableau{4,6,8}` specializations, and `kmax = 4` 6th-order witness on `sinCosSplitODE` |
| `Papers/arxiv_2101_07846/Errata.lean` | Sec. 2–3 | Compiling counterexamples on genuine `SplitODE` and matrix carriers and sharp repaired theorems for all three items in [Formalization Notes](#formalization-notes) |

## Source & Attribution

- **Title**: *Parallel-in-time high-order multiderivative IMEX solvers*
- **Author(s)**: Jochen Schütz, David C. Seal, Jonas Zeifang
- **Copyright**: Copyright © 2021 Jochen Schütz, David C. Seal, Jonas Zeifang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.07846 (`arXiv:2101.07846v1`); DOI: https://doi.org/10.1007/s10915-021-01733-3; *Journal of Scientific Computing* (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

This file documents statement discrepancies identified in `arXiv:2101.07846v1` during formalization, recording exact source citations, counterexamples with compiling Lean disproofs in `Papers/arxiv_2101_07846/Errata.lean`, and sharp repaired statements.

---

### Erratum 1: Stage Quadrature Upper Integration Limit (`t^{n+1}` vs `t^n + c_l \Delta t`)

1. **Source location**: `arXiv:2101.07846v1`, `sec_algorithm.tex:121-126`, displayed lemma:
   $$\int_{t^n}^{t^{n+1}} \Phi(w(t))\,dt = \mathcal{I}_l\bigl(\Phi(w(t^n + c_1 \Delta t)), \ldots, \Phi(w(t^n + c_s \Delta t))\bigr) + \mathcal{O}(\Delta t^{q+1}).$$
2. **Counterexample & explanation**: As written, the upper integration limit is the full step endpoint $t^{n+1} = t^n + \Delta t$ for every stage $l$, whereas $\mathcal{I}_l$ uses row $l$ of $B^{(1)}, B^{(2)}$ and approximates the sub-interval integral up to $t^n + c_l \Delta t$. For `hbTableau6` ($s = 3$, $q = 6$, $c = (0, 1/2, 1)$) on the constant-flux ODE $w'(t) = 1$ ($\Phi \equiv 1$, $\dot\Phi \equiv 0$, $w(0) = 0$) over $[0, \Delta t]$ with $\Delta t = 1/N$:
   - $\int_0^{\Delta t} 1\,dt = \Delta t$, whereas
   - at stage $l = 1$ ($c_1 = 1/2$), $\mathcal{I}_1(1, 1, 1) = \Delta t\,(101/480 + 8/30 + 55/2400) = \Delta t / 2$, leaving error $|\Delta t - \Delta t/2| = \Delta t/2 \neq \mathcal{O}(\Delta t^7)$;
   - at stage $l = 0$ ($c_0 = 0$), $\mathcal{I}_0(1, 1, 1) = 0$, leaving error $\Delta t \neq \mathcal{O}(\Delta t^7)$.
3. **Compiling Lean disproof (`Papers/arxiv_2101_07846/Errata.lean`)**:
   - `Papers.arxiv_2101_07846.rkQuad_hbTableau6_const_one_zero`, `Papers.arxiv_2101_07846.rkQuad_hbTableau6_const_one_one`, `Papers.arxiv_2101_07846.const_flux_integral_and_rkQuad_hbTableau6`
   - `Papers.arxiv_2101_07846.erratum_quadrature_upper_limit_disproof` (stage `l = 1`) and `Papers.arxiv_2101_07846.erratum_quadrature_upper_limit_disproof_zero` (stage `l = 0`).
4. **Sharp repaired theorem**: Replace the upper integral limit $t^{n+1}$ with $t^n + c_l \Delta t$ (assuming equidistant Hermite–Birkhoff nodes $c_j \in [0, 1]$ and $C^{2s}$ regularity of $\Phi \circ w$):
   - General theorem in `Papers/arxiv_2101_07846/Defs.lean`: `Papers.arxiv_2101_07846.norm_integral_sub_rkQuad_hermiteBirkhoff` (backed by `NumericalAnalysis.TwoDerivativeButcherTableau.norm_integral_sub_quadRule_hermiteBirkhoff_le` in `PaperLib/NumericalAnalysis/TimeIntegration/TwoDerivativeRungeKutta/HermiteBirkhoff.lean`).
   - Specialized repair in `Papers/arxiv_2101_07846/Errata.lean`: `Papers.arxiv_2101_07846.repaired_quadrature_hbTableau6` and `Papers.arxiv_2101_07846.repaired_quadrature_const_one_eq_zero`.

---

### Erratum 2: Indexing and Dimension Mismatches (`\mathcal{I}_l` Arity & Block-Row Footnote Bounds)

1. **Source locations** (`arXiv:2101.07846v1`):
   - `sec_algorithm.tex:175` (`\eqref{eq:correct}`), `sec_parallel.tex:56` (`\eqref{eq:lo-parallel}`), and `sec_results_modifications.tex:45` (`\eqref{eq:correctmod}`): call $\mathcal{I}_l$ with $s + 1$ zero-indexed arguments ($0, \ldots, s$) despite defining $\mathcal{I}_l$ as an $s$-argument operator $\mathcal{I}_l(\phi^1, \ldots, \phi^s)$ (`sec_algorithm.tex:116`).
   - `sec_convergence_analysis.tex:321` footnote: defines matrices of dimension $s \cdot (k_{\max}+1) \times s \cdot (k_{\max}+1)$ and states block-row $k$ occupies 1-indexed rows $k(s+1)+1$ to $(k+1)(s+1)$.
2. **Counterexample & explanation**:
   - Passing $s+1$ entries to an $s$-argument operator has incompatible arity ($s+1 \neq s$ and `Fin (s+1) ≃ Fin s` is empty).
   - For $s = 2$, $k_{\max} = 1$, $k = 1 \le k_{\max}$, the matrix dimension is $s \cdot (k_{\max}+1) = 4$, whereas the footnote's upper row index $(k+1)(s+1) = 6 > 4$ exceeds the matrix dimension.
3. **Compiling Lean disproof (`Papers/arxiv_2101_07846/Errata.lean`)**:
   - `Papers.arxiv_2101_07846.erratum_block_row_index_exceeds_dim` and `Papers.arxiv_2101_07846.erratum_block_row_footnote_disproof`
   - `Papers.arxiv_2101_07846.erratum_rkQuad_arity_mismatch`.
4. **Sharp repaired theorem**: Use consistent $s = M + 1$ indexing `Fin (M + 1)` on `Papers.arxiv_2101_07846.rkQuad` and block-row indices $k s + 1$ to $(k + 1) s$:
   - `Papers.arxiv_2101_07846.repaired_block_row_upper_le`, `Papers.arxiv_2101_07846.repaired_block_row_range`, and `Papers.arxiv_2101_07846.repaired_rkQuad_stage_arity` in `Papers/arxiv_2101_07846/Errata.lean` (matching `Papers.arxiv_2101_07846.rkQuad` in `Papers/arxiv_2101_07846/Defs.lean`).

---

### Erratum 3: Matrix Power Stabilization Threshold (`j \ge k_{\max} - 1` vs `j \ge \max(1, k_{\max} - 1)`)

1. **Source location**: `arXiv:2101.07846v1`, `sec_convergence_analysis.tex:273`:
   > "More formally, we have $A^j = A^\infty$ for all $j \ge k_{\max} - 1$."
2. **Counterexample & explanation**: At $k_{\max} = 1$ (one correction step, $M \ge 1$, i.e., $s \ge 2$ stages covering `hbTableau4`, `hbTableau6`, and `hbTableau8`), $j = 0$ satisfies $j \ge k_{\max} - 1 = 0$, yet $A^0 = I \neq A^\infty$: at entry `((0, 0), (0, 0))`, $I_{(0,0),(0,0)} = 1$ whereas $A^\infty_{(0,0),(0,0)} = 0$ since stage index $0 \neq \mathrm{last}(M)$ for $M \ge 1$.
3. **Compiling Lean disproof (`Papers/arxiv_2101_07846/Errata.lean`)**:
   - `Papers.arxiv_2101_07846.erratum_matA_pow_zero_ne_matAInf`, `Papers.arxiv_2101_07846.erratum_matA_pow_eq_matAInf_disproof`, and `Papers.arxiv_2101_07846.erratum_matA_pow_zero_ne_matAInf_tableaus`.
4. **Sharp repaired theorem**: Require $j \ge \max(1, k_{\max} - 1)$, which is both sufficient and necessary for every $M \ge 1$:
   - Sufficient direction in `Papers/arxiv_2101_07846/MatrixForm.lean`: `Papers.arxiv_2101_07846.matA_pow_eq_matAInf`.
   - Sharp equivalence in `Papers/arxiv_2101_07846/Errata.lean`: `Papers.arxiv_2101_07846.matA_pow_eq_matAInf_iff` (`matA kmax M ^ j = matAInf kmax M ↔ max 1 (kmax - 1) ≤ j` for `1 ≤ M`).
