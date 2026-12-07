# Optimal Design of Membrane Cascades for Gaseous and Liquid Mixtures via MINLP

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the
mathematical models, crossflow permeator differential-algebraic theory, monotonicity and concavity
results, mixed-integer nonlinear programming (MINLP) superstructure formulations, valid linear cuts,
McCormick compressor linearizations, and case-study separation topologies from `arXiv:2102.05226v1`.

## Source & Attribution

- **Title**: *Optimal Design of Membrane Cascades for Gaseous and Liquid Mixtures via MINLP*
- **Author(s)**: Jose Adrian Chavez Velasco, Radhakrishna Tumbalam Gooty, Mohit Tawarmalani, Rakesh Agrawal
- **Copyright**: Copyright © 2021 Jose Adrian Chavez Velasco, Radhakrishna Tumbalam Gooty, Mohit Tawarmalani, Rakesh Agrawal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2102.05226 (`arXiv:2102.05226`, formalized from `arXiv:2102.05226v1`); arXiv math.OC (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Canonical Carriers

- **Namespace**: Every declaration in `Papers/arxiv_2102_05226/` is isolated inside
  `namespace Papers.arxiv_2102_05226`.
- **Canonical carriers**:
  - `Optimization.IsBinary` (`PaperLib.Optimization.BigM.IntervalIndicator`) for $\{0, 1\}$
    arc-routing, stage-bypass, and compressor indicators.
  - `Optimization.mccormickUnder`, `Optimization.mccormickOver`,
    `Optimization.IsMcCormickProduct` (`PaperLib.Optimization.Convex.McCormickEnvelope`), and
    `Optimization.InBilinearMcCormick` (`PaperLib.Optimization.McCormick.Envelope`) for
    unit-square and general-box McCormick bilinear relaxations.
  - `ConcaveOn`, `StrictConcaveOn`, `ConvexOn` (`Mathlib.Analysis.Convex.Function`) for the
    composition-gap map $z(y) = k (S - 1)^2 y (1 - y) / (S - (S - 1) y)$ (`fluxGap`) and McCormick
    under-/over-estimators.
  - `IsLeast`, `IsGreatest`, `IsMaxOn` (`Order.Bounds`) for tight hyperrectangle interval bounds on
    $[y^{\mathrm{L}}, y^{\mathrm{U}}]$.
  - `HasDerivAt`, `deriv`, `IntervalIntegrable`, `intervalIntegral` (`Mathlib.Analysis.Calculus`,
    `Mathlib.MeasureTheory.Integral.IntervalIntegral`) for the crossflow permeator DAE, inverse
    equilibrium derivatives, and separation-of-variables integration.
  - `Fin N` (`0`-based indexing for stages $1, \dots, N$) for $N$-stage cascade superstructures.
- **Formalized mathematical coverage**: Every mathematical equation, equivalence theorem,
  calculus and concavity result (Properties P1–P5), unified gas/liquid power objective, MINLP `(W)`
  mass-balance and big-$M$ routing formulation, hyperrectangle bound, valid linear cut family,
  McCormick bilinear envelope, compressor-count linearization, stage-bypass splitter formulation,
  and case-study mass balance and optimal cascade topology across §§2–5 and Appendices A.1–A.3 is
  formalized (with empirical experimental curves in §3.1 and numerical GAMS/BARON/CONOPT solver
  tables in §§4.6–4.7 and §5 noted as computational benchmarks).

## Section-to-Module Mapping

| Paper Section (`arXiv:2102.05226v1`) | Mathematical Content | Lean Module(s) |
| :--- | :--- | :--- |
| §2, §3, §4.2, §4.4, §4.5 | Core crossflow maps, $N$-stage cascade structures (`CascadeFlows`, `CascadeCompositions`, `CascadeRouting`, `CascadeBounds`), `IsCrossflowSolution`, `IsAnalyticalPermeator`, `IsSuperstructureBalance`, `IsSingleArcRouting`, `IsBoxBounded`, `IsCascadeFeasible`, Property P5 (`IsStageMonotone`), `MeetsLinearCuts` | `Papers/arxiv_2102_05226/Defs.lean` |
| §3, §4.4 | Partial-fraction decomposition, strict concavity of `fluxGapFactor`, concavity of `fluxGap`, unique interior maximizer `fluxGapMaxArg`, and exact `IsLeast`/`IsGreatest` bounds `zLowerBound` and `zUpperBound` on $[y^{\mathrm{L}}, y^{\mathrm{U}}]$ | `Papers/arxiv_2102_05226/ConcavityBounds.lean` |
| §3, §3.2, §4.7, App. A.1 | Gas and liquid solution-diffusion local flux unification (`unifiedFluxA`, `unifiedFluxB`), driving parameter $k(u)$ sign, derivative, and strict monotonicity, minimum-selectivity criterion `MeetsMinSelectivity` (including supremum characterization and gas/xylene specializations) | `Papers/arxiv_2102_05226/LocalFlux.lean` |
| §3.2, §3.3, App. A.3 | Inverse local permeate-retentate equilibrium `permeateOfRetentate`, local permeate enrichment $x < y$, strict monotonicity in $x$ and $k$, explicit derivative $\partial y/\partial x$ (Property P3) and $\partial y/\partial u$ (with gas $\partial y/\partial r$ and liquid $\partial y/\partial \Delta P$ specializations) | `Papers/arxiv_2102_05226/PermeatorEquilibrium.lean` |
| §3, §3.3, App. A.2 | Differential component-balance product rule `d(fx) = y df ↔ dx/df = (y - x)/f`, logarithmic disaggregation of the integrated permeator equation, overall stage convex-combination balance (Property P2), and strict monotonicity and inverse differentiability of `crossflowStatePotential` | `Papers/arxiv_2102_05226/PermeatorPotential.lean` |
| §3, §3.3, App. A.2 | Forward and converse equivalence (`isAnalyticalPermeator_iff_exists_isCrossflowSolution`) between the crossflow DAE (`IsCrossflowSolution`) and closed-form analytical equations (`IsAnalyticalPermeator`), existence and uniqueness of DAE trajectories and exit states, and spatial/overall enrichment bounds (Properties P1, P2, P4) | `Papers/arxiv_2102_05226/PermeatorDAE.lean` |
| §4.1, §4.3, §4.7 | Ideal molar volume bounds, gas compression power `gasPower`, liquid pump/turbocharger power `liquidPowerRaw` and turbocharger flow elimination `liquidPowerRaw_eq_liquidPower`, unified linear power objective `unifiedPower`, and unique overall cascade mass balance `existsUnique_overallBalance` (plus Case 8 and Case 12 checks) | `Papers/arxiv_2102_05226/Objective.lean` |
| §5.1.2 | McCormick bilinear relaxation (`mccormickLower`, `mccormickUpper`, `IsMcCormickBilinear`), convexity/concavity, interval sandwich tightness, binary exactness (`isMcCormickBilinear_iff_eq_mul_of_isBinary`), and continuous midpoint gap $1/2$ | `Papers/arxiv_2102_05226/McCormickEnvelope.lean` |
| §5.1.2, §5.2 | Bilinear vs. linearized intermediate compressor count (`bilinearCompressorCount`, `linearCompressorCount`, `linearCompressorCount_eq_bilinear`, `exists_linearCompressorCount_le_iff`), mixer-indicator `max` identity and $[0, N-1]$ bounds, Equation (W31) $j = 1$ index discrepancy analysis, stage-bypass permeate splitters (`IsBypassPermeateSplit`), and Case 8 / Case 12 optimal cascade topologies | `Papers/arxiv_2102_05226/CompressorCuts.lean` |
| §4.2, §4.4, §4.7 | Implied component-B stage and mixer mass balances, implied retentate and permeate splitter component-A balances, non-redundancy of splitter component balances under McCormick continuous relaxation (`splitter_cmb_not_implied_in_relaxation`), global cascade conservation, and single-arc routing properties | `Papers/arxiv_2102_05226/SuperstructureBalance.lean` |
| §4.2, §4.4, §4.5 | Product-mixer composition sandwiches, direct derivation of all six valid linear cut families (`IsCascadeFeasible.meetsLinearCuts`, `IsCascadeFeasible.meetsLinearCuts_of_meetsMinSelectivity`) from `IsCascadeFeasible` and Property P5 (`IsStageMonotone`), canonical hyperrectangle bounds `standardCascadeBounds` (`isBoxBounded_standardCascadeBounds`), and a genuine two-stage active crossflow cascade witness `twoStage_cascadeFeasible_witness` | `Papers/arxiv_2102_05226/SuperstructureMINLP.lean` |

## Principal Formalized Results

1. **Crossflow DAE and Analytical Solution Equivalence (`PermeatorDAE.lean`)**:
   - `IsCrossflowSolution.isAnalyticalPermeator` and
     `isAnalyticalPermeator_iff_exists_isCrossflowSolution` establish that a stage cut $\theta \in
     (0, 1)$ and boundary compositions $(x^{\mathrm{in}}, x^{\mathrm{out}}, y^{\mathrm{in}},
     y^{\mathrm{out}})$ satisfy the integrated algebraic crossflow permeator equations if and only
     if they arise from a continuously differentiable solution $(x(f), y(f))$ of the crossflow
     differential-algebraic system on $[f^{\mathrm{out}}, f^{\mathrm{in}}]$.
   - `existsUnique_isCrossflowSolution_on_Icc` and `existsUnique_analyticalPermeator_exit` prove
     existence and uniqueness of both the spatial trajectory and the exit state.
2. **Concavity and Exact Hyperrectangle Composition-Gap Bounds (`ConcavityBounds.lean`)**:
   - `strictConcaveOn_fluxGapFactor` and `concaveOn_fluxGap` prove concavity of the auxiliary
     composition-gap function $z(y) = k (S - 1)^2 y (1 - y) / (S - (S - 1) y)$ on $[0, 1]$.
   - `isLeast_fluxGap_zLowerBound` and `isGreatest_fluxGap_zUpperBound` prove that `zLowerBound`
     ($\min(z(y^{\mathrm{L}}), z(y^{\mathrm{U}}))$) and the three-branch piecewise formula
     `zUpperBound` (attained at the closed-form interior maximizer `fluxGapMaxArg` when inside
     $[y^{\mathrm{L}}, y^{\mathrm{U}}]$) are the exact minimum and maximum of $z$ on
     $[y^{\mathrm{L}}, y^{\mathrm{U}}]$.
3. **Permeator Enrichment and Monotonicity Properties P1–P5 (`PermeatorEquilibrium.lean`, `PermeatorPotential.lean`, `PermeatorDAE.lean`, `Defs.lean`)**:
   - **P1**: `IsCrossflowSolution.retentate_monotone`, `IsCrossflowSolution.xOut_le_xIn`,
     `IsAnalyticalPermeator.xOut_le_xIn`, and `IsAnalyticalPermeator.xOut_lt_xIn`.
   - **P2**: `permeate_ge_feed_of_retentate_le` and `IsAnalyticalPermeator.xIn_le_yPer`.
   - **P3**: `hasDerivAt_permeateOfRetentate_x` and `deriv_permeateOfRetentate_x_pos` (together with
     local permeate enrichment `lt_permeateOfRetentate` and driving derivatives
     `hasDerivAt_permeateOfRetentate_u`, `deriv_permeateOfRetentate_gas_r_pos`, and
     `deriv_permeateOfRetentate_liquid_dp_pos`).
   - **P4**: `IsCrossflowSolution.permeate_monotone`, `IsCrossflowSolution.yOut_le_yIn`,
     `IsCrossflowSolution.yPer_mem_Icc`, `IsAnalyticalPermeator.yOut_le_yIn`,
     `IsAnalyticalPermeator.yOut_lt_yIn`, and `IsAnalyticalPermeator.yPer_mem_Icc`.
   - **P5**: Stagewise cascade monotonicity `IsStageMonotone` across stages $j \ge 2$, used in
     deriving `standardCascadeBounds` and `MeetsLinearCuts` and inhabited by
     `twoStage_cascadeFeasible_witness`.
4. **MINLP `(W)` Valid Cuts, Bounds, and Relaxation Structure (`SuperstructureBalance.lean`, `SuperstructureMINLP.lean`)**:
   - `IsCascadeFeasible.meetsLinearCuts` derives all six valid linear cut families in §4.5 directly
     from `IsCascadeFeasible` and stage-ordering Property P5 (`IsStageMonotone`).
   - `isBoxBounded_standardCascadeBounds` proves soundness of the hyperrectangle bounds in §4.4, and
     `standardCascadeBounds_zLo_pos` proves strict positivity of $z_j^{\mathrm{L}}$ (preventing
     division-by-zero singularities in $\ln z_j$).
   - `splitter_cmb_not_implied_in_relaxation` proves that omitting redundant splitter component
     balances strictly enlarges the McCormick continuous relaxation while preserving exactness on
     feasible nonlinear points.
   - `twoStage_cascadeFeasible_witness` constructs a concrete two-stage active crossflow gas
     separation cascade ($S = 2$, $r = 2$, $k = 1/2$, $\theta_1 = \theta_2 = 1/2$) simultaneously
     satisfying `IsCascadeFeasible`, `IsOverallBalance`, `MeetsMinSelectivity`, `IsStageMonotone`,
     `MeetsLinearCuts`, and `IsBypassPermeateSplit`.
5. **McCormick Compressor Linearization and Stage-Bypass Splitters (`McCormickEnvelope.lean`, `CompressorCuts.lean`)**:
   - `linearCompressorCount_eq_bilinear` and `exists_linearCompressorCount_le_iff` prove exactness
     of the McCormick compressor-count linearization on binary recycle indicators.
   - `bilinearCompressorCount_eq_sum_mixer_max` rewrites the bilinear count as
     $\sum_{m=1}^{N-1} \max(\omega_{m+1}^{\mathrm{recy},1}, \omega_{m+2}^{\mathrm{recy},2}) \in
     [0, N - 1]$.

## Formalization Notes

- **Active-stage guard for permeate composition bounds (Section 3.3 Properties P2 & P4, Section 4.4 Equations (25d)–(25e), and Section 4.5 Equations (W25)–(W26), `arXiv:2102.05226v1`)**:
  In the overall stage component balance Equation (10), $f^{\mathrm{in}} x^{\mathrm{in}} =
  f^{\mathrm{out}} x^{\mathrm{out}} + f^{\mathrm{per}} y^{\mathrm{per}}$ with $f^{\mathrm{per}} =
  \theta f^{\mathrm{in}}$, the aggregate permeate mole fraction $y^{\mathrm{per}}$ is multiplied by
  $\theta f^{\mathrm{in}}$. Because MINLP `(W)` permits bypassed stages with $\theta_j^{\mathrm{lo}}
  = 0$ (§§4.4 and 5.1.2), an inactive or bypassed stage ($f^{\mathrm{in}} = 0$ or $\theta = 0$)
  satisfies Equation (10) trivially and leaves $y_j^{\mathrm{per}}$ unconstrained. Accordingly, our
  formalizations of Properties P2 and P4
  (`Papers.arxiv_2102_05226.permeate_ge_feed_of_retentate_le`,
  `Papers.arxiv_2102_05226.IsAnalyticalPermeator.xIn_le_yPer`,
  `Papers.arxiv_2102_05226.IsCrossflowSolution.yPer_mem_Icc`,
  `Papers.arxiv_2102_05226.IsAnalyticalPermeator.yPer_mem_Icc`), the hyperrectangle bounds
  Equations (25d)–(25e) (`Papers.arxiv_2102_05226.isBoxBounded_standardCascadeBounds`), and the
  valid linear cuts Equations (W25)–(W26) (`Papers.arxiv_2102_05226.IsCascadeFeasible.meetsLinearCuts`)
  explicitly assume the active-stage guard (`0 < fIn`, `θ ∈ Set.Ioo 0 1`), matching the intended
  physical regime of active membrane stages.
- **Lower summation index in linearized compressor constraint (Section 5.1.2, Equation (W31), `main.tex:1047`, `arXiv:2102.05226v1`)**:
  Equation (28) (`main.tex:1042`) counts intermediate recycle compressors as
  $\sum_{j=2}^N \omega_j^{\mathrm{recy},1} + \sum_{j=3}^N \omega_j^{\mathrm{recy},2} -
  \sum_{j=3}^N \omega_{j-1}^{\mathrm{recy},1}\omega_j^{\mathrm{recy},2} \le M_{\mathrm{comp}}$,
  starting the first sum at stage $j = 2$ because stage $1$ has no upstream stage $0$ to recycle
  into. In the linearized constraint Equation (W31) (`main.tex:1047`), the first sum is printed from
  $j = 1$ to $N$ ($\sum_{j=1}^N \omega_j^{\mathrm{recy},1} +
  \sum_{j=3}^N \omega_j^{\mathrm{recy},2} - \sum_{j=3}^N h_{j-1} \le M_{\mathrm{comp}}$), while
  Equation (W33) (`main.tex:1063–1067`) declares $\omega_j^{\mathrm{recy},1} \in \{0, 1\}$ for all
  $j \in \mathcal{J} = \{1, \dots, N\}$ and multiplies $\omega_1^{\mathrm{recy},1}$ by
  $\delta_{j \ge 2} = 0$, leaving $\omega_1^{\mathrm{recy},1}$ unconstrained by the
  permeate-splitter and big-$M$ routing constraints. Consequently, when $\omega_1^{\mathrm{recy},1}
  = 1$, the left-hand side of Equation (W31) exceeds Equation (28) by $1$ for every vector $h$
  satisfying Equation (W32) (`main.tex:1048–1055`), so the equivalence claim at `main.tex:1056` does
  not hold literally with the $j = 1$ lower bound.
  - **Discrepancy identity and counterexamples (standard Lean axioms)**:
    - `Papers.arxiv_2102_05226.const_comp1_index_one_eq_add`
      (`Papers/arxiv_2102_05226/CompressorCuts.lean`): proves that the $j = 1, \dots, N$ sum
      equals $\omega_1^{\mathrm{recy},1}$ plus `linearCompressorCount`.
    - `Papers.arxiv_2102_05226.const_comp1_index_one_discrepancy`
      (`Papers/arxiv_2102_05226/CompressorCuts.lean`): constructs a $4$-stage active cascade
      satisfying both unit permeate-splitter sums and `IsBypassPermeateSplit` with $\theta_j = 1/2
      \in (0, 1)$ for all $j$ and `bilinearCompressorCount = 1`, where every McCormick-valid
      vector $h$ (`IsCompressorLinearized`) makes the $j = 1$ sum evaluate to $2$.
    - `Papers.arxiv_2102_05226.twoStage_cascadeFeasible_witness`
      (`Papers/arxiv_2102_05226/SuperstructureMINLP.lean`): constructs a complete $2$-stage
      active crossflow cascade satisfying `IsCascadeFeasible`, `IsOverallBalance`,
      `MeetsMinSelectivity`, `IsStageMonotone`, `MeetsLinearCuts`, and `IsBypassPermeateSplit`
      with `bilinearCompressorCount = 0`, where $\omega_1^{\mathrm{recy},1} = 1$ makes the
      $j = 1$ sum evaluate to $1$ for every `IsCompressorLinearized` vector $h$.
  - **Repaired statement and equivalence**: Summing $\omega_j^{\mathrm{recy},1}$ over $j = 2,
    \dots, N$ (`1 ≤ j.val` in `Fin N`, matching Equation (28)) in
    `Papers.arxiv_2102_05226.linearCompressorCount` restores exact equality
    (`Papers.arxiv_2102_05226.linearCompressorCount_eq_bilinear`) and exact feasibility
    equivalence under $\le M_{\mathrm{comp}}$
    (`Papers.arxiv_2102_05226.exists_linearCompressorCount_le_iff`).
