# Formalization of `arXiv:2106.05206`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

**Title:** *Avoiding Traps in Nonconvex Problems*
**Authors:** Sean Deyo and Veit Elser (2021)
**Source:** [arXiv:2106.05206](https://arxiv.org/abs/2106.05206) (`arXiv:2106.05206v2`)
**Umbrella module:** `Papers.arxiv_2106_05206` (`Papers/arxiv_2106_05206.lean`)

## Source & Attribution

- **Title**: *Avoiding Traps in Nonconvex Problems*
- **Author(s)**: Sean Deyo and Veit Elser (Department of Physics, Cornell University)
- **Source**: [https://arxiv.org/abs/2106.05206](https://arxiv.org/abs/2106.05206) (formalized version: [`arXiv:2106.05206v2`](https://arxiv.org/abs/2106.05206v2), initial submission 2021-06-09, revised 2021-11-04)
- **Copyright**: Copyright © 2021 Sean Deyo and Veit Elser (retained by the original authors / copyright holders under CC BY 4.0).
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original preprint is provided under CC BY 4.0 without warranties of any kind, subject to the disclaimer of warranties and limitation of liability in Section 5 of [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2106_05206.lean` and `Papers/arxiv_2106_05206/*.lean`) and accompanying `README.md` documentation are an AI-generated formalization adapted from the source preprint: mathematical definitions, constraint sets, projection operators, and derivations were translated into machine-checked Lean 4 declarations and proofs (with formalization notes recorded under `## Formalization Notes` below). Nothing in this formalization implies endorsement by, or affiliation with, the original authors or copyright holders.

## Mathematical Scope

This directory formalizes the mathematical content of `arXiv:2106.05206v2` in Lean with standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), zero `sorry`s, and zero megatheorems:

- **Formalized in full**: All projection and reflection operators (`R_i`, `R_i[δ]`, generalized
  Douglas–Rachford `T_β`, tuneable multi-double-reflector `DR_n[δ]`, and constraint error `ε`),
  Zamfirescu's Haar-almost-everywhere single-valuedness of Euclidean nearest-point projections onto
  nonempty closed sets, non-negative matrix factorization (NMF) scaling invariance, compactness, and
  metric equivalence (together with small-`η` and large-`η` compliance bounds), ambient
  affine-subspace and Voronoi trap-line reductions and exact one-dimensional local trap dynamics
  (`DR_n[δ](x) = γ x + c`, contractivity, fixed points, and `δ → 0⁺` escape asymptotics), the
  bipartite divide-and-concur CNF satisfiability formulation and its exact projections, multi-type
  RMS error diagnostics and adiabatic metric-parameter update rules (`η_i` updates), the
  dominating-set constraint formulation with exact proofs of its 3-step discrete projection `P_A`
  and weighted-average projection `P_B` (instantiated on the order-`8` and order-`12` queens' graphs
  with `γ(Q₈) = 5` and Spencer's universal lower bound proving `γ(Q₁₂) = 6`), and the layered
  `{NOT, OR}` Boolean generative network (BGN) constraint formulation, isosceles wire-state
  geometry, exact local `P_A` and weighted/copy-mean `P_B` projections, `2^M` output-set bound,
  4-level metric-tuning hierarchy, 4-type discrepancy partition bridge, and concrete 3-layer BGN
  witness.
- **Outside formal scope (empirical experiments)**: Random-trial floating-point benchmark counts,
  wall-clock iteration rates, and empirical PCA / constraint-error trajectory plots in Tables 1–3
  and Figures 1, 3, and 6 are numerical experiments rather than formal theorems.

## Build & Verification

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system 'Papers.arxiv_2106_05206'
```

## Module Layout

| File | Scope |
| :--- | :--- |
| `Papers/arxiv_2106_05206/DouglasRachford.lean` | Reflectors, damped reflectors, generalized Douglas–Rachford (`β ∈ (0, 2)`), tuneable multi-double-reflector `DR_n[δ]`, constraint error, fixed-point and feasible-point characterizations, convex Hilbert averagedness and Fejér monotonicity, and Haar-a.e. nearest-point uniqueness bridge. |
| `Papers/arxiv_2106_05206/TrapDynamics.lean` | Ambient affine-subspace and Voronoi trap-line conjugation, exact 1D local trap dynamics (`DR_n[δ](x) = γ x + c`, contractivity, fixed points, `δ → 0⁺` escape asymptotics), and coordinate / reflection-order discrepancy analysis (see `## Formalization Notes`). |
| `Papers/arxiv_2106_05206/MatrixFactorization.lean` | Non-negative matrix factorization `Z = X Y`, positive diagonal rescaling invariance, Frobenius and row/column `ℓ₂` norms, compactness under norm normalization vs. unboundedness without normalization, standard and `η`-weighted product distances, isometric rescaling `Ỹ = Y / η`, projection equivalence, small-`η` / large-`η` compliance inequalities, and rank-`2` factorization and compliance witnesses. |
| `Papers/arxiv_2106_05206/SatisfiabilityDefs.lean` | Bipartite clause–variable CNF model, discrete clause constraint `satSetA`, exact closed-form clausewise discrete projection `satProjA` (`isMetricProj_satProjA`), and uniform `k`-SAT (`(2^k - 1)^{\lvert C \rvert}`) / `3`-SAT (`7^{\lvert C \rvert}`) cardinalities. |
| `Papers/arxiv_2106_05206/Satisfiability.lean` | Continuous consensus subspace `satSetB` and exact edge-mean orthogonal projection `satProjB`, feasibility equivalence and bijection `satAssignEquivInter`, `DR_n[δ]` / `constraintError` solution certificates, and satisfiable 3-SAT witness. |
| `Papers/arxiv_2106_05206/MetricTuning.lean` | Partitioned `k`-type Euclidean space `PartitionedSpace`, normalized per-type RMS error `ε_i`, cross-type RMS average `ε̄`, symmetric and reference-type adiabatic updates (`η_i` rules), positivity preservation (`0 ≤ α < 1`) and `α > 1` sharpness, directional equilibration, equipartition fixed points, and scale invariance. |
| `Papers/arxiv_2106_05206/DominatingSets.lean` | Doubled directed-edge state space on `SimpleGraph V`, constraint sets `domSetA` and `domSetB`, bijection `domFeasibleEquiv` with bounded dominating sets, and exact weighted-average projection `domProjB`. |
| `Papers/arxiv_2106_05206/DominatingSetsProjA.lean` | Three-step vertex-ranking discrete projection algorithm `domProjA` onto `domSetA` and proof of global Euclidean optimality `isMetricProj_domProjA`. |
| `Papers/arxiv_2106_05206/DominatingSetsQueens.lean` | Relaxed Douglas–Rachford fixed-point extraction, two-type metric-tuning bridge `metricUpdateRel_domPartitionedEquiv`, and order-`8` (`γ(Q₈) = 5`) / order-`12` (`γ(Q₁₂) = 6`) queens'-graph benchmarks. |
| `Papers/arxiv_2106_05206/BooleanNetworks.lean` | Three-state wire type `WireState`, 2D isosceles embedding `wireStateVec` (with universal characterization of symmetric 3-point `ℝ²` configurations), layered `{NOT, OR}` circuit evaluation, 2-input fan-in predicate `IsTwoInputWireAssign`, `2^M` output bound, and `D`-copy BGN constraints `bgnSetA` and `bgnSetB`. |
| `Papers/arxiv_2106_05206/BooleanNetworksProj.lean` | Per-`(copy, node)` local discrete projection `bgnProjA` (`isMetricProj_bgnProjA`), exact weighted / copy-mean orthogonal projection `bgnProjB` (`isMetricProj_bgnProjB`), feasibility equivalence, and Douglas–Rachford fixed-point characterization. |
| `Papers/arxiv_2106_05206/BooleanNetworksHierarchy.lean` | Strict 4-level metric-tuning hierarchy (`IsUntunedParams` through `IsTunedByTypeLocAndData`), `metricUpdate` closure and strict inclusions, 4-variable-type discrepancy partition bridge `bgnTypePartitionedEquiv`, and concrete 3-layer BGN witness (`M = 2 < N = 3`, `D = 2`). |
| `Papers/arxiv_2106_05206.lean` | Umbrella module re-exporting all twelve submodules. |

Supporting general modules in `PaperLib`:

- `PaperLib/Optimization/VariationalAnalysis/NearestPoint.lean`: Metric nearest-point sets
  `VariationalAnalysis.nearestPts`, `VariationalAnalysis.IsMetricProj`, Hilbert convex and
  affine-subspace projections, and Zamfirescu's Haar-almost-everywhere single-valuedness theorem
  `VariationalAnalysis.ae_existsUnique_mem_nearestPts_of_isClosed`.
- `PaperLib/Combinatorics/Domination/Basic.lean`: Graph domination predicates
  `SimpleGraph.IsDominatingSet` and domination number `SimpleGraph.dominationNumber`.
- `PaperLib/Combinatorics/Chessboard/QueenDomination.lean`: Non-isolation of `queenGraph` for
  `n ≥ 2`, Spencer's universal lower bound `n - 1 ≤ 2 γ(Q_n)`
  (`Combinatorics.Chessboard.sub_one_le_two_mul_dominationNumber_queenGraph_squareBoard`), order-`8`
  5-queen domination bound, and exact order-`12` domination number `γ(Q₁₂) = 6`
  (`Combinatorics.Chessboard.dominationNumber_queenGraph_squareBoard_twelve`).

## Paper-to-Lean Correspondence

All declarations live in namespace `Papers.arxiv_2106_05206`:

| Paper item (`arXiv:2106.05206v2`) | Lean declaration(s) | Notes |
| :--- | :--- | :--- |
| Generalized Douglas–Rachford iteration, Eq. (2.1) (``) & reflectors `R_i(x) = 2 P_i(x) - x` | `reflectOp`, `genDouglasRachford`, `genDouglasRachford_eq_add_smul`, `isAveraged_genDouglasRachford_of_convex`, `isFejerMonotone_fixedPoints_iterate_genDouglasRachford_of_convex`, `mem_inter_of_isFixedPt_genDouglasRachford` | Includes fixed-point-implies-solution principle (`β ≠ 0`), Fejér monotonicity and vanishing constraint error in the convex Hilbert case. |
| Almost-everywhere uniqueness of nonconvex nearest-point projections (Section 2, citing Zamfirescu 1990) | `VariationalAnalysis.subsingleton_nearestPts_of_differentiableAt_infDist`, `VariationalAnalysis.ae_existsUnique_mem_nearestPts_of_isClosed`, `ae_existsUnique_nearestPts_pair` | Proved via Rademacher's theorem on `Metric.infDist · S` for arbitrary nonempty closed subsets of finite-dimensional real inner product spaces. |
| NMF positive diagonal scaling ambiguity, compactness, & standard / `η`-rescaled Frobenius metrics, Eqs. (2.2)–(2.3) (``, ``) | `IsNMF`, `isNMF_rescale_diagonal_iff`, `exists_isNMF_rowNorm_eq`, `exists_isNMF_colNorm_eq`, `isCompact_nmfFeatureConstraint_inter_nmfBilinearConstraint`, `not_isCompact_nmfBilinearConstraint_of_exists`, `nmfDist`, `nmfScaledDist`, `nmfScaledDist_triangle`, `nmfRescaleEquiv`, `isMinOn_nmfDist_nmfFeatureConstraint_iff`, `isMinOn_nmfDist_nmfBilinearConstraint_iff`, `not_isMinOn_nmfBilinearConstraint_of_small_eta`, `not_isMinOn_nmfBilinearConstraint_of_large_eta`, `nmf_rankTwo_witness`, `nmf_compliance_witness` | Proves compactness under norm normalization vs. unboundedness without normalization, exact isometric equivalence of feature normalization vs. metric rescaling, and small-`η` / large-`η` feature-vs.-mixture compliance bounds. |
| Tuneable double-reflector `DR_n[δ]` & damped reflectors `R_i[δ]`, Eqs. (3.1)–(3.2) (``) | `dampedReflectOp`, `doubleReflectStep`, `doubleReflectDR`, `doubleReflectDR_one_zero`, `doubleReflectDR_eq_self_of_mem_inter` | Recovers `DR₁[0] = genDouglasRachford 1` and proves feasible-point invariance for all `n` and `δ`. |
| Ambient trap-line reduction & 1D local trap dynamics, Eqs. (3.3)–(3.5) (``, ``) | `trapUnitLinePoint`, `doubleReflectDR_trapUnitLinePoint_of_orthogonal`, `doubleReflectDR_trapUnitLinePoint_of_voronoi`, `trapQ`, `trapGamma`, `trapGamma_eq_one_sub`, `trapGamma_mem_Ioo`, `doubleReflectDR_const`, `isFixedPt_doubleReflectDR_const_iff`, `tendsto_iterate_doubleReflectDR_const`, `tendsto_one_sub_trapGamma_div_nhdsWithin_zero`, `doubleReflectDR_neg_delta_zero`, `doubleReflectDR_reversed_zero_neg_delta` | Conjugates the full Hilbert-space hyperplane and Voronoi trap models to 1D; proves `0 < γ < 1`, geometric convergence, `c ~ n Δ` as `δ → 0⁺`, and documents the `a = 0, b = -Δ` vs `a = -Δ, b = 0` sign/factor note under `## Formalization Notes`. |
| Bipartite SAT CNF formulation, constraint sets `A, B`, and constraint error `ε`, Eqs. (3.6)–(3.10) (``) | `evalSatClause`, `evalSatCNF`, `satSetA`, `satSetB`, `isMetricProj_satProjA`, `isMetricProj_satProjB`, `ncard_satSetA_three_sat`, `nonempty_satSetA_inter_satSetB_iff`, `satAssignEquivInter`, `evalSatCNF_extractSatAssign_of_constraintError_eq_zero`, `doubleReflectDR_three_witness3Sat` | Exact clausewise discrete projection `satProjA`, edge-mean orthogonal projection `satProjB`, `7^{\lvert C \rvert}` 3-SAT cardinality, and zero-error solution extraction. |
| Multi-type partitioned distance, normalized RMS errors `ε_i, ε̄`, and metric updates, Eqs. (4.1)–(4.4) (``, ``) | `PartitionedSpace`, `dist_partitionedSpace_eq_sqrt_sum`, `typeRmsError`, `meanTypeError`, `metricUpdate`, `metricUpdateRel`, `metricUpdate_pos`, `metricUpdate_neg_of_one_lt_alpha`, `metricUpdate_lt_iff`, `lt_metricUpdate_iff`, `metricUpdate_eq_self_iff_const`, `metricUpdateFromDiscrepancy_smul`, `abs_metricUpdate_div_sub_metricUpdateRel_rescaled_le` | Proves positivity preservation (`0 ≤ α < 1`), directional equilibration, equipartition fixed points, `O(α²)` symmetric-vs.-reference correspondence, and projective scale invariance. |
| Dominating-set constraints `(A1)–(A3), B`, 3-step discrete projection `P_A`, weighted-average `P_B`, and queens' graphs (Section 4.1) | `domSetA`, `domSetB`, `domFeasibleEquiv`, `nonempty_domSetA_inter_domSetB_iff`, `domProjB`, `isMetricProj_domProjB`, `domDelta1`, `domDelta0`, `domProjA`, `isMetricProj_domProjA`, `metricUpdateRel_domPartitionedEquiv`, `dominationNumber_queenGraph_squareBoard_eight`, `nonempty_domSetA_inter_domSetB_queenGraph_eight`, `nonempty_domSetA_inter_domSetB_queenGraph_twelve`, `domSetA_inter_domSetB_queenGraph_twelve_eq_empty_of_lt`, `card_eq_six_of_isFixedPt_queenGraph_twelve` | Proves global Euclidean optimality of the 3-bullet vertex-ranking `P_A` algorithm and instantiates on `Q₈` (`γ(Q₈) = 5`) and `Q₁₂` (`γ(Q₁₂) = 6`). |
| Boolean generative network wire geometry, `{NOT, OR}` circuit constraints `A, B`, `P_A` / `P_B` projections, `2^M` bound, and 4 tuning levels (Section 4.2) | `WireState`, `wireStateVec`, `dist_fin2_eq_wireStateVec_of_symmetric`, `LayeredBGNArch`, `evalBGNOutput`, `IsTwoInputWireAssign`, `ncard_range_evalBGNOutput_le`, `ncard_range_evalBGNOutput_lt_of_unused_input`, `bgnSetA`, `bgnSetB`, `bgnProjA`, `isMetricProj_bgnProjA`, `bgnProjB`, `isMetricProj_bgnProjB`, `bgnProjB_wire_eq_avg_of_copyInvariant`, `nonempty_bgnSetA_inter_bgnSetB_iff`, `IsUntunedParams`, `IsTunedByType`, `IsTunedByTypeAndLoc`, `IsTunedByTypeLocAndData`, `bgnTypePartitionedEquiv`, `nonempty_bgnSetA_inter_bgnSetB_witness`, `witnessBGNArch_tuning_hierarchy_strict` | Proves universal characterization of symmetric 3-point `ℝ²` wire states, exact local `P_A` and orthogonal `P_B` projections, circuit feasibility equivalence, strict separation of the 4 tuning levels, 4-type discrepancy partition bridge, and concrete 3-layer BGN witness. |

## Formalization Notes

### Coordinate Origin and Reflection Order in the 1D Local Trap Model (Section 3, Eqs. (3.3)–(3.5))

In `main.tex` (`arXiv:2106.05206v2`, Section 3, lines 107–139), the
tuneable double-reflector iteration (``, line 108) is defined using the composition
$R_B[\delta] \circ R_A[\delta]$ (matching Eq. (2.1), line 81) with damped reflectors
$R_i[\delta](x) = (2 - \delta) P_i(x) - (1 - \delta) x$. For constant singleton projections
$P_A(x) = a$ and $P_B(x) = b$ on $\mathbb{R}$, one double-reflection step evaluates to
$$R_B[\delta](R_A[\delta](x)) = q x + (2 - \delta)\bigl(b - (1 - \delta) a\bigr), \qquad q = (1 - \delta)^2,$$
so averaging over $r = 0, \dots, n$ yields for $\delta \in (0, 1)$
$$\mathrm{DR}_n[\delta](x) = \gamma x + (1 - \gamma)\frac{b - (1 - \delta) a}{\delta}, \qquad \mathrm{DR}_1[0](x) = x + (b - a), \qquad x^* = \frac{b - (1 - \delta) a}{\delta}.$$

- **Evaluation under the stated coordinates $a = 0, b = -\Delta$ ($\Delta > 0$) with $R_B[\delta] \circ R_A[\delta]$**:
  Since $b - (1 - \delta) a = -\Delta$, one obtains $c = -(1 - \gamma)\Delta/\delta$,
  $\mathrm{DR}_1[0](x) = x - \Delta$, and $x^* = -\Delta/\delta$, rather than the printed
  $c = (1 - \gamma)\frac{1 - \delta}{\delta}\Delta$, $\mathrm{DR}_1[0](x) = x + \Delta$, and
  $x^* = \frac{1 - \delta}{\delta}\Delta$ in Eqs. (3.3)–(3.5) (``,
  ``). In `Papers/arxiv_2106_05206/TrapDynamics.lean`,
  `Papers.arxiv_2106_05206.erratum_1d_trap_zero_neg_delta_counterexample` gives the explicit
  standard-Lean-axioms witness at $n = 1, \delta = 1/2, \Delta = 1, x = 0$ (where
  $\mathrm{DR}_1[0](0) = -1 \ne 1$, $\mathrm{DR}_1[1/2](0) = -3/4 \ne 3/8$, and $x^* = -2 \ne 1$),
  and `Papers.arxiv_2106_05206.doubleReflectDR_zero_neg_delta_ne_printed` proves the uniform
  discrepancy for all $n \ge 1$, $\delta \in (0, 1)$, and $\Delta > 0$.
- **Exact coordinate/order reconciliation**:
  Shifting the 1D origin to $a = -\Delta, b = 0$ under $R_B[\delta] \circ R_A[\delta]$—or
  equivalently keeping $a = 0, b = -\Delta$ and applying the reversed reflection order
  $R_A[\delta] \circ R_B[\delta]$—gives $b - (1 - \delta) a = +(1 - \delta)\Delta$ and reproduces
  Eqs. (3.3)–(3.5) and the small-$\delta$ asymptotic $\lim_{\delta \to 0^+} c = n\Delta$ verbatim.
  Both conventions have $|x^*| = \Theta(\Delta/\delta)$ and preserve the qualitative tuning
  prescription $\delta^* = O(\Delta)$. `TrapDynamics.lean` formalizes the general $(a, b)$ law
  (`doubleReflectDR_const`, `isFixedPt_doubleReflectDR_const_iff`,
  `tendsto_iterate_doubleReflectDR_const`), the direct $a = 0, b = -\Delta$ evaluation
  (`doubleReflectDR_zero_neg_delta`, `doubleReflectDR_one_zero_neg_delta`,
  `isFixedPt_doubleReflectDR_zero_neg_delta_iff`, `tendsto_neg_trapConst_nhdsWithin_zero`), and the
  shifted/reversed-order exact match to Eqs. (3.3)–(3.5) (`doubleReflectDR_neg_delta_zero`,
  `doubleReflectDR_one_zero_neg_delta_zero`, `isFixedPt_doubleReflectDR_neg_delta_zero_iff`,
  `tendsto_printedTrapConst_nhdsWithin_zero`, `doubleReflectDR_reversed_zero_neg_delta`,
  `doubleReflectDR_reversed_trapUnitLinePoint`).
