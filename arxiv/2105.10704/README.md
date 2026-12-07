# Nash-Bargaining-Based Models for Matching Markets: One-Sided and Two-Sided; Fisher and Arrow-Debreu

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Mojtaba Hosseini and Vijay V. Vazirani,
*Nash-Bargaining-Based Models for Matching Markets: One-Sided and Two-Sided; Fisher and
Arrow-Debreu* (`arXiv:2105.10704`).

## Source & Attribution

- **Title**: *Nash-Bargaining-Based Models for Matching Markets: One-Sided and Two-Sided; Fisher and Arrow-Debreu*
- **Author(s)**: Mojtaba Hosseini, Vijay V. Vazirani
- **Copyright**: Copyright © 2021 Mojtaba Hosseini, Vijay V. Vazirani (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.10704 (`arXiv:2105.10704`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Map

All declarations live in `namespace Papers.arxiv_2105_10704` and are exported through the root
module [`Papers/arxiv_2105_10704.lean`](Papers/arxiv_2105_10704/).

| Module | Paper Sections | Contents |
|---|---|---|
| [`NashBargaining.lean`](Papers/arxiv_2105_10704/NashBargaining.lean) | §2.1 (`sec.Nash`, `thm.nash`, `eq.CP-Nash`) | $n$-person Nash bargaining games, strict concavity of the log-Nash program, first-order optimality, axiomatic uniqueness (**Theorem 2**), 2-player bridge to `CslibFrontier`, and 3-player witness. |
| [`LinearModels.lean`](Papers/arxiv_2105_10704/LinearModels.lean) | §3 (`def.pm`, *1LF*, *1LAD*, *2LF*), §4 (`eq.CP-LF`, `eq.CP-LAD`, `eq.2CP`) | Fractional perfect matchings (`doublyStochastic`), Birkhoff–von Neumann expected-utility preservation, and convex program equivalences for *1LF*, *1LAD*, and *2LF*. |
| [`PiecewiseModels.lean`](Papers/arxiv_2105_10704/PiecewiseModels.lean) | §3–4 (*1SAD* / `eq.CP-SPLC`, *1NAD* / `eq.CP-NPLC`) | SPLC and NPLC utility structures, Leontief specialization, exact convex program equivalences, embeddings *1LAD* $\hookrightarrow$ *1SAD* $\hookrightarrow$ *1NAD*, and joint non-degenerate witnesses. |
| [`Connection.lean`](Papers/arxiv_2105_10704/Connection.lean) | §1.1 (`sec.connection`, `eq.EG-LF`), §1.4 (`ex.GTV`), §2.4 (`sec.HZ`) | Equivalence of *1LF* and linear Fisher / Eisenberg–Gale markets (`CslibFrontier`), HZ affine invariance vs. *1LF* shift sensitivity, and **Example 1** (`ex.GTV`) on `Fin 100`. |
| [`CuttingPlane.lean`](Papers/arxiv_2105_10704/CuttingPlane.lean) | §5.1 (`eq:cp-cut`, `eq.silp`, `eq.central_silp`, Algorithm 1, §5.1.1–5.1.2) | Tangent cutting planes (*1LAD* and *2LF*), SILP equivalence, central LP, Algorithm 1 trace & existence, Section 5.1.1 enhancements, strong concavity, and formalization-note counterexamples. |
| [`CuttingPlaneConvergence.lean`](Papers/arxiv_2105_10704/CuttingPlaneConvergence.lean) | §5.1 (**Theorem 5** `thm.ccp`) | Unconditional linear convergence proof for Algorithm 1 on safeguarded superlevel domains and for unmodified Algorithm 1 under uniform strict feasibility. |
| [`FrankWolfe.lean`](Papers/arxiv_2105_10704/FrankWolfe.lean) | §5.2 (Algorithm 2 `pseudo-code-frank-wolfe`, **Theorem 6** `thm.fw-rate`, `eq:gap-fw`, *2LF*) | Integral permutation-atom linear maximization, exact line search, convex-combination sparsity, duality gap, unconditional $O(1/t)$ objective and $O(1/\sqrt{t})$ utility convergence for *1LAD* and *2LF*, plus integral-start counterexample. |

## Paper-to-Lean Coverage Map

Every mathematical definition, theorem, example, convex program, and algorithm in
`arXiv:2105.10704` (`main.tex`) is formalized in Lean 4 (Section 6, `main.tex:871-1037`,
consists of empirical C#/CPLEX runtime tables outside formal proof scope, and Remark 4
(`rem.ij`, `main.tex:647-650`) is an indexing convention):

| Source Item (`main.tex`) | Lean Declaration(s) in `Papers.arxiv_2105_10704` |
|---|---|
| §1.1 Fisher / Eisenberg–Gale connection (`eq.EG-LF`, `L435-474`) | `lfpMarket`, `lfpNashGame`, `lfp_nashSolution_iff_isEquilibrium` |
| §1.1 & §2.4 HZ affine invariance vs. *1LF* shift sensitivity (`L439, 591-601`) | `IsHZEquilibrium`, `isHZEquilibrium_affine`, `oneLF_not_shift_invariant` |
| **Example 1** (`ex.GTV`, `L521-526`) | `exGTVUtility`, `exGTVPrice`, `exGTVAlloc`, `exGTV_same_ordinal_order`, `exGTV_hzEquilibrium` |
| §2.1 Nash bargaining game & `eq.CP-Nash` (`L532-575`) | `NashBargainingGame`, `NashBargainingGame.logNashObj`, `NashBargainingGame.strictConcaveOn_logNashObj`, `nashSolution`, `eq_nashSolution_iff_isMaxOn_logNashObj` |
| **Theorem 2** (`thm.nash`, Nash 1953, `L558-562`) | `thm_nash`, `eq_nashSolution_of_axioms`, `nashSolution_fin2_eq_cslib` |
| **Definition 3** (`def.pm`, `L615-619`) & Birkhoff–von Neumann (`L600, 621, 658`) | `IsFractionalPerfectMatching`, `isFractionalPerfectMatching_iff`, `birkhoff_expected_utility`, `birkhoff_expected_utility_twoSided` |
| Models *1LF* & *1LAD* (`eq.CP-LF`, `eq.CP-LAD`, `L623-625, 675-689`) | `OneSidedLinearAD`, `OneSidedLinearAD.ofLinearFisher`, `OneSidedLinearAD.exists_optimal_allocation`, `OneSidedLinearAD.eq_nashSolution_iff_isMaxOn_cp`, `OneSidedLinearAD.nashSolution_exactImage_eq` |
| Model *1SAD* (`eq.CP-SPLC`, `L627-633, 691-705`) | `SPLCFunction`, `OneSidedSPLC`, `OneSidedSPLC.eq_nashSolution_iff_isMaxOn_cpSPLC`, `OneSidedSPLC.exists_optimal_cpSPLC`, `OneSidedSPLC.ofOneSidedLinearAD` |
| Model *1NAD* (`eq.CP-NPLC`, `L635-645, 707-718`) | `NPLCUtility`, `NPLCUtility.leontief`, `OneSidedNPLC`, `OneSidedNPLC.eq_nashSolution_iff_isMaxOn_cpNPLC`, `OneSidedNPLC.exists_optimal_cpNPLC`, `OneSidedSPLC.toOneSidedNPLC` |
| Model *2LF* (`eq.2CP`, `L653-668, 720-727`) | `TwoSidedLinearFisher`, `TwoSidedLinearFisher.exists_optimal_allocation`, `TwoSidedLinearFisher.eq_nashSolution_iff_isMaxOn_cp` |
| §5.1 Tangent cuts (`eq:cp-cut`, *2LF* cut) & §5.1.1 enhancements (`L737, 792-814`) | `logObj_le_tangentCut`, `twoLF_tangentCut`, `intermediate_cut_separates`, `scaled_central_cut_iff` |
| §5.1 SILP equivalence (`eq.silp`, `L740-747`) | `IsSILPFeasible`, `silp_feasible_iff`, `silp_eq_oneLAD` |
| **Algorithm 1** (`pseudo-code-cutting-plane`, `eq.central_silp`, `L750-790`) | `IsCentralLPFeasible`, `IsCentralLPOptimal`, `IsCCPRun`, `exists_centralLPOptimal`, `exists_ccpRun` |
| **Theorem 5** (`thm.ccp`, `L763-769`) | `thm_ccp_linear_convergence`, `thm_ccp_safeguarded`, `thm_ccp_unmodified_of_uniform` |
| **Algorithm 2** (`pseudo-code-frank-wolfe`, `L826-849`) & duality gap (`eq:gap-fw`, `L858-862`) | `exists_permMatrix_isMaxOn_linear`, `IsFrankWolfeRun`, `exists_frankWolfeRun`, `fw_iterate_convex_comb`, `fw_duality_gap_le` |
| **Theorem 6** (`thm.fw-rate`, `L853-856`) & *2LF* extension (`L865-867`) | `thm_fw_sublinear_rate`, `IsFrankWolfeTwoSidedRun`, `exists_frankWolfeTwoSidedRun`, `fw_twoSided_duality_gap_le`, `thm_fw_twoSided_sublinear_rate` |

## Upstream Library Reuse

- **`Mathlib`**: `doublyStochastic` (`Mathlib.Analysis.Convex.DoublyStochasticMatrix`),
  Birkhoff–von Neumann decomposition (`Mathlib.Analysis.Convex.Birkhoff`), permutation matrices
  (`Mathlib.LinearAlgebra.Matrix.Permutation`), convexity, calculus, and compactness.
- **`Cslib` & `CslibFrontier`**: 2-player `Cslib.GameTheory.BargainingProblem` and
  `Cslib.GameTheory.nashBargainingSolution` (`CslibFrontier.GameTheory.Cooperative.ShapleyValue`),
  plus `Cslib.GameTheory.Market.LinearFisherMarket.unitSupply` and
  `Cslib.GameTheory.Market.LinearFisherMarket.isEquilibrium_iff_isMaxOn_eisenbergGaleObjective`
  (`CslibFrontier.GameTheory.Market.EisenbergGale`).

## Formalization Notes

During formalization of `arXiv:2105.10704` (`main.tex`), four
boundary and precision details in Section 5 required explicit clarification; each is witnessed by
a public counterexample theorem proved under standard Lean axioms and paired with a sharp repair:

1. **Algorithm 1 domain boundary (`main.tex:763-790`, `arXiv:2105.10704`)**:
   On a feasible *1LF*/*1LAD* instance, solving the unmodified central LP (`eq.central_silp`) over
   the full matching polyhedron $D = \mathcal{X}$ can produce an iterate on the boundary
   $v_i^{(1)} = c_i$ where $\log(v_i - c_i)$ and $\nabla f(v^{(1)})$ are undefined, as the authors
   informally note in Section 5.1.1 (`main.tex:802`). This is witnessed by
   `Papers.arxiv_2105_10704.ccp_unmodified_exits_domain_counterexample` ($n = 2$,
   $u = \begin{pmatrix} 1 & 0 \\ 1 & 0 \end{pmatrix}$, $c = 0$, $x^{(0)} =
   \begin{pmatrix} 1/4 & 3/4 \\ 3/4 & 1/4 \end{pmatrix}$). Restricting the central LP to the
   explicit compact convex superlevel-safe subdomain
   `OneSidedLinearAD.safeguardedDomain (M.superlevelMargin x₀)` preserves $x^{(0)}$ and all optimal
   allocations while yielding unconditional linear convergence on every feasible *1LAD* market
   (`Papers.arxiv_2105_10704.thm_ccp_safeguarded`); for instances where every $x \in \mathcal{X}$
   is strictly feasible, unmodified Algorithm 1 over $D = \mathcal{X}$ itself converges linearly
   (`Papers.arxiv_2105_10704.thm_ccp_unmodified_of_uniform`).

2. **Allocation non-uniqueness in Theorem 5's proof (`main.tex:768`, `arXiv:2105.10704`)**:
   Strict concavity of $\sum_i \log(v_i - c_i)$ ensures uniqueness of the optimal *utility vector*
   $v^*$, not necessarily of the optimal *allocation* $x^* \in \mathcal{X}$ (witnessed by
   `Papers.arxiv_2105_10704.oneLAD_nonunique_allocation_counterexample`, where $n = 2$,
   $u_{ij} = 1$, $c = 0$ admits both the identity and swap matchings as optimal). Theorem 5 is
   proved in `Papers.arxiv_2105_10704.thm_ccp_linear_convergence` for geometric convergence of
   $\sigma^{(t)}$, the incumbent objective gap $f(v^*) - \underline{f}_t$, and the incumbent
   utility vector $v^{(k)}$ to the unique Nash bargaining solution $v^*$.

3. **Section 5.1.1 step-back parameter $\alpha$ (`main.tex:802`, `arXiv:2105.10704`)**:
   In the "Avoiding unboundedness" paragraph, the formula
   $\alpha = \min_{i : \hat{v}_i = c_i}\{\epsilon / (\bar{v}_i - c_i)\}$ should take $\max$ rather
   than $\min$ when multiple agents satisfy $\hat{v}_i = c_i$ with distinct margins
   $\bar{v}_i - c_i$; otherwise the agent with smaller margin remains strictly below $c_i + \epsilon$.
   This is witnessed by `Papers.arxiv_2105_10704.avoiding_unboundedness_min_counterexample`.

4. **Algorithm 2 initial integral matching (`main.tex:831`) and Theorem 6 cross-reference (`main.tex:855`, `arXiv:2105.10704`)**:
   Algorithm 2 initializes with an *integral* perfect matching $x^{(0)}$, but feasible *1LF*/*1LAD*
   instances need not possess any strictly feasible integral perfect matching (witnessed by
   `Papers.arxiv_2105_10704.fw_no_integral_strictly_feasible_start_counterexample`, on $n = 2$,
   $u = \begin{pmatrix} 1 & 0 \\ 1 & 0 \end{pmatrix}$, $c = 0$). Allowing any strictly feasible
   *fractional* matching $x^{(0)} \in \mathcal{X}$ — while keeping every subsequent atom
   $\hat{x}^{(t)}$ an integral permutation matrix — makes Algorithm 2 applicable to every feasible
   *1LAD* and *2LF* market and yields unconditional $O(1/t)$ objective and $O(1/\sqrt{t})$ utility
   convergence (`Papers.arxiv_2105_10704.thm_fw_sublinear_rate`,
   `Papers.arxiv_2105_10704.thm_fw_twoSided_sublinear_rate`). In addition, Theorem 6
   (`main.tex:855`) has a minor cross-reference typo referring to Algorithm 1 (the cutting-plane
   algorithm) instead of Algorithm 2 (the Frank–Wolfe algorithm).
