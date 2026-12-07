# Probing for the Trace Estimation of a Permuted Matrix Inverse Corresponding to a Lattice Displacement

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2106.01275v2` inside `namespace Papers.arxiv_2106_01275`.

## Formalization Notes

The notes below record statement discrepancies identified in the compiled LaTeX source of
*Probing for the Trace Estimation of a Permuted Matrix Inverse Corresponding to a Lattice
Displacement* (`arXiv:2106.01275v2`, Switzer, Stathopoulos, Romero, Laeuchli, and Orginos, 2021),
together with the corresponding Lean 4 counterexamples and sharp mathematical repairs in
`namespace Papers.arxiv_2106_01275`.

### 1. Hutchinson Variance Formula (`Sections/Introduction.tex`, ``, line 16)

- **Compiled statement (`arXiv:2106.01275v2`)**: For a matrix $A \in \mathbb{C}^{N \times N}$ and
  real $\mathbb{Z}_2$ Rademacher vectors $z_j \in \{-1, 1\}^N$, equation ``
  writes
  $$\mathrm{Var}(z_j^T A^{-1} z_j) = 2\left(\|A^{-1}\|_F^2 - \sum_{i=1}^N A_{i,i}^2\right).$$
- **Note**:
  1. The subtracted diagonal sum uses the entries $A_{i,i}$ of $A$ rather than the diagonal entries
     $(A^{-1})_{i,i}$ of $A^{-1}$.
  2. Even after replacing $A_{i,i}$ by $(A^{-1})_{i,i}$, the identity
     $\mathrm{Var}(z^T M z) = 2(\|M\|_F^2 - \sum_i M_{i,i}^2)$ requires $M$ to be real symmetric
     ($M^T = M$). For a general real matrix $M$ (including permuted matrices $M = P_p A^{-1}$ with
     nonzero lattice displacement $p \ne 0$), the exact real Rademacher variance is
     $\sum_{i \ne j} (M_{i,j}^2 + M_{i,j} M_{j,i}) = \frac{1}{2} \sum_{i \ne j} (M_{i,j} + M_{j,i})^2$.
- **Counterexample and formalization**:
  - `Papers.arxiv_2106_01275.erratum_hutchinsonVar_diag_entry`: exhibits the $2 \times 2$ real
    symmetric invertible matrix $A = \begin{pmatrix} 2 & 1 \\ 1 & 2 \end{pmatrix}$, where
    $2(\|A^{-1}\|_F^2 - \sum_i A_{i,i}^2) = -124/9 \ne 4/9 = \mathrm{Var}(z^T A^{-1} z)$.
  - `Papers.arxiv_2106_01275.erratum_hutchinsonVar_nonsymm_perm`: exhibits $M = P_1 A^{-1}$ on
    the $3$-site 1D torus ($D = [3]$, $A = I_3$, $p = 1 \ne 0$), where
    $\mathrm{Var}(z^T M z) = 3 \ne 6 = 2(\|M\|_F^2 - \sum_x M_{x,x}^2)$.
  - Adjusted formulations: `Papers.arxiv_2106_01275.rademacher_variance_eq` (general real matrices),
    `Papers.arxiv_2106_01275.rademacher_variance_inv_of_isSymm` (real symmetric $A$), and
    `Papers.arxiv_2106_01275.z4Rademacher_variance_eq` (complex $\mathbb{Z}_4$ Rademacher
    vectors, where $\mathrm{Var}(z^* M z) = \sum_{i \ne j} |M_{i,j}|^2 = \|M\|_F^2 - \sum_i |M_{i,i}|^2$).

### 2. Neumann Series Convergence Condition (`Sections/Background.tex`, Section 2.1, line 17)

- **Compiled statement (`arXiv:2106.01275v2`)**: Section 2.1 writes that when $A$ is nonsingular
  and $\|A\| < 1$, the inverse can be expanded via the Neumann series
  $A^{-1} = \sum_{k=0}^\infty (I - A)^k$.
- **Note**: Convergence of $\sum_{k=0}^\infty (I - A)^k$ requires $\|I - A\| < 1$ (or
  spectral radius $\rho(I - A) < 1$), rather than $\|A\| < 1$.
- **Counterexample and formalization**:
  - `Papers.arxiv_2106_01275.erratum_neumann_norm_condition`: for $A = -\frac{1}{2} I_2$ on
    $\mathbb{R}^{2 \times 2}$, $A$ is invertible and $\|A\|_2 = \frac{1}{2} < 1$, while
    $\|(I - A)^k\|_2 = (3/2)^k \ge 1$ so $\sum_{k=0}^\infty (I - A)^k$ is not summable.
  - Adjusted formulation: `Papers.arxiv_2106_01275.neumannSeries_hasSum` and
    `Papers.arxiv_2106_01275.permMatrix_mul_neumannSeries_hasSum` under $\|I - A\|_2 < 1$.

### 3. Upper Bound on $x_2$ in the Odd-Parity Clique Hyper-Surface $T$ (`Sections/Probing_w_Displacements.tex`, ``, line 240)

- **Compiled statement (`arXiv:2106.01275v2`)**: In Theorem ``, for $p < k$ with
  $k + p$ odd, $\alpha = \lfloor \frac{k+p}{2} \rfloor$, and $\beta = \lfloor \frac{k-p}{2} \rfloor$,
  the hyper-surface $T$ (``, line 240) is written with a strict upper inequality
  $1 \le x_2 < \beta + 1$ alongside $\sum_{i=2}^d |x_i| = \beta + 1$, and line 248 states that
  $C' = C(d, \alpha, \beta) \cup T \cup S$ has cardinality
  $|C'| = |C(d, \alpha, \beta)| + |C(d - 1, \alpha, \beta)|$.
- **Note**: With the strict inequality $x_2 < \beta + 1$, every point with $x_2 = \beta + 1$
  (and $x_3 = \dots = x_d = 0$) is excluded from $T$. In particular, when $\beta = 0$ (e.g.
  $d = 2, p = 1, k = 2$) the condition $1 \le x_2 < 1$ makes $T$ empty, and in Figure 5c
  (``, subfigure ``, `Graphics/Cliquek7p4.pdf`,
  $d = 3, p = 4, k = 7$, $\alpha = 5, \beta = 1$) the blue $T$ region explicitly includes the top
  ridge $x_2 = 2 = \beta + 1$. Excluding $x_2 = \beta + 1$ makes $|C'|$ strictly smaller than
  $|C(d, \alpha, \beta)| + |C(d - 1, \alpha, \beta)|$.
- **Counterexample and formalization**:
  - `Papers.arxiv_2106_01275.erratum_oddC_printed_strict_ineq`: proves both at
    $(d, p, k) = (2, 1, 2)$ ($v = (1, 1)$) and at Figure 5c's $(d, p, k) = (3, 4, 7)$
    ($w = (1, 2, 0)$) that the printed set `oddCliqueTPrinted` omits valid clique vertices and
    yields $|C'_{\mathrm{printed}}| < |C(d, \alpha, \beta)| + |C(d - 1, \alpha, \beta)|$.
  - Adjusted formulation: `Papers.arxiv_2106_01275.oddCliqueT` uses $1 \le x_2 \le \beta + 1$, for which
    both the clique property (`Papers.arxiv_2106_01275.oddClique_isClique`) and the exact
    cardinality identity (`Papers.arxiv_2106_01275.card_oddClique`) hold for all $d \ge 1$ and
    $p < k$ with $k + p$ odd (while `Papers.arxiv_2106_01275.oddCliquePrinted_isClique` confirms
    the printed subset remains a clique).

### 4. Recursive Clique-Size Pseudocode (`Algorithms/RecursiveAlg.tex`, ``, lines 10–31)

- **Compiled statement (`arXiv:2106.01275v2`)**: Algorithm `` (`Min_Num_Colors`)
  states that for $p < k$ it recursively computes the theoretical minimum number of colors from
  ``, using base case `minColors + 2 * (floor((k - p) / 2) - sum) + 1` at
  $d = 1$.
- **Note**: At $d = 1$ (the displaced coordinate $x_1$), the remaining $\ell_1$ budget in
  $C(d, \alpha, \beta)$ is $\alpha - s = \lfloor \frac{k+p}{2} \rfloor - s$ rather than
  $\beta - s = \lfloor \frac{k-p}{2} \rfloor - s$; in addition, the pseudocode omits the
  $(d - 1)$-dimensional hyper-surface term $|C(d - 1, \alpha, \beta)|$ when $k + p$ is odd.
- **Counterexample and formalization**:
  - `Papers.arxiv_2106_01275.erratum_algRecMin_printed`: proves that the verbatim function
    `recMinColorsPrinted` returns `3` at $(d, p, k) = (1, 1, 3)$ (whereas
    `dispColorLowerBound 1 1 3 = 5`) and `5` at $(d, p, k) = (2, 2, 4)$ (whereas
    `dispColorLowerBound 2 2 4 = 17`).
  - Adjusted formulation: `Papers.arxiv_2106_01275.recMinColorsRepaired` is proved equal to
    `dispColorLowerBound d p k` for all $d, p, k \in \mathbb{N}$ in
    `Papers.arxiv_2106_01275.recMinColorsRepaired_eq_dispColorLowerBound`.

### 5. Two Theoretical Lower-Bound Entries in `Tables/ActualColsTab.tex` (lines 7 and 13)

- **Compiled statement (`arXiv:2106.01275v2`)**: Each cell of `Tables/ActualColsTab.tex`
  (``) lists `achieved colors / theoretical minimum` on $d = 4$ for
  $p \in \{0,\dots,8\}$ and $k \in \{1,\dots,10\}$ according to `` and
  ``.
- **Note**:
  1. At $(p, k) = (6, 1)$ ($p > k$), the table prints `4/4`, whereas
     $\lceil \frac{2p}{p - k} \rceil = \lceil \frac{12}{5} \rceil = 3$.
  2. At $(p, k) = (3, 7)$ ($p < k$, $k + p = 10$ even, $\alpha = 5, \beta = 2$), the table prints
     `866/192`, whereas $|C(4, 5, 2)| = 191$ ($192 = |C(4, 3, 3)|$ is the $(p, k) = (0, 7)$ entry
     in the same row).
- **Lean verification**:
  - `Papers.arxiv_2106_01275.erratum_actualColsTab_lowerBounds`: proves
    `dispColorLowerBound 4 6 1 = 3 ≠ 4` and `dispColorLowerBound 4 3 7 = 191 ≠ 192`, while
    verifying that all remaining 88 cells in $p \in \{0,\dots,8\} \times k \in \{1,\dots,10\}$
    match `dispColorLowerBound 4 p k` and all 90 cells satisfy
    `dispColorLowerBound 4 p k ≤ actualColsPrinted p k`.

## Source & Attribution

- **Title**: *Probing for the Trace Estimation of a Permuted Matrix Inverse Corresponding to a Lattice Displacement*
- **Author(s)**: Heather Switzer, Andreas Stathopoulos, Eloy Romero, Jesse Laeuchli, Kostas Orginos
- **Copyright**: Copyright © 2021 Heather Switzer, Andreas Stathopoulos, Eloy Romero, Jesse Laeuchli, Kostas Orginos (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.01275 (`arXiv:2106.01275v2`); arXiv hep-lat (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled mathematical definitions, algorithms, lemmas, theorems, closed-form clique polynomials,
and experimental variance/clearance/error definitions in `arXiv:2106.01275v2` are formalized and
proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero
external megatheorems and zero unproved conjecture hypotheses.

In Section 4, the mathematical definitions and structural identities—spin-color Kronecker dilution,
probing variance speedups (``, ``), punctured displaced
distance-$k$ shells and exact clearance (``), normalized relative error scale
invariance (``), all 90 power-of-two tile dimensions on $32^3 \times 64$
(`Tables/TileSizesTab.tex`), and the theoretical lower-bound column of `Tables/ActualColsTab.tex`—are
proved in Lean, whereas empirical Monte Carlo variance and wall-clock measurements on specific
Lattice QCD Clover fermion gauge configurations (`Tables/VarianceTable.tex`,
`Tables/TimingsTable.tex`, the nonzero empirical cells of `Tables/ClearanceTable.tex`, and the
experimental plots) are numerical benchmarks rather than mathematical theorems. Five statement
discrepancies in `arXiv:2106.01275v2` are documented with compiling counterexamples and sharp
repairs in `## Formalization Notes`.

## Module Map

- [`Papers/arxiv_2106_01275.lean`](Papers/arxiv_2106_01275/) — top-level umbrella module exporting
  `Papers.arxiv_2106_01275`.
- [`Papers/arxiv_2106_01275/HutchinsonEstimator.lean`](Papers/arxiv_2106_01275/HutchinsonEstimator.lean) — Section 1 real
  $\mathbb{Z}_2$ and complex $\mathbb{Z}_4$ Rademacher Hutchinson trace estimators, bridges to
  `ProbabilityTheory.hutchinsonEst` / `ProbabilityTheory.hutchinsonSampleEst` and
  `MeasureTheory.variance` on `TauCeti.Probability.rademacherMeasure`, and Frobenius variance
  identities (`rademacher_variance_eq`, `rademacher_variance_inv_of_isSymm`,
  `z4Rademacher_variance_eq_frobenius`).
- [`Papers/arxiv_2106_01275/ClassicalProbing.lean`](Papers/arxiv_2106_01275/ClassicalProbing.lean) — Section 2 and Section
  3.0 Neumann series convergence (`neumannSeries_hasSum`, `permMatrix_mul_neumannSeries_hasSum`),
  classical and general-permutation probing (`probedMatrix`,
  `trace_permMatrix_mul_pow_eq_sum_probingVec`, `hutchinsonVariance_probedMatrix_le`), debiased
  Rademacher probing (`debiasedProbingEstimator`, `integral_debiasedProbingEstimator_eq_trace_rademacher`,
  `variance_debiasedProbing_eq_rademacher`), nested hierarchical colorings (`IsNestedColoring`), and
  singular-value deflation (`deflationProjector`, `trace_perm_inv_eq_add_deflation`).
- [`Papers/arxiv_2106_01275/DisplacementGraph.lean`](Papers/arxiv_2106_01275/DisplacementGraph.lean) — Section 3.0–3.1
  infinite and toroidal displaced $\ell_1$ neighborhoods (`dispNeighborhood`, `dispGraph`,
  `torusDispNeighborhood`, `torusDispGraph`), stencil generator correctness
  (`createStencil_toFinset_eq`), greedy coloring (`dispGreedyColoring`,
  `dispGreedyColoring_colorable`), toroidal shift permutation matrices (`torusShiftMatrix`),
  nearest-neighbor power support (`mem_torusDispNeighborhood_of_shift_mul_pow_add_transpose_ne`),
  and main-diagonal annihilation (`diag_inv_annihilated_of_dispColoring`).
- [`Papers/arxiv_2106_01275/ClearancesAndTiling.lean`](Papers/arxiv_2106_01275/ClearancesAndTiling.lean) — Section 3.3–3.5
  clearances (`dispNeighborhood_add_subset_of_l1_le`, `clearance_axis_displacement`,
  `torusDispNeighborhood_add_subset_of_l1_le`), multiple displacements
  (`multiDispNeighborhood_clearance`), periodic tile homomorphisms (`torusProjDispGraphHom`,
  `torusDivHomDispGraphHom`, `chromaticNumber_torusDispGraph_le_tile`), and the clamped power-of-two
  LQCD tile rule (`lqcdTileDim`, `lqcdTile_colorable_full`).
- [`Papers/arxiv_2106_01275/ColorLowerBounds.lean`](Papers/arxiv_2106_01275/ColorLowerBounds.lean) — Section 3.2 and
  Appendix A chromatic-number bridge (`chromaticNumber_dispGraph_eq`), 1D reduction for $p \ge k$
  (`not_mem_dispNeighborhood_of_fst_eq`, `dispChromaticNum_eq_one_dim`), and exact chromatic numbers
  for $p = k$ (`dispChromaticNum_eq_of_eq`, `chromaticNumber_dispGraph_of_eq`) and $p > k$
  (`dispChromaticNum_eq_ceil_of_lt`, `chromaticNumber_dispGraph_of_lt`).
- [`Papers/arxiv_2106_01275/DisplacedCliques.lean`](Papers/arxiv_2106_01275/DisplacedCliques.lean) — Section 3.2 and
  Appendix A overlapping-regime ($p < k$) cliques for even $k + p$ (`evenClique`,
  `evenClique_isClique`) and odd $k + p$ (`oddClique`, `oddClique_isClique`,
  `oddCliquePrinted_isClique`).
- [`Papers/arxiv_2106_01275/CliqueFormulas.lean`](Papers/arxiv_2106_01275/CliqueFormulas.lean) — Section 3.2 odd-clique
  cardinality identity (`card_oddClique`), unified color lower bound
  (`dispColorLowerBound_le_dispChromaticNum`, `dispColorLowerBound_le_chromaticNumber_torus`),
  closed-form clique polynomials for $d = 1, 2, 3, 4$ in $\mathbb{Z}$ and $\mathbb{Q}$
  (`card_evenClique_one`, `card_evenClique_two`, `card_evenClique_three_rat`,
  `card_evenClique_four_rat`), and recursive counter (`recMinColorsRepaired_eq_dispColorLowerBound`).
- [`Papers/arxiv_2106_01275/ExperimentalMetrics.lean`](Papers/arxiv_2106_01275/ExperimentalMetrics.lean) — Section 4
  Kronecker spin-color dilution (`spinColorProbingMatrix`, `trace_eq_sum_spinColorProbing`),
  variance speedups (`speedupOverHutchinson`, `speedupOverCP_eq_div_speedupOverHutchinson`),
  clearance shells (`torusDispShell_nonempty`, `avgUnclearedDispPercent_eq_zero_of_clearance`), and
  normalized relative error (`normalizedRelError_smul`, `normalizedRelError_sq_mul_speedup`).
- [`Papers/arxiv_2106_01275/ErrataAndExamples.lean`](Papers/arxiv_2106_01275/ErrataAndExamples.lean) — compiling source
  formalization notes counterexamples, $32^3 \times 64$ Lattice QCD benchmark verifications
  (`lqcdTileDim_matches_tileSizesTab`, `lqcdGreedy_colorable_example`), and joint intended-domain
  non-vacuity on a 64-site 2D shifted toroidal Laplacian (`shiftedTorusLaplacian_joint_nonvacuity`).

## Shared Foundations Added

- [`PaperLib/Combinatorics/Grid/ToroidalLattice.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Grid/ToroidalLattice.lean) —
  toroidal $\ell_1$ (Lee) norm and distance on $\prod_i \mathbb{Z}/D_i\mathbb{Z}$, quotient and
  periodic tile homomorphisms (`torusProj`, `torusDivHom`), `SimpleGraph.torusLatticeGraph`, and
  computable greedy vertex coloring (`greedyColoringOfNbrs`,
  `colorable_of_forall_card_neighborFinset_le`).
