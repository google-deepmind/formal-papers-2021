# Formalization of `arXiv:2105.14425v2` — Feynman Amplitudes in Periodically Compactified Spaces (Spin 0)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`module` system) formalization of Erich Cavalcanti, *"Feynman Amplitudes in Periodically Compactified Spaces -- Spin 0"* (`arXiv:2105.14425v2`), formalized inside `namespace Papers.arxiv_2105_14425` and re-exported by [`Papers/arxiv_2105_14425.lean`](Papers/arxiv_2105_14425/), **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Four statement discrepancies in `CompactifiedParametricRepresentation.tex` (`arXiv:2105.14425v2`) are documented in detail below and demonstrated formally in [`Errata.lean`](Papers/arxiv_2105_14425/Errata.lean):
1. **Componentwise rounding (`Sec:NearRedDim`, lines 460–463)**: for $L \ge 2$ with non-diagonal $M$, rounding to $[-1/2, 1/2]^L$ does not guarantee $w = 0$ minimizes $G_\alpha(w)$ (`erratum1_rounding_shift_not_minimizer`).
2. **Product split & unsummed index $\alpha$ (`Sec:NearRedDim`, lines 468–501)**: for $d \ge 2$, naive product splitting omits mixed modes, while an unsummed free $\alpha$ diverges (`erratum2_naive_product_split_lt`, `not_summable_nearRedDim_unsummed_alpha`, `erratum2_single_direction_lt_amplitude`).
3. **Omitted $\overline U(t)^{-D/2}$ factor (`Eq:Amplitude_NearBulk`, lines 644–653)**: omitting $\overline U(t)^{D/2}$ from the Bessel-K denominator underestimates multi-loop amplitudes (`erratum3_nearBulk_missing_barredU_lt`).
4. **Ball-1 `(s, t)` sector typos (`Eqs:ball1`, lines 722, 730, 738)**: algebraic typos in $V/Q^2$, $M$, and $A$ in $(s, t)$ coordinates (`erratum4_ball1_V_sectorCoord_ne`, `erratum4_ball1_M_sectorCoord_ne`, `erratum4_ball1_A_sectorCoord_ne`).

All notes below pertain strictly to the compiled LaTeX source
`CompactifiedParametricRepresentation.tex`
for Erich Cavalcanti, *"Feynman Amplitudes in Periodically Compactified Spaces -- Spin 0"*
(`arXiv:2105.14425v2`, DOI `10.1103/PhysRevD.104.085019`). Each discrepancy below has a compiling
formal counterexample under all standing hypotheses of the paper in
[`Errata.lean`](Papers/arxiv_2105_14425/Errata.lean) together
with the corresponding proved repair in the main formalization modules.

### 1. Componentwise Rounding in Near-Dimensional-Reduction Shift (``, lines 460–463)

- **Source text**: Lines 460–463 state that choosing $\widetilde Y_\alpha = \mathrm{round}(M^{-1} \widetilde B_\alpha) \in \mathbb{Z}^L$ so that $(\widetilde Z_\alpha)_\ell \in [-1/2, 1/2]$ guarantees that the minimum of $G_\alpha(\widetilde W_\alpha)$ occurs at $\widetilde W_\alpha = 0$.
- **Note**: Componentwise rounding restricts $\widetilde Z_\alpha$ to the box $[-1/2, 1/2]^L$, which coincides with the Voronoi cell of $0$ for the inner product induced by $M(u)$ when $M(u)$ is diagonal (and in particular for $L = 1$), or when $\widetilde Z_\alpha = 0$. For $L \ge 2$ with non-diagonal positive-definite $M(u)$, a vector in $[-1/2, 1/2]^L$ can lie closer in the $M(u)$-norm to a nonzero lattice point than to $0$.
- **Counterexample**: On `ball1Graph` ($L = 2$) with $u = ![8, 2, 8, 2, 10]$ (equivalently $s = 30$, $t = ![2/3, 9/10, 5/9, 4/5] \in (0, 1)^4$) and external Matsubara mode $n^p = ![1, 0, 0]$, componentwise rounding yields $\widetilde Z = ![2/5, -2/5] \in [-1/2, 1/2]^2$, yet $w = ![1, 0]$ achieves $(w - \widetilde Z)^T M (w - \widetilde Z) = 28/5 < 48/5 = \widetilde Z^T M \widetilde Z$ (see `erratum1_rounding_shift_not_minimizer` and `erratum1_barred_rounding_shift_not_minimizer` in `Errata.lean`).
- **Formalization**: [`NearRedDimRepresentation.lean`](Papers/arxiv_2105_14425/NearRedDimRepresentation.lean) proves general lattice minimizer existence (`exists_isMinOn_nearRedDimObjective`), proves optimality of componentwise rounding for diagonal loop matrices (`shifted_quadForm_zero_min_of_isDiag`) and for all one-loop graphs (`shifted_quadForm_zero_min_of_one_loop`), and [`NearRedDimSectorized.lean`](Papers/arxiv_2105_14425/NearRedDimSectorized.lean) proves the exact lattice reindexing identity (`tsum_exp_nearRedDimShift_eq`) without assuming $w = 0$ is always the strict minimum for $L \ge 2$.

### 2. Near-Dimensional-Reduction Product Split and Unsummed Direction Index `α` (``, lines 468–480; ``, lines 486–501)

- **Source text**:
  1. Lines 468–480 split the product over compactified directions $\alpha \in \{1, \dots, d\}$ into $\prod_\alpha \{ L_\alpha^{-L} e^{-Z_\alpha^T M Z_\alpha} \} + \prod_\alpha \{ L_\alpha^{-L} \sum'_{n_\alpha} e^{-\frac{4\pi^2}{L_\alpha^2}(\widetilde W_\alpha - \widetilde Z_\alpha)^T M (\widetilde W_\alpha - \widetilde Z_\alpha)} \}$.
  2. Lines 496–499 write $\sum'_{n_\alpha^{(\ell)}} [\mathcal{M}^2 + \overline V / \overline U + (\overline W_\alpha - \overline Z_\alpha)^T \overline M (\overline W_\alpha - \overline Z_\alpha)]^{-(I - (D-d)L/2)}$ with a single unsummed direction index $\alpha$ inside the joint nonzero series over $\forall \ell, \forall \alpha$.
- **Note**:
  1. For $d \ge 2$, $\prod_\alpha (a_\alpha + S_\alpha) \neq \prod_\alpha a_\alpha + \prod_\alpha S_\alpha$ because mixed terms with $w_\alpha = 0$ in one compactified direction and $w_\beta \neq 0$ in another are omitted.
  2. For $d \ge 2$, leaving a single index $\alpha_0$ unsummed inside a sum over all nonzero $w \in (\mathbb{Z}^L)^d \setminus \{0\}$ yields infinitely many identical terms whenever $w_{\alpha_0} = 0$, so the series diverges; conversely, summing only over modes supported in one direction omits the remaining directions and mixed modes.
- **Counterexamples**: On `fishGraph` with $d = 2, D_{\mathrm{nc}} = 1, L_{\mathrm{len}} = ![1, 1], p = 0, n^p = 0$: `erratum2_naive_product_split_lt` proves the naive split is strictly less than `compactifiedSimplifiedIntegrand` on all of $(0, \infty)^2$; `not_summable_nearRedDim_unsummed_alpha` proves the unsummed-$\alpha$ joint series is not summable at $t = ![1/2]$; and `erratum2_single_direction_lt_amplitude` proves restricting to a single direction gives a strictly smaller integrand and amplitude.
- **Formalization**: [`NearRedDimSectorized.lean`](Papers/arxiv_2105_14425/NearRedDimSectorized.lean) decomposes the joint product into the global zero mode $w = 0$ plus the joint nonzero series over $\{w : \mathrm{Fin}\, d \to \mathrm{Fin}\, L \to \mathbb{Z} \mid w \neq 0\}$ (`compactifiedSimplifiedIntegrand_eq_leading_add_subdominant`, matching lines 468–480 verbatim when $d = 1$ in `nearRedDimSubdominantIntegrand_fin_one`) and sums $\sum_{\alpha} (\overline W_\alpha - \overline Z_\alpha)^T \overline M (\overline W_\alpha - \overline Z_\alpha)$ inside the Epstein-zeta denominator (`nearRedDimSeriesTerm`), proving `compactifiedSimplifiedAmplitude_eq_integral_nearRedDimAngularIntegrand`.

### 3. Omitted Factor $\overline U(t)^{-D/2}$ in the Near-Bulk Bessel-K Term (``, lines 644–653)

- **Source text**: In lines 639–654 (``), the zero-mode Gamma term (line 641) includes $\overline U(t)^{-D/2}$, whereas the nonzero-mode Bessel-K series (lines 644–653) omits $\overline U(t)^{-D/2}$.
- **Note**: In lines 618–630 before proper-time integration over $s \in (0, \infty)$, the entire $(u_1, \dots, u_I) = s(\overline u_1, \dots, \overline u_I)$ reparametrization factors $U(u)^{-D/2} = s^{-DL/2} \overline U(t)^{-D/2}$ uniformly outside both zero and nonzero winding modes. For one-loop graphs such as `fishGraph` (lines 690–705), $\overline U(t) = 1$, so the omission is invisible there; for $L \ge 2$ (`ball1Graph`), $\overline U(t) < 1/2$ on $(0, 1)^4$, so omitting $\overline U(t)^{-D/2}$ underestimates the finite-size Bessel-K term.
- **Counterexample**: `erratum3_nearBulk_missing_barredU_lt` proves on `ball1Graph` ($L = 2$) at $D_{\mathrm{nc}} = 1, d = 2, C_G = 1, m = 1, L_{\mathrm{len}} = ![1, 1], p = 0, n^p = 0$ that $0 < \overline U(t) < 1/2$ for all $t \in (0, 1)^4$ and that omitting $\overline U(t)^{D/2}$ from the Bessel-K denominator gives an integrable density whose integral over $(0, 1)^4$ has strictly smaller real part than `nearBulkAmplitude` and differs from `withDeltasAmplitude`.
- **Formalization**: `nearBulkBesselSeriesTerm` in [`AmplitudeDefs.lean`](Papers/arxiv_2105_14425/AmplitudeDefs.lean) restores $\overline U(t)^{D/2}$ in the denominator, and [`NearBulkSectorized.lean`](Papers/arxiv_2105_14425/NearBulkSectorized.lean) proves exact equality with `nearBulkAmplitude` and `compactifiedSimplifiedAmplitude` (`nearBulkAmplitude_eq_integral_angular`, `compactifiedSimplifiedAmplitude_eq_integral_nearBulkAngularIntegrand`, and `withDeltasAmplitude_ball1Graph_eq_integral_nearBulkAngularIntegrand`).

### 4. Two-Loop Ball-1 `(s, t)` Sector Coordinate Expressions (``, lines 722, 730, 738)

- **Source text**: Under the sector parameterization $u_1 = s t_1 t_2 t_3 t_4$, $u_2 = s t_1 t_2 t_3 (1 - t_4)$, $u_3 = s t_1 t_2 (1 - t_3)$, $u_4 = s t_1 (1 - t_2)$, $u_5 = s (1 - t_1)$, lines 720–746 (``) state $(s, t)$ formulas for $U$, $V/Q^2$, $M$, $A$, and $B$ alongside the exact $u$-coordinate expressions.
- **Note**: While the $u$-coordinate expressions for $U, V, M, A, B$ on lines 720–744 are exact, three $(s, t)$-coordinate rewritings contain algebraic typos:
  1. Line 722 (`V / Q^2`): the bracketed factor evaluates to $65/2048$ (times $s^3$) at $s = 1, t = ![1/2, 1/2, 1/2, 1/2]$, whereas substituting the sector coordinates into the exact $u$-polynomial $u_5 (u_1 + u_2)(u_3 + u_4) + (u_1 + u_2) u_3 u_4 + u_1 u_2 (u_3 + u_4)$ yields $59/2048$.
  2. Line 730 (`M`): the diagonal entries are written $1 - t_2 + t_1 t_2 t_3 t_4$ and $1 - t_1 + t_2(1 - t_3 t_4)$, omitting factors of $t_1$ from $u_1 + u_4 + u_5 = s(1 - t_1 t_2 + t_1 t_2 t_3 t_4)$ and $u_2 + u_3 + u_5 = s(1 - t_1 + t_1 t_2(1 - t_3 t_4))$; at $s = 1, t = ![1/2, 1/2, 1/2, 1/2]$, the true diagonal entries are $13/16$ and $11/16$ rather than $9/16$ and $7/8$.
  3. Line 738 (`A`): as the adjugate swaps the diagonal entries of $M$, the $(0, 0)$ and $(1, 1)$ entries omit the same $t_1$ factors ($11/16$ and $13/16$ vs. $7/8$ and $9/16$ at $s = 1, t = ![1/2, 1/2, 1/2, 1/2]$).
- **Counterexamples**: `erratum4_ball1_V_sectorCoord_ne`, `erratum4_ball1_M_sectorCoord_ne`, and `erratum4_ball1_A_sectorCoord_ne` in `Errata.lean`.
- **Formalization**: [`ExamplesBall1.lean`](Papers/arxiv_2105_14425/ExamplesBall1.lean) proves the exact $(s, t)$-coordinate identities `symanzikV_ball1Graph_sectorCoord`, `loopMatrix_ball1Graph_sectorCoord`, and `adjugateLoopMatrix_ball1Graph_sectorCoord` (and matching barred identities).

## Source & Attribution

- **Title**: *Feynman Amplitudes in Periodically Compactified Spaces -- Spin 0*
- **Author(s)**: Erich Cavalcanti
- **Copyright**: Copyright © 2021 Erich Cavalcanti (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.14425 (`arXiv:2105.14425v2`); DOI: https://doi.org/10.1103/PhysRevD.104.085019; arXiv hep-th (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers the mathematical definitions, combinatorial and matrix-tree identities, Schwinger parametric derivations, near-dimensional-reduction ($L_\alpha \to 0^+$) and near-bulk ($L_\alpha \to \infty$) representations, and all spin-0 $g\phi^3$ diagram specializations (1-loop fish, 2-loop ball-1, 2-loop ball-2, and 3-loop pokéball) from the compiled source `CompactifiedParametricRepresentation.tex` (`arXiv:2105.14425v2`), together with [`Errata.lean`](Papers/arxiv_2105_14425/Errata.lean) and [Formalization Notes](#formalization-notes) for four verified source discrepancies. All results are verified under standard Lean axioms without `sorry`. (Remarked future external-momentum asymptotics outside the paper's scope in Section 5 contain no results in the source.)

Built on canonical shared mathematical carriers: `DirectedMultigraph` (`PaperLib.Combinatorics.MatrixTree.Directed`), `IsTree`/`IsForest`/`componentCount` (`PaperLib.Combinatorics.Graph.Tree`), `Real.besselK` (`PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind`), `TauCeti` graph connectivity and integer matrix divisibility, and Mathlib `EuclideanSpace`, `Matrix.PosDef`, and Lebesgue/Bochner measure theory.

## Module Map

- **Umbrella**: [`Papers/arxiv_2105_14425.lean`](Papers/arxiv_2105_14425/) — public re-export of all 20 leaf modules.
- **Core Definitions & Foundations**:
  - [`Defs.lean`](Papers/arxiv_2105_14425/Defs.lean) — signed graph incidence, reduced Laplacian, Symanzik polynomials $U, V$ (determinantal/adjugate and 1-tree/2-tree), Todorov loop matrix $M$, adjugate $A$, linear vector $B$, tree quadratic form $F$, `nearRedDimShift`, `nearRedDimObjective`, and `(s, t)` sector/barred quantities.
  - [`GaussianIntegrals.lean`](Papers/arxiv_2105_14425/GaussianIntegrals.lean) — 1D complex Gaussian Fourier integral and multivariate positive-definite Gaussian integration over `Fin n → EuclideanSpace ℝ (Fin D)`.
  - [`ProperTimeIntegrals.lean`](Papers/arxiv_2105_14425/ProperTimeIntegrals.lean) — Mellin-type proper-time integrals on $(0, \infty)$ evaluating to `Real.Gamma` and `Real.besselK`.
  - [`Sectorization.lean`](Papers/arxiv_2105_14425/Sectorization.lean) — recursive sector change-of-variables isomorphism $(0, \infty)^{m+1} \simeq (0, \infty) \times (0, 1)^m$ with `sectorJacobian`.
  - [`JacobiTheta.lean`](Papers/arxiv_2105_14425/JacobiTheta.lean) — absolute convergence and Poisson-resummation modular transformation for multivariate shifted Jacobi theta series and Matsubara loop sums.
- **Combinatorics, Matrix-Tree & Todorov Elimination (Section 2)**:
  - [`SymanzikUnimodularity.lean`](Papers/arxiv_2105_14425/SymanzikUnimodularity.lean) — vertex-shift invariance, total unimodularity via integer walk flows, $\det(\text{subIncidence})^2 \in \{0, 1\}$, and positive definiteness of reduced Laplacian and loop matrices.
  - [`TwoTreeColDeterminant.lean`](Papers/arxiv_2105_14425/TwoTreeColDeterminant.lean) — augmented-graph determinant identity evaluating squared 2-tree column determinants as spanning 2-tree momentum sums.
  - [`SymanzikTrees.lean`](Papers/arxiv_2105_14425/SymanzikTrees.lean) — Cauchy–Binet expansion, `symanzikU_eq_symanzikUTree`, and rank-1 matrix determinant lemma.
  - [`SymanzikTwoTrees.lean`](Papers/arxiv_2105_14425/SymanzikTwoTrees.lean) — `symanzikV_eq_symanzikVTree` and adjugate quadratic-form representation of $V(q; u)$.
  - [`TodorovReduction.lean`](Papers/arxiv_2105_14425/TodorovReduction.lean) — Woodbury/Schur-complement identities $U = \det M$, $V/U = F - B^T M^{-1} B$, and sectorized `barred*` counterparts.
- **Compactified Parametric Representations (Sections 2–4)**:
  - [`AmplitudeDefs.lean`](Papers/arxiv_2105_14425/AmplitudeDefs.lean) — amplitude and integrand definitions across Kronecker-delta, loop-eliminated, near-dimensional-reduction, and near-bulk/sectorized representations.
  - [`ParametricRepresentation.lean`](Papers/arxiv_2105_14425/ParametricRepresentation.lean) — full derivation of the Schwinger representation, compact-circle Matsubara orthogonality (`pretreatmentAmplitude_eq_withDeltasAmplitude`), edge-relabeling invariance, and loop-mode elimination (`withDeltasAmplitude_eq_simplified`).
  - [`NearRedDimRepresentation.lean`](Papers/arxiv_2105_14425/NearRedDimRepresentation.lean) — fundamental-domain bounds for `nearRedDimShift`, lattice minimizers (`exists_isMinOn_nearRedDimObjective`), optimality of rounding when $M$ is diagonal or $L = 1$, $L_\alpha \to 0^+$ dominance, and static zero-mode bulk reduction.
  - [`NearRedDimSectorized.lean`](Papers/arxiv_2105_14425/NearRedDimSectorized.lean) — integer shift reindexing, joint zero/nonzero mode split, unconditional Epstein-zeta series summability, and sectorized reduction `compactifiedSimplifiedAmplitude_eq_integral_nearRedDimAngularIntegrand`.
  - [`NearBulkRepresentation.lean`](Papers/arxiv_2105_14425/NearBulkRepresentation.lean) — Jacobi modular transformation `(compactifiedSimplifiedAmplitude ... : ℂ) = nearBulkAmplitude ...` and $L_\alpha \to \infty$ bulk recovery.
  - [`NearBulkSectorized.lean`](Papers/arxiv_2105_14425/NearBulkSectorized.lean) — proper-time Gamma/Bessel-K evaluation and sectorized unit-cube reduction `nearBulkAmplitude_eq_integral_angular`.
- **Examples & Statement Discrepancies (Section 5)**:
  - [`ExamplesFishBall.lean`](Papers/arxiv_2105_14425/ExamplesFishBall.lean) — 1-loop fish diagram `fishGraph`: explicit $U, V, M, A, B$ in $u$ and $(s, t)$ coordinates, positive-orthant integrability, and Bessel-K specialization `nearBulkAmplitude_fishGraph_eq`.
  - [`ExamplesPokeball.lean`](Papers/arxiv_2105_14425/ExamplesPokeball.lean) — 2-loop `ball2Graph` and 3-loop `pokeballGraph`: spanning trees, explicit $U, V, M, A, B$, and sectorized formulas.
  - [`ExamplesBall1.lean`](Papers/arxiv_2105_14425/ExamplesBall1.lean) — 2-loop `ball1Graph`: explicit $U, V, M, A, B$, positive-orthant integrability, unconditional amplitude specializations, and joint non-vacuity checks (`fishGraph_nearBulk_joint_nonvacuity`, `ball1Graph_nearBulk_joint_nonvacuity`).
  - [`Errata.lean`](Papers/arxiv_2105_14425/Errata.lean) — formal counterexamples under all standing assumptions for the four compiled source discrepancies.
