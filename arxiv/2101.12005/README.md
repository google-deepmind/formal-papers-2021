# Multigrid as an Exact Solver (`arXiv:2101.12005v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Adem Kaya, *"Multigrid as an exact solver"* (`arXiv:2101.12005v1`, 2021).

All definitions, Lemma 1 (``), spectral derivations, optimal-weight
calculations, iterative updates, oscillatory smoother bounds, and modal error expansions in
`manuscript.tex` (`arXiv:2101.12005v1`) are formalized in
`Papers/arxiv_2101_12005/` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
together with explicit counterexamples and sharp repairs for four source claims documented in
`## Formalization Notes` below.

## Source & Attribution

- **Title**: *Multigrid as an exact solver*
- **Author(s)**: Adem Kaya
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain
  Dedication.
- **Source**: https://arxiv.org/abs/2101.12005 (`arXiv:2101.12005v1`); arXiv math.GM (2021)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication
  (https://creativecommons.org/publicdomain/zero/1.0/, legal code:
  https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of
  CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an
  AI-generated mathematical formalization adapted from the source preprint. No endorsement by or
  affiliation with the original authors or copyright holders is implied.

## Scope & Verification

The formalization builds directly on canonical `PaperLib` carriers: `Matrix.dirichletLaplacian1D`,
`Matrix.discreteSineMode`, `Matrix.poissonTridiagEig`, `Matrix.diagPart`,
`Matrix.weightedJacobiMatrix`, `Matrix.IsMatrixSplitting`, `Matrix.amgCoarseMatrix`,
`Matrix.amgErrorPropagation`, and `Matrix.twoGridErrorMatrix`. Every declaration is proved
with `0 sorry` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Four literal statements in `manuscript.tex` (`arXiv:2101.12005v1`)
require qualification or correction; each has both a proved counterexample and a proved sharp
repair in `Papers/arxiv_2101_12005/`:

1. **Two-grid eigenvalue numerator factor (`manuscript.tex:442`, `\eqref{eqn:twogrideigenvalue}`,
   `arXiv:2101.12005v1`)**:
   - *Source discrepancy*: For $1 \le k \le (n - 3) / 2$, `\eqref{eqn:twogrideigenvalue}` omits the
     factor of $2$ in both terms of the numerator (present in the coupled-mode expansion at
     `manuscript.tex:403-406` and in the reduced formula `\eqref{eqn:eigenvalueslaplace}` at
     `manuscript.tex:477`), making the literal quotient equal $\frac{1}{2} \lambda_k(R^{TG})$.
   - *Counterexamples & sharp repair*:
     `Papers.arxiv_2101_12005.twoGridEig_unscaled_div_coarseEig`,
     `Papers.arxiv_2101_12005.unscaled_twogrideigenvalue_ne_twoGridEig`, and
     `Papers.arxiv_2101_12005.twoGridEig_eq_div_coarseEig`.

2. **Iteration count for exactness of two-grid and multigrid with $(\omega_1, \omega_2) = (1, 1/2)$
   (`manuscript.tex:528-531`, `arXiv:2101.12005v1`)**:
   - *Source discrepancy*: Although all eigenvalues of $R^{TG}(1, 1/2)$ vanish
     (`Papers.arxiv_2101_12005.twoGridEig_twoStep_exact_weights`), for odd $n = 2p + 3 \ge 5$
     ($p \ge 1$) the paired low- and high-frequency eigenvectors coalesce
     ($c_1(k) = c_2(n - 1 - k) = 1$,
     `Papers.arxiv_2101_12005.smootherEig_exact_weights_compMode_ne_zero`), creating $2 \times 2$
     nilpotent Jordan blocks. Thus $R^{TG}(1, 1/2) = 0$ holds only on $n = 3$
     (`Papers.arxiv_2101_12005.twoGridMatrix_exact_weights_three`), whereas for every odd
     $n \ge 5$ we have $R^{TG}(1, 1/2) \neq 0$, so neither two-grid nor multigrid is exact on all
     vectors in a single iteration.
   - *Sharp two-grid repair*: For $p \ge 1$, $R^{TG}(1, 1/2) \neq 0$
     (`Papers.arxiv_2101_12005.twoGridMatrix_exact_weights_ne_zero`, witnessed at $n = 5$ by
     `Papers.arxiv_2101_12005.twoGridMatrix_exact_weights_ne_zero_five` and on
     $\mathbf{v}_1^h - \mathbf{v}_{n-2}^h$ by
     `Papers.arxiv_2101_12005.not_mem_symmModeSubmodule_antisymm`); 1 iteration annihilates
     $\mathbf{e}$ if and only if $\mathbf{e} \in \mathrm{symmModeSubmodule}\ p$
     (`Papers.arxiv_2101_12005.mulVec_twoGridMatrix_exact_weights_eq_zero_iff`); and **2
     iterations** are exact on all vectors via $(R^{TG}(1, 1/2))^2 = 0$
     (`Papers.arxiv_2101_12005.twoGridMatrix_exact_weights_sq_eq_zero`,
     `Papers.arxiv_2101_12005.twoGridUpdate_exact_weights_two_iter`).
   - *Sharp multigrid repair*: Because $A^{2h} = 2 A_{\mathrm{coarse}}$
     (`Papers.arxiv_2101_12005.coarseStiffness_eq_two_smul_dirichletLaplacian1D`), a recursive
     dyadic **W-cycle** (2 recursive coarse calls per level) satisfies
     $R^W_L(1, 1/2) = R^{TG}(1, 1/2)$
     (`Papers.arxiv_2101_12005.wCycleMatrix_exact_weights_eq_twoGridMatrix`), so it is nonzero
     after 1 iteration for $L \ge 1$ (`Papers.arxiv_2101_12005.wCycleMatrix_exact_weights_ne_zero`)
     and exact in **2 iterations** (`Papers.arxiv_2101_12005.wCycleMatrix_exact_weights_sq_eq_zero`,
     `Papers.arxiv_2101_12005.dyadicMGUpdate_wCycle_exact_weights_two_iter`). By contrast, a
     3-grid **V-cycle** (1 recursive coarse call) on $n = 9$ has eigenvalue $1/16$ on
     `![5, 2, 1, 0, 1, 2, 5]` (`Papers.arxiv_2101_12005.threeGridVCycleMatrix_exact_weights_eig`)
     and is non-nilpotent (`Papers.arxiv_2101_12005.threeGridVCycleMatrix_exact_weights_pow_ne_zero`,
     `Papers.arxiv_2101_12005.dyadicMGUpdate_threeGridVCycle_exact_weights_ne_zero`).

3. **Oscillatory smoother comparison for $n = 33$ (`manuscript.tex:535-537` & Figure 1,
   `arXiv:2101.12005v1`)**:
   - *Source discrepancy*: On the oscillatory band $16 \le k \le 31$ (`15 ≤ k.1 < 31` in 0-based
     `Fin 31` indexing) for $n = 33$ ($p = 15$): (a) the peak magnitude of $S_J(1, 1/2)$ at $k = 21$
     satisfies $0.12459 < |\lambda_{21}(S_J(1, 1/2))| < 0.12460$ (slightly above the rounded value
     $0.124581$ printed at `manuscript.tex:535`), and (b) the bound $0.\overline{1} = 1/9$ at
     `manuscript.tex:536-537` is the maximum of $S_J(2/3, 2/3)$ attained at the middle mode
     $k = 16$, whereas $\lambda_{31}(S_J(1, 1/2)) < 0$ and $\lambda_{31}(S_J(2/3, 2/3)) < 1/9$.
   - *Counterexamples & sharp repair*:
     `Papers.arxiv_2101_12005.oscillatory_smoother_n33_comparison` and
     `Papers.arxiv_2101_12005.smoother_n33_sign_and_range`.

4. **Section 4 two-grid eigenbasis expansion and modal coefficients (`manuscript.tex:564-572`,
   `arXiv:2101.12005v1`)**:
   - *Source discrepancy*: Expanding $\mathbf{e} = \sum_{k=1}^{n-2} d_k \mathbf{b}_k$
     (`manuscript.tex:564`, which also prints $d_i$ in the first sum) requires
     $\lambda_k(S_J^m) \neq 0$ and $\lambda_k(R^{TG}) \neq 0$ for $1 \le k \le (n - 3) / 2$; in
     addition, the oscillatory coefficients $l_k$ in `manuscript.tex:570-572` must satisfy
     $l_k = d_{n-1-k}$ (rather than arbitrary constants), with both sums including the middle mode
     $k = (n - 1) / 2$.
   - *Counterexamples & sharp repair*:
     `Papers.arxiv_2101_12005.exists_error_expansion_in_twoGridEigenvectors`,
     `Papers.arxiv_2101_12005.not_exists_error_expansion_exact_weights`,
     `Papers.arxiv_2101_12005.error_expansion_iter`,
     `Papers.arxiv_2101_12005.error_expansion_iter_reduced`, and
     `Papers.arxiv_2101_12005.error_expansion_iter_arbitrary_osc_coeff_false`.

## Module Map

- `Papers/arxiv_2101_12005.lean`: Top-level barrel module importing all formalization components.
- `Papers/arxiv_2101_12005/Defs.lean`: Uniform 1D grid parameters for odd `n = 2p + 3`, fine
  finite-difference Dirichlet stiffness matrix `A^h`, diagonal splitting `A^h = D + K`,
  weighted-Jacobi smoother `R_J^ω` and `S_J(ω₁, …, ω_m)`, linear prolongation `I_{2h}^h`,
  transpose restriction `I_h^{2h}`, Galerkin coarse operator `A^{2h}`, two-grid iteration matrix
  `R^{TG}`, and two-grid eigenvector/eigenvalue definitions.
- `Papers/arxiv_2101_12005/IntergridSpectrum.lean`: Eigenpairs of `A^h` and `S_J(ω₁, …, ω_m)`,
  intergrid mode transformations for `I_{2h}^h` and `I_h^{2h}`, positive definiteness and exact
  spectrum of `A^{2h}`, and the rediscretization proportionality `A^{2h} = 2 A_{\mathrm{coarse}}`.
- `Papers/arxiv_2101_12005/TwoGridExactSolver.lean`: Coupled-pair action of `R^{TG}`, quadratic
  coupling equation (`c₁ = 1` and `c₂`), denominator-free null-mode action, complete two-grid
  eigenpair theorems, single-step optimal weight `ω = 2 / 3` (`|λ_k(R^{TG})| ≤ 1 / 3` and unique
  minimax optimality), two-step spectrum, Lemma 1 (`3(sin⁴ x + cos⁴ x) - 2(sin⁶ x + cos⁶ x) = 1`),
  exact-solver annihilation `λ_k(R^{TG}) = 0` and `(R^{TG})² = 0` for `(ω₁, ω₂) = (1, 1 / 2)`,
  Section 4 modal error equation after `m ≥ 1` iterations, and a concrete `n = 5` (`p = 1`) witness.
- `Papers/arxiv_2101_12005/IterativeSolverAndSpectrum.lean`: Grid boundary coordinates `x₀ = 0`
  and `x_{n-1} = 1`, eigenvector non-vanishing, matrix-splitting and `Matrix.weightedJacobiMatrix`
  bridges, multi-step weighted-Jacobi and two-grid iterative recurrences (including 2-step exact
  convergence at `(ω₁, ω₂) = (1, 1 / 2)`), bridge to `Matrix.twoGridErrorMatrix`, unreduced
  two-grid eigenvalue quotient (with factor-`2` counterexample for `\eqref{eqn:twogrideigenvalue}`),
  single-step `ω = 2 / 3` strict interior bounds, and Section 4 eigenbasis completeness and
  counterexamples.
- `Papers/arxiv_2101_12005/ExactSolverAndMultigrid.lean`: Sharp 1-iteration symmetric kernel
  characterization (`mulVec_twoGridMatrix_exact_weights_eq_zero_iff`) and `R^{TG}(1, 1/2) ≠ 0`
  disproof for `n ≥ 5`, plus dyadic W-cycle (`wCycleMatrix`) and 3-grid V-cycle
  (`threeGridVCycleMatrix`) iteration matrix spectra and nilpotency/non-nilpotency.
- `Papers/arxiv_2101_12005/OscillatorySmootherComparison.lean`: Oscillatory smoother comparison for
  `n = 33` (including `k = 21` and `k = 31` bounds and Figure 1 band signs).
- `Papers/arxiv_2101_12005/MultigridCycleSolver.lean`: Recursive affine multigrid cycle solver
  (`dyadicMGUpdate`), dyadic W-cycle 2-step exactness vs. 3-grid V-cycle non-nilpotency on
  `n = 9`, and joint non-vacuity witnesses across `n = 5, 9, 33`.
