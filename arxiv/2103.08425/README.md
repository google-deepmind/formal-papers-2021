# Formalization of `arXiv:2103.08425v1`: Disorder Solutions for the Free Energy of Ising-Like Models

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All compiled items below refer to `main.tex` (`arXiv:2103.08425v1`,
Pavel V. Khrapov, *"Disorder solutions for the free energy of the Ising-like models"*). Each
discrepancy below is formally verified under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) in `namespace Papers.arxiv_2103_08425` alongside the sharp intended version.

1. **Missing simplex constraint in $\mathcal{S}_\nu$ set-builder definition (``, `main.tex:727`, `arXiv:2103.08425v1`)**:
   - *Source text*: Defines the $\nu$-dimensional unit simplex $\mathcal{S}_\nu$ as
     `{t = (t_1, t_2, ..., t_\nu) \in \mathcal{L}_\nu : t_i = 0, 1, i = 1, 2, ..., \nu}` and
     immediately equates this with `{\omega^0, \omega^1, ..., \omega^\nu}` (`\nu + 1` sites).
   - *Discrepancy & repair*: Without the constraint $\sum_{i=1}^\nu t_i \le 1$, the set-builder
     expression defines the $2^\nu$-vertex unit hypercube $\Pi_\nu$ rather than the $(\nu + 1)$-vertex
     simplex. For every $\nu \ge 2$ and all lattice side lengths $L_i \ge 2$,
     `Papers.arxiv_2103_08425.simplex_setBuilder_ne_simplexSupport` proves under standard Lean
     axioms that the literal set-builder has cardinality $2^\nu \ne \nu + 1$ and contains the
     vertex $(1, 1, 0, \dots, 0) \notin \{\omega^0, \dots, \omega^\nu\}$. Adding the simplex bound
     $\sum_{i=1}^\nu t_i \le 1$ recovers the intended $(\nu + 1)$-element set
     `Papers.arxiv_2103_08425.simplexSupport`, proved in
     `Papers.arxiv_2103_08425.simplexSupport_eq_set`.

2. **2D cube rank typography and numerical-example parameter labels (``, `main.tex:1485`, `main.tex:1526-1529`, `arXiv:2103.08425v1`)**:
   - *Source text*: Line `1485` writes `r = 2` alongside
     `\Omega = \{\omega^0, \omega^1, \omega^2, \omega^3\}` (`|\Omega| = 4`), and lines `1526-1529`
     list the 2D cube example parameters as `W_0 = 1, W_1 = 9, W_2 = 0.03, W_3 = 2.4`.
   - *Discrepancy & repair*: For the 2D unit cube $\Pi_2$, the reduced-support rank is
     $r = |\Omega| - 1 = 2^2 - 1 = 3$ (not $2$; proved by
     `Papers.arxiv_2103_08425.cube2D_rank_eq_three`), matching the 8-equation system in Section 4.1.
     In the eigenvector parameterization `(2D_eigenvector_1)`–`(2D_eigenvector_2)` (`main.tex:1487-1506`),
     the four weights are indexed `(W_0, W_1, W_3, W_4)` (`W_2` does not appear). Evaluating the
     model with `W_0 = 1, W_1 = 9, W_3 = 0.03, W_4 = 2.4` (`Papers.arxiv_2103_08425.cube2DExampleProfile`)
     reproduces all nine numerical outputs in `` (`main.tex:1532-1543`),
     certified in `Papers.arxiv_2103_08425.cube2D_example_values`.

3. **3D even-spin cube Example 2 eigenvector weights mismatch (``, ``, `main.tex:2199-2226`, `arXiv:2103.08425v1`)**:
   - *Source text*: Lines `2205-2206` specify `W_i = 1` for $i \notin \{1, 14\}$ and `W_1 = W_{14} = 2`
     together with $K_{\omega^3,\omega^7} = K_{\omega^5,\omega^7} = K_{\omega^6,\omega^7} = 1$ (all
     other free couplings $0$), while `` (`main.tex:2216-2226`) reports
     $K_{\omega^3,\omega^5} = K_{\omega^3,\omega^6} = K_{\omega^5,\omega^6} = -0.468886918524$, all
     other derived couplings equal to $0$, $\lambda_{\max} = 4.932346950116$, and
     $-f/(k_B T) = 1.595814929567$.
   - *Discrepancy & repair*: Under the printed weights `W_1 = W_{14} = 2` (other `W_i = 1`),
     `Papers.arxiv_2103_08425.example_3D_even_2_nonvacuous` first verifies that all standing
     hypotheses of Section 4.4 hold jointly, and
     `Papers.arxiv_2103_08425.example_3D_even_2_refuted_for_W1_W14_eq_2` proves under standard Lean
     axioms for all lattice dimensions $L_0 \ge 3, L_1 \ge 2, L_2 \ge 2$ that
     $K_{\omega^0,\omega^2} = -\ln(2)/8 \ne 0$ and $K_{\omega^3,\omega^5} \ne K_{\omega^3,\omega^6}$.
     Setting uniform weights $W_i = 1$ for all $i = 0, \dots, 15$ (`example3DEven2WeightsOnes`) gives
     the exact closed form $K_{\omega^3,\omega^5} = K_{\omega^3,\omega^6} = K_{\omega^5,\omega^6} =
     \frac{1}{4}\ln(\cosh 1 / \cosh 3)$ (all other derived couplings $0$) and
     $\lambda_{\max} = 2 \exp(\frac{3}{4}\ln(\cosh 1 / \cosh 3)) \cosh 3$, certified to match
     `` in `Papers.arxiv_2103_08425.example_3D_even_2_ones_derivedCoupling`,
     `example_3D_even_2_ones_lambdaMax`, and `example_3D_even_2_ones_numerical`.

## Source & Attribution

- **Title**: *Disorder solutions for the free energy of the Ising-like models*
- **Author(s)**: Pavel V. Khrapov
- **Copyright**: Copyright © 2021 Pavel V. Khrapov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.08425 (`arXiv:2103.08425v1`); arXiv cond-mat.stat-mech (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This project formalizes all sections, constructions, theorems, remarks, closed-form comparisons,
and certified numerical examples (including Tables 1 and 2) of `main.tex`
(`arXiv:2103.08425v1`) inside `namespace Papers.arxiv_2103_08425`.

- **Source Discrepancies (`## Formalization Notes`)**: Three localized typographic/parameter discrepancies in
  `main.tex` (``, ``, and ``) are proved and
  repaired in Lean alongside their exact intended statements; see [Formalization Notes](#formalization-notes).

## Canonical Shared Foundations

The formalization reuses shared carriers and results from `Mathlib`, `TauCeti`, and `PaperLib`:
- Spin products and identities (`isingSpin`, `isingSpinProd`, `isingSpinProd_mul`,
  `isingSpinProd_sq`) from `PaperLib.Probability.StatisticalMechanics.IsingCorrelation` and
  `PaperLib.Probability.StatisticalMechanics.IsingModel`.
- Transfer-matrix irreducibility, primitivity, Perron root characterizations, and Perron–Frobenius
  asymptotics (`Matrix.IsIrreducible`, `Matrix.IsPrimitive`, `Matrix.perronRoot`,
  `Matrix.perronRoot_eq_of_isIrreducible_mulVec`, `Matrix.IsPrimitive.tendsto_pow_perronRoot_inv_smul`)
  from `Mathlib.LinearAlgebra.Matrix.Irreducible.Defs`,
  `PaperLib.LinearAlgebra.Matrix.PerronReducible`, and
  `PaperLib.LinearAlgebra.Matrix.PerronFrobeniusLimit`.
- Trace power formula (`Matrix.trace_pow_eq_sum_prod`) from `TauCeti.LinearAlgebra.Matrix.Trace.Pow`.
- Rigorous exponential remainder bounds (`Real.exp_bound`) from `Mathlib.Analysis.Complex.ExponentialBounds`.

## Module Map

- [`Papers/arxiv_2103_08425.lean`](Papers/arxiv_2103_08425/): root umbrella module exporting all 11
  submodules.
- [`LatticeModel.lean`](Papers/arxiv_2103_08425/LatticeModel.lean) (Sections 1–2.1): helical $\nu$-dimensional lattice
  `latticeIdx`, support `Support`, shift interior `phiSet`, multi-spin Hamiltonian
  `helicalHamiltonian`, partition function `helicalPartition`, elementary transfer matrix
  `transferMatrix`, exact trace identity `helicalPartition_eq_trace_pow`, primitivity
  `isPrimitive_transferMatrix`, and Perron–Frobenius thermodynamic limit `tendsto_freeEnergy_perronRoot`.
- [`DisorderGeneral.lean`](Papers/arxiv_2103_08425/DisorderGeneral.lean) (Section 2.2): Walsh–Hadamard difference matrix
  `hadamardDiffMatrix` and explicit inverse `hadamardDiffInv`, reduced eigenvector profile lift
  `liftedEigenvector`, explicit Perron root `disorderLambdaMax` and derived couplings
  `disorderDerivedCoupling`, eigenvector and Perron-root theorems (`transferMatrix_mulVec_liftedEigenvector`,
  `perronRoot_transferMatrix_disorder`), thermodynamic limit `tendsto_freeEnergy_disorder`, uniform
  growing-lattice limit `tendsto_freeEnergy_growingLattice`, and uniqueness
  `disorderCoupling_unique_of_eigenvector`.
- [`EvenSpinDisorder.lean`](Papers/arxiv_2103_08425/EvenSpinDisorder.lean) (Section 2.3): spin-flip central symmetry
  `IsCentSymmProfile`, `transferMatrix_flip`, `rhsVec_flip`, vanishing of odd-size couplings
  `disorderDerivedCoupling_odd_eq_zero`, and halved formula `disorderDerivedCoupling_even_eq_half_sum`.
- [`NumericalBounds.lean`](Papers/arxiv_2103_08425/NumericalBounds.lean): verified `expIvlQ` fixed-point Taylor intervals for
  `Real.exp`, `Real.log`, and `Real.sqrt`, plus $O(\log n)$-depth batch verifier `checkPow2`.
- [`SimplexModels.lean`](Papers/arxiv_2103_08425/SimplexModels.lean) (Section 3): $\nu$-D unit simplex `simplexSupport`,
  disproof `simplex_setBuilder_ne_simplexSupport` and repair `simplexSupport_eq_set`, general
  $W_1$-gauge invariance `simplex_gauge_invariance`, 2D checkerboard-triangular (`chess_K0_eq`,
  `chess_K1_eq`, `chess_K01_eq`, `chess_lambdaMax_eq`, `tendsto_freeEnergy_chess`, and paired
  reduction `chess_paired_K01_eq`), and 3D simplex (`simplex3D_K_eq`, `simplex3D_even_K_eq`,
  `tendsto_freeEnergy_simplex3D`).
- [`SimplexExamples.lean`](Papers/arxiv_2103_08425/SimplexExamples.lean) (Section 3.1): certified 2D checkerboard-triangular
  example `chess_example_values` and `chess_example_tendsto_freeEnergy`, $W_1$-gauge remark
  `chess_remark_gauge_invariance` and `chess_remark_W1_eq_3_values`, and exact algebraic and
  numerical equivalence with Wu (1985) (`wu1985_general_identities`, `wu1985_example_verification`).
- [`CubeModels.lean`](Papers/arxiv_2103_08425/CubeModels.lean) (Sections 4, 4.1–4.2): $\nu$-D unit cube `cubeSupport`,
  general and even-spin disorder theorems (`cube_eigenvector_eq`, `cube_perronRoot_eq`,
  `cube_tendsto_freeEnergy`, `cube_even_eq_half_sum`), 2D cube rank `cube2D_rank_eq_three`, explicit
  7-coupling and 3-coupling solutions, certified 2D example `cube2D_example_values`, and triangular
  reductions `remark_2D_triangular_reduction` and `remark_2D_even_triangular_reduction`.
- [`Cube3DModels.lean`](Papers/arxiv_2103_08425/Cube3DModels.lean) (Sections 4.3–4.4): 3D cube `cube3DSupport`, 16-weight
  eigenvector `cube3D_disorder_eigenvector`, thermodynamic limits `cube3D_tendsto_freeEnergy` and
  `cube3D_tendsto_freeEnergy_growingLattice`, even-spin reduction `cube3D_even_half_sum`, and
  Section 4.4 Example 2 (`example_3D_even_2_nonvacuous`, disproof
  `example_3D_even_2_refuted_for_W1_W14_eq_2`, and uniform-weight exact verification
  `example_3D_even_2_ones_numerical`).
- [`Cube3DTable1.lean`](Papers/arxiv_2103_08425/Cube3DTable1.lean) (Section 4.3 Table 1): kernel-certified verification of
  all 128 free parameters and 127 derived couplings in Table 1 (`table1_derivedCouplings_eq`,
  `table1_all_derivedCouplings_via_finset` within `≤ 1 / 10 ^ 12`), $\lambda_{\max}$ and free
  energy `table1_lambdaMax_and_freeEnergy`, and thermodynamic limits `table1_tendsto_freeEnergy` and
  `table1_tendsto_freeEnergy_growingLattice`.
- [`Cube3DTable2.lean`](Papers/arxiv_2103_08425/Cube3DTable2.lean) (Section 4.4 Example 1 & Table 2): even-spin Table 2
  verification certifying all 64 even free parameters equal `0`, all 64 odd derived couplings vanish
  identically (`table2_odd_derivedCouplings_eq_zero`), all 63 nonzero even derived couplings match
  Table 2 to `≤ 1 / 10 ^ 12` (`table2_all_derivedCouplings_close`), `table2_lambdaMax_and_freeEnergy`,
  and thermodynamic limits (`table2_tendsto_freeEnergy`, `table2_tendsto_freeEnergy_growingLattice`).
- [`AnnniModels.lean`](Papers/arxiv_2103_08425/AnnniModels.lean) (Section 5): $\nu$-D generalized ANNNI support
  `annniSupport` of cardinality $2^\nu + 2^{\nu - 1}$, shift set `annniSupport_phiSet_card`,
  general and even-spin disorder theorems (`annni_eigenvector_eq`, `annni_perronRoot_eq`,
  `annni_tendsto_freeEnergy`, `annni_even_eq_half_sum`), and concrete non-vacuity witness
  `annni_2D_nonvacuity`.
- [Formalization Notes](#formalization-notes): detailed summary of the three compiled-source discrepancies and their
  formal counterexamples and repairs.
