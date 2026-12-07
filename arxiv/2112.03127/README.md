# Schur's Theorem in Integer Lattices (`arXiv:2112.03127v4`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Vishal Balaji, Andrew Lott, and Alex Rice, *"Schur's theorem in integer
lattices"*, `arXiv:2112.03127v4` (*Involve* **15** (2022), 857–884).

## Formalization Notes

Source paper: Vishal Balaji, Andrew Lott, and Alex Rice, *"Schur's theorem in integer lattices"*,
`arXiv:2112.03127v4` (https://arxiv.org/abs/2112.03127; *Involve* **15** (2022), 857–884,
DOI: https://doi.org/10.2140/involve.2022.15.857).

### 1. Theorem 1.4 at the Boundary Case $k = 1$

1. **Source location**: `SchurLatticeREVISED2.tex`
   (`arXiv:2112.03127v4`), Section 1, Theorem 1.4, lines 99–104.
2. **Note**: Theorem 1.4 states: *"Suppose $N, r, k \in \mathbb{N}$. If
   $N \ge R_r(k) - 1$, then every $r$-coloring of $[N]$ yields a monochromatic solution to
   $x_1 + \cdots + x_{k-1} = x_k$."* Under the paper's positive-integer convention
   $\mathbb{N} = \{1, 2, \dots\}$ (lines 80, 85), take $N = 1$, $r = 1$, and $k = 1$. Since the
   complete graph $K_1$ already contains a complete subgraph on $1$ vertex, $R_1(1) = 1$, so
   $N = 1 \ge R_1(1) - 1 = 0$ holds. However, at $k = 1$, the equation
   $\sum_{\ell=1}^{k-1} x_\ell = x_k$ has an empty left-hand sum $0 = x_1$, which admits no
   solution $x_1 \in [1] = \{1\}$. In the proof on line 104, the endpoint difference
   $i_k - i_1 = i_1 - i_1 = 0$ does not belong to $[N]$.
3. **Compiling Lean counterexample**:
   `Papers.arxiv_2112_03127.not_one_dim_schur_at_k_eq_one` in
   `Papers/arxiv_2112_03127/OneDimBounds.lean` jointly verifies $1 \le N$, $1 \le r$, $1 \le k$,
   and `SimpleGraph.multicolorCliqueRamsey (fun _ : Fin r ↦ k) - 1 ≤ N` at $(N, r, k) = (1, 1, 1)$
   while exhibiting a $1$-coloring of $[1]$ admitting no monochromatic $1$-variable Schur solution
   (both on `Finset.Icc 1 N` and on `Papers.arxiv_2112_03127.latticeBox 1 N`). See also
   `Papers.arxiv_2112_03127.not_isLatticeSchurRamsey_at_k_eq_one`.
4. **Sharp amended theorem**:
   `Papers.arxiv_2112_03127.exists_mono_schur_icc_of_ramsey_sub_one_le` and
   `Papers.arxiv_2112_03127.isLatticeSchurRamsey_one_one_of_ramsey_sub_one_le` in
   `Papers/arxiv_2112_03127/OneDimBounds.lean` establish Theorem 1.4 with the sharp hypothesis
   $2 \le k$ (for every $r \in \mathbb{N}$, including $r = 0$). Note that Theorem 1.5
   (lines 113–115) assumes $k \ge d + 1$ with $d \in \mathbb{N}_{>0}$ (`1 ≤ d`),
   which automatically implies $k \ge 2$ and therefore requires no modification.

## Source & Attribution

- **Title**: *Schur's theorem in integer lattices*
- **Author(s)**: Vishal Balaji, Andrew Lott, Alex Rice
- **Copyright**: Copyright © 2021 Vishal Balaji, Andrew Lott, Alex Rice (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.03127 (`arXiv:2112.03127`, version `arXiv:2112.03127v4`); DOI: https://doi.org/10.2140/involve.2022.15.857; *Involve* **15** (2022), 857–884
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, propositions, theorems, corollaries, CNF encodings, and planar computational
results in `SchurLatticeREVISED2.tex` (`arXiv:2112.03127v4`) —
including the three counterexample colorings in Figures 1–3 (`6by6counterexample.png`,
`17by17counterexample.png`, `48by48counterexample.png`) and the exact planar evaluations
$S^*_2(2, 3) = 7$, $S^*_2(3, 3) = 18$, and $S^*_2(4, 3) \ge 49$ — are formalized inside
`namespace Papers.arxiv_2112_03127` under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with no external megatheorems and no unproved conjecture
hypotheses.

Literature examples mentioned purely as historical remarks in Section 1 (such as Heule's
petabyte SAT computation $S(5) = 161$ and the three-color formula $S(3, k) = k^3 - k^2 - k - 1$
of Boza, Marín, Revuelta, and Sanz) are background context rather than proved results of the
source paper; classical Schur numbers `Nat.schurNumber` and multicolor graph Ramsey numbers
`SimpleGraph.multicolorCliqueRamsey` are reused directly from `PaperLib`. One boundary edge
case at $k = 1$ in Theorem 1.4 is documented with a compiling counterexample and
sharp $2 \le k$ hypothesis in `## Formalization Notes`.

## Module Map

- [`Papers/arxiv_2112_03127.lean`](Papers/arxiv_2112_03127/): Top-level umbrella module exporting
  the formalization.
- [`Defs.lean`](Papers/arxiv_2112_03127/Defs.lean): Integer lattice boxes $[N]^d \subseteq \mathbb{Z}^d$ (`latticeBox`),
  $k$-variable Schur solutions (`IsSchurSolution`), $j$-nondegenerate Schur $k$-configurations
  over $\mathbb{Z}$ / $\mathbb{Q}$ / $\mathbb{R}$ (`IsNondegenSchur`), monochromatic
  configurations (`HasMonoNondegenSchur`), and modified Schur numbers $S_{d,j}(r, k)$
  (`modifiedSchurNumber`) and $S^*_d(r, k)$ (`maxModifiedSchurNumber`) (Sections 1, 2, and 4).
- [`OneDimBounds.lean`](Papers/arxiv_2112_03127/OneDimBounds.lean): Classical Schur's theorem,
  multicolor Ramsey's theorem and $R_r(k)$ (`SimpleGraph.multicolorCliqueRamsey`),
  Theorem 1.4 with its $k = 1$ counterexample and sharp $2 \le k$ proof,
  generalized Schur numbers $S(r, k)$ (`generalizedSchurNumber`), diagonal invariance
  $S_{d,0}(r, k) = S(r, k)$, and Proposition 2.2 (`modifiedSchurNumber_succ_le_of_exists`) (Sections 1 and 2).
- [`MainTheorem.lean`](Papers/arxiv_2112_03127/MainTheorem.lean): Discrete moment curve $y_i = (i, i^2, \dots, i^d)$
  (`momentCurve`), consecutive Vandermonde row-difference matrix (`momentDiffMatrix`), determinant
  identity $\det(A) = \det(V)$ (`det_momentDiffMatrix_eq_det_vandermonde`) and polynomial-root
  nonsingularity (`vandermonde_mulVec_eq_zero_of_injective`), Theorem 1.5 (`hasMonoNondegenSchur_of_ramsey_pow_sub_one_le` and
  `maxModifiedSchurNumber_le_ramsey_pow_sub_one`), and Corollary 2.3
  (`modifiedSchurNumber_le_ramsey_pow_sub_one` and
  `modifiedSchurNumber_le_ramsey_pow_sub_one_of_le_min`) (Sections 1–3).
- [`SatEncoding.lean`](Papers/arxiv_2112_03127/SatEncoding.lean): Propositional CNF encoding (`Std.Sat.CNF`) of lattice
  Schur avoidance (`\eqref{iffexp}`): color-bit valuations $\phi_m(p)$ (`schurColoringValuation`,
  `coloringOfValuation`), at-most-one-color clauses $\mathcal{D}$ (`atMostOneColorCNF`),
  configuration family $\mathcal{F}$ (`nondegenSchurFinset`, `nondegenSchurSetFamily`), avoidance
  clauses $\mathcal{C}_p$ and $\mathcal{C}$ (`configClauseCNF`, `noMonoConfigCNF`), and combined
  formula $\mathcal{D} \land \mathcal{C}$ (`schurLatticeCNF`) with satisfiability and
  unsatisfiability characterizations of $S_{d,j}(r, k)$ (Section 4).
- [`TwoColors.lean`](Papers/arxiv_2112_03127/TwoColors.lean): Planar CNF benchmarks on $[2]^2$ and $[3]^2$, algebraic
  formalization of Figure 1 (`fig1Coloring` on $[6]^2$), and forced-color proof on $[7]^2$
  establishing $S^*_2(2, 3) = 7$ (`maxModifiedSchurNumber_two_two_three`) (Section 4).
- [`ThreeColorsCertA.lean`](Papers/arxiv_2112_03127/ThreeColorsCertA.lean),
  [`ThreeColorsCertB.lean`](Papers/arxiv_2112_03127/ThreeColorsCertB.lean),
  [`ThreeColorsCert.lean`](Papers/arxiv_2112_03127/ThreeColorsCert.lean): Packed 31-bit unit-propagation and case-split
  refutation certificate and kernel-checked verifier (`runThreeColorCert_valid`) for
  $3$-colorings of $[18]^2$ (Section 4).
- [`ThreeColors.lean`](Papers/arxiv_2112_03127/ThreeColors.lean): Figure 2 counterexample (`fig2Coloring` on $[17]^2$)
  together with soundness of `runThreeColorCert` on $[18]^2$, establishing $S^*_2(3, 3) = 18$
  (`maxModifiedSchurNumber_two_three_three`) (Section 4).
- [`FourColors.lean`](Papers/arxiv_2112_03127/FourColors.lean): Figure 3 counterexample (`fig3Coloring` on $[48]^2$) and
  bitwise row-mask verification establishing $S^*_2(4, 3) \ge 49$
  (`fortyNine_le_maxModifiedSchurNumber_two_four_three`) (Section 4).
