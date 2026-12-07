# Solving Linear Tensor Equations II: Including Parity Odd Terms in $4$-Dimensions (`arXiv:2112.07975v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of Damianos Iosifidis, *"Solving Linear Tensor
Equations II: Including Parity Odd Terms in $4$-dimensions"* (`arXiv:2112.07975v1`, submitted
2021-12-15).

## Formalization Notes

All references below are to the compiled LaTeX source
`Solving_Linear_Tensor_Equations_II-Including_the_Parity_Odd_Terms.tex`
of Damianos Iosifidis, *"Solving Linear Tensor Equations II: Including Parity Odd Terms in
$4$-dimensions"* (`arXiv:2112.07975v1`, submitted 2021-12-15). Each discrepancy below is a minor sign,
index-ordering, or typographical misprint in intermediate expressions of the preprint; the
underlying derivation method and main uniqueness/inversion theorem hold once these expressions are
corrected as formalized in `Papers/arxiv_2112_07975/`.

### 1. Appendix A: Entries and Labels of the $4 \times 4$ Trace Matrix $\Gamma$ (lines 361–367)

- **Source location**: Appendix A (lines 361–367) in `arXiv:2112.07975v1` (submitted 2021-12-15).
- **Note**:
  1. In rows $1$–$3$ of $\Gamma$, the printed scalar $a_i$ combinations permute the contractions
     of the six index-permuted terms $a_1 N_{\alpha\mu\nu} + a_2 N_{\nu\alpha\mu} +
     a_3 N_{\mu\nu\alpha} + a_4 N_{\alpha\nu\mu} + a_5 N_{\nu\mu\alpha} + a_6 N_{\mu\alpha\nu}$
     differently from the contractions of Eq. (4) (lines 114–120) with $g^{\alpha\mu}$,
     $g^{\alpha\nu}$, and $g^{\mu\nu}$. Specifically:
     - Contracting Eq. (4) with $g^{\alpha\mu}$ yields
       $(a_1 + a_6) N^{(1)}_\nu + (a_3 + a_4) N^{(2)}_\nu + (a_2 + a_5) N^{(3)}_\nu$
       (whereas line 361 prints $(a_1 + a_3), (a_2 + a_4), (a_5 + a_6)$).
     - Contracting Eq. (4) with $g^{\alpha\nu}$ yields
       $(a_2 + a_4) N^{(1)}_\mu + (a_1 + a_5) N^{(2)}_\mu + (a_3 + a_6) N^{(3)}_\mu$
       (whereas line 362 prints $(a_2 + a_5), (a_1 + a_6), (a_3 + a_4)$).
     - Contracting Eq. (4) with $g^{\mu\nu}$ yields
       $(a_3 + a_5) N^{(1)}_\alpha + (a_2 + a_6) N^{(2)}_\alpha + (a_1 + a_4) N^{(3)}_\alpha$
       (whereas line 363 prints $(a_5 + a_6), (a_3 + a_4), (a_1 + a_2)$).
  2. On line 363, the $(3,3)$ entry is printed with the duplicate label $\gamma_{31}$ in place of
     $\gamma_{33}$.
  3. On line 366, the literal source prints
     $\gamma_{14} = c_1 + 4c_2 + c_3 - b_{12} - b_{13} - b_{21} - b_{23} - b_{31} - b_{33}$
     (omitting $-b_{11}$, inserting $-b_{12}$, and flipping the signs of $+b_{13}$, $+b_{21}$,
     and $+b_{33}$) and
     $\gamma_{24} = 4c_1 + c_2 + c_3 + b_{11} + b_{22} - b_{12} - b_{21} - b_{31} - b_{32}$
     (flipping the sign of $+b_{31}$ to $-b_{31}$). Contracting the $b_{kl} M^{(k)}$ terms in
     Eq. (4) with $g^{\alpha\mu}$ and $g^{\alpha\nu}$ via
     $g^{\mu\nu} M^{(1)}_{\mu\nu\alpha} = -g^{\mu\nu} M^{(2)}_{\mu\nu\alpha} =
     g^{\mu\nu} M^{(3)}_{\mu\nu\alpha} = -M_\alpha$ (line 107) instead gives
     $\gamma_{14} = c_1 + 4c_2 + c_3 - b_{11} + b_{13} + b_{21} - b_{23} - b_{31} + b_{33}$ and
     $\gamma_{24} = 4c_1 + c_2 + c_3 + b_{11} - b_{12} - b_{21} + b_{22} + b_{31} - b_{32}$.
- **Counterexample and formalization**:
  - `Papers.arxiv_2112_07975.paperTraceMatrix` (`Papers/arxiv_2112_07975/Matrices.lean`) preserves
    the literal printed Appendix A matrix, and both
    `Papers.arxiv_2112_07975.counterexample_appendixA_paperTraceMatrix` (`a = (0, 0, 1, 0, 0, 0)`)
    and `Papers.arxiv_2112_07975.counterexample_appendixA_paperTraceMatrix_bmat` (`b_{11} = 1`)
    in `Papers/arxiv_2112_07975/Witnesses.lean` prove on $4$-dimensional Minkowski spacetime that
    `paperTraceMatrix` disagrees with the first metric contraction of Eq. (4).
  - `Papers.arxiv_2112_07975.traceMatrix` (`Papers/arxiv_2112_07975/Matrices.lean`) records the
    corrected matrix, and `Papers.arxiv_2112_07975.traceMatrix_mulVec_traceVec`
    (`Papers/arxiv_2112_07975/Contractions.lean`) proves $\Gamma X = Y$ identically.

### 2. Cyclic Permutations in the $S_3$-Permuted System (Eqs. (25)–(26), lines 226–227)

- **Source location**: Section 3, Eqs. (25)–(26) of the $S_3$-permuted system Eqs. (24)–(29)
  (lines 226–227) in `arXiv:2112.07975v1` (submitted 2021-12-15).
- **Note**: Applying the cyclic index substitutions
  $(\alpha, \mu, \nu) \mapsto (\nu, \alpha, \mu)$ and
  $(\alpha, \mu, \nu) \mapsto (\mu, \nu, \alpha)$ to the six scalar terms
  $a_1 N_{\alpha\mu\nu} + a_2 N_{\nu\alpha\mu} + a_3 N_{\mu\nu\alpha} + a_4 N_{\alpha\nu\mu} +
  a_5 N_{\nu\mu\alpha} + a_6 N_{\mu\alpha\nu}$ of Eq. (24) (line 225) yields
  $$a_3 N_{\alpha\mu\nu} + a_1 N_{\nu\alpha\mu} + a_2 N_{\mu\nu\alpha} +
    a_6 N_{\alpha\nu\mu} + a_4 N_{\nu\mu\alpha} + a_5 N_{\mu\alpha\nu}$$
  in Eq. (25) (line 226) and
  $$a_2 N_{\alpha\mu\nu} + a_3 N_{\nu\alpha\mu} + a_1 N_{\mu\nu\alpha} +
    a_5 N_{\alpha\nu\mu} + a_6 N_{\nu\mu\alpha} + a_4 N_{\mu\alpha\nu}$$
  in Eq. (26) (line 227). Lines 226–227 instead print $a_4 N_{\mu\alpha\nu} + a_5 N_{\alpha\nu\mu} +
  a_6 N_{\nu\mu\alpha}$ on line 226 and $a_4 N_{\nu\mu\alpha} + a_5 N_{\mu\alpha\nu} +
  a_6 N_{\alpha\nu\mu}$ on line 227, reversing the cyclic order of $(a_4, a_5, a_6)$.
- **Counterexample and formalization**:
  - `Papers.arxiv_2112_07975.counterexample_cyclic_perm_eq14`
    (`Papers/arxiv_2112_07975/Witnesses.lean`) proves on $4$-dimensional Minkowski spacetime that
    the printed scalar combination on line 226 disagrees with `perm1Op` applied to Eq. (22).
  - `Papers.arxiv_2112_07975.systemRow` and `Papers.arxiv_2112_07975.systemMatrix`
    (`Papers/arxiv_2112_07975/Matrices.lean`) use the permutation-consistent entries, verified in
    `Papers.arxiv_2112_07975.systemMatrix_mulVec_Nvec` (`Papers/arxiv_2112_07975/System.lean`).

### 3. Sign of the Trace-Correction Term in $\breve{B}_{\alpha\mu\nu}$ (Eqs. (10) and (32), lines 166 and 245)

- **Source location**: Section 3, Theorem 1 (Eq. (10), line 166) and proof (Eq. (32), line 245) in
  `arXiv:2112.07975v1` (submitted 2021-12-15).
- **Note**: In the contracted equation (Eq. (30), lines 234–235), the trace terms
  $+2(-1)^{s+1}[\dots] N^{(i)}_{[\beta} g_{\gamma]\nu}$ appear on the left-hand side. Moving them
  to the right-hand side multiplies by $-1$, changing $+2(-1)^{s+1}$ to $+2(-1)^s$. Lines 166 and
  245 instead retain a minus sign and print $-2(-1)^s$.
- **Counterexample and formalization**:
  - `Papers.arxiv_2112_07975.counterexample_breveB_sign`
    (`Papers/arxiv_2112_07975/Witnesses.lean`) proves on $4$-dimensional Minkowski spacetime
    (`s = 1`, `a = (1, 0, 0, 0, 0, 0)`, `b_{21} = b_{31} = 1`) that the formula with $-2(-1)^s$
    disagrees with `breveB` (and hence with row $6$ of $A\mathcal{N} = \mathcal{B}$).
  - `Papers.arxiv_2112_07975.breveB` (`Papers/arxiv_2112_07975/System.lean`) uses $+2(-1)^s$.

### 4. Metric Index Order in $\bar{B}_{\alpha\mu\nu}$ (Eqs. (11) and (41), lines 169 and 292)

- **Source location**: Section 3, Theorem 1 (Eq. (11), line 169) and proof (Eq. (41), line 292) in
  `arXiv:2112.07975v1` (submitted 2021-12-15).
- **Note**: Contracting Eq. (22) with
  $\varepsilon^{\alpha\nu}_{\;\;\;\;\beta\gamma}$ and relabeling $(\beta, \gamma) \mapsto
  (\alpha, \nu)$ produces the antisymmetrized metric combination $B^{(j)}_{[\alpha} g_{\nu]\mu} =
  \tfrac{1}{2}(B^{(j)}_\alpha g_{\nu\mu} - B^{(j)}_\nu g_{\alpha\mu})$, matching the
  $(\alpha, \nu)$-antisymmetry of $\varepsilon^{\beta\gamma}_{\;\;\;\;\alpha\nu}
  \hat{B}_{\beta\mu\gamma}$. Lines 169 and 292 print $B^{(j)}_{[\alpha} g_{\mu]\nu}$ instead.
- **Counterexample and formalization**:
  - `Papers.arxiv_2112_07975.counterexample_barB_index`
    (`Papers/arxiv_2112_07975/Witnesses.lean`) proves on $4$-dimensional Minkowski spacetime
    (`s = 1`, `a = (1, 0, 0, 0, 0, 0)`, `b_{21} = b_{31} = 1`) that using
    $B^{(j)}_{[\alpha} g_{\mu]\nu}$ disagrees with `barB` (and hence with row $9$ of
    $A\mathcal{N} = \mathcal{B}$).
  - `Papers.arxiv_2112_07975.barB` (`Papers/arxiv_2112_07975/System.lean`) uses
    $B^{(j)}_{[\alpha} g_{\nu]\mu}$.

### 5. Circular Right-Hand Side Symbol in $\mathring{B}_{\alpha\mu\nu}$ (Eqs. (12) and (42), lines 172 and 296)

- **Source location**: Section 3, Theorem 1 (Eq. (12), line 172) and proof (Eq. (42), line 296) in
  `arXiv:2112.07975v1` (submitted 2021-12-15).
- **Note**: Contracting Eq. (22) with
  $\varepsilon^{\mu\nu}_{\;\;\;\;\beta\gamma}$ and relabeling $(\beta, \gamma) \mapsto (\mu, \nu)$
  applies $\varepsilon^{\beta\gamma}_{\;\;\;\;\mu\nu}$ to $\hat{B}_{\alpha\beta\gamma}$. Lines
  172 and 296 print $\varepsilon^{\beta\gamma}_{\;\;\;\;\mu\nu} \mathring{B}_{\alpha\beta\gamma}$,
  repeating $\mathring{B}$ on the right-hand side of its own definition.
- **Counterexample and formalization**:
  - `Papers.arxiv_2112_07975.counterexample_ringB_circular`
    (`Papers/arxiv_2112_07975/Witnesses.lean`) proves on $4$-dimensional Minkowski spacetime that
    replacing $\hat{B}$ by $0$ (a trivial fixed point of the circular expression) fails row $12$
    of $A\mathcal{N} = \mathcal{B}$.
  - `Papers.arxiv_2112_07975.ringB` (`Papers/arxiv_2112_07975/System.lean`) contracts
    $\hat{B}_{\alpha\beta\gamma}$.

### 6. Typographical Row/Column Indices in Matrix $A$ (Eq. (5), lines 126–127, 137–138) and Appendix B (line 382)

- **Source location**: Section 3, Eq. (5) (lines 126–127, 137–138) and Appendix B
  (line 382) in `arXiv:2112.07975v1` (submitted 2021-12-15).
- **Note**:
  1. In Eq. (5), several entries in rows $2$, $3$, $13$, and $14$ are typeset with
     mismatched row subscripts: $\alpha_{1,12}$ in row $2$ (line 126),
     $\alpha_{1,12}\dots\alpha_{1,15}$ in row $3$ (line 127), $\alpha_{14,4}\dots\alpha_{14,9}$ and
     $\alpha_{1,10}\dots\alpha_{1,15}$ in row $13$ (line 137), and $\alpha_{11}\dots\alpha_{1,10}$ in
     row $14$ (line 138).
  2. On line 382 of Appendix B, the thirteenth entry of row $15$ is typeset as $\alpha_{15,3}=0$
     instead of $\alpha_{15,13}=0$ ($\alpha_{15,3}$ was already listed on line 379).
- **Formalization**: `Papers.arxiv_2112_07975.systemRow` and `Papers.arxiv_2112_07975.systemMatrix`
  (`Papers/arxiv_2112_07975/Matrices.lean`) index all $15 \times 15$ entries consistently from
  the $15$ derived equations.

## Source & Attribution

- **Title**: *Solving Linear Tensor Equations II: Including Parity Odd Terms in $4$-dimensions*
- **Author**: Damianos Iosifidis
- **Copyright**: Copyright © 2021 Damianos Iosifidis (retained under CC BY 4.0)
- **Source**: <https://arxiv.org/abs/2112.07975v1> (`arXiv:2112.07975v1`, submitted 2021-12-15)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  <https://creativecommons.org/licenses/by/4.0/> (legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: As set forth in Section 5 of the Creative Commons Attribution 4.0
  International Public License (<https://creativecommons.org/licenses/by/4.0/legalcode>), the
  source work and this adapted formalization are provided as-is without warranties or
  representations of any kind.
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2112_07975.lean` and
  `Papers/arxiv_2112_07975/*.lean`) and accompanying documentation (`README.md`) constitute an
  AI-generated formalization adapted from the source preprint, translating its definitions, matrix
  constructions, contraction identities, and uniqueness/inversion proofs into Lean 4. No endorsement
  by or affiliation with the original author is implied.

## Mathematical Scope

This formalization models the algebraic tensor problem of Sections 2–3 and Appendices A–C of
`arXiv:2112.07975v1` (submitted 2021-12-15) on any $4$-dimensional oriented real vector space
`(V, g, o)` equipped with a symmetric nondegenerate bilinear form `g` of negative index
`s = QuadraticMap.sigNeg g.toQuadraticMap` and an orientation `o : Orientation ℝ V (Fin 4)`,
together with its pointwise lift to rank-$3$ covariant tensor fields on any $4$-dimensional
oriented smooth pseudo-Riemannian manifold `(M, g, o)` via
`TauCeti.Manifold.ContMDiffNondegenerateMetric` and `TauCeti.Manifold.Orientation`:

- **Oriented pseudo-Riemannian volume form**
  (`PaperLib.Geometry.PseudoRiemannian.VolumeForm`): constructs the canonical Levi-Civita
  volume form `LinearMap.BilinForm.volumeForm` on any finite-dimensional oriented space `(V, g, o)`,
  proves Sylvester pseudo-orthonormal frame existence and the signed Gram determinant identity
  $\varepsilon(u)\varepsilon(v) = (-1)^s \det(g(u_i, v_j))$, establishes the $1$-, $2$-, and
  $3$-index metric contraction formulas, and lifts `volumeForm` to a smooth top-degree differential
  form on oriented pseudo-Riemannian manifolds.
- **30-parameter linear tensor equation and exact solution** (`Papers.arxiv_2112_07975`):
  formalizes the three metric traces $N^{(1)}, N^{(2)}, N^{(3)}$, the three parity-odd Levi-Civita
  dualizations $M^{(1)}, M^{(2)}, M^{(3)}$, the axial pseudo-trace $M = N^{(4)}$, the
  $30$-parameter linear tensor operator `linearTensorOp`, the $4 \times 4$ trace-elimination
  system $\Gamma X = Y$, the $15 \times 15$ permutation-and-dual system $A\mathcal{N} = \mathcal{B}$,
  the main theorem and its homogeneous corollary (`existsUnique_linearTensorOp_eq`,
  `linearTensorOp_eq_iff_eq_solutionN`, `eq_zero_of_linearTensorOp_eq_zero`), and their pointwise
  manifold lifts (`existsUnique_linearTensorOp_eq_manifold`,
  `eq_zero_of_linearTensorOp_eq_zero_manifold`) under $\det(\Gamma) \neq 0$ and $\det(A) \neq 0$.
- **Parity invariance, intended-domain non-vacuity, and formalization notes counterexamples**: establishes
  invariance of `linearTensorOp` and `solutionN` under simultaneous orientation reversal `o ↦ -o`
  and pseudo-scalar negation `(bmat, b, c) ↦ (-bmat, -b, -c)`, instantiates the full theorem on
  $4$-dimensional Minkowski spacetime $(\mathbb{R}^4, \eta, o_{\mathrm{std}})$ (`s = 1`) with
  coupled parity-even and parity-odd parameters, and provides compiling counterexamples on
  $4$-dimensional Minkowski spacetime for the typographical discrepancies in the preprint.

## Module Overview

| Module | Source correspondence (`arXiv:2112.07975v1`, submitted 2021-12-15) | Main declarations |
|:--- |:--- |:--- |
| `PaperLib.Geometry.PseudoRiemannian.VolumeForm` | Levi-Civita pseudo-tensor contractions (lines 101–107, 232, 411) | `LinearMap.BilinForm.volumeForm`, `volumeForm_mul_volumeForm`, `sum_volumeForm_one_contraction`, `sum_volumeForm_two_contraction`, `sum_volumeForm_three_contraction`, `ContMDiffNondegenerateMetric.volumeForm` |
| `Papers.arxiv_2112_07975.Matrices` | Section 3 (Eqs. (5)–(6)), Appendices A–B (lines 358–383) | `traceMatrix`, `paperTraceMatrix`, `systemRow`, `systemMatrix`, `signDiag4`, `signDiag15`, `traceMatrix_neg_pseudoScalars`, `systemMatrix_neg_pseudoScalars`, `det_ne_zero_of_rat_left_inv` |
| `Papers.arxiv_2112_07975.Defs` | Section 2 Definitions 1–2 (Eqs. (1)–(3), lines 93–108), Section 3 Eq. (4) (lines 114–120) | `perm1Op`–`perm5Op`, `trace1`–`trace3`, `traceFin3`, `parityDual1`–`parityDual3`, `parityDualFin3`, `axialTrace`, `linearTensorOp`, `linearTensorOp_apply`, `linearTensorOp_neg_orientation` |
| `Papers.arxiv_2112_07975.Contractions` | Section 2 (line 107), Section 3 Eqs. (17)–(21) (lines 179–211), Appendix C (lines 392–421) | `trace1_parityDual1`–`trace3_parityDual3`, `axialTrace_parityDual1`–`axialTrace_parityDual3`, `traceVec`, `traceMatrix_mulVec_traceVec`, `traceVec_eq_inv_mulVec`, `epsContract₁₂`, `epsContract₁₂_parityDual1`–`3`, `epsContract₁₂_perm1Op_parityDual1`–`3` |
| `Papers.arxiv_2112_07975.System` | Section 3 Theorem 1 (Eqs. (4)–(12), lines 112–175), Eqs. (22)–(48) (lines 213–323), Corollary (lines 339–341) | `hatB`, `breveB`, `barB`, `ringB`, `Nvec`, `Bvec`, `linearTensorOp_zero_traces_eq_hatB`, `systemMatrix_mulVec_Nvec`, `solutionN`, `linearTensorOp_eq_iff_eq_solutionN`, `existsUnique_linearTensorOp_eq`, `eq_zero_of_linearTensorOp_eq_zero`, `solutionN_neg_orientation`, `existsUnique_linearTensorOp_eq_manifold`, `eq_zero_of_linearTensorOp_eq_zero_manifold` |
| `Papers.arxiv_2112_07975.Witnesses` | Section 3 instantiation & Appendix A / Section 3 formalization notes checks | `sigNeg_minkowskiBilin`, `det_sampleTraceMatrix_ne_zero`, `det_sampleSystemMatrix_ne_zero`, `minkowski_joint_nonvacuity`, `counterexample_appendixA_paperTraceMatrix`, `counterexample_appendixA_paperTraceMatrix_bmat`, `counterexample_cyclic_perm_eq14`, `counterexample_breveB_sign`, `counterexample_barB_index`, `counterexample_ringB_circular` |
| `Papers.arxiv_2112_07975` | Umbrella export | Re-exports all paper modules above |
