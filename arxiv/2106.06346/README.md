# Formalization of `arXiv:2106.06346`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Zhihong Xia and Tingjie Zhou, *Symmetry in $n$-body problem via group
representations* (`arXiv:2106.06346`), verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Symmetry in n-body problem via group representations*
- **Author(s)**: Zhihong Xia, Tingjie Zhou
- **Copyright**: Copyright © 2021 Zhihong Xia, Tingjie Zhou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.06346 (`arXiv:2106.06346v2`); arXiv math.DS (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

*Note on source archival files*: `SOURCE_LICENSE.txt` records the
arXiv title *Symmetry in n-body problem via group representations* (2021-06-11), while the LaTeX
source `main_rev.tex` carries `\title{Applying the symmetry groups
to study the $n$ body problem}` and `\date{November 4, 2021}`. Both files are included unchanged
in `arXiv:2106.06346`.

## Scope

- **Scope**: Complete formalization of all formalizable definitions, propositions, character
  tables, trace-character spectral reductions, Palmore degeneracy analysis, and relative-equilibrium
  linear stability analyses in `main_rev.tex` (§§2–4).
- **Namespace**: Every declaration lives in `namespace Papers.arxiv_2106_06346`.

## Module Map

- `Papers.arxiv_2106_06346`: Top-level entry point re-exporting all thirteen modules below.
- [`Preliminaries.lean`](Papers/arxiv_2106_06346/Preliminaries.lean) (§§2.1–2.2): Planar moment of inertia $I$, Newtonian
  potential $U$, scaled potential $\sqrt{I}\,U$, planar central configurations and rotation/scaling
  equivalence, inertial Hamiltonian equations of motion, circular relative equilibria
  (Equation (1)), and rotating-frame Hamiltonian and second-order equations
  (Equation (3)).
- [`PotentialHessian.lean`](Papers/arxiv_2106_06346/PotentialHessian.lean) (§§2.1–2.2, §§3.2–3.3, §§4.1–4.2): Linear
  isometry `vec8EquivConfig` identifying $\mathbb{R}^8$ with $(\mathbb{R}^2)^4$, Fréchet
  gradients and second-order product rules for $U$, $\sqrt{I}\,U$, and $\sqrt{2I}\,U$, closed-form
  algebraic Hessian formulas away from collisions, and the $16 \times 16$ Fréchet linearization
  `linearizedRotatingMatrix16` of `rotatingPhaseField4`.
- [`GroupRepresentations.lean`](Papers/arxiv_2106_06346/GroupRepresentations.lean) (§2.4): Finite-group matrix
  representations `MatRep`, `RealMatRep`, equivalence, direct sums, Hermitian character inner
  product, character-class dimension, and Theorem 1 (Theorem 1,
  `matRep_decomposition_of_irreducible_family`).
- [`CharacterTables.lean`](Papers/arxiv_2106_06346/CharacterTables.lean) (§§2.5–2.6): Explicit generators, conjugacy
  classes, real and complex irreducible representations, and complete character tables of $D_4$
  (Table 2) and $S_3$ (Table 3).
- [`EquivariantSpectral.lean`](Papers/arxiv_2106_06346/EquivariantSpectral.lean) (§3.1): $G$-invariance of eigenspaces of
  commuting operators, existence of invariant orthonormal eigenbases, conjugation invariance of
  `charpoly`/`det`/`trace`, and simultaneous irreducible block-diagonalization with trace formulas.
- [`SquareCentralConfig.lean`](Papers/arxiv_2106_06346/SquareCentralConfig.lean) (§3.2): Equal-mass square central
  configuration $z_0 = (2, 0, 0, 2, -2, 0, 0, -2)$, Fréchet Hessian $H_1$ of $\sqrt{2I}\,U$,
  $D_4$ action $\mathscr{D}$ and Table 4, trace equations
  (Equation (4)), $\det(H_1 + I_8)$, complete spectrum $(0, 0, 3/8, 3\sqrt{2}/4,
  \sqrt{2}/4 + 1/8, \sqrt{2}/2 + 1/8)$, and two-dimensional zero-mode kernel.
- [`TriangleCenterConfig.lean`](Papers/arxiv_2106_06346/TriangleCenterConfig.lean) (§3.3): Equilateral triangle plus
  arbitrary center mass $m > 0$, Fréchet Hessian $H_2(m)$ of $\sqrt{2I}\,U$, $S_3$ action and
  Table 5, trace equations (Equation (5)), characteristic cubic
  $f_1, f_2, f_3$, Palmore's degeneracy criterion, and critical mass
  $m^* = \frac{2\sqrt{3}+9}{18\sqrt{3}-15}$.
- [`TriangleCenterStabilityHessian.lean`](Papers/arxiv_2106_06346/TriangleCenterStabilityHessian.lean) (§4.1, part 1):
  Circular relative equilibrium with $\omega^2 = \sqrt{3}/3 + m$, rotating rest point $(z_0, 0)$,
  Fréchet potential Hessian $H_3(m)$, $S_3$ trace-character reduction, and exact eigenvalues
  $\lambda_1, \dots, \lambda_5$ of $H_3(m)$.
- [`TriangleCenterStabilityBlocks.lean`](Papers/arxiv_2106_06346/TriangleCenterStabilityBlocks.lean) (§4.1, part 2):
  $J_4$-pairing of modes $(v_1, v_2)$ and $(v_3, v_4)$, reduced second-order equations
  (Equation (6)), decoupled $4 \times 4$ blocks $B_1(m), B_2(m)$, and their exact
  complex characteristic polynomials.
- [`TriangleCenterStability.lean`](Papers/arxiv_2106_06346/TriangleCenterStability.lean) (§4.1, part 3): $J_4$-mixing on
  $\lambda_4, \lambda_5$, mass-weighting counterexample at $m = 2$, and the $16 \times 16$ block
  factorization into $B_1(m)$, $B_2(m)$, and the $8 \times 8$ mass-weighted
  zero-momentum-center $\mathscr{D}_3$ block `triReducedB8 m`.
- [`SquareStabilityHessian.lean`](Papers/arxiv_2106_06346/SquareStabilityHessian.lean) (§4.2, part 1): Circular square
  relative equilibrium with $\omega'^2 = \sqrt{2}/16 + 1/32$, rotating rest point $(z_0, 0)$,
  Fréchet potential Hessian $H_4$, $16 \times 16$ linearization `squareLinMat16`, and $D_4$
  trace-character spectrum of $H_4$.
- [`SquareStabilityBlocks.lean`](Papers/arxiv_2106_06346/SquareStabilityBlocks.lean) (§4.2, part 2): $J_4$-invariant
  subspaces of $H_4$, $16 \times 16$ orthogonal block-diagonalization of `squareLinMat16` into
  four $4 \times 4$ blocks $B_1', \dots, B_4'$, and exact factorization of the complex
  characteristic polynomial into sixteen explicit roots $\lambda_1', \dots, \lambda_{16}'$.
- [`SquareStability.lean`](Papers/arxiv_2106_06346/SquareStability.lean) (§4.2, part 3): Real-part sign classification,
  spectral instability (`squareLinMat16_spectrally_unstable`), explicit exponentially growing
  linearized trajectory (`squareLinMat16_exponentially_growing_solution`), and the $6$-dimensional
  generalized elliptic subspace (`finrank_ker_squareLinMat16_gen_elliptic`).

## Formalization Notes

Four minor typographical or technical discrepancies between displayed formulas and the underlying
mathematical derivations in `main_rev.tex` are documented with
verified Lean counterexamples in [Formalization Notes](#formalization-notes).

This file records discrepancies identified during formalization between displayed formulas in
`main_rev.tex` (*Applying the symmetry groups to study the $n$ body
problem*, `\date{November 4, 2021}`; arXiv title *Symmetry in n-body problem via group
representations*, `arXiv:2106.06346`) and the underlying mathematical derivations. Each item is
paired with a machine-checked counterexample theorem in `Papers.arxiv_2106_06346`.

### 1. Upper-Triangular Index Bound in the Central-Configuration Equation (§2.1, line 145)

- **Source text**: Section 2.1 (`main_rev.tex`, line 145) defines planar central configurations by
  $$\lambda m_i q_i = \sum_{1 \le i < j \le n} \frac{m_i m_j}{|q_i - q_j|^3} (q_j - q_i)
  \quad (1 \le i \le n).$$
- **Mathematical discrepancy**: For fixed $i$, the gravitational force exerted on particle $i$
  sums over all $j \in \{1, \dots, n\} \setminus \{i\}$ (as written in Equation (1)
  on line 189 and Equation (3) on line 212), rather than restricting to $j > i$.
  With the strict inequality $j > i$, the right-hand side is identically $0$ for $i = n$.
- **Lean verification**: [`Preliminaries.lean`](Papers/arxiv_2106_06346/Preliminaries.lean) uses the full off-diagonal sum
  $j \ne i$ in `IsPlanarCentralConfigWith`, and
  `not_exists_upperTriangularCentralConfig_square` proves that on the paper's equal-mass square
  central configuration $z_0 = ((2,0), (0,2), (-2,0), (0,-2))$, the upper-triangular sum admits no
  real multiplier $\lambda$.

### 2. Displayed $H_2(m)$ Entry $(6, 8)$, Sign of $f_3(m)$, Cubic Variable Labels, and Multiplicity at $m^*$ (§3.3, lines 873, 1024, 1044, 1064–1065)

- **Source text**:
  1. Line 873 prints entry $(6, 8)$ of the Hessian $H_2$ of $\sqrt{2I}\,U$ at
     $z_0 = (1, 0, -1/2, \sqrt{3}/2, -1/2, -\sqrt{3}/2, 0, 0)$ as $-\frac{5\sqrt{3}}{4}$ (missing
     the factor $m$, whereas entries $(4, 8)$ and $(6, 4)$ print $-\frac{5\sqrt{3}m}{4}$ and
     $+\frac{3\sqrt{3}m}{4}$).
  2. Line 1024 writes $\lambda_3 \lambda_4 \lambda_5 = \sqrt{a_6}$ where $a_6$ is the $\lambda^2$
     coefficient of $|\lambda I_8 - H_2|$.
  3. Line 1044 writes that $\lambda_1, \lambda_2$, and $\lambda_3$ are the three roots of the
     cubic $\lambda^3 - f_1(m)\lambda^2 + f_2(m)\lambda - f_3(m) = 0$.
  4. Lines 1064–1065 state that at Palmore's critical mass $m^* = \frac{2\sqrt{3}+9}{18\sqrt{3}-15}$,
     $H_2$ has "one additional zero eigenvalue" (beyond the two zero eigenvalues $\lambda_1 =
     \lambda_2 = 0$).
- **Mathematical discrepancy**:
  1. Differentiating $\sqrt{2I}\,U$ gives $-\frac{5\sqrt{3}m}{4}$ at $(6, 8)$; omitting $m$ breaks
     both symmetry of $H_2$ and commutation with the $S_3$ action $\mathscr{D}(T)$.
  2. Since $a_6 = (\lambda_3 \lambda_4 \lambda_5)^2 = f_3(m)^2$, the nonnegative square root is
     $\sqrt{a_6} = |f_3(m)|$, which equals $-f_3(m) > 0$ whenever $f_3(m) < 0$ (for example, at
     $m = 1$, $f_3(1) = 6 - 6\sqrt{3} < 0$).
  3. By lines 1014 and 1036–1041, $\lambda_1 = \lambda_2 = 0$ and the three roots of the cubic are
     $\lambda_3, \lambda_4, \lambda_5$.
  4. Because $H_2(m)$ has characteristic polynomial $X^2 (\mathrm{triCubic}\,m)^2$ (each root of
     the cubic belongs to a two-dimensional $\mathscr{D}_3$ block), a simple zero of $f_3$ at $m^*$
     adds two zero eigenvalues, raising the algebraic multiplicity of $0$ from $2$ to $4$ (and
     $\dim \ker H_2(m^*) = 4$).
- **Lean verification**: [`TriangleCenterConfig.lean`](Papers/arxiv_2106_06346/TriangleCenterConfig.lean) proves
  `hessianMatrix_sqrtTwoInertia_triangleCenter` for the exact symmetric matrix `H2`, together with
  `hessianMatrix_sqrtTwoInertia_triangleCenter_ne_H2Displayed`, `not_isSymm_H2Displayed_two`, and
  `H2Displayed_two_mul_s3T_ne` (item 1); `sqrt_charpoly_H2_coeff_two` and
  `triF3_one_ne_sqrt_coeff_two` (item 2); `eval_zero_triCubic_one_ne_zero` (item 3); and
  `rootMultiplicity_zero_charpoly_H2_palmoreMass`,
  `rootMultiplicity_zero_charpoly_H2_palmoreMass_ne_three`, and `finrank_ker_H2_palmoreMass`
  (item 4).

### 3. Unweighted $H_3(m)$-Eigenspace Sum vs. Mass-Weighted $M^{-1} H_3(m)$ Reduction (§4.1, lines 1236–1241)

- **Source text**: Section 4.1 (`main_rev.tex`, lines 1236–1241) states that the subspace spanned by
  the $\lambda_4$ and $\lambda_5$ eigenspaces of $H_3(m)$ is invariant under $J_4$ and yields the
  remaining $8 \times 8$ first-order linear system.
- **Mathematical discrepancy**: While the $4$-dimensional Euclidean sum of the $\lambda_4(m)$ and
  $\lambda_5(m)$ eigenspaces of $H_3(m)$ is indeed $J_4$-invariant (whenever $\lambda_4, \lambda_5
  \notin \{0, \lambda_1, \lambda_2\}$), the linearized second-order equation
  Equation (3) involves $M^{-1} H_3(m)$ with $M = \mathrm{diag}(1,1,1,1,1,1,m,m)$.
  For $m \ne 1$, the unweighted $H_3(m)$-eigenspace sum is not invariant under $M^{-1} H_3(m)$; the
  genuinely $M^{-1} H_3(m)$- and $J_4$-invariant complementary $4$-dimensional subspace is the
  mass-weighted zero-momentum-center $\mathscr{D}_3$ subspace spanned by the last four columns of
  `triStabBasis8 m`.
- **Lean verification**: [`TriangleCenterStability.lean`](Papers/arxiv_2106_06346/TriangleCenterStability.lean) proves
  `eigenspace_triPotEig4_sup_triPotEig5_blockJ8` ($J_4$-invariance of the unweighted eigenspace
  sum), `invMassDiag8_mul_H3_u2_not_mem_eigenspace_sup` (explicit counterexample at $m = 2$ showing
  that $(M^{-1} H_3(2)) u_2$ has nonzero inner product $\frac{3\sqrt{3}}{4}$ with the translation
  mode $v_3$ and leaves the unweighted eigenspace sum), and
  `charpoly_linearizedRotatingMatrix16_triangleCenter` (the exact $16 \times 16$ characteristic
  polynomial factorization into `triB1 m`, `triB2 m`, and `triReducedB8 m` for every $m > 0$).

### 4. Sign of the $A = ar$ Trace Equation for $H_4$ (§4.2, line 1325)

- **Source text**: Section 4.2 (`main_rev.tex`, line 1325) prints the trace equation for $A = ar
  \in D_4$ as
  $$\lambda_1 - \lambda_2 - \lambda_3 + \lambda_4 = -\frac{3\sqrt{2}}{8}.$$
- **Mathematical discrepancy**: Direct computation from $H_4$ (lines 1299–1308) and $\mathscr{D}(ar)$
  (lines 703–713) gives $\mathrm{Tr}(H_4 \mathscr{D}(ar)) = +\frac{3\sqrt{2}}{8}$, and the paper's
  own stated eigenvalues on lines 1327–1328
  ($\lambda_1 = \frac{1}{16} + \frac{\sqrt{2}}{8}$,
  $\lambda_2 = -\frac{1}{32} - \frac{\sqrt{2}}{16}$,
  $\lambda_3 = \frac{1}{16} - \frac{\sqrt{2}}{16}$,
  $\lambda_4 = -\frac{1}{32} + \frac{\sqrt{2}}{8}$) satisfy
  $\lambda_1 - \lambda_2 - \lambda_3 + \lambda_4 = +\frac{3\sqrt{2}}{8}$.
- **Lean verification**: [`SquareStabilityHessian.lean`](Papers/arxiv_2106_06346/SquareStabilityHessian.lean) proves
  `trace_H4_mul_d4a_mul_d4r`, `trace_H4_mul_d4ar_ne_neg`,
  `not_printed_d4ar_trace_eq_of_eigenvals`, and `square_H4_trace_linear_system_iff`.
