# Smaller Gershgorin Disks for Multiple Eigenvalues for Complex Matrices (`arXiv:2109.09000`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Imre Bárány and József Solymosi, *Smaller Gershgorin disks for multiple
eigenvalues for complex matrices* (`arXiv:2109.09000`).

## Formalization Notes

The notes below record two statement discrepancies identified while formalizing the compiled LaTeX
source `Gersh2022Oct.tex` (`arXiv:2109.09000`, Imre Bárány and
József Solymosi, *Smaller Gershgorin disks for multiple eigenvalues for complex matrices*). For each
item, we provide the exact compiled source location, a factual mathematical explanation, a compiling
Lean 4 counterexample satisfying every standing and local assumption of the paper, and the sharp
amended theorem proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Off-Diagonal Median Disk Centers and Geometric vs. Algebraic Multiplicity (Corollary 1.3 (`\label{cor:BS}`) and Section 1, line 186)

- **Source location**: `Gersh2022Oct.tex` (`arXiv:2109.09000`),
  Section 1, prose following Theorem 1.2 (`\label{th:complex}`, line 186) and Corollary 1.3 (`\label{cor:BS}`, lines 198–202).
- **Statement in the paper**:
  - Line 186 reformulates Theorem 1.2 (`\label{th:complex}`) by stating that if $\lambda$ is an eigenvalue of $A$
    with multiplicity at least two, then $\lambda \in \bigcup_{i=1}^n D(a_{i,i} - c_i, \rho_i)$,
    adding that *"there is no need for any condition on geometric multiplicity"*.
  - Lines 196–202 define $t_i^*$ as the median of the $n - 1$ off-diagonal entries
    $a_{i,1}, \dots, a_{i,i-1}, a_{i,i+1}, \dots, a_{i,n}$ and
    $r_i^* = \sum_{j \ne i} \lvert a_{i,j} - t_i^* \rvert$, and state in Corollary 1.3 (`\label{cor:BS}`) that if
    $\lambda \notin \bigcup_{i=1}^n D(a_{i,i}, r_i^*)$, then $\mathrm{rank}(A - \lambda I) \ge n - 1$,
    or equivalently that if $\lambda$ is a usual (algebraic) eigenvalue of $A$ of multiplicity at
    least two, then $\lambda \in \bigcup_{i=1}^n D(a_{i,i}, r_i^*)$.
- **Note**:
  1. *Shifted disk center in Corollary 1.3 (`\label{cor:BS}`)*: Theorem 1.2 (`\label{th:complex}`, proved unconditionally in
     `Papers.arxiv_2109_09000.rank_sub_smul_one_ge_sub_one_of_shifted_diag_dom`) assumes
     $\lvert a_{i,i} - c_i - \lambda \rvert > \sum_{j \ne i} \lvert a_{i,j} - c_i \rvert$. Setting
     $c_i = t_i^*$ centers the $i$-th disk at $a_{i,i} - t_i^*$, not $a_{i,i}$. Without shifting
     the center by $-t_i^*$ (or retaining the $\lvert t_i \rvert$ term in
     $r_i = \lvert t_i \rvert + \sum_{j \ne i} \lvert a_{i,j} - t_i \rvert$), even the rank
     assertion of Corollary 1.3 (`\label{cor:BS}`) does not hold: for the $4 \times 4$ all-ones matrix $J_4$
     ($n = 4$ even), every row has unique off-diagonal median $t_i^* = 1$ and $r_i^* = 0$, so
     $\bigcup_{i=1}^4 D(a_{i,i}, r_i^*) = \{1\}$ does not contain $\lambda = 0$, whereas
     $\mathrm{rank}(J_4 - 0 I) = 1 < 3 = n - 1$ and $\lambda = 0$ has both geometric and algebraic
     multiplicity $3$.
  2. *Geometric versus algebraic multiplicity*: By rank-nullity, the conclusion
     $\mathrm{rank}(A - \lambda I) \ge n - 1$ of Theorem 1.2 (`\label{th:complex}`) is equivalent to
     $\dim \ker(A - \lambda I) \le 1$, which bounds the *geometric* multiplicity of $\lambda$ by $1$
     rather than its algebraic multiplicity as a root of the characteristic polynomial. A
     non-diagonalizable real $4 \times 4$ block upper-triangular matrix with rows $(4, 2, 2, 2)$,
     $(-8, -4, -8, -8)$, $(0, 0, 5, 0)$, $(0, 0, 0, 6)$ has characteristic polynomial
     $x^2(x - 5)(x - 6)$ (so $\lambda = 0$ has algebraic multiplicity $2$ and geometric
     multiplicity $1$), unique off-diagonal medians $t^* = (2, -8, 0, 0)$, and $r_i^* = 0$ for all
     $i$, so $\lambda = 0$ lies outside both
     $\bigcup_{i=1}^4 D(a_{i,i} - t_i^*, r_i^*) = \{2, 4, 5, 6\}$ and
     $\bigcup_{i=1}^4 D(a_{i,i}, r_i^*) = \{4, -4, 5, 6\}$.
- **Lean counterexamples**:
  - `Papers.arxiv_2109_09000.counterexample_cor_bs_unshifted_center`
    (`Papers/arxiv_2109_09000/RealEigenvalues.lean`) on `Papers.arxiv_2109_09000.allOnesMatrix 4`.
  - `Papers.arxiv_2109_09000.counterexample_cor_bs_algebraic_multiplicity`
    (`Papers/arxiv_2109_09000/RealEigenvalues.lean`) on
    `Papers.arxiv_2109_09000.realAlgMultCounterexample`, and
    `Papers.arxiv_2109_09000.exists_rootMultiplicity_ge_two_notMem_iUnion_shiftedGershgorinDisk`
    (`Papers/arxiv_2109_09000/ShiftedGershgorin.lean`) over $\mathbb{C}$.
- **Sharp amended statements**:
  - `Papers.arxiv_2109_09000.mem_iUnion_shiftedGershgorinDisk_of_two_le_rank_eigenspace`
    (`Papers/arxiv_2109_09000/ShiftedGershgorin.lean`): if $\dim_{\mathbb{C}} \ker(A - \mu I) \ge 2$,
    then $\mu \in \bigcup_i D(a_{i,i} - c_i, \rho_i(c))$ for every shift vector $c$.
  - `Papers.arxiv_2109_09000.rank_sub_smul_one_ge_sub_one_of_notMem_offDiagShiftedDisk` and
    `Papers.arxiv_2109_09000.mem_iUnion_offDiagShiftedDisk_of_two_le_rank_eigenspace`
    (`Papers/arxiv_2109_09000/RealEigenvalues.lean`): for every real $n \times n$ matrix $A$
    ($n \ge 2$), if $\mu \notin \bigcup_i D(a_{i,i} - t_i^*, r_i^*)$, then
    $\mathrm{rank}(A - \mu I) \ge n - 1$, and every eigenvalue of geometric multiplicity at least
    two lies in $\bigcup_i D(a_{i,i} - t_i^*, r_i^*)$ (and for odd $n \ge 3$, in the sharper
    endpoint-disk intersection union via
    `Papers.arxiv_2109_09000.mem_iUnion_offDiagEndpointDiskInter_of_two_le_rank_eigenspace`).

---

### 2. Signed vs. Entrywise / $\ell_2$ Row-Column Asymmetry in Section 6 (Theorem 6.1, `\label{th:symm}`)

- **Source location**: `Gersh2022Oct.tex` (`arXiv:2109.09000`),
  Section 6 (`\label{sec:symm}`), display defining $\Delta(A)$ (lines 367–369), Theorem 6.1 (`\label{th:symm}`,
  lines 385–387), and display (lines 423–428).
- **Statement in the paper**: Section 6 defines the symmetry parameter
  $$\Delta(A) = \max_{i \in [n]} \left\lvert \sum_{j=1}^n (a_{i,j} - a_{j,i}) \right\rvert$$
  and states in Theorem 6.1 (`\label{th:symm}`) that if $A$ is a real $n \times n$ matrix ($n \ge 3$) with
  distinct eigenvalues $\lambda$ and $\mu$, then there exists $i \in [n]$ such that both $\lambda$
  and $\mu$ lie in $D(a_{i,i}, r_i + \sqrt{n}(\Delta(A) + \lvert \lambda - \mu \rvert))$.
- **Note**: In the proof display on lines 424–425, the term
  $\left\lvert \beta \sum_{j=1}^n w_j (a_{j,i} - a_{i,j}) \right\rvert$ is bounded using
  $\lvert \beta w_j \rvert \le \sqrt{n}$ by
  $\sqrt{n} \left\lvert \sum_{j=1}^n (a_{j,i} - a_{i,j}) \right\rvert \le \sqrt{n}\,\Delta(A)$.
  Because the coordinates $w_j$ of the left eigenvector vary with $j$, factoring the bound on
  $\lvert \beta w_j \rvert$ outside the sum requires placing absolute values inside the sum (or
  applying Cauchy–Schwarz). When $\sum_{j=1}^n (a_{i,j} - a_{j,i}) = 0$ via sign cancellations
  while $a_{i,j} \ne a_{j,i}$, $\Delta(A)$ vanishes even though
  $\beta \sum_{j=1}^n w_j (a_{j,i} - a_{i,j})$ can be large. Specifically, the $6 \times 6$ integer
  matrix `Papers.arxiv_2109_09000.almostSymmCounterexample` has $n = 6 \ge 3$, identical row and
  column sums on every index (so $\Delta(A) = 0$), unique zero-augmented medians $t_i$ on every row
  ($r_0 = \dots = r_3 = 80$, $r_4 = 18$, $r_5 = 294$), and distinct real eigenvalues $\lambda = 0$
  and $\mu = 4$, yet for every $i \in \{1, \dots, 6\}$ the disk $D(a_{i,i}, r_i + 4\sqrt{6})$
  contains neither $0$ nor $4$. (In addition, for conjugate non-real eigenvalue pairs
  $\mu = \overline{\lambda}$ of a real matrix, Hermitian orthogonality uses the conjugated
  eigenvector $\overline{w}$ of $A^T$.)
- **Lean counterexample**: `Papers.arxiv_2109_09000.counterexample_thm_symm_signedAsymmetry` on
  `Papers.arxiv_2109_09000.almostSymmCounterexample` (`Papers/arxiv_2109_09000/AlmostSymmetric.lean`).
- **Sharp amended statements**: Defining the entrywise $\ell_1$ row-column asymmetry
  $\Delta_1(A) = \max_{i \in [n]} \sum_{j=1}^n \lvert a_{i,j} - a_{j,i} \rvert$
  (`Papers.arxiv_2109_09000.entrywiseRowColAsymmetry`) and the sharper $\ell_2$ row-column asymmetry
  $\Delta_2(A) = \max_{i \in [n]} \sqrt{\sum_{j=1}^n (a_{i,j} - a_{j,i})^2} \le \Delta_1(A)$
  (`Papers.arxiv_2109_09000.l2RowColAsymmetry`), both vanishing if and only if $A$ is symmetric,
  `Papers.arxiv_2109_09000.exists_mem_closedBall_l2RowColAsymmetry` and
  `Papers.arxiv_2109_09000.exists_mem_closedBall_entrywiseRowColAsymmetry`
  (`Papers/arxiv_2109_09000/AlmostSymmetric.lean`) prove that for every real $n \times n$ matrix $A$
  and every pair of distinct complex eigenvalues $\mu_1 \ne \mu_2$ of $A$, there exists $i$ such
  that both $\mu_1$ and $\mu_2$ lie in
  $D(a_{i,i}, r_i + \sqrt{n}(\Delta_2(A) + \lvert \mu_1 - \mu_2 \rvert)) \subseteq
   D(a_{i,i}, r_i + \sqrt{n}(\Delta_1(A) + \lvert \mu_1 - \mu_2 \rvert))$.

## Source & Attribution

- **Title**: *Smaller Gershgorin disks for multiple eigenvalues for complex matrices*
- **Author(s)**: Imre Bárány, József Solymosi (Alfréd Rényi Institute of Mathematics, Budapest;
  University of British Columbia, Vancouver and Óbuda University, Budapest)
- **Copyright**: Copyright © 2021 Imre Bárány, József Solymosi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.09000 (`arXiv:2109.09000v2`); arXiv math.RA (2021), initial
  preprint posted 2021-09-18 (`Gersh2022Oct.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules under `Papers/arxiv_2109_09000/`, the
  umbrella module `Papers/arxiv_2109_09000.lean`, and the accompanying `README.md`
  files are an AI-generated mathematical formalization adapted from the source preprint, translating
  its definitions, theorems, proofs, and repaired formulations into Lean 4. No endorsement by or
  affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

- **Scope**: Covers all compiled mathematical content (Sections 1–6) of `Gersh2022Oct.tex`
  (`arXiv:2109.09000`), including row-shifted and row-and-column-shifted Gershgorin rank bounds for
  complex matrices, finite sorted-tuple medians and $\ell_1$-deviation minimization, real
  zero-augmented and off-diagonal reduced Gershgorin radii, almost-orthogonal antipodal point pairs
  in $\mathbb{R}^d$ and the Hadamard projection construction, close-eigenvalue localization for real
  normal matrices, and asymmetry-adjusted eigenvalue localization for general real matrices. For the
  parity-dependent real-shift characterization in Section 3 (Claim 3.1, `\label{cl:real}`), the formalization
  proves the equivalence over all $c \in \mathbb{C}$ when $n$ is even
  (`exists_complex_shifted_diag_dom_iff_of_even`), over $c \in \mathbb{R}$ for complex $\mu$ when
  $n$ is odd (`exists_real_shifted_diag_dom_iff_of_odd`), and over $c \in \mathbb{C}$ for real $\mu$
  when $n$ is odd (`exists_complex_shifted_diag_dom_real_iff_of_odd`), together with a $5 \times 5$
  witness showing a non-real shift $c \in \mathbb{C}$ can satisfy strict dominance for non-real $\mu$
  even when neither real median endpoint does (`exists_odd_complex_shift_not_endpoint`).
- **Statement Discrepancies & Repairs**: Two compiled-source statement discrepancies (the shifted
  disk center and geometric versus algebraic multiplicity in Section 1, Corollary 1.3 `\label{cor:BS}` / line 186,
  and the signed versus entrywise/$\ell_2$ row-column asymmetry parameter in Section 6, Theorem 6.1
  `\label{th:symm}`) are documented in `## Formalization Notes` alongside compiling counterexamples
  satisfying all standing assumptions and sharp amended theorems.

## Section-to-Module Mapping

All paper-specific declarations are isolated in `namespace Papers.arxiv_2109_09000`:

| Paper Section (`Gersh2022Oct.tex`) | Lean Module | Contents |
|:--- |:--- |:--- |
| Sections 1 & 2 (Eqs. (1.1) `\label{eq:gersh}`, (1.2) `\label{eq:gersh0}`, Theorem 1.2 `\label{th:complex}`, Lemma 2.1 `\label{rank_bound_1}`) | `Papers/arxiv_2109_09000/ShiftedGershgorin.lean` | Classical and row-shifted Gershgorin disks (`Matrix.gershgorinRowDisk`, `shiftedGershgorinDisk`), strict diagonal dominance (`Matrix.IsStrictlyRowDiagDominant`), rank bounds $\mathrm{rank}(A - \mu I) \ge n - 1$ under row shifts and $\mathrm{rank}(A) \ge n - 2$ under row-and-column shifts, geometric-multiplicity disk inclusion, and non-vacuity witness |
| Sections 1, 3 & 5 (Section 3 `\label{sec:real}`, Claim 3.1 `\label{cl:real}`, Lemma 5.2 `\label{l:basic}`) | `Papers/arxiv_2109_09000/RowMedian.lean` | Sorted-tuple lower/upper medians (`TauCeti.orderStatistic`), convexity and $\ell_1$ minimization on the median interval, reduced radii $r_i$ and $r_i^* \le r_i$, parity-dependent shift characterization, and zero-sum bounded off-diagonal dot-product bound |
| Sections 1 & 3 (Theorem 1.1 `\label{th:BS}`, $J_n$ remark, Corollary 1.3 `\label{cor:BS}`) | `Papers/arxiv_2109_09000/RealEigenvalues.lean` | Reduced Gershgorin disk inclusion for real matrices, boundary sharpness on the all-ones matrix $J_n$, repaired shifted-disk off-diagonal median corollaries, and counterexamples on $J_4$ and non-diagonalizable $4 \times 4$ real matrices |
| Section 4 (`\label{sec:example}`, Claim 4.1 `\label{Octahedron}`) | `Papers/arxiv_2109_09000/AntipodalPairs.lean` | Standard $\ell_1$-ball vertex pairs in `EuclideanSpace ℝ (Fin d)`, cardinality bound $k \le d + 2$ for $\varepsilon < 2 / (3d + 5)$ (and relaxed bound $\varepsilon < 2 / (3d + 6)$), and Hadamard projection construction with `Matrix.sylvesterMatrix` witnesses |
| Section 5 (`\label{sec:normal}`, Theorem 5.1 `\label{th:norm}`) | `Papers/arxiv_2109_09000/NormalMatrices.lean` | Complex eigenvector orthogonality for real normal matrices (`IsStarNormal`), zero-sum $\ell_\infty$-normalized combinations, simultaneous inclusion in $D(a_{i,i}, r_i + \sqrt{n}\,\lvert \mu_1 - \mu_2 \rvert)$, symmetric corollaries, and $3 \times 3$ block-rotation witness |
| Section 6 (`\label{sec:symm}`, Theorem 6.1 `\label{th:symm}`) | `Papers/arxiv_2109_09000/AlmostSymmetric.lean` | $2 \times 2$ non-orthogonal perturbation example, signed ($\Delta$), entrywise $\ell_1$ ($\Delta_1$), and $\ell_2$ ($\Delta_2$) row-column asymmetry parameters, doubly stochastic vanishing, eigenvector biorthogonality, $6 \times 6$ counterexample for $\Delta(A)$, and sharp repaired $\Delta_2(A) \le \Delta_1(A)$ localization theorems |
| Umbrella export | `Papers/arxiv_2109_09000.lean` | Re-exports all six paper modules |

## Main Formalized Results

All declarations below live in `namespace Papers.arxiv_2109_09000`:

- **Complex row-shifted Gershgorin rank bound (Theorem 1.2 `\label{th:complex}` & Lemma 2.1 `\label{rank_bound_1}`)**:
  `Papers.arxiv_2109_09000.rank_sub_smul_one_ge_sub_one_of_shifted_diag_dom` and
  `Papers.arxiv_2109_09000.rank_ge_sub_one_of_shifted_diag_dom` prove that if there exist
  $c_i \in \mathbb{C}$ such that
  $\lvert a_{i,i} - c_i - \mu \rvert > \sum_{j \ne i} \lvert a_{i,j} - c_i \rvert$ for all $i$,
  then $\mathrm{rank}(A - \mu I) \ge n - 1$, and consequently every eigenvalue $\mu$ of geometric
  multiplicity at least $2$ lies in $\bigcup_i D(a_{i,i} - c_i, \rho_i(c))$
  (`Papers.arxiv_2109_09000.mem_iUnion_shiftedGershgorinDisk_of_two_le_rank_eigenspace`).
- **Reduced Gershgorin disks for real matrices (Theorem 1.1 `\label{th:BS}`, Claim 3.1 `\label{cl:real}`, repaired Corollary 1.3 `\label{cor:BS}`)**:
  `Papers.arxiv_2109_09000.mem_iUnion_reducedGershgorinDisk_of_two_le_rank_eigenspace` proves
  $\mu \in \bigcup_i D(a_{i,i}, r_i)$ whenever $\dim \ker(A - \mu I) \ge 2$;
  `Papers.arxiv_2109_09000.exists_complex_shifted_diag_dom_iff_of_even`,
  `Papers.arxiv_2109_09000.exists_real_shifted_diag_dom_iff_of_odd`, and
  `Papers.arxiv_2109_09000.exists_complex_shifted_diag_dom_real_iff_of_odd` establish Claim 3.1
  (`\label{cl:real}`); and
  `Papers.arxiv_2109_09000.mem_iUnion_offDiagShiftedDisk_of_two_le_rank_eigenspace` establishes the
  shifted off-diagonal median localization $\mu \in \bigcup_i D(a_{i,i} - t_i^*, r_i^*)$.
- **Perturbed cross-polytope antipodal pairs (Claim 4.1 `\label{Octahedron}`)**:
  `Papers.arxiv_2109_09000.card_antipodal_pairs_le_add_two` proves that any $k$ point pairs
  $(p_i, q_i)$ in $\mathbb{R}^d$ with $\lVert p_i - q_i \rVert^2 = 4$ and off-pair squared
  distances within $\varepsilon < 2 / (3d + 5)$ of $2$ satisfy $k \le d + 2$, complemented by the
  Hadamard projection construction
  `Papers.arxiv_2109_09000.hadamardProj_antipodal_pairs_bounds`.
- **Real normal and almost symmetric matrices (Theorem 5.1 `\label{th:norm}` & repaired Theorem 6.1 `\label{th:symm}`)**:
  `Papers.arxiv_2109_09000.exists_mem_closedBall_reducedRadius_of_isStarNormal` proves
  simultaneous localization of any two distinct complex eigenvalues $\mu_1, \mu_2$ of a real normal
  matrix in a common disk $D(a_{i,i}, r_i + \sqrt{n}\,\lvert \mu_1 - \mu_2 \rvert)$, and
  `Papers.arxiv_2109_09000.exists_mem_closedBall_l2RowColAsymmetry` /
  `Papers.arxiv_2109_09000.exists_mem_closedBall_entrywiseRowColAsymmetry` extend this to arbitrary
  real matrices with radius $r_i + \sqrt{n}(\Delta_2(A) + \lvert \mu_1 - \mu_2 \rvert) \le
  r_i + \sqrt{n}(\Delta_1(A) + \lvert \mu_1 - \mu_2 \rvert)$.
