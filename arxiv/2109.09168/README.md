# Inner Functions of Matrix Argument and Conjugacy Classes in Unitary Groups

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yury A. Neretin, *Inner functions of matrix argument and conjugacy classes
in unitary groups* (`arXiv:2109.09168v1`).

## Source & Attribution

- **Title**: *Inner functions of matrix argument and conjugacy classes in unitary groups*
- **Author(s)**: Yury A. Neretin
- **Copyright**: Copyright © 2021 Yury A. Neretin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.09168 (`arXiv:2109.09168v1`); DOI: https://doi.org/10.4213/sm9673e; Mat. Sb., 213:8 (2022), 26–43
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and accompanying documentation (including the [Formalization Notes](#formalization-notes) below) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, proposition, lemma, theorem, corollary, and proof in `arXiv:2109.09168v1` is
formalized in `namespace Papers.arxiv_2109_09168` under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with zero additional axioms.

- **Open Conjecture 1.1** (`main.tex:537-540`, $\mathrm{Inn}(m, \alpha) = \mathrm{Char}(m, \alpha)$):
  formalized as the predicate `Papers.arxiv_2109_09168.neretinColligationConjecture` with proofs of
  the base cases `m = 0` and `α = 0`; no theorem depends on this conjecture.
- **Theorem 1.6 and Corollary 1.7** (`main.tex:639-649`, proof in Subsect. 3.6 `main.tex:1507-1520`):
  the statements in Section 1 write $\mathrm{Inn}$ while the proof in Subsection 3.6 establishes the
  stronger statements for $\mathrm{Char}$. Both the $\mathrm{Char}$ versions (`thm_1_6_char`,
  `cor_1_7_char`) and the literal $\mathrm{Inn}$ versions (`thm_1_6_inn`, `cor_1_7_inn`) are proved.
- **Formalization notes**: three minor discrepancies in `arXiv:2109.09168v1` (factor order in
  equation `(2.3)` for Krein–Shmul'yan maps, missing $\lambda$ factor in equation `(1.4)` for the
  $m = 1$ Livshits characteristic function, and literal single-point continuity in Proposition 1.8(b))
  are documented in [Formalization Notes](#formalization-notes) together with explicit counterexamples and sharp repaired
  theorems under standard Lean axioms.

## Module Structure

| Module | Paper Sections | Key Declarations |
| --- | --- | --- |
| `Papers/arxiv_2109_09168/MatrixBall.lean` | Subsect. 1.1–1.2 | `neretinTensor`, `matrixBall`, `closedMatrixBall`, `matrixBallBoundary`, `unitaryGroup_subset_of_forall_exists_norm_le` |
| `Papers/arxiv_2109_09168/RationalInnerMaps.lean` | Subsect. 1.2, 1.4, 2.1 | `IsRationalInnerMap`, `innSet`, `innCircSet`, `pseudoUnitarySet`, `linFrac`, `isBiholomorphicOn_linFrac`, `exists_mem_pseudoUnitarySet_linFrac_zero_eq` |
| `Papers/arxiv_2109_09168/IsotropicCategory.lean` | Subsect. 2.4–2.6 (Prop. 2.1, Lem. 2.2) | `IsIsotropicMorphism`, `isotropicStar`, `relComp_isotropicGraphRel_and_mem_unitaryGroup`, `kreinShmulyan`, `kreinShmulyan_kreinShmulyan`, `kreinShmulyan_literalEq23_ball_counterexample`, `kreinShmulyan_literalEq23_unitary_counterexample` |
| `Papers/arxiv_2109_09168/PolynomialRepresentations.lean` | Subsect. 1.5, 2.8 | `polyMatrixRepExt`, `l2_opNorm_polyMatrixRepExt_le_one`, `isPolynomialRep_rationalWeylRep_iff_isPolynomial` |
| `Papers/arxiv_2109_09168/TensorPowerSplitting.lean` | Subsect. 2.8, 3.6 | `iteratedKroneckerMat`, `IsPolyUnitaryMatrixMap`, `exists_unitary_iteratedKroneckerMat_fromBlocks`, `polyUnitaryRep_induction` |
| `Papers/arxiv_2109_09168/BoundaryStrata.lean` | Subsect. 2.2–2.3 | `rowGraphSubspace`, `bijOn_rowGraphSubspace_matrixBall`, `boundaryOrbit`, `boundaryComponent`, `isBiholomorphicOn_boundaryComponent_chart`, `homeomorph_closure_boundaryComponent` |
| `Papers/arxiv_2109_09168/BoundaryRestrictions.lean` | Subsect. 1.6 (Prop. 1.8) | `prop_1_8_a`, `exists_reduce_prop_1_8_a`, `prop_1_8_b_counterexample`, `prop_1_8_b_repaired` |
| `Papers/arxiv_2109_09168/Colligations.lean` | Subsect. 1.3–1.4, 1.7, 2.7 (Conj. 1.1, Q. 1.10) | `Colligation`, `charFun`, `charSet`, `charCircSet`, `charFun_m_eq_one`, `livshits_literal_eq_char_mismatch`, `neretinColligationConjecture`, `potapovGinzburg`, `linFrac_mem_charCircSet`, `hilbertBallCharFun`, `norm_hilbertBallCharFun_le_one`, `hilbertBallNonInnerExample_not_inner` |
| `Papers/arxiv_2109_09168/CharacteristicOperations.lean` | Subsect. 3.1–3.4 (Thms. 1.2(a), 1.3–1.5, Cor. 3.1) | `colligationDirectSum`, `thm_1_2_a`, `colligationProd`, `thm_1_3`, `colligationTensor`, `thm_1_4`, `colligationComp`, `thm_1_5_cond1`, `cor_3_1_a`, `cor_3_1_b`, `thm_1_5_cond2` |
| `Papers/arxiv_2109_09168/MainTheorems.lean` | Subsect. 3.5–3.7 (Thms. 1.2(b), 1.6, 1.9, Cor. 1.7) | `thm_1_2_b`, `thm_1_6_char`, `thm_1_6_inn`, `cor_1_7_char`, `cor_1_7_inn`, `thm_1_9_a`, `thm_1_9_b`, `intended_domain_nonvacuity` |

## Formalization Notes

This note records minor discrepancies found in the compiled LaTeX source `main.tex` of Yury A.
Neretin, *Inner functions of matrix argument and conjugacy classes in unitary groups*
(`arXiv:2109.09168v1`). Each discrepancy is accompanied by a counterexample and a repaired
formalization proved under standard Lean axioms.

### 1. Factor order in the Krein–Shmul'yan formula (eq. (2.3), `main.tex:998`)

- **Source statement** (`main.tex:997-1001`, Subsect. 2.6): For a unitary block matrix
  $\zeta = \begin{pmatrix} a & b \\ c & d \end{pmatrix} \in \mathrm{U}(n + m)$, equation `(2.3)`
  writes the Krein–Shmul'yan map as
  $$\sigma[\zeta; u] = a + b u (1_m - u d)^{-1} c,$$
  which swaps the matrix product $d u$ to $u d$ relative to the characteristic-function formula
  `(1.3)` (`main.tex:452`) and `(2.8)` (`main.tex:1163-1169`), where the denominator is
  $(1_{mj} - d (1_j \otimes S))^{-1}$. (Related typographical swaps such as $1 - d q$ for $1 - d p$
  also appear in the algebraic steps of the proof of Lemma 2.2 at `main.tex:1065-1126`.)
- **Counterexamples**: With the cyclic permutation unitary matrix
  `Papers.arxiv_2109_09168.kreinShmulyanErratumZeta` $\in \mathrm{U}(1 + 2)$:
  - `Papers.arxiv_2109_09168.kreinShmulyan_literalEq23_ball_counterexample` constructs
    $u_0 \in \mathrm{B}_2$ (`‖u₀‖ < 1`) with $\det(1 - u_0 d) \ne 0$ for which
    $\|a + b u_0 (1 - u_0 d)^{-1} c\| = 12/5 > 1$, so the literal `(2.3)` expression fails to map
    $\mathrm{B}_2$ into $\overline{\mathrm{B}}_1$ (whereas $\|a + b u_0 (1 - d u_0)^{-1} c\| = 3/10$).
  - `Papers.arxiv_2109_09168.kreinShmulyan_literalEq23_unitary_counterexample` constructs
    $u_1 \in \mathrm{U}(2)$ with $\det(1 - u_1 d) \ne 0$ for which
    $a + b u_1 (1 - u_1 d)^{-1} c \notin \mathrm{U}(1)$ (norm $29/5$), whereas
    $a + b u_1 (1 - d u_1)^{-1} c \in \mathrm{U}(1)$.
- **Repair**: Using the order-consistent formula
  `Papers.arxiv_2109_09168.kreinShmulyan ζ u := a + b * u * (1 - d * u)⁻¹ * c`, all results in
  Subsect. 2.6–2.7 hold: `kreinShmulyan_ball_mem_closedBall`, `kreinShmulyan_mem_unitaryGroup`,
  `kreinShmulyan_kreinShmulyan` (Lemma 2.2), and `charFun_eq_explicit`.

### 2. Missing $\lambda$ factor in the $m = 1$ Livshits formula (eq. (1.4), `main.tex:483`)

- **Source statement** (`main.tex:482-486`, Subsect. 1.3 Remark): For $m = 1$, equation `(1.4)`
  writes the Livshits characteristic function as $\Theta(\lambda) = a + b (1 - \lambda d)^{-1} c$,
  omitting the factor $\lambda$ before $b (1 - \lambda d)^{-1} c$ that appears in the general
  formula `(1.3)` (`main.tex:452`) when specialized to $S = [\lambda]$.
- **Counterexample**: `Papers.arxiv_2109_09168.livshits_literal_eq_char_mismatch` shows that for
  $g_0 = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix} \in \mathrm{U}(1 + 1)$ and $\lambda = 0$,
  $\Theta[g_0; 0] = 0 \ne 1 = a + b (1 - 0 \cdot d)^{-1} c$.
- **Repair**: `Papers.arxiv_2109_09168.charFun_m_eq_one` proves the exact $m = 1$ specialization
  $\Theta[g; \lambda] = a + \lambda b (1 - \lambda d)^{-1} c$.

### 3. Single-point boundary continuity in Proposition 1.8(b) (`main.tex:670-671`)

- **Source statement** (`main.tex:670-672`, Subsect. 1.6): Proposition 1.8(b) states that if
  $F \in \mathrm{Inn}[\mathrm{B}_m, \mathrm{B}_\alpha]$ is continuous at some point of a boundary
  component $C \subset \partial \mathrm{B}_m$, then $F \in \mathrm{Inn}[C, \mathrm{B}_\alpha]$.
- **Counterexample**: `Papers.arxiv_2109_09168.prop_1_8_b_counterexample` constructs the rational
  inner function
  $$F(z) = \frac{\det(z)\,(z_{11} - \det(z))}{1 - z_{22}} \in \mathrm{Inn}(2, 1)$$
  (`prop18bCounterexample`, verified in `prop18bCounterexample_mem_innSet`). On the canonical
  boundary component $C = \{\mathrm{diag}(u, 1) : |u| < 1\} \subset \partial \mathrm{B}_2$, $F$ has
  limit $0$ at $S_0 = \mathrm{diag}(0, 1) \in C$ (so it extends continuously at $S_0$), yet admits no
  limit as $z \to S_1 = \mathrm{diag}(1/2, 1) \in C$ from $\mathrm{B}_2$. Thus continuity at a
  single point of $C$ does not imply that $F$ restricts to an inner map on $C$.
- **Repair**: `Papers.arxiv_2109_09168.prop_1_8_b_repaired` proves the sharp corrected statement:
  if $F \in \mathrm{Inn}(m, \alpha)$ admits a rational representation $F = P / Q$ whose denominator
  $Q$ is nonzero on $\mathrm{B}_m$ and satisfies $Q(S_0) \ne 0$ at some point $S_0 \in C$, then $Q$
  is nonzero on all of $C$, $F$ extends continuously from $\mathrm{B}_m$ to $P / Q$ at every point
  of $C$, and the chart restriction belongs to $\mathrm{Inn}(m - \dim W, \alpha)$. (This also aligns
  with the nonvanishing-denominator condition in Theorem 1.9(b), `main.tex:686`.)
