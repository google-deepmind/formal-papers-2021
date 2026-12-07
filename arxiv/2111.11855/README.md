# Discrepancy Values of Matrices and Bounding Norms of Commutators (`arXiv:2111.11855v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Pourya Habib Zadeh and Suvrit Sra, *Introducing Discrepancy Values of
Matrices with Application to Bounding Norms of Commutators* (`arXiv:2111.11855v3`, *Linear
Algebra and its Applications*, 2022, DOI: `https://doi.org/10.1016/j.laa.2022.06.026`).

## Source & Attribution

- **Title**: *Introducing discrepancy values of matrices with application to bounding norms of commutators*
- **Author(s)**: Pourya Habib Zadeh, Suvrit Sra
- **Copyright**: Copyright © 2022 Pourya Habib Zadeh, Suvrit Sra (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.11855v3 (`arXiv:2111.11855v3`); DOI: `https://doi.org/10.1016/j.laa.2022.06.026`; *Linear Algebra and its Applications* (`math.FA`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** `Papers.arxiv_2111_11855.CommutatorDiscrepancyConjecture` ([`Discussion.lean`](Papers/arxiv_2111_11855/Discussion.lean), formalizing Conjecture 7.1 at `discussion.tex:8-15`), passed as an explicit `Prop` hypothesis to `Papers.arxiv_2111_11855.isWeaklyMajorizedBy_singularValuesVec_sq_mul_sq_sub_mul_sq_of_conjecture`, `Papers.arxiv_2111_11855.isWeaklyMajorizedBy_singularValuesVec_rightIteratedComm_all_of_conjecture`, and `Papers.arxiv_2111_11855.isWeaklyMajorizedBy_singularValuesVec_rightIteratedComm_of_conjecture` (and proved unconditionally for $n \le 2$ in `Papers.arxiv_2111_11855.commutatorDiscrepancy_of_le_two`, `Papers.arxiv_2111_11855.isWeaklyMajorizedBy_singularValuesVec_rightIteratedComm_all_of_le_two`, and `Papers.arxiv_2111_11855.isWeaklyMajorizedBy_singularValuesVec_rightIteratedComm_of_le_two`).

## Scope

* **Finite-dimensional matrix scope & open conjecture**: All finite-dimensional definitions,
  constructions, intermediate lemmas, propositions, theorems, and corollaries in the compiled TeX
  (`§§1–7` and Appendix A of `arXiv:2111.11855v3`, published in *Linear Algebra and its
  Applications*, 2022-10-01) are formalized on `Matrix (Fin n) (Fin n) ℂ` (and `ℝ`) using
  canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers, with zero `sorry`s and proved under
  standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
  * The open commutator conjecture (Conjecture 7.1, `discussion.tex:8-15`) is formalized as
    the named predicate `Papers.arxiv_2111_11855.CommutatorDiscrepancyConjecture` in
    [`Discussion.lean`](Papers/arxiv_2111_11855/Discussion.lean) and proved unconditionally for $n \le 2$
    (`Papers.arxiv_2111_11855.commutatorDiscrepancy_of_le_two`).
  * The brief informal remark on extending discrepancy values to compact operators + scalar shifts
    on infinite-dimensional Hilbert spaces (`discussion.tex:3-5`) lies outside the finite-dimensional
    `Fin n` matrix setting of this formalization.
* **Formalization Notes (verified counterexamples & sharp repairs)**: Several literal statements in
  `arXiv:2111.11855v3` omit side conditions (such as $n \ne 1$, Hermitian/real/symmetry
  assumptions, block count, or vanishing center entry) or equate an extreme-point set with a larger
  convex relaxation. In each case, the literal claim is refuted by a compiling counterexample
  theorem under all standing assumptions and replaced by its sharp repaired theorem with all
  downstream results proved (detailed below). Additional historical notes record counterexamples
  targeting claims from `arXiv:2111.11855v1` that were already fixed or commented out in v3.

## Formalization Notes

Each note below cites the corresponding section and numbered statement in `arXiv:2111.11855v3`,
the Lean counterexample theorem(s) in `Papers.arxiv_2111_11855`, and the sharp repaired
formalization.

### Notes on `arXiv:2111.11855v3` Statements

1. **Proposition 3.2: feasibility of $\mathcal{P}_k^0(n)$ at $n = 1, k = 1$ (`definitions.tex`)**:
   * At $n = 1, k = 1$, no unit vectors satisfy $\langle x_0, y_0 \rangle = 0$, so
     $\mathcal{P}_1^0(1)$ is empty
     (`Papers.arxiv_2111_11855.tracelessPartialIsometrySet_one_one_eq_empty`).
   * **Repair**: Sharp feasibility for $\mathcal{P}_k^0(n)$ is `k = 0 ∨ (2 ≤ n ∧ k ≤ n)`
     (`tracelessPartialIsometrySet_nonempty_iff`), while `discrepancyNorm` (defined over
     `tracelessKyFanDualBall n k`, equal to $\min_{\alpha \in \mathbb{C}} \|A - \alpha I_n\|_{(k)}$)
     is well-defined for all $n, k$ and satisfies all Proposition 3.3 invariances
     (`discrepancyValues_exp_I_mul_smul`, `discrepancyValues_sub_smul_one`).

2. **Theorem 4.1 and Corollary 4.4 require $n \ne 1$ when $k > 0$ (`properties.tex:19-26,102-107`)**:
   * At $n = 1, k = 1$, every $Q \in \mathbf{U}(1)$ gives $\|I_1 Q\|_{(1)}^\delta = 0 \ne 1 = \|I_1\|_{(1)}$
     (`Papers.arxiv_2111_11855.discrepancyNorm_mul_unitary_one_ne_kyFanNorm`).
   * **Repair**: Restrict to `n ≠ 1 ∨ k = 0` (`isGreatest_discrepancyNorm_mul_unitary`,
     `isGreatest_min_kyFanNorm_sub_smul_unitary`).

3. **Lemma 2 (Part 2): extreme points of $\mathrm{Conv}(\mathcal{P}_k^0(n))$ and nuclear SDP (`properties.tex:50-53`, Section 6.2)**:
   * While `Set.extremePoints ℝ (kyFanDualBall n k) = partialIsometryOrderSet n k` holds for all
     $k \le n$ (`extremePoints_kyFanDualBall_eq`), at $n = 3, k = 3$ the rank-$2$ matrix
     $X_0 = \mathrm{diag}(0, 1, -1)$ is an extreme point of `tracelessKyFanDualBall 3 3` outside
     $\mathcal{P}_3^0(3)$
     (`Papers.arxiv_2111_11855.exists_extremePoint_tracelessKyFanDualBall_not_mem_partialIsometry`).
   * **Repair**: Minimax duality (Theorem 4.3, `isLeast_kyFanNorm_sub_smul`) and the nuclear SDP
     formulation in Section 6.2 (`isGreatest_sdp_nuclear_discrepancyNorm`) hold directly over
     `tracelessKyFanDualBall n k`.

4. **Proposition 4.6: Hermitian interlacing at corank $\ge 2$ (`properties.tex:122-125`)**:
   * For $A = \mathrm{diag}(10, 9, 1, 0)$ and leading $2 \times 2$ principal submatrix
     $B = \mathrm{diag}(10, 9)$, $\delta_1(B) = 1/2 < 4 = \delta_3(A)$
     (`Papers.arxiv_2111_11855.not_discrepancyValues_interlacing_corank_two`).
   * **Repair**: Arbitrary principal submatrices satisfy `discrepancyValues_submatrix_le`
     ($\delta_i(B) \le \delta_i(A)$), and full interlacing holds for corank-$1$ principal
     submatrices (`discrepancyValues_corank_one_interlacing`).

5. **Proposition 4.7, Corollary 4.10, Proposition 4.11, and Remark 4.12 (`properties.tex:136-187`)**:
   * On singular $A = \mathrm{diag}(1, -1, 0)$, $\boldsymbol{\delta}(A) = \boldsymbol{\sigma}(A) = (1, 1, 0)$
     yet every SVD has $|(U^* V)_{2,2}| = 1 \ne 0$
     (`Papers.arxiv_2111_11855.not_exists_svd_all_diag_zero_diag_one_neg_one_zero`).
   * At $n = 3$, the antidiagonal exchange matrix $J_3$ has central entry $1 \ne 0$, so
     $\boldsymbol{\delta}(J_3) = (1, 1, 0) \ne (1, 1, 1) = \boldsymbol{\sigma}(J_3)$
     (`Papers.arxiv_2111_11855.discrepancyValues_exchangeMatrix_three_ne_singularValuesVec`).
   * In Remark 4.12 after Proposition 4.11, for $m \ge 1$, $N = -J_{2m}$ is normal yet
     $J_{2m} N = I_{2m}$ has $\boldsymbol{\delta}(I_{2m}) = 0 \ne \mathbf{1} = \boldsymbol{\sigma}(I_{2m})$,
     and $H = i I_{2m}$ satisfies $(J_{2m} H)^* = J_{2m} H$ (Hermitian rather than symmetric) yet
     $\boldsymbol{\delta}(H) = 0 \ne \mathbf{1} = \boldsymbol{\sigma}(H)$
     (`Papers.arxiv_2111_11855.discrepancyValues_hamiltonianJ_mul_normal_ne_singularValuesVec`,
     `Papers.arxiv_2111_11855.not_discrepancyValues_eq_singularValuesVec_of_isHermitian_hamiltonianJ_mul`).
   * **Repair**: `discrepancyValues_eq_singularValuesVec_iff` requires $(U^* V)_{ii} = 0$ on indices
     with $\sigma_i(A) \ne 0$; `discrepancyValues_unitary_conj_antidiagonal` adds a vanishing center
     entry for odd $n$; and Proposition 4.11 holds for all complex (and real) Hamiltonian matrices
     $H = J_{2m} S$ with $S^\top = S$ via Autonne–Takagi factorization
     (`discrepancyValues_eq_singularValuesVec_of_isHamiltonian`,
     `discrepancyValues_eq_singularValuesVec_of_isRealHamiltonian`).

6. **Discrepancy-rank remark after Definition 4.14 and $\Psi_2(3)$ example before Lemma 3 (`properties.tex:206-213`)**:
   * On $A = \mathrm{diag}(1, 0, 0) \in M_3(\mathbb{C})$, optimal $\bar\alpha = 0$ gives
     $\mathrm{rank}(A - \bar\alpha I_3) = 1 < 2 = r^\delta(A)$
     (`Papers.arxiv_2111_11855.rank_sub_smul_lt_discrepancyRank_diag_one_zero_zero`).
   * $\boldsymbol{\delta}(\mathrm{diag}(1, 3, 4)) = (3/2, 3/2, 0) \notin \Psi_2(3)$
     (`Papers.arxiv_2111_11855.diag_one_three_four_not_mem_unitDiscrepancyRankSet`).
   * **Repair**: Rank satisfies `rank_sub_smul_le_discrepancyRank`, and
     $\mathrm{diag}(2, 3, 4) \in \Psi_2(3) \setminus \mathcal{P}_2^0(3)$ witnesses strictness in
     Lemma 3 (`diag_two_three_four_mem_unitDiscrepancyRankSet_diff`).

7. **Lower bound in Proposition 4.16(1) and 3-block anti-pinching in Proposition 4.17 (`properties.tex:227-252`)**:
   * On $3 \times 3$ normal matrices $A = \mathrm{diag}(-1/2, \omega, \bar\omega)$ and
     $B = \mathrm{diag}(1, \omega, \bar\omega)$ ($\omega = (-1 + i\sqrt{3})/2$), neither
     $|\boldsymbol{\delta}(A) - \boldsymbol{\delta}(B)|$ nor its decreasing rearrangement is weakly
     majorized by $\boldsymbol{\delta}(A - B)$, and for $(A, -B)$ neither is weakly majorized by
     $\boldsymbol{\delta}(A + (-B))$
     (`Papers.arxiv_2111_11855.not_isWeaklyMajorizedBy_decSort_abs_discrepancyValues_sub`,
     `Papers.arxiv_2111_11855.not_isWeaklyMajorizedBy_abs_discrepancyValues_sub`,
     `Papers.arxiv_2111_11855.not_isWeaklyMajorizedBy_decSort_abs_discrepancyValues_add`,
     `Papers.arxiv_2111_11855.not_isWeaklyMajorizedBy_abs_discrepancyValues_add`).
   * On real symmetric $M = v v^\top - 4 I_3$ ($v = (2, -2, 1)^\top$), the 3-block diagonal
     anti-pinching fails $\boldsymbol{\delta}(\mathcal{L}(M)) \prec_w \boldsymbol{\delta}(M)$
     (`Papers.arxiv_2111_11855.not_isWeaklyMajorizedBy_discrepancyValues_antiPinching_three`).
   * **Repair**: For Hermitian $A, B$, the sorted lower bounds hold
     (`isWeaklyMajorizedBy_decSort_abs_discrepancyValues_sub_of_isHermitian`,
     `isWeaklyMajorizedBy_decSort_abs_discrepancyValues_add_of_isHermitian`). Both pinching
     (`isWeaklyMajorizedBy_discrepancyValues_matrixPinching`, `..._fintype`) and anti-pinching hold
     for arbitrary orthogonal projections with constant $1$ for 2 projections
     (`isWeaklyMajorizedBy_discrepancyValues_sub_matrixPinching_two`,
     `isWeaklyMajorizedBy_discrepancyValues_antiPinching_two`) and with factor $2(m - 1)/m$ for
     $m \ge 1$ orthogonal projections
     (`isWeaklyMajorizedBy_discrepancyValues_sub_matrixPinching_smul`,
     `isWeaklyMajorizedBy_discrepancyValues_antiPinching_smul`).

8. **Trailing $A^*$ direct-sum remark after Lemma 5 (`properties.tex:467`)**:
   * At $k = 2$ on $A = \mathrm{diag}(i, 0)$, $\mu_2(\boldsymbol{\delta}(A \oplus A^*))_0 = 1 \ne 1/2 = \delta_0(A)$
     (`Papers.arxiv_2111_11855.not_blockAvg_two_discrepancyValues_blockMatrix2_conjTranspose`).
   * **Repair**: Lemma 5 holds unconditionally for $k$-fold direct sums of $A$
     (`blockAvg_discrepancyValues_directSumRepeat`), and $\mu_k(\boldsymbol{\delta}(A)) \prec_w \mu_k(\boldsymbol{\sigma}(A))$
     holds for all $k > 0$ and arbitrary $A \in M_{kn}(\mathbb{C})$
     (`isWeaklyMajorizedBy_blockAvg_discrepancyValues_singularValuesVec`).

9. **Lemma 8 (Hermitian decomposition): $n \ne 1$ and central shift $Y = I + O$ (Section 5.1, `application.tex`)**:
   * At $n = 1$, no $X_0 \in M_1(\mathbb{C})$ satisfies $\boldsymbol{\delta}(X_0) = \mathbf{1}_1$
     (`Papers.arxiv_2111_11855.not_exists_hermitian_discrepancy_decomposition_fin_one`), and for
     odd $n = 3$, adding any nonzero central entry to $I_3$ gives nonzero discrepancy
     (`Papers.arxiv_2111_11855.not_discrepancyValues_add_center_fin_three`).
   * **Repair**: Choosing $Y = I_n$ and absorbing the central eigenvalue difference into $X_{n-2}$
     repairs the decomposition for all $n \ne 1$ (`exists_hermitian_discrepancy_decomposition`),
     yielding Theorem 5.5 for all $n$ (`isWeaklyMajorizedBy_singularValuesVec_commutator_of_isHermitian`).

10. **Corollary 5.17: positive-definite conjugation maximizer (Section 5.3, `application.tex`)**:
    * At $n = 2$ with $A = B = \mathrm{diag}(2, 1)$ in the operator norm $\|\cdot\|_{(1)}$,
      $(R_2(\pi/4), R_2(\pi/4))$ gives $3 < 4$
      (`Papers.arxiv_2111_11855.not_isMaxOn_pairedRotation_posDef_conj`).
    * **Repair**: The sharp maximizer in every unitarily invariant seminorm is $(V Q^*, V J_n P^*)$
      (`isMaxOn_exchange_posDef_conj`).

11. **Complex scalar $s \in \mathbb{C}$ in Hermitian SDP constraint (Section 6.2, `computation.tex`)**:
    * Whenever $m \ge 1$, $(Z + s I_m - X) \succeq 0$ with $Z \succeq 0$ and $X$ Hermitian forces
      $s.\mathrm{im} = 0$ (`Papers.arxiv_2111_11855.im_eq_zero_of_posSemidef_add_smul_one_sub`,
      `Papers.arxiv_2111_11855.not_posSemidef_smul_I_one`).
    * **Repair**: Both `hermitian_kyFan_sdp_iff` ($s \in \mathbb{R}$) and
      `hermitian_kyFan_sdp_complex_iff` ($s \in \mathbb{C}$) hold and yield exact SDP formulas
      (`isLeast_sdp_discrepancyNorm`, `isLeast_real_sdp_discrepancyNorm`).

12. **Explicit $2 \times 2$ formula in Section 7 (`discussion.tex:20-23`)**:
    * The explicit $2 \times 2$ display formula omits conjugation / real restriction and fails on
      $\mathrm{diag}(i, -i)$
      (`Papers.arxiv_2111_11855.discrepancyValues_fin_two_complex_erratum_example`).
    * **Repair**: The display formula holds for all real $2 \times 2$ matrices
      (`discrepancyValues_real_fin_two`), while
      $\boldsymbol{\delta}(A) = \boldsymbol{\sigma}(A - \frac{\mathrm{tr}(A)}{2} I_2)$ holds for all
      complex $2 \times 2$ matrices (`discrepancyValues_fin_two`), proving Conjecture 7.1 for
      $n \le 2$ (`commutatorDiscrepancy_of_le_two`).

### Historical Notes (v1 Preprint Statements Fixed or Commented Out in v3)

The following counterexample theorems are retained in the Lean library for completeness; they
target claims from `arXiv:2111.11855v1` that were already fixed or commented out in
`arXiv:2111.11855v3`:

* **v1 Variational frame definition for $k \ge 2$ (revised in v3 `definitions.tex`)**: At
  $n = 2, k = 2$, maximizing $\sum_{j=1}^2 |\langle A x_j, y_j \rangle|$ over orthonormal pairs
  with $\sum_j \langle x_j, y_j \rangle = 0$ strictly exceeds `discrepancyNorm` and fails shift
  invariance (`variationalDiscrepancyFrameSet_one_one_eq_empty`,
  `variationalDiscrepancyNorm_two_ne_partialIsometryDiscrepancyNorm_two`,
  `not_variationalDiscrepancyNorm_two_le_discrepancyNorm_two`,
  `variationalDiscrepancyNorm_sub_smul_one_two_ne`,
  `not_variationalDiscrepancyNorm_eq_discrepancyNorm_hermitian_two`), whereas for $k = 1$
  (`discrepancyNorm_one_eq_variationalDiscrepancyNorm_one`) and for Hermitian $A$ with paired
  eigenvector frames (`exists_hermitian_discrepancy_frame_maximizer_of_le`,
  `partialIsometryDiscrepancyNorm_of_isHermitian`) agreement holds.
* **v1 $\mathrm{Re}\,\mathrm{tr}(M) = 0$ and $\Psi(1)$ wording in Theorem 4.13 (fixed in v3
  `properties.tex:190-200`)**: v3 states $\mathrm{tr}(M) = 0$ and explicitly notes $n \ge 2$; the
  library retains `re_trace_zero_unitary_not_mem_unitDiscrepancySet` and
  `unitDiscrepancySet_one_eq_empty` alongside the exact v3 characterization
  `mem_unitDiscrepancySet_iff_exists_traceless_unitary_sub_smul` and
  `unitDiscrepancySet_nonempty_iff`.
* **v1 Entrywise inequality $\mu_2(\boldsymbol{\delta}(A)) \le \mu_2(\boldsymbol{\sigma}(A))$
  (commented out in v3 `properties.tex:444-450`)**: The library retains
  `not_blockAvg_two_discrepancyValues_le_singularValuesVec_psd` on $\mathrm{diag}(3, 1, 0, 0)$
  alongside the general weak-majorization theorem
  `isWeaklyMajorizedBy_blockAvg_discrepancyValues_singularValuesVec`.
* **v1 Complex $\boldsymbol{\delta}(A, A^*) = \boldsymbol{\delta}(A)$ claim (revised in v3
  `application.tex`)**: The library retains `not_pairDiscrepancyValues_self_conjTranspose_complex`
  on $\mathrm{diag}(i, 0)$ alongside the general complex pair-discrepancy bounds
  (`isWeaklyMajorizedBy_singularValuesVec_sub_conjTranspose_pair`,
  `isWeaklyMajorizedBy_abs_eigVal_skewPart_pairDiscrepancyValues`,
  `isWeaklyMajorizedBy_singularValuesVec_sq_sub_mul_conjTranspose_pair`) and the real-matrix
  specializations (`pairDiscrepancyValues_self_conjTranspose`, etc.).
* **v1 Iterated commutator factor ordering, $k = 1$, and higher-order `argmax` set equality
  (revised in v3 `application.tex`)**: The library retains unconditional right/left iterated
  commutator bounds (`isWeaklyMajorizedBy_singularValuesVec_rightIteratedComm`, `_leftIteratedComm`),
  the $k = 1$ edge case (`not_isWeaklyMajorizedBy_rightIteratedComm_fin_one`), maximizer membership
  of $Q R_n(\pi/4) V^*$ (`isMaxOn_pairedRotation_iteratedComm_three`, `_five_left`, `_five_alt`),
  and the $4 \times 4$ `argmax`-separation theorems
  (`not_argmax_eq_iteratedComm_three_five_left_and_five_alt`,
  `not_argmax_eq_iteratedComm_five_left_five_alt`).
* **v1 Shift-minimization justification in Remark 5.3 (commented out in v3
  `application.tex:75-78`)**: The v1 phrase *"by minimizing the RHS of the above inequalities"* was
  commented out in v3. The library retains
  `not_isWeaklyMajorizedBy_sub_smul_diag_one_neg_one_one` on $\mathrm{diag}(1, -1, 1) \in \Psi_2(3)$
  alongside the unconditionally proved $\Psi_k(n)$ commutator cases
  (`isWeaklyMajorizedBy_singularValuesVec_commutator_of_mem_tracelessPartialIsometrySet`,
  `isWeaklyMajorizedBy_singularValuesVec_commutator_of_mem_unitDiscrepancySet`,
  `isWeaklyMajorizedBy_singularValuesVec_commutator_of_mem_unitDiscrepancyRankSet_le_one`,
  `isWeaklyMajorizedBy_singularValuesVec_commutator_of_exists_sub_smul`).

## Module Map

Root umbrella: [`Papers/arxiv_2111_11855.lean`](Papers/arxiv_2111_11855/) (imports all 21 modules
below; all declarations live inside `namespace Papers.arxiv_2111_11855`).

1. [`Defs.lean`](Papers/arxiv_2111_11855/Defs.lean) — Singular values, Ky Fan norms, partial-isometry and dual-ball sets,
   variational vs. dual-ball discrepancy norms and values (`§§1–3` and shared `§4` carriers).
2. [`MinimaxDuality.lean`](Papers/arxiv_2111_11855/MinimaxDuality.lean) — Weak/log-majorization preliminaries, paired
   rotations $R_n(\theta)$, Parker–Fillmore zero-diagonal conjugation, Sion minimax duality (`§4.1`).
3. [`HermitianDiscrepancy.lean`](Papers/arxiv_2111_11855/HermitianDiscrepancy.lean) — Closed-form discrepancy values and
   optimal frames for Hermitian matrices (`§4.2`).
4. [`HermitianInterlacing.lean`](Papers/arxiv_2111_11855/HermitianInterlacing.lean) — Hermitian looseness/slackness,
   corank-$1$ interlacing, spectral spread link (`§4.2`).
5. [`ExtremePoints.lean`](Papers/arxiv_2111_11855/ExtremePoints.lean) — Full equality characterization of extreme points of
   `kyFanDualBall n k` for $k \le n$ (`Lemma 2`, Part 1, `§4.1`).
6. [`Calculation.lean`](Papers/arxiv_2111_11855/Calculation.lean) — Collinear-eigenvalue normal matrices, real skew-symmetric
   matrices, real symmetric commutators, normal SOCP, smallest enclosing circle, geometric median
   (`§6`, `§6.1`).
7. [`Semidefinite.lean`](Papers/arxiv_2111_11855/Semidefinite.lean) — Nuclear and Ky Fan SDP characterizations of discrepancy
   norms (`§6.2`).
8. [`Discussion.lean`](Papers/arxiv_2111_11855/Discussion.lean) — `CommutatorDiscrepancyConjecture`, $2 \times 2$ complex
   and real closed forms, unconditional $n \le 2$ commutator bound (`§7`).
9. [`HermitianClasses.lean`](Papers/arxiv_2111_11855/HermitianClasses.lean) — Zero-diagonal SVD characterization, nilpotent
   rank-$1$ expansions, antidiagonal matrices, and complex/real Hamiltonian matrices (`§4.3`).
10. [`XDecomposition.lean`](Papers/arxiv_2111_11855/XDecomposition.lean) — X-matrices, $2 \times 2$ block decomposition,
    and Hermitian X-decomposition (`Appendix A`).
11. [`DiscrepancyClasses.lean`](Papers/arxiv_2111_11855/DiscrepancyClasses.lean) — Unit-discrepancy class $\Psi(n)$,
    discrepancy-rank $r^\delta$, rank-$1$ characterization, and $\mathcal{P}_k^0(n) \subset \Psi_k(n)$
    (`§4.3`).
12. [`Majorization.lean`](Papers/arxiv_2111_11855/Majorization.lean) — Additive, orthogonal-projection pinching, and
    2-/$m$-projection anti-pinching discrepancy majorization inequalities (`§4.4`).
13. [`BlockMajorization.lean`](Papers/arxiv_2111_11855/BlockMajorization.lean) — $2 \times 2$ off-diagonal block inequality,
    $S^* A S_\perp$ bound, $\boldsymbol{\delta}(e^{iX}) \prec_w \boldsymbol{\sigma}(X)$, and polar
    majorization (`§4.4`).
14. [`PrincipalAngles.lean`](Papers/arxiv_2111_11855/PrincipalAngles.lean) — Principal angles $\Theta(\mathcal{S}, e^{iX}\mathcal{S})
    \prec_w \boldsymbol{\delta}(X)|_{\min(k,n-k)}$ and $3 \times 3$ non-diagonal witness (`§4.4`).
15. [`DirectSumDiscrepancy.lean`](Papers/arxiv_2111_11855/DirectSumDiscrepancy.lean) — Pair-discrepancy direct-sum bound,
    $\mu_2$ spectral spread formula, repaired $\mu_k$ weak majorization, and $k$-fold direct sums
    (`§4.5`).
16. [`CommutatorBounds.lean`](Papers/arxiv_2111_11855/CommutatorBounds.lean) — Partial-isometry decomposition,
    $\boldsymbol{\sigma}([A, B]) \prec_w 2\boldsymbol{\delta}(A)\boldsymbol{\sigma}(B)$,
    $\Psi_k(n)$ cases, and $(A, A^*)$ / real skew-part bounds (`§§5–5.1`).
17. [`HermitianCommutator.lean`](Papers/arxiv_2111_11855/HermitianCommutator.lean) — Repaired Hermitian discrepancy
    decomposition, $\boldsymbol{\sigma}([A, B]) \prec_w 2\boldsymbol{\delta}(A)\boldsymbol{\delta}(B)$
    for Hermitian/collinear-normal matrices, orthogonal projections, and $A^2 B^2 - (AB)^2$ (`§5.1`).
18. [`MaximalNoncommutativity.lean`](Papers/arxiv_2111_11855/MaximalNoncommutativity.lean) — Fan's dominance theorem,
    unitary orbit diameter $d_k(A)$, and paired-rotation commutator maximizer (`§5.2`).
19. [`ExponentialConjugation.lean`](Papers/arxiv_2111_11855/ExponentialConjugation.lean) — Similarity majorization
    $\boldsymbol{\sigma}(e^A B e^{-A}) \prec_w \boldsymbol{\sigma}(B)\exp(2\boldsymbol{\delta}(A))$,
    $A B A^{-1}$ condition-number bound, and repaired sharp maximizer (`§5.3`).
20. [`IteratedCommutators.lean`](Papers/arxiv_2111_11855/IteratedCommutators.lean) — Right/left iterated commutator
    majorization bounds and $Q R_n(\pi/4) V^*$ maximizer membership (`§5.2`).
21. [`IteratedMaximizerCounterexamples.lean`](Papers/arxiv_2111_11855/IteratedMaximizerCounterexamples.lean) — Explicit
    $4 \times 4$ diagonal and positive-definite unitarily invariant norm counterexamples separating
    the three higher-order commutator `argmax` sets (`§5.2`).
