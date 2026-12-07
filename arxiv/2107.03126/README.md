# `arxiv-2107.03126` — A Generalized CUR Decomposition for Matrix Pairs

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`, zero custom axioms or megatheorems) of:

> Perfect Y. Gidisu and Michiel E. Hochstenbach,
> *A Generalized CUR decomposition for matrix pairs*,
> SIAM Journal on Mathematics of Data Science **4**(1), 386–409, 2022
> (`arXiv:2107.03126`, DOI `10.1137/21m1432119`, staged TeX source
> `gcur.tex`).

## Source & Attribution

- **Title**: *A Generalized CUR decomposition for matrix pairs*
- **Author(s)**: Perfect Y. Gidisu, Michiel E. Hochstenbach
- **Copyright**: Copyright © 2022 Perfect Y. Gidisu, Michiel E. Hochstenbach (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.03126 (`arXiv:2107.03126v2`); DOI: https://doi.org/10.1137/21m1432119; SIAM Journal on Mathematics of Data Science **4**(1), 386–409 (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` documentation are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope and Overview

Given two real matrices $A \in \mathbb{R}^{m \times n}$ and $B \in \mathbb{R}^{d \times n}$ sharing
a column space ($m \ge n$, $d \ge n$, $\mathrm{rank}(B) = n$), Gidisu and Hochstenbach introduce a
generalized CUR (GCUR) decomposition
$$A_k = C_A M_A R_A = (A P)\, M_A\, (S_A^{\mathsf{T}} A), \qquad B_k = C_B M_B R_B = (B P)\, M_B\, (S_B^{\mathsf{T}} B)$$
that couples the column-selection matrix $P$ across $A$ and $B$ by applying the Discrete Empirical
Interpolation Method (DEIM) to the generalized singular vectors of the Van Loan GSVD
$A = U \Gamma Y^{\mathsf{T}}$, $B = V \Sigma Y^{\mathsf{T}}$ ($Y = (X^{-1})^{\mathsf{T}}$).

All definitions, algorithms, propositions, theorems, algebraic examples, and deterministic
variational formulations across Sections 1–5 of `arXiv:2107.03126` are formalized inside
`namespace Papers.arxiv_2107_03126` under standard Lean axioms:

- **Formalized under standard Lean axioms**:
  - Section 1 deterministic colored-noise model (Example 1.1's rank-2 $3 \times 3$ matrix $A$,
    positive-definite non-isotropic covariance matrix $E^{\mathsf{T}} E$, and Cholesky factor $R$);
  - Section 2 full and reduced Van Loan GSVD existence, diagonalization, Pythagorean relation,
    nonincreasing ratio ordering, dual factor $Y = (X^{-1})^{\mathsf{T}}$, Gram congruence and
    Sylvester inertia / nullity preservation, pencil similarity diagonalizations and eigenvector
    identities, truncated GSVD residuals, and Proposition 2.1 (``) singular-value and
    spectral-norm bounds;
  - Section 3 deterministic smallest-index greedy DEIM selection (Algorithm 3.1, ``),
    stepwise $\ell_\infty$ residual attainment, coordinate interpolation, and Proposition 3.1
    (``) basis invariance;
  - Section 4.1 Definition 4.1 (``, `GeneralizedCUR`), Moore–Penrose middle matrix
    $M = C^+ A R^+$ (Gram-inverse closed form, joint Frobenius optimality, sequential spectral
    2-norm optimality, and submatrix-inverse interpolation comparison), Proposition 4.2 (``)
    relating GCUR of $(A, B)$ to DEIM-CUR of $A B^+$, $A B^{-1}$, and $A$, Generalized Interpolative
    Decompositions (`\eqref{eq:ID}`), and Algorithm 4.1 (``, `deimGCUR`)
    soundness and recurrence;
  - Section 4.2 SVD block partition, Proposition 4.3 principal-angle and per-vector directed-angle
    bounds on $\lVert A(I - Q_k Q_k^{\mathsf{T}}) \rVert_2^2$, exact equality $\psi_{k+1}(A)$ when
    $\mathrm{range}(Q_k) = \mathrm{range}(Z_k)$, and Example 4.4 ($\sin(\mathcal{Z}_1, \mathcal{Q}_1) = 1$);
  - Section 4.3 QR block partition of $Y$ (`\eqref{eq:QR}`, `\eqref{eq:T_hat}`), Propositions 4.5
    (``), 4.6 (``), and 4.7 (``), Theorem 4.8 (``)
    spectral error bounds for both $A$ and $B$, end-to-end Algorithm 4.1 (`deimGCUR`) bounds, and a
    rectangular $4 \times 3$ / $3 \times 3$ rank-2 intended-domain witness;
  - Section 5 Experiment 5.3 (``) trace-ratio maximization problem
    $\max_{U^{\mathsf{T}} U = I_k} \mathrm{Tr}[(U^{\mathsf{T}} B^{\mathsf{T}} B U)^{-1} (U^{\mathsf{T}} A^{\mathsf{T}} A U)]$,
    proving basis invariance, the global upper bound $\sum_{j < k} \gamma_j^2 / \sigma_j^2$, and
    exact attainment by any orthonormal basis of the leading $k$ right generalized singular vectors.
- **Empirical numerical benchmarks not formalized as theorems**:
  Monte Carlo subspace-angle averages in Table 1 (``) and the floating-point random
  matrix experiments, ten-fold ECOC / decision-tree cross-validation loss rates in Tables 2
  (``) and 3 (``), and scRNA-seq visualizations in Section 5 (Experiments
  5.1 ``, 5.2 ``, 5.3 `` classification benchmarks, and 5.4
  ``).

---

## Section-to-Module Mapping

All declarations below reside in `namespace Papers.arxiv_2107_03126`.

| Paper Section (`gcur.tex`) | Mathematical Content | Module & Key Declarations |
| :--- | :--- | :--- |
| Section 1, Example 1.1 (lines 208–223) | Rank-2 $3 \times 3$ matrix, colored-noise covariance $E^{\mathsf{T}} E \succ 0$, non-isotropy, and Cholesky factorization | `Papers/arxiv_2107_03126/SvdErrorBounds.lean`: `gcur_intro_example1_colored_noise` |
| Section 2 (``, lines 249–304) | Full & reduced Van Loan GSVD existence, congruence, Sylvester inertia, pencil similarity, TGSVD residuals, and Proposition 2.1 (``) | `Papers/arxiv_2107_03126/GsvdAndTruncated.lean`: `gcur_exists_fullVanLoanGSVD`, `gcur_exists_vanLoanGSVD`, `gcur_gsvd_diag_and_bounds`, `gcur_gram_inertia`, `gcur_similarity_left_inv_right`, `gcur_trunc_residual`, `gcur_pp1_singular_bounds`, `gcur_pp1_gamma_bounds`, `gcur_pp1_trunc_norm_bounds` |
| Section 3 (``, lines 305–348) | Deterministic DEIM selection (Algorithm 3.1 ``), $\ell_\infty$ pivot norm attainment, interpolation, and Proposition 3.1 (``) basis invariance | `Papers/arxiv_2107_03126/Defs.lean`: `gcur_deim_proj_interp`, `gcur_alg1_deim_recurrence`, `gcur_alg1_deim_inf_norm_and_nonzero`, `gcur_pp2_basis_invariance`, `gcur_pp2_basis_invariance_qr` |
| Section 4.1 (``, lines 349–441) | Definition 4.1 (``), middle-matrix optimality, Generalized ID (`\eqref{eq:ID}`), Algorithm 4.1 (``), and Proposition 4.2 (``) | `Papers/arxiv_2107_03126/Defs.lean`: `GeneralizedCUR`, `deimGCUR`, `gcur_deimGCUR_spec`, `gcur_middle_frobenius_opt`, `gcur_middle_seq_spectral_opt`, `gcur_id_pair`; `Papers/arxiv_2107_03126/DeimAndGcur.lean`: `gcur_pp3_induced_svd_fullRank`, `gcur_pp3_indices_eq_of_fullRank`, `gcur_pp3_eq_cur_of_one`, `gcur_deimGCUR_witness_fin_two` |
| Section 4.2 (lines 442–484) | Proposition 4.3 SVD subspace-angle & per-vector principal-angle bounds on $\lVert A(I - Q_k Q_k^{\mathsf{T}}) \rVert_2^2$, $\mathcal{Q}_k = \mathcal{Z}_k$ recovery, and Example 4.4 | `Papers/arxiv_2107_03126/SvdErrorBounds.lean`: `gcur_sec42_svd_partition`, `gcur_sec42_proposition`, `gcur_sec42_eq_singularValue_of_range_eq`, `gcur_sec42_example_large_sin` |
| Section 4.3 (lines 485–603) | Block QR of $Y$ (`\eqref{eq:QR}`), Propositions 4.5 (``), 4.6 (``), 4.7 (``), Theorem 4.8 (``) on $A$ and $B$, and rectangular witness | `Papers/arxiv_2107_03126/GsvdErrorBounds.lean`: `gcur_exists_qr_Y`, `gcur_qr_partition_identities`, `gcur_pp4_general`, `gcur_pp4_gsvd`, `gcur_pp4b_gsvd`, `gcur_pp5_orth_proj_bounds`, `gcur_theorem1_error_bound`, `gcur_theorem1_deimGCUR`, `gcur_theorem1_deimGCUR_B`, `gcur_theorem1_intended_domain_witness` |
| Section 5, Experiment 5.3 (``, lines 681–685) | Trace-ratio maximization $\max_{U^{\mathsf{T}} U = I_k} \mathrm{Tr}[(U^{\mathsf{T}} B^{\mathsf{T}} B U)^{-1} (U^{\mathsf{T}} A^{\mathsf{T}} A U)]$ via generalized singular vectors | `Papers/arxiv_2107_03126/SvdErrorBounds.lean`: `gcurTraceRatioObj`, `gcur_exp3_trace_ratio_max` |
| Statement Discrepancies & Witnesses | Full-rank counterexamples for Propositions 4.5 (``) / 4.6 (``) lower bounds, middle-matrix 2-norm optimality, Proposition 4.3 proof equalities, and Proposition 4.2 (``) repeated singular values | `Papers/arxiv_2107_03126/ErrataWitnesses.lean` and [Formalization Notes](#formalization-notes) below |

---

## Reusable Foundations

The paper modules build on two general matrix-analysis modules:
- `PaperLib.Analysis.Matrix.VanLoanGsvd`: singular-value product and minimum-singular-value
  inequalities, full and reduced Van Loan GSVD structures and existence from the Paige–Saunders
  GSVD, Gram congruence, pencil similarity, quotient SVD of $A B^+$, and truncated GSVD bounds.
- `PaperLib.NumericalAnalysis.LinearAlgebra.DeimCur`: deterministic smallest-index greedy DEIM
  selection with diagonal column-scaling invariance, DEIM projector basis invariance and Szyld
  Euclidean norm identities, Pythagorean Frobenius and sequential spectral optimality of
  $C^+ A R^+$, SVD principal-angle bounds, and Sorensen–Embree DEIM-CUR error bounds.

---

## Formalization Notes

All upper bounds in `arXiv:2107.03126` (`gcur.tex`) — including the
main GCUR approximation error bound in Theorem 4.8 (``, `gcur.tex:588–592`) and
Proposition 4.7 (``, `gcur.tex:557–562`) — hold unconditionally as stated under
standard Lean axioms. For several lower-bound, optimality, and proof-step statements where the
literal wording can fail on full-rank real matrices satisfying all standing assumptions of the paper,
we formalize explicit counterexamples alongside the sharp repaired statements:

1. **Trailing generalized singular value lower bound in Proposition 4.5 (``, `gcur.tex:510, 513`, `arXiv:2107.03126`)**:
   On `gcur.tex:510`, $A(I - Q_k Q_k^{\mathsf{T}})$ has rank at most $n - k < n$ for $k \ge 1$, so
   $\psi_{\min}(A(I - Q_k Q_k^{\mathsf{T}})) = 0$, whereas the sharp lower bound uses the
   $(n - k)$-th singular value $\psi_{n-k}(A(I - Q_k Q_k^{\mathsf{T}}))$
   (`Papers.arxiv_2107_03126.gcur_pp4_general`). On `gcur.tex:513`, the trailing diagonal block
   $\widehat{\Gamma} = \mathrm{diag}(\gamma_{k+1}, \dots, \gamma_n)$ satisfies
   $\gamma_{k+1} \ge \dots \ge \gamma_n$, so its minimum singular value is $\gamma_n$ rather than
   $\gamma_{k+1}$ whenever $k + 1 < n$. On a full-rank $3 \times 3$ pair $(A, B)$ with $k = 1$,
   `Papers.arxiv_2107_03126.errata_pp4_lower_bound_counterexample` proves
   $\lVert A - A \mathbb{P} \rVert_2 = 4/5 < 1 = \gamma_2 \cdot \psi_{\min}(T_{22}) \cdot \lVert (Q_1^{\mathsf{T}} P)^{-1} \rVert_2$,
   while `Papers.arxiv_2107_03126.gcur_pp4_gsvd` establishes the repaired $\gamma_n$ lower bound
   for all $1 \le k < n$, the $\gamma_{k+1}$ lower bound when $k + 1 = n$, and the unconditional
   $\gamma_{k+1}$ upper bound used downstream in Proposition 4.7 and Theorem 4.8.

2. **Left-side DEIM-GSVD lower bound in Proposition 4.6 (``, `gcur.tex:544`, `arXiv:2107.03126`)**:
   The stated lower bound $\gamma_{k+1} \cdot \psi_{\min}(\widehat{T}) \cdot \lVert (S^{\mathsf{T}} U_k)^{-1} \rVert_2 \le \lVert A - \mathbb{S} A \rVert_2$
   has two caveats while the $\gamma_{k+1}$ upper bound holds unconditionally: (a) when $m = n$ and
   $k + 1 < n$, the trailing diagonal factor is bounded below by $\gamma_n$ rather than
   $\gamma_{k+1}$ (`Papers.arxiv_2107_03126.errata_pp4b_square_counterexample`); and (b) when
   $m > n$, $\widehat{U} \in \mathbb{R}^{m \times (n - k)}$ spans an $(n - k)$-dimensional subspace
   of the $(m - k)$-dimensional complement of $\mathrm{range}(U_k)$, so $\lVert (S^{\mathsf{T}} U_k)^{-1} \rVert_2$
   must be replaced by $\lVert (I - \mathbb{S}) \widehat{U} \rVert_2$ even when $k + 1 = n$
   (`Papers.arxiv_2107_03126.errata_pp4b_tall_counterexample`). The repaired bounds for all $m \ge n$
   and $m = n$ are proved in `Papers.arxiv_2107_03126.gcur_pp4b_gsvd`.

3. **Joint Frobenius vs. sequential spectral 2-norm optimality of $M_A = C_A^+ A R_A^+$ (`gcur.tex:371`, `arXiv:2107.03126`)**:
   Under the paper's convention that $\lVert \cdot \rVert$ denotes the spectral 2-norm (`gcur.tex:244`),
   the prose at `gcur.tex:371` states that $M_A = (C_A^{\mathsf{T}} C_A)^{-1} C_A^{\mathsf{T}} A R_A^{\mathsf{T}} (R_A R_A^{\mathsf{T}})^{-1}$
   *"minimizes $\lVert A - C M R \rVert$ for a given $p$ and $s$"*. On the full-rank $2 \times 2$
   matrix $A = \bigl[\begin{smallmatrix} 1 & 1 \\ 2 & 0 \end{smallmatrix}\bigr]$ with $p = s = (0)$,
   `Papers.arxiv_2107_03126.errata_middle_spectral_norm_counterexample` proves that
   $M' = [1/2]$ gives strictly smaller spectral 2-norm error ($\le \sqrt{2}$) than
   $M_{\mathrm{opt}} = C^+ A R^+ = [3/5]$ ($\ge \sqrt{52/25}$). Joint Frobenius-norm optimality and
   sequential spectral 2-norm optimality of the two projection steps are proved in
   `Papers.arxiv_2107_03126.gcur_middle_frobenius_opt` and
   `Papers.arxiv_2107_03126.gcur_middle_seq_spectral_opt`.

4. **Repeated top-$k$ singular values under independent thin SVDs in Proposition 4.2 (``, `gcur.tex:374, 381`, `arXiv:2107.03126`)**:
   The standing assumption $\psi_k \ne \psi_{k+1}$ (`gcur.tex:201`) makes the $k$-dimensional
   dominant singular subspace unique, but when two singular values within the leading $k$ coincide
   (e.g., $\psi_1 = \psi_2 = 2 > 1 = \psi_3$ with $B = I_3$ and $k = 2$), an independently chosen
   ordered thin SVD of $A B^{-1}$ (or $A$) can rotate the repeated singular vectors and yield
   strictly different DEIM indices and column factors
   (`Papers.arxiv_2107_03126.errata_pp3_repeated_singular_values_counterexample`). The
   correspondence holds unconditionally for the GSVD-induced compact SVD
   (`Papers.arxiv_2107_03126.gcur_pp3_induced_svd_fullRank`,
   `Papers.arxiv_2107_03126.gcur_pp3_induced_svd_isUnit_sq`,
   `Papers.arxiv_2107_03126.gcur_pp3_induced_svd_eq_cur_of_one`) and for any ordered thin SVD
   when the leading $k$ nonzero generalized singular-value ratios are simple
   (`Papers.arxiv_2107_03126.gcur_pp3_indices_eq_of_fullRank`,
   `Papers.arxiv_2107_03126.gcur_pp3_indices_eq_of_isUnit_sq`,
   `Papers.arxiv_2107_03126.gcur_pp3_eq_cur_of_one`). Additionally, the final sentence of the
   proof on `gcur.tex:381` swaps the words "column and row indices" relative to lines 374 and 377.

5. **Proof-display and notational details (`gcur.tex:464, 472, 476, 505, 682–684`, `arXiv:2107.03126`)**:
   - In the proof of Proposition 4.3 (`gcur.tex:464, 472`), splitting $\lVert A(I - Q_k Q_k^{\mathsf{T}}) \rVert_2^2$ across the orthogonal column ranges $W_k$ and $W_\perp$ satisfies $\le$ (`Papers.arxiv_2107_03126.gcur_sec42_svd_partition`) rather than $=$ in general (`Papers.arxiv_2107_03126.errata_sec42_proof_equality_counterexample`), while both target inequalities of Proposition 4.3 (`gcur.tex:448–459`) hold as stated (`Papers.arxiv_2107_03126.gcur_sec42_proposition`). On `gcur.tex:476`, when $\mathcal{Q}_k = \mathcal{Z}_k$, $\lVert A(I - Q_k Q_k^{\mathsf{T}}) \rVert_2$ equals $\psi_{k+1}(A)$ rather than $\psi_k(A)$ (`Papers.arxiv_2107_03126.gcur_sec42_eq_singularValue_of_range_eq`).
   - On `gcur.tex:505`, expanding $A = U_k \Gamma_k Y_k^{\mathsf{T}} + \widehat{U} \widehat{\Gamma} \widehat{Y}^{\mathsf{T}}$ with $Y_k = Q_k T_k$ and $\widehat{Y} = Q \widehat{T}$ carries $T_k^{\mathsf{T}}$ and $\widehat{T}^{\mathsf{T}}$ (as written on lines 526 and 551; proved in `Papers.arxiv_2107_03126.gcur_qr_partition_identities`).
   - In Experiment 5.3 (``, `gcur.tex:682–684`), the leading $k$ right eigenvectors of $(B^{\mathsf{T}} B)^{-1} (A^{\mathsf{T}} A)$ are the leading $k$ columns of $X = (Y^{\mathsf{T}})^{-1}$, and an orthonormal basis $U_{\mathrm{hat}}$ ($U_{\mathrm{hat}}^{\mathsf{T}} U_{\mathrm{hat}} = I_k$) of their span attains the trace-ratio maximum $\sum_{j=1}^k \gamma_j^2 / \sigma_j^2$ (`Papers.arxiv_2107_03126.gcur_exp3_trace_ratio_max`).
