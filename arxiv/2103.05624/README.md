# Formalization of `arXiv:2103.05624` — *Characterizing total positivity: single vector tests via Linear Complementarity, sign non-reversal, and variation diminution*

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Paper**: Projesh Nath Choudhury, *Characterizing total positivity: single vector tests via
  Linear Complementarity, sign non-reversal, and variation diminution*,
  [arXiv:2103.05624v4](https://arxiv.org/abs/2103.05624) (published in *Bulletin of the London
  Mathematical Society*, 2022, DOI: [10.1112/blms.12601](https://doi.org/10.1112/blms.12601))
- **Root module**: `Papers/arxiv_2103_05624.lean` (`Papers.arxiv_2103_05624`)
- **Build**: `lake build`
- **Foundation**: Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
  with no custom axioms or incomplete proofs.
- **Scope**: Complete formalization of all definitions, main theorems (Theorems A, B, C, and D),
  corollaries, propositions, lemmas, remarks, examples, and cited prerequisites (Ingleton /
  Samelson–Thrall–Wesler, Fekete–Schoenberg, Choudhury–Kannan–Khare, Karlin, Pinkus /
  Gantmacher–Krein / Brown–Johnstone–MacGibbon, Whitney density, and Karlin–Khare kernel
  determinant signs) from the compiled source `TP_R1.tex`.

## Formalization Notes

One quantifier-range discrepancy in Theorem C(2) (``, `r ∈ [n]` printed in place of
`r ∈ [k]`) is documented with a compiling counterexample and amended theorem in
[Formalization Notes](#formalization-notes).

Recorded against the compiled LaTeX source `TP_R1.tex`
(`arXiv:2103.05624`, published in *Bull. London Math. Soc.*, 2022,
DOI: [10.1112/blms.12601](https://doi.org/10.1112/blms.12601)).

### 1. Theorem C(2) (``, `TP_R1.tex`, line 450): quantifier range `r ∈ [n]` vs `r ∈ [k]`

- **Source location**: Section 3 (``), Theorem C (``), item (2),
  `TP_R1.tex`, lines 444–457.
- **Note**: For integers $m, n \ge k \ge 1$ and $A \in \mathbb{R}^{m \times n}$,
  statement (1) is that $A$ is totally positive of order $k$, whereas statement (2) reads
  *"For every $r \in [n]$ and contiguous $r \times r$ submatrix $A_r$ of $A$, ..."* rather than
  $r \in [k]$. When $k < \min(m, n)$, condition (2) as printed tests contiguous minors of sizes
  $r > k$ as well, so the implication $(1) \Rightarrow (2)$ does not hold literally (and the proof
  on line 461 explicitly restricts the induction to $2 \le r \le k$).
- **Counterexample (Lean)**: `Papers.arxiv_2103_05624.tp_snr_literal_counterexample` in
  `Papers/arxiv_2103_05624/SignNonReversalTests.lean` exhibits the $3 \times 3$ matrix
  $$A = \begin{pmatrix} 3 & 2 & 1 \\ 2 & 2 & 2 \\ 1 & 2 & 3 \end{pmatrix}$$
  with $m = n = 3$ and $k = 2$. Here $A$ is $\mathrm{TP}_2$ (all $1 \times 1$ and $2 \times 2$
  minors are strictly positive), yet for $r = 3 \in [n]$ we have $\det A = 0$,
  $x^A = (2, -4, 2)^T \ne 0$, and $A x^A = 0$, so $A$ fails strict sign non-reversal at $x^A$.
- **Amended statement (Lean)**:
  `Papers.arxiv_2103_05624.isTotallyPositiveOfOrder_iff_singleVector_snr` in
  `Papers/arxiv_2103_05624/SignNonReversalTests.lean` (and its generalization
  `Papers.arxiv_2103_05624.isTotallyPositiveOfOrder_iff_singleVector_snr_of_isWeakAltSign`)
  restricts $r$ to $1 \le r \le k$, under which the equivalence $(1) \Leftrightarrow (2)$ holds
  unconditionally.

*(Minor typographical note not affecting mathematical content: in Lemma 2.11, `TP_R1.tex` line 387,
the conclusion prints $A_r z^1 = A_r z^2$ where the matrix is named $A \in \mathbb{R}^{n \times n}$;
the formalization `Papers.arxiv_2103_05624.mulVec_eq_of_isTotallyNonneg_isNondegenerateLCPVector`
states $A z^1 = A z^2$. Similarly, Proposition 5.7 on line 732 prints $\mathrm{SOL}(A_r, q)$ for
$A \in \mathbb{R}^{r \times r}$, and
`Papers.arxiv_2103_05624.not_exists_lcp_disjoint_consecutive_pos_of_isTotallyPositiveOfOrder` uses
$A$.)*

## Source & Attribution

- **Title**: *Characterizing total positivity: single vector tests via Linear Complementarity, sign
  non-reversal, and variation diminution*
- **Author(s)**: Projesh Nath Choudhury
- **Source**: [https://arxiv.org/abs/2103.05624](https://arxiv.org/abs/2103.05624)
  (`arXiv:2103.05624`; compiled LaTeX `TP_R1.tex` corresponding to the published revision);
  DOI: [10.1112/blms.12601](https://doi.org/10.1112/blms.12601); Journal reference: *Bulletin of
  the London Mathematical Society*, 2022-03-23.
- **Copyright**: Copyright © 2021–2022 Projesh Nath Choudhury (retained by the original author
  under CC BY 4.0).
- **Source Paper License**:
  [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/)
  ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Disclaimer of Warranties**: The original preprint is provided under CC BY 4.0 subject to its
  disclaimer of warranties and limitation of liability (Section 5 of
  [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2103_05624.lean` and
  `Papers/arxiv_2103_05624/**/*.lean`) and accompanying `README.md` files are a
  modified, adapted work generated by AI from the source preprint: informal definitions, lemmas,
  theorems, examples, and proofs were translated and formalized in Lean 4 (with one
  quantifier-range discrepancy recorded in [Formalization Notes](#formalization-notes)). Nothing in this formalization
  implies endorsement by, or affiliation with, the original author or copyright holders.

## Overview of Results

All paper-specific definitions and theorems are defined inside `namespace Papers.arxiv_2103_05624`.

1. **Linear Complementarity and Total Positivity (`LcpTotalPositivity.lean`)**:
   - **Theorem A (`Papers.arxiv_2103_05624.isTotallyPositiveOfOrder_tfae_lcp`)**: 4-way
     equivalence characterizing `TP_k` matrices via unique solvability of `LCP(A_r, q)` on
     arbitrary or contiguous square submatrices (`q < 0`), and via exclusion of simultaneous
     alternating-pattern solutions `(+, 0, +, 0, ...)^T` and `(0, +, 0, +, ...)^T`.
   - **Theorem B (`Papers.arxiv_2103_05624.isTotallyPositiveOfOrder_iff_singleVector_lcp`)** and
     Remark 2.4 (`Papers.arxiv_2103_05624.isTotallyPositiveOfOrder_iff_singleVector_lcp_weighted`):
     single-vector LCP characterizations at `x^{A_r} = (A_r^{11}, 0, A_r^{13}, 0, ...)^T`,
     `q^{A_r} = -A_r x^{A_r}` and weighted odd-row combinations.
   - **Corollary 1.2 (`Papers.arxiv_2103_05624.isPolyaFreqSeqOfOrder_iff_lcp`)**: characterization
     of `TP_k` Pólya frequency sequences `(c_n)_{n ∈ ℤ}` via unique solvability of contiguous
     Toeplitz LCPs for `q < 0`.
   - **Subsection 2.1 (`TN_k` / `TN` and LCP)**: sufficient conditions (`Proposition 2.6`,
     `Proposition 2.8`), explicit counterexamples to their converses (`Example 2.7`, `Remark 2.9`,
     and a `2 × 2` `TN` matrix with unsolvable LCP), unique solvability for nonsingular `TN`
     matrices via Karlin's lemma, partial converses under nondegenerate `q` (`Lemma 2.11`) and
     under invertible column-basis principal submatrices (`Theorem 2.12`), and zero-coordinate
     reduction when `q_i ≥ 0` (`Remark 2.13`).

2. **Single-Vector Sign Non-Reversal Tests (`SignNonReversalTests.lean`)**:
   - **Theorem 3.1 (`Papers.arxiv_2103_05624.isTotallyPositiveOfOrder_iff_ckk_singleVector`)**:
     the Choudhury–Kannan–Khare single-vector sign non-reversal criterion with non-annihilation on
     `ℝ^r_alt`.
   - **Theorem C (`Papers.arxiv_2103_05624.isTotallyPositiveOfOrder_iff_singleVector_snr`)** and
     **Remark 3.2 (`Papers.arxiv_2103_05624.isTotallyPositiveOfOrder_iff_singleVector_snr_of_isWeakAltSign`)**:
     unconditional single-vector sign non-reversal characterization of `TP_k` at the first adjugate
     column `x^{A_r} = adj(A_r) e_1` (and at `adj(A_r) α` for any nonzero weakly alternating `α`),
     together with `Papers.arxiv_2103_05624.tp_snr_literal_counterexample` documenting the
     `r ∈ [n]` vs `r ∈ [k]` quantifier typo.
   - **Remark 3.3 (`Papers.arxiv_2103_05624.isTotallyNonnegOfOrder_iff_singleVector_snr_of_altSignOrthant`,
     `Papers.arxiv_2103_05624.isTotallyNonnegOfOrder_iff_singleVector_snr_detPow`)**: `TN_k`
     single-vector non-strict sign non-reversal characterizations at `adj(A_r) α` and
     `(det A_r)^p adj(A_r) d`.

3. **Single-Vector Variation Diminishing Tests (`VariationDiminishingTests.lean`)**:
   - **Theorem D (`Papers.arxiv_2103_05624.isTotallyPositive_tfae_singleVector_variationDiminishing`)**
     and **Remark 4.4**: 3-way equivalence between total positivity, the full Gantmacher–Krein /
     Brown–Johnstone–MacGibbon variation-diminishing property, and single-vector strict variation
     diminution at `x^{A_r} = adj(A_r) e_1` (and `adj(A_r) α` for weakly alternating `α`).
   - **Theorem 4.5 (`Papers.arxiv_2103_05624.isTotallyNonnegRect_tfae_singleVector_variationDiminishing`)**:
     3-way equivalence between total nonnegativity, full weak variation diminution, and
     single-vector weak variation diminution at `adj(A_r) α` for any fixed `α ∈ ℝ^r_alt`.

4. **Failure of Non-Alternating Open Orthants (`OtherOrthants.lean`)**:
   - **Theorem 5.1 (`Papers.arxiv_2103_05624.isTotallyPositiveOfOrder_pred_vd_and_snr_of_not_altSign`)**
     and **Theorem 5.3 (`Papers.arxiv_2103_05624.isTotallyNonnegOfOrder_pred_vd_and_snr_of_not_altSign`)**:
     every `TP_{r-1}` (resp. `TN_{r-1}`) `r × r` matrix automatically satisfies strict (resp. weak)
     variation diminution and strict (resp. non-strict) sign non-reversal at every vector in every
     open orthant other than `ℝ^r_alt`.
   - **Example 5.2 (`Papers.arxiv_2103_05624.karlinExample_isTotallyPositiveOfOrder_pred_and_det_neg`,
     `Papers.arxiv_2103_05624.karlinExample_khare_threshold`)**: full Lean 4 proof via
     iterated interval integration of Khare's power-difference determinant sign theorem for
     Karlin's kernel `Ω(x) = x e^{-x} 1_{x > 0}`, producing explicit `n × n` `TP_{n-1}` matrices
     with negative determinant for every `n ≥ 3`.
   - **Propositions 5.6 and 5.7 (`Papers.arxiv_2103_05624.otherOrthants_cannot_characterize_tp_or_tn`,
     `Papers.arxiv_2103_05624.not_exists_lcp_disjoint_consecutive_pos_of_isTotallyPositiveOfOrder`,
     `Papers.arxiv_2103_05624.otherOrthants_cannot_characterize_tp_via_lcp`)**: impossibility of
     characterizing `TP` or `TN` via variation diminution, sign non-reversal, or disjoint-support
     LCP solution pairs using any open orthant other than `ℝ^r_alt`.

## Source-to-Lean Correspondence

| Paper Item (`TP_R1.tex`, `arXiv:2103.05624`) | Primary Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sec. 1, Def. 1.1 & Eq. (1.1)–(1.2) | `LcpTotalPositivity.lean`, `PaperLib.Analysis.TotalPositivity.{SignNonReversal,Basic}`, `PaperLib.Optimization.Complementarity.Basic` | `Complementarity.IsLCPSolution`, `Matrix.HasSignNonReversalOn`, `Matrix.HasNonStrictSignNonReversalOn`, `Matrix.altSignOrthant`, `Matrix.contiguousSubmatrix`, `Papers.arxiv_2103_05624.lcpTestVec`, `Papers.arxiv_2103_05624.lcpTestRHS` |
| Sec. 1–2, Thm. A (``) | `LcpTotalPositivity.lean` | `Papers.arxiv_2103_05624.isTotallyPositiveOfOrder_tfae_lcp` |
| Sec. 1–2, Thm. B (``) & Rem. 2.4 | `LcpTotalPositivity.lean` | `Papers.arxiv_2103_05624.isTotallyPositiveOfOrder_iff_singleVector_lcp`, `Papers.arxiv_2103_05624.isTotallyPositiveOfOrder_iff_singleVector_lcp_weighted` |
| Sec. 1, Cor. 1.2 (Pólya frequency sequences) | `LcpTotalPositivity.lean` | `Papers.arxiv_2103_05624.IsPolyaFreqSeqOfOrder`, `Papers.arxiv_2103_05624.isPolyaFreqSeqOfOrder_iff_lcp` |
| Sec. 2, Thm. 2.1 (``), Thm. 2.2 (``), Thm. 2.3 (``), Thm. 2.5 (``), Lem. 2.10 (``) | `PaperLib.Optimization.Complementarity.PositivelyBounded`, `PaperLib.Analysis.TotalPositivity.{Basic,SignNonReversal}` | `Matrix.isPMatrix_iff_forall_existsUnique_isLCPSolution`, `Matrix.isTotallyPositiveOfOrder_tfae_signNonReversal`, `Matrix.isTotallyPositiveOfOrder_iff_hasPosContiguousMinorsOfOrder`, `Matrix.isTotallyNonnegOfOrder_tfae_nonStrictSignNonReversal`, `Matrix.IsTotallyNonneg.isPMatrix_of_det_ne_zero` |
| Sec. 2.1, Prop. 2.6 (``), Ex. 2.7, Prop. 2.8 (``), Rem. 2.9, Lem. 2.11, Thm. 2.12, Rem. 2.13 | `LcpTotalPositivity.lean` | `Papers.arxiv_2103_05624.isTotallyNonnegOfOrder_of_lcp_mulVec_eq`, `Papers.arxiv_2103_05624.tnlcp_converse_counterexample`, `Papers.arxiv_2103_05624.isTotallyNonnegOfOrder_of_singleVector_lcp_mulVec_eq`, `Papers.arxiv_2103_05624.tnlcp1_converse_counterexample`, `Papers.arxiv_2103_05624.mulVec_eq_of_isTotallyNonneg_isNondegenerateLCPVector`, `Papers.arxiv_2103_05624.mulVec_eq_of_isTotallyNonneg_colBasis_principalMinor_ne_zero`, `Papers.arxiv_2103_05624.isLCPSolution_insertZero_of_nonneg` |
| Sec. 3, Thm. 3.1 (``), Thm. C (``), Rem. 3.2 (``), Rem. 3.3 | `SignNonReversalTests.lean` | `Papers.arxiv_2103_05624.isTotallyPositiveOfOrder_iff_ckk_singleVector`, `Papers.arxiv_2103_05624.isTotallyPositiveOfOrder_iff_singleVector_snr`, `Papers.arxiv_2103_05624.tp_snr_literal_counterexample`, `Papers.arxiv_2103_05624.isTotallyPositiveOfOrder_iff_singleVector_snr_of_isWeakAltSign`, `Papers.arxiv_2103_05624.isTotallyNonnegOfOrder_iff_singleVector_snr_of_altSignOrthant`, `Papers.arxiv_2103_05624.isTotallyNonnegOfOrder_iff_singleVector_snr_detPow` |
| Sec. 4, Def. 4.1, Thm. 4.2 (``), Thm. 4.3 (``) | `PaperLib.Analysis.SignRegularity.SignVariations`, `PaperLib.Analysis.TotalPositivity.OrderVariationDiminishing` | `Matrix.weakSignChanges`, `Matrix.strongSignChanges`, `Matrix.isTotallyPositive_iff_variationDiminishing`, `Matrix.isTotallyNonnegRect_iff_variationDiminishing` |
| Sec. 4, Thm. D (``), Rem. 4.4, Thm. 4.5 (``) | `VariationDiminishingTests.lean` | `Papers.arxiv_2103_05624.isTotallyPositive_tfae_singleVector_variationDiminishing`, `Papers.arxiv_2103_05624.isTotallyPositive_tfae_singleVector_vd_of_isWeakAltSign`, `Papers.arxiv_2103_05624.isTotallyNonnegRect_tfae_singleVector_variationDiminishing` |
| Sec. 5, Thm. 5.1 (``), Ex. 5.2 (``), Thm. 5.3 (``), Thm. 5.4 (``), Lem. 5.5 (``), Prop. 5.6, Prop. 5.7 | `OtherOrthants.lean`, `PaperLib.Analysis.SignRegularity.SignVariations`, `PaperLib.Analysis.TotalPositivity.{OrderVariationDiminishing,KarlinKernel}` | `Papers.arxiv_2103_05624.isTotallyPositiveOfOrder_pred_vd_and_snr_of_not_altSign`, `Papers.arxiv_2103_05624.karlinExample_isTotallyPositiveOfOrder_pred_and_det_neg`, `Papers.arxiv_2103_05624.isTotallyNonnegOfOrder_pred_vd_and_snr_of_not_altSign`, `Matrix.dense_isTotallyPositiveOfOrder`, `Matrix.strongSignChanges_add_weakSignChanges_altSign`, `Matrix.weakSignChanges_le_liminf`, `Matrix.limsup_strongSignChanges_le`, `Papers.arxiv_2103_05624.otherOrthants_cannot_characterize_tp_or_tn`, `Papers.arxiv_2103_05624.not_exists_lcp_disjoint_consecutive_pos_of_isTotallyPositiveOfOrder` |
