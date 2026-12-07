# On Eigenvalues of Symmetric Matrices with PSD Principal Submatrices

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Khazhgali Kozhasov, *"On eigenvalues of symmetric matrices with PSD
principal submatrices"* (`arXiv:2103.15811v1`), verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

This file records one minor boundary hypothesis needed for a sentence in Section 2 of Khazhgali
Kozhasov, *"On eigenvalues of symmetric matrices with PSD principal submatrices"*
(`arXiv:2103.15811v1`, `locally_symmetric_matrices.tex`).

### 1. Endpoint `k = n` in the Hyperbolicity Cone Positive-Entry Remark (Section 2, line 130)

- **Source location**: `locally_symmetric_matrices.tex` (`arXiv:2103.15811v1`), Section 2 (*Some
  open questions*), line 130, sentence 2:
  > *"Generalizing [BDSS2020, Lemma 2] one can show that if a vector $\lambda \in H(e^n_k)$ has
  > $n - k$ negative entries, then the other $k$ entries must be positive."*
- **Note**: In Section 1 (line 42), the standing parameter range is $k \in \{1, \dots, n\}$.
  When $k = n$, the hyperbolicity cone $H(e^n_n)$ of $e^n_n(\lambda) = \lambda_1 \cdots \lambda_n$
  is the nonnegative orthant $\mathbb{R}^n_{\ge 0}$, and $n - k = 0$. Any nonzero vector on the
  boundary of $\mathbb{R}^n_{\ge 0}$ — for example, $\lambda = (1, 0) \in H(e^2_2)$ for
  $n = k = 2$ — is a nonzero element of $H(e^n_n)$ with $n - n = 0$ negative entries, yet has at
  least one entry equal to $0$ rather than strictly positive. (In the cited paper by Blekherman,
  Dey, Shu, and Sun, `arXiv:2012.04031`, Lemma 2 is stated for $k = n - 1$, where $k < n$ holds
  automatically and $P(t) = \prod_{i=1}^n (t + \lambda_i)$ undergoes at least $n - k \ge 1$
  differentiations so that a root at $t = 0$ forces a strictly positive root of $P^{(n-k)}$ by
  Rolle's theorem.)
- **Counterexample in Lean**:
  `Papers.arxiv_2103_15811.esymmHyperbolicityCone_boundary_zero_counterexample` in
  `Papers/arxiv_2103_15811/OpenQuestions.lean` verifies (under standard Lean axioms) that for
  $n = k = 2$ (satisfying $k \in \{1, \dots, n\}$), the nonzero vector
  $\lambda = (1, 0) \in \mathbb{R}^2$ belongs to
  `Papers.arxiv_2103_15811.esymmHyperbolicityCone 2 2`, has `0 = 2 - 2` negative entries, and
  has second coordinate $\lambda_2 = 0 \not> 0$.
- **Amended statement in Lean**: Adding the strict inequality `k < n`,
  `Papers.arxiv_2103_15811.other_entries_pos_of_mem_esymmHyperbolicityCone` in
  `Papers/arxiv_2103_15811/OpenQuestions.lean` proves that for every `k < n` and every
  `lam ∈ Papers.arxiv_2103_15811.esymmHyperbolicityCone n k` with `n - k` negative entries, all
  remaining `k` entries are strictly positive (with non-vacuity verified by
  `Papers.arxiv_2103_15811.other_entries_pos_of_mem_esymmHyperbolicityCone_nonvacuous`).

## Source & Attribution

- **Title**: *On eigenvalues of symmetric matrices with PSD principal submatrices*
- **Author**: Khazhgali Kozhasov (Technische Universität Braunschweig)
- **Source**: `arXiv:2103.15811v1` (`2021-03-29`), <https://arxiv.org/abs/2103.15811>
- **Copyright**: Copyright © 2021 Khazhgali Kozhasov, retained under the license below.
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — canonical deed
  <https://creativecommons.org/licenses/by/4.0/> and legal code
  <https://creativecommons.org/licenses/by/4.0/legalcode>.
- **Disclaimer of Warranties**: The source preprint is provided without warranties of any kind, as
  set forth in Section 5 (Disclaimer of Warranties and Limitation of Liability) of the CC BY 4.0
  license.
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2103_15811.lean` and
  `Papers/arxiv_2103_15811/*.lean`) together with `README.md` constitute an
  AI-generated formalization adapted from `arXiv:2103.15811v1`, including constructive matrix-level
  realizations of cited results from Blekherman, Dey, Shu, and Sun (`arXiv:2012.04031`) and the
  classical Schur–Horn theorem.
- **Non-Endorsement**: Nothing in this formalization constitutes or implies any endorsement by the
  original author or licensor.

## Mathematical Scope

Every formalizable definition, lemma, proposition, theorem, corollary, remark, and concrete example
in the compiled preprint `locally_symmetric_matrices.tex` (`arXiv:2103.15811v1`) is proved inside
`namespace Papers.arxiv_2103_15811` under standard Lean axioms, with no custom axioms or
megatheorems, on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (including
`MvPolynomial.hyperbolicityCone` for the hyperbolicity cone $H(e^n_k)$ and
`TauCeti.Analysis.Matrix.UnitaryGroup.SchurHorn` for Schur–Horn):

1. **`k`-Locally PSD Cones, Hierarchy, Hyperbolicity Cones, and Zero-Padding (`Defs.lean`,
   `LocallyPsdCone.lean`, `HyperbolicityEmbedding.lean`)**: For `n, k : ℕ`, the set
   $\mathcal{S}^{n,k}$ of $n \times n$ real symmetric matrices whose $k \times k$ principal
   submatrices are positive semidefinite is formalized as a closed pointed convex cone
   (`Papers.arxiv_2103_15811.locallyPosSemidefCone`), satisfying $\mathcal{S}^{n,n} = \mathrm{PSD}_n$
   (`locallyPosSemidefSet_self_eq`), $\lambda(\mathcal{S}^{n,n}) = \mathbb{R}^n_{\ge 0}$
   (`permutedEigenvalueSet_self_eq`), and the strict hierarchy $\mathcal{S}^{n,k+1} \subsetneq
   \mathcal{S}^{n,k}$ for $k < n$ (`locallyPosSemidefSet_succ_ssubset`). The permuted eigenvalue
   locus $\lambda(\mathcal{S}^{n,k})$ is contained in the canonical closed hyperbolicity cone
   $H(e^n_k) = \mathrm{MvPolynomial.hyperbolicityCone}\,(\mathrm{MvPolynomial.esymm}\,(\mathrm{Fin}\,n)\,\mathbb{R}\,k)\,1$
   (`permutedEigenvalueSet_subset_esymmHyperbolicityCone`), and satisfies the zero-padding embedding
   `` (`finAppend_zero_mem_permutedEigenvalueSet`,
   `append_zero_mem_permutedEigenvalueSet`).
2. **Nonconvexity of $\lambda(\mathcal{S}^{4,2})$ and Elimination Ideal (`Nonconvexity.lean`,
   `EliminationIdeal.lean`)**: Proves that $(4, 4, -1, -1) \in H(e^4_2)$ is the midpoint of
   $(4, 4, -2, 0), (4, 4, 0, -2) \in \lambda(\mathcal{S}^{4,2})$, yet
   $(4, 4, -1, -1) \notin \lambda(\mathcal{S}^{4,2})$, establishing both the strict inclusion
   $\lambda(\mathcal{S}^{4,2}) \subsetneq H(e^4_2)$
   (`permutedEigenvalueSet_four_two_ssubset_esymmHyperbolicityCone`) and nonconvexity of
   $\lambda(\mathcal{S}^{4,2})$ (`not_convex_permutedEigenvalueSet_four_two`). Also formalizes
   the elimination-ideal polynomials $L$ and $F$ (`paperIdealPolyL`, `paperIdealPolyF`), proves
   their algebraic vanishing on the $2 \times 2$ principal minors of any real symmetric matrix with
   spectrum $(4, 4, -1, -1)$ (`paperIdealPolyL_eq_zero_of_charpoly`,
   `sq_mul_paperIdealPolyF_eq_zero_of_charpoly`), proves $F \le -1155 < 0$ on the unit $5$-simplex
   $\Delta$ (`paperIdealPolyF_neg_on_unitSimplex`), the lower bound $\sum m_{ij} > 1$ on
   nonnegative zeros of $F$, and the explicit nonnegative root $(0, 0, 0, 0, 16/5)$ of $F$ with
   coordinate sum $3.2$ (`paperIdealPolyF_witness_sixteen_fifths`).
3. **Star-Shapedness and the $k = 1$ Characterization (`StarAndRankOne.lean`)**: Proves that
   $\lambda(\mathcal{S}^{n,k})$ is closed under addition of nonnegative vectors in
   $\mathbb{R}^n_{\ge 0}$ (`add_nonneg_mem_permutedEigenvalueSet`) and star-shaped with respect to
   every point of $\mathbb{R}^n_{\ge 0}$ (`starConvex_permutedEigenvalueSet_of_nonneg`),
   establishes the Schur–Horn majorization characterization for real symmetric matrices with
   antitone diagonals and eigenvalues (`schurHorn_antitone_iff`), characterizes the ordered cone
   $\lambda_\le(\mathcal{S}^{n,1})$ as a convex polyhedral cone (`orderedEigenvalueSet_one_eq`,
   `convex_orderedEigenvalueSet_one`), and proves
   $\lambda(\mathcal{S}^{n,1}) = H(e^n_1) = \{\lambda \in \mathbb{R}^n : \sum_{j=1}^n \lambda_j \ge 0\}$
   (`permutedEigenvalueSet_one_eq`, `permutedEigenvalueSet_one_eq_esymmHyperbolicityCone`).
4. **Vectors in $H(e^4_2)$ with at Most One Negative Entry (`HyperbolicBoundary.lean`)**: Proves
   constructively that every $\lambda \in H(e^4_2)$ with at most one negative entry belongs to
   $\lambda(\mathcal{S}^{4,2})$ (`mem_permutedEigenvalueSet_four_two_of_neg_card_le_one`),
   including a self-contained constructive proof of the `frontier (H(e^4_2))` / $e^4_2(\mu) = 0$
   boundary realization (`mem_permutedEigenvalueSet_four_two_of_boundary`,
   `mem_permutedEigenvalueSet_four_two_of_frontier`) via the rank-one matrix determinant lemma
   (`det_diagonal_add_vecMulVec`).
5. **Hyperbolicity Negative-Entry Bounds and Section 2 Example (`OpenQuestions.lean`)**: Proves via
   iterated Rolle's theorem that every $\lambda \in H(e^n_k)$ ($k \le n$) has at most $n - k$
   negative entries (`neg_count_le_of_mem_esymmHyperbolicityCone`), that when $k < n$ and
   $\lambda \in H(e^n_k)$ has $n - k$ negative entries all remaining entries are strictly positive
   (`other_entries_pos_of_mem_esymmHyperbolicityCone`, with non-vacuity witness
   `other_entries_pos_of_mem_esymmHyperbolicityCone_nonvacuous` and the $k = n = 2$ endpoint
   counterexample `esymmHyperbolicityCone_boundary_zero_counterexample` documented in `## Formalization Notes`),
   and that the explicit $4 \times 4$ matrix in Section 2 belongs to $\mathcal{S}^{4,2}$ and has
   characteristic polynomial $t^4 - 786 t^3 + 153259 t^2 + 467900 t + 156800$ with exactly two
   negative eigenvalues (`openQuestionsMatrix_mem_locallyPosSemidefSet`,
   `openQuestionsMatrix_neg_eigenvalue_card`). Open questions posed in Section 2 and Remark
   `rem:sos` (convexity of $\lambda_\le(\mathcal{S}^{n,k})$ in general, existence of $n - k$
   negative eigenvalues in $\mathcal{S}^{n,k}$ for arbitrary $(n, k)$, and an explicit algebraic SOS
   certificate for $\ell - 2$ on $\{F = 0\} \cap \mathbb{R}^5_{\ge 0}$) are informal research
   problems in the source paper rather than proved theorems.

## Section-to-Module Mapping

All declarations below reside in `namespace Papers.arxiv_2103_15811`.

| Source section / label (`arXiv:2103.15811v1`) | Lean module | Key declarations |
|:--- |:--- |:--- |
| Section 1 (definitions of $\mathcal{S}^{n,k}$, $\lambda(\mathcal{S}^{n,k})$, $H(e^n_k)$) | `Papers/arxiv_2103_15811/Defs.lean` | `IsLocallyPosSemidef`, `locallyPosSemidefSet`, `orderedEigenvalues`, `orderedEigenvalueSet`, `permutedEigenvalueSet`, `esymmHyperbolicityCone` |
| Section 1 (cone structure, hierarchy, $\lambda(\mathcal{S}^{n,n}) = \mathbb{R}^n_{\ge 0}$) | `Papers/arxiv_2103_15811/LocallyPsdCone.lean` | `locallyPosSemidefCone`, `locallyPosSemidefSet_self_eq`, `locallyPosSemidefSet_succ_ssubset`, `permutedEigenvalueSet_self_eq` |
| Section 1 ($\lambda(\mathcal{S}^{n,k}) \subseteq H(e^n_k)$) & Section 4 (``) | `Papers/arxiv_2103_15811/HyperbolicityEmbedding.lean` | `mem_esymmHyperbolicityCone_iff`, `mem_frontier_esymmHyperbolicityCone_iff`, `permutedEigenvalueSet_subset_esymmHyperbolicityCone`, `finAppend_zero_mem_permutedEigenvalueSet`, `append_zero_mem_permutedEigenvalueSet` |
| Section 1 (``, ``) | `Papers/arxiv_2103_15811/Nonconvexity.lean` | `vec44Neg1_mem_esymmHyperbolicityCone`, `vec44Neg20_mem_permutedEigenvalueSet`, `vec440Neg2_mem_permutedEigenvalueSet`, `vec44Neg1_notMem_permutedEigenvalueSet`, `permutedEigenvalueSet_four_two_ssubset_esymmHyperbolicityCone`, `not_convex_permutedEigenvalueSet_four_two` |
| Section 4 (elimination ideal $L, F$ & ``) | `Papers/arxiv_2103_15811/EliminationIdeal.lean` | `paperIdealPolyL`, `paperIdealPolyF`, `paperIdealPolyL_eq_zero_of_charpoly`, `sq_mul_paperIdealPolyF_eq_zero_of_charpoly`, `paperIdealPolyF_neg_on_unitSimplex`, `one_lt_sum_of_paperIdealPolyF_eq_zero`, `no_nonneg_common_zero_paperIdealPolyL_paperIdealPolyF`, `paperIdealPolyF_witness_sixteen_fifths` |
| Section 1 (``, ``), Section 2 ($\lambda_\le(\mathcal{S}^{n,1})$), Section 4 (``) | `Papers/arxiv_2103_15811/StarAndRankOne.lean` | `add_nonneg_mem_permutedEigenvalueSet`, `starConvex_permutedEigenvalueSet_of_nonneg`, `schurHorn_antitone_iff`, `orderedEigenvalueSet_one_eq`, `convex_orderedEigenvalueSet_one`, `permutedEigenvalueSet_one_eq`, `permutedEigenvalueSet_one_eq_esymmHyperbolicityCone` |
| Section 1 & Section 4 (``) | `Papers/arxiv_2103_15811/HyperbolicBoundary.lean` | `det_diagonal_add_vecMulVec`, `mem_permutedEigenvalueSet_four_two_of_boundary`, `mem_permutedEigenvalueSet_four_two_of_frontier`, `mem_permutedEigenvalueSet_four_two_of_neg_card_le_one` |
| Section 2 (negative-entry bounds & $4 \times 4$ matrix) | `Papers/arxiv_2103_15811/OpenQuestions.lean` | `neg_count_le_of_mem_esymmHyperbolicityCone`, `other_entries_pos_of_mem_esymmHyperbolicityCone`, `other_entries_pos_of_mem_esymmHyperbolicityCone_nonvacuous`, `esymmHyperbolicityCone_boundary_zero_counterexample`, `openQuestionsMatrix_mem_locallyPosSemidefSet`, `openQuestionsMatrix_charpoly`, `openQuestionsMatrix_neg_eigenvalue_card` |
