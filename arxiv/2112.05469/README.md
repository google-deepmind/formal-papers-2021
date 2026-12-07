# Linear complementary dual code-based Multi-secret sharing scheme (`arXiv:2112.05469v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record mathematical discrepancies and typographical misprints encountered when formalizing the compiled source `main.tex` (`arXiv:2112.05469v1`). Every item below was verified with a concrete Lean counterexample and paired with a sharp amended statement.

### 1. Lemma 2.3 row-vs-column vector orientation (`main.tex:118–120`, Section 2)

- **Source statement**: Lemma 2.3 states that a $k \times n$ matrix $A$ over a commutative local ring $R$ is not full row-rank if and only if there exists a nonzero vector $x \in R^k$ such that $A x^T = 0$.
- **Note**: When $k \ne n$, the matrix-vector product $A x^T$ is not conformable for $x \in R^k$. Even when $x$ is taken in $R^n$, $A x^T = 0$ can hold for a nonzero vector $x \in R^n$ while $A$ has full row rank.
- **Lean counterexample**: `Papers.arxiv_2112_05469.lemma2_3_literal_counterexample` (`Papers/arxiv_2112_05469/LocalRingCodes.lean`) constructs the $1 \times 2$ matrix `Matrix.of ![![(1 : ZMod 2), 0]]`, which has full row rank (`A * B = 1`), yet `A *ᵥ ![0, 1] = 0` with `![0, 1] ≠ 0`.
- **Formalized statement**: `Papers.arxiv_2112_05469.not_isFullRowRank_iff_exists_vecMul_eq_zero` proves that $A$ fails to have full row rank if and only if there exists a nonzero row vector `x : Fin k → R` satisfying `x ᵥ* A = 0` ($x A = 0$).

### 2. Truncated length and row selection in secret recovery (`main.tex:161–171`, Section 3.1.2)

- **Source statements**:
  1. Line 161 describes forming $L'$ of order $k \times (n - k)$ by *"deleting last $2r$ entries from each $l''_i$"*.
  2. Lines 163–171 define $c''_i = l'''_i H$ where $l'''_i$ are the $i$-th rows of $L'$ for $i = 1, \dots, n - k$, and form $B' = (x_1, \dots, x_k, y_1, \dots, y_{n-k})^T$.
- **Discrepancies**:
  1. For even $n$, $k = n/2 + r$ implies $k - 2r = n - k$, whereas for odd $n$, $k = (n + 1)/2 + r$ leaves $k - 2r = n - k + 1 \ne n - k$ columns (Section 3.1.1 at line 150 correctly takes the first $n - k$ positions).
  2. Even when $L$ is invertible and $L'$ has full column rank $n - k$, the first $n - k$ rows of $L'$ need not be nonsingular.
- **Lean counterexamples**:
  1. `Papers.arxiv_2112_05469.counterexample_delete_last_two_mul_r` (`Papers/arxiv_2112_05469/Scheme.lean`): for $n = 5$, $r = 0$, $k = 3$, all parameter bounds hold while $k - 2r = 3 \ne 2 = n - k$.
  2. `Papers.arxiv_2112_05469.counterexample_first_rows_dependent` (`Papers/arxiv_2112_05469/Scheme.lean`): for $n = 4$, $k = 3$ over `ZMod 2`, the $3 \times 3$ cyclic permutation matrix `L = ![![0,0,1], ![1,0,0], ![0,1,0]]` is invertible and its first-column truncation `L'` has full column rank $1$, yet the first row of `L'` is zero. (See also `Papers.arxiv_2112_05469.ex2_recovery_first_rows_fail` in Example 2.)
- **Amended statements**: `Papers.arxiv_2112_05469.truncatePrefix` / `Papers.arxiv_2112_05469.truncateMatrixColumns` retain the first $n - k$ columns; `Papers.arxiv_2112_05469.exists_nonsingular_submatrix_of_truncateMatrixColumns`, `Papers.arxiv_2112_05469.secret_recover_of_minor`, and `Papers.arxiv_2112_05469.secret_recover_correct` extract an $(n - k)$-row selection `σ : Fin (n - k) ↪ Fin k` with unit minor and form `B'` from `(P (σ j)).dualEval`.

### 3. Non-independent share choice in Example 1 (`main.tex:204–267`, Section 4)

- **Source statement**: Example 1 selects participants $P_1, P_3, P_4, P_9$ (with $l_9 = (1, 1, 2, 2)$ over $\mathbb{Z}/4\mathbb{Z}$) as independent shares and asserts that the resulting $8 \times 8$ system $A s^T = (2, 0, 0, 0, 2, 0, 2, 0)^T$ has rank $8$ and unique solution $s = (2, 2, 0, 0, 0, 0, 0, 0)$.
- **Note**: In $(\mathbb{Z}/4\mathbb{Z})^8$, the codewords satisfy $2 c_9 - 2 c_3 = 0$, so $\{c_1, c_3, c_4, c_9\}$ is linearly dependent, neither $L_{\mathrm{paper}}$ nor $A_{\mathrm{paper}}$ is a unit, and the linear system has $4$ distinct solutions.
- **Lean counterexample**: `Papers.arxiv_2112_05469.ex1_paper_recovery_nonunique` (`Papers/arxiv_2112_05469/Examples.lean`) proves `¬ LinearIndependent`, `¬ IsUnit L_paper`, `¬ IsUnit A_paper`, and characterizes all $4$ solutions: `![2, 2, 0, 0, 0, 0, 0, 0]`, `![0, 2, 0, 0, 0, 2, 0, 0]`, `![0, 0, 2, 2, 2, 0, 2, 2]`, and `![2, 0, 2, 2, 2, 2, 2, 2]`.
- **Formalized statement**: `Papers.arxiv_2112_05469.ex1_repaired_recovery_unique` replaces $l_9 = (1, 1, 2, 2)$ with $(1, 1, 2, 1)$ and proves unique recovery of `ex1Secret`.

### 4. Typographical misprints in Examples 2 and 3 (`main.tex:292–294, 320, 368–372, 407–408, 423–424`, Section 4)

- **Source statements & discrepancies**:
  - In Example 2: `c_6` is printed as a 9-bit string `110001000` (actual `l_6 G = 11000100`, matching line 314), `c'_6` at line 294 is printed as `01011110` instead of `01110110` (matching line 321), and line 320 writes $i = 1, 3, 4, 6, 7$ for $i = 1, 3, 4, 6, 9$.
  - In Example 3: `c_6` is printed with 9 bits (`101011010` for `10101101`), `c_{12}` is printed as `11010110` ($x_{12} = 0$) instead of `11010111` ($x_{12} = 1$), `c'_{13}` is printed as `10100110` ($y_{13} = 1$) instead of `10100111` ($y_{13} = 0$), and the displayed matrices $H'$ and $A$ (lines 407–408, 423–424) copy rows 3 and 4 of $H$ (`00010010`, `11010001`) rather than $c''_{11} = 00001110$ and $c''_{15} = 11011111$ computed at line 395.
- **Lean verification**: `Papers.arxiv_2112_05469.ex2_p6_dual_typo`, `Papers.arxiv_2112_05469.ex3_p12_codeword_typo`, `Papers.arxiv_2112_05469.ex3_p13_dual_typo`, and `Papers.arxiv_2112_05469.ex3_displayed_matrix_typo` (`Papers/arxiv_2112_05469/Examples.lean`), together with the exact dealer and recovery theorems `Papers.arxiv_2112_05469.ex2_dealer_shares`, `Papers.arxiv_2112_05469.ex2_recovery_unique`, `Papers.arxiv_2112_05469.ex3_dealer_shares`, and `Papers.arxiv_2112_05469.ex3_recovery_unique`.

### 5. Basis-extension count $X(k, t)$ (`main.tex:435–436`, Section 5.1)

- **Source statement**: For a $t$-dimensional subspace $V_t \le C$ ($\dim C = k$ over $\mathbb{F}_q$), line 436 states that the number of ways any basis of $V_t$ can be extended to a basis of $C$ is
  $$X(k, t) = \frac{\prod_{i=0}^{k-1}(q^k - q^i)}{(k - t)! \prod_{i=0}^{t-1}(q^t - q^i)}.$$
- **Note**: Dividing by $\prod_{i=0}^{t-1}(q^t - q^i)$ instead of $\prod_{i=0}^{t-1}(q^k - q^i)$ strictly overcounts the true number of unordered $(k - t)$-element basis extensions $\frac{\prod_{i=t}^{k-1}(q^k - q^i)}{(k - t)!}$ whenever $q \ge 2$ and $0 < t < k$.
- **Lean counterexample**: `Papers.arxiv_2112_05469.paperBasisExtensionCount_counterexample` (`Papers/arxiv_2112_05469/SecurityAndComparison.lean`) shows `trueBasisExtensionCount 2 2 1 = 2` while `paperBasisExtensionCount 2 2 1 = 6`; `Papers.arxiv_2112_05469.trueBasisExtensionCount_lt_paperBasisExtensionCount` proves strict inequality for all `2 ≤ q` and `0 < t < k`.
- **Formalized statement**: `Papers.arxiv_2112_05469.card_ordered_basis_extensions` and `Papers.arxiv_2112_05469.card_unordered_basis_extensions`.

### 6. Perfectness and strict ideality (`main.tex:77, 139, 437, 471, 475`, Abstract, Sections 2.1, 5.1–5.2, 6, 7)

- **Source statements**: Line 77 claims the scheme is *"perfect and almost ideal"*, line 139 defines a secret sharing scheme so that *"any unauthorized subset cannot reveal any information on the secret"*, and line 471 writes *"All the schemes in Table 1 are ideal because the size of each secret is equal to the size of any shares."*
- **Discrepancies**:
  1. Knowing the shares of $1 \le t < k$ linearly independent participants reveals $t$ independent linear equations $c_i \cdot s^T = x_i$ (and additional dual equations $c'_i \cdot s^T = y_i$), shrinking the set of secrets consistent with the observed shares from $|R|^n$ to at most $|R|^{n - t} < |R|^n$; thus the scheme is not perfect.
  2. For every finite code length $n$ over any nontrivial finite ring $R$, $|R^n| = |R|^n < |R|^{n+2} = |\mathrm{Share}\ R\ n|$ and $\rho(n) = \frac{n}{n + 2} < 1$, so the scheme is asymptotically ideal as $n \to \infty$ rather than strictly ideal for finite $n$.
- **Lean counterexamples**: `Papers.arxiv_2112_05469.scheme_not_perfect` (`Papers/arxiv_2112_05469/SecurityAndComparison.lean`) proves the general $|R|^{n - t} < |R|^n$ shrinkage for all $1 \le t < k$; concretely on Example 2 (`n = 8, k = 5` over `ZMod 2`), `Papers.arxiv_2112_05469.ex2_nonperfect_one_share` shows $t = 1$ share narrows $256$ secrets to $64$, and `Papers.arxiv_2112_05469.ex2_nonperfect_four_shares` shows $t = 4 < 5$ shares narrow $256$ secrets to $2$. `Papers.arxiv_2112_05469.infoRate_lt_one` and `Papers.arxiv_2112_05469.card_secretSpace_lt_card_share` establish strict non-ideality alongside `Papers.arxiv_2112_05469.tendsto_infoRate_atTop`.

### 7. Local-ring coalition count in Table 1 (`main.tex:461`, Section 6)

- **Source statement**: Table 1 lists the number of coalitions $C$ for an $[n, k]$ code over a finite commutative local ring $R$ of cardinality $r$ as $\frac{\prod_{i=0}^{k-1}(r^k - r^i)}{k!}$.
- **Note**: Over a non-field finite commutative local ring $(R, \mathfrak{m})$ with $|\mathfrak{m}| \ge 2$ and residue field $K$ of order $q_0$ ($r = |\mathfrak{m}| q_0$), a $k$-tuple of codewords is linearly independent over $R$ if and only if its reduction modulo $\mathfrak{m}$ lies in $\mathrm{GL}_k(K)$. Hence $|\mathrm{GL}_k(R)| = |\mathfrak{m}|^{k^2} \prod_{i=0}^{k-1}(q_0^k - q_0^i)$ and the exact unordered $k$-coalition count is $\frac{|\mathfrak{m}|^{k^2} \prod_{i=0}^{k-1}(q_0^k - q_0^i)}{k!}$, which is strictly less than Table 1's formula for all $|\mathfrak{m}| \ge 2$, $q_0 \ge 2$, $k \ge 1$.
- **Lean counterexample**: `Papers.arxiv_2112_05469.paperLocalCoalitionCount_counterexample` (`Papers/arxiv_2112_05469/SecurityAndComparison.lean`) proves `paperLocalCoalitionCount 4 1 = 3` vs `exactLocalCoalitionCount 2 2 1 = 2` (and `90` vs `48` at $k = 2$), and instantiates `G = 1` over `ZMod 4` ($k = 1$) to verify that only `{1}` and `{3}` are linearly independent coalitions (`2 ≠ 3`). `Papers.arxiv_2112_05469.exactLocalCoalitionCount_lt_paperLocalCoalitionCount` proves strict overcounting for all `2 ≤ m`, `2 ≤ q₀`, `1 ≤ k`.
- **Amended statements**: `Papers.arxiv_2112_05469.card_GL_localRing` and `Papers.arxiv_2112_05469.card_coalitions_localRing`.

## Source & Attribution

- **Title**: Linear complementary dual code-based Multi-secret sharing scheme
- **Authors**: Haradhan Ghosh, Sanjit Bhowmick, Pramod Kumar Maurya, Satya Bagchi
- **Source**: [arXiv:2112.05469](https://arxiv.org/abs/2112.05469) (`arXiv:2112.05469v1`, submitted 2021-12-10; compiled LaTeX source `main.tex`)
- **Copyright**: Copyright © 2021 Haradhan Ghosh, Sanjit Bhowmick, Pramod Kumar Maurya, Satya Bagchi (retained by the authors under the source paper license)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) ([legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source preprint is licensed "as-is" without warranties of any kind (see Section 5 of the [CC BY 4.0 legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)), and this formalization is provided on the same basis.
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2112_05469.lean`, `Papers/arxiv_2112_05469/*.lean`) and the accompanying `README.md` are an AI-generated adaptation translating and formalizing the mathematical definitions, claims, worked examples, and proofs of the source preprint into Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all formal mathematical definitions, lemmas, scheme constructions, worked examples, security and efficiency calculations, and comparison formulas in Sections 2–6 of `arXiv:2112.05469v1` (`main.tex`, strictly before `\end{document}`; Sections 1 and 7 are introductory/concluding prose). All declarations are proved in Lean under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, no imported megatheorems, and no unproven conjecture assumptions.

Where literal statements in `arXiv:2112.05469v1` require correction or refinement (row-vs-column vector orientation in Lemma 2.3, prefix truncation and minor selection in Section 3.1.2, Example 1's share tuple and Example 2–3 print typos, the denominator of $X(k, t)$ in Section 5.1, non-perfectness and strict non-ideality in Sections 5.1–5.2, and the local-ring coalition count in Table 1), the formalization proves both explicit Lean counterexamples to the literal statements and the sharp amended theorems (summarized in `## Formalization Notes`).

## Section-to-Module Mapping

| Source section (`arXiv:2112.05469v1`) | Lean module | Main formalized content (`namespace Papers.arxiv_2112_05469`) |
|:--- |:--- |:--- |
| Section 2 & 2.1 (Preliminaries, Lemmas 2.1–2.4, Terminologies) | [`LocalRingCodes.lean`](Papers/arxiv_2112_05469/LocalRingCodes.lean) | `ZMod (p ^ i)` local-ring structure, `IsFullRowRank` characterizations (minor, right inverse, row linear independence), `rowCode` / `checkCode`, `stackMatrices` LCD criterion, LCD duality symmetry, existence of full-row-rank `G`/`H`, `IsMonotoneCollection`, `IsAccessStructure` |
| Section 3.1 & Remark 3.1 (MSSS description, distribution, recovery) | [`Scheme.lean`](Papers/arxiv_2112_05469/Scheme.lean) | `scheme_params_bounds`, `Share`, `truncatePrefix`, `truncateMatrixColumns`, `distributeShare`, `recoverLeftMatrix`, `exists_nonsingular_submatrix_of_truncateMatrixColumns`, `recoveryMatrix_isUnit`, `secret_recover_correct`, `remark_even_r_zero`, `schemeAuthorizedSets_isAccessStructure` |
| Section 4 (Examples 1, 2, 3) | [`Examples.lean`](Papers/arxiv_2112_05469/Examples.lean) | `[8, 4]` LCD scheme over `ZMod 4` (`ex1_*`), Example 1 non-uniqueness (`ex1_paper_recovery_nonunique`) and repair (`ex1_repaired_recovery_unique`); `[8, 5]` binary LCD scheme (`ex2_*`) with first-row failure and `σ₂` recovery; `[8, 4]` binary LCD scheme (`ex3_*`) |
| Section 5 & Section 6 / Table 1 (Security, efficiency, comparison) | [`SecurityAndComparison.lean`](Papers/arxiv_2112_05469/SecurityAndComparison.lean) | `card_ordered_basis_extensions`, `card_unordered_basis_extensions`, `trueBasisExtensionCount_lt_paperBasisExtensionCount`, `scheme_not_perfect`, `ex2_nonperfect_one_share`, `ex2_nonperfect_four_shares`, `infoRate` / `tendsto_infoRate_atTop`, `card_GL_localRing`, `card_coalitions_localRing`, `card_coalitions_field`, `exactLocalCoalitionCount_lt_paperLocalCoalitionCount` |
| Umbrella export | [`../arxiv-2112.05469.lean`](Papers/arxiv_2112_05469/) | Re-exports all four modules cleanly |

## Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2112_05469'
lake exe axioms --module 'Papers.arxiv_2112_05469'
```
