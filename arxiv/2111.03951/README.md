# The Lehmer Factorial Norm on $S_n$ (`arXiv:2111.03951v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Paweł Zawiślak, *"The Lehmer factorial norm on $S_{n}$"* (`arXiv:2111.03951v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with all declarations isolated inside `namespace Papers.arxiv_2111_03951`.

## Source & Attribution

- **Title**: *The Lehmer factorial norm on $S_{n}$*
- **Author(s)**: Paweł Zawiślak
- **Copyright**: Copyright © 2021 Paweł Zawiślak (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.03951 (`arXiv:2111.03951v1`); arXiv math.GR (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Content

Every formalizable definition, lemma, theorem, corollary, remark, table, and graph value in the compiled LaTeX source (`main.tex`, `arXiv:2111.03951v1`) is formalized and proved unconditionally under standard Lean axioms:

1. **Lehmer Code & Lexicographic Numbering (`Papers/arxiv_2111_03951/LehmerCode.lean`)**
   - Structural properties of the left-to-right Lehmer code (Lemma 3.1): `val_apply_le_add_lehmerCode`, `lehmerCode_mul_le`, and the suffix-set bijection `lehmerPrefixUnionEquiv`.
   - Inversion identity (Corollary 3.2): `lehmerCode_inv` and `lehmerCode_inv_int`.
   - Adjacent-transposition formulas (Lemma 3.3): `lehmerCode_transposition`, `lehmerCode_mul_transposition_of_lt`, `lehmerCode_mul_transposition_of_gt`, and `lehmerCode_mul_transposition`.
   - Reversed Lehmer code $k_i(\sigma) = c_{n-1-i}(\sigma)$ (`lehmerRevCode`), lexicographic rank `permLexRank` ($\mathrm{n}_{\mathrm{lex}}$), and the order isomorphism `permLexRankOrderIso` (Remark 3.5).

2. **The Lehmer Factorial Norm on $S_n$ (`Papers/arxiv_2111_03951/LehmerNorm.lean`)**
   - Definition of $\mathcal{LF}_2(\sigma) = \sum_{i=0}^{n-1} (2^{n-1-i} - 2^{n-1-i - c_i(\sigma)})$ (`lehmerFactorialNorm`, Definition 3.4) and its base-$2$ digit relation to $\mathrm{n}_{\mathrm{lex}}(\sigma)$ (`lehmerFactorialNorm_eq_lf2Nat_permLexRank`, Remark 3.5).
   - All seven properties of Theorem 3.6:
     - `(i)` Nondegeneracy: `lehmerFactorialNorm_one`, `lehmerFactorialNorm_eq_zero_iff`.
     - `(ii)` Upper bound and sharp characterization at the reversing permutation: `lehmerFactorialNorm_revPerm`, `lehmerFactorialNorm_le_two_pow_sub`, `lehmerFactorialNorm_eq_two_pow_sub_iff`.
     - `(iii)` Evaluation and strict monotonicity on adjacent transpositions: `lehmerFactorialNorm_transposition`, `lehmerFactorialNorm_transposition_strictAnti`.
     - `(iv)` Invariance under the shift embedding $\iota_n : S_n \to^* S_{n+1}$: `lehmerFactorialNorm_lehmerShiftEmb`.
     - `(v)` Symmetry under inversion: `lehmerFactorialNorm_inv`.
     - `(vi)` Subadditivity (triangle inequality): `lehmerFactorialNorm_mul_le`.
     - `(vii)` Lipschitz / Lipschitz-like bound under adjacent transpositions: `two_pow_min_mul_natAbs_lehmerFactorialNorm_sub`, `abs_lehmerFactorialNorm_mul_transposition_sub_rat`, and `abs_lehmerFactorialNorm_mul_transposition_sub_real`.
   - Left-invariant metric `lehmerDist`, restriction bounds (Remark 4.2), and Table 1 verification (`lehmerFactorialNorm_table_three`, Table 1).

3. **Direct Limit $\varinjlim(S_n, \iota_n) \cong S_\infty$ (`Papers/arxiv_2111_03951/DirectLimitNorm.lean`)**
   - Group isomorphism between the direct limit along the shift embeddings $\iota_n$ and the finitary symmetric group $S_\infty$ (`Combinatorics.DoubleSchubert.SymmInf := Equiv.Perm.finitary ℕ`, Theorem 4.1): `stdDirectLimitMulEquivSymmInf`, `lehmerRevConj_lehmerShiftEmb`, `shiftDirectLimitMulEquivStd`, and `shiftDirectLimitMulEquivSymmInf`.
   - Well-defined extension of $\mathcal{LF}_2$ to $\varinjlim(S_n, \iota_n)$ (`lehmerFactorialNormDirectLimit`) and $S_\infty$ (`lehmerFactorialNormInf`), together with its norm axioms and the infinite reversed Lehmer code `infRevCode`.

4. **Decomposition Numbers & Fiber Cardinality (`Papers/arxiv_2111_03951/DistributionNumbers.lean`)**
   - Valid decomposition sets $S_k(m)$ (`decompSet`, computable enumeration `validDecompLists`) and counts $s_k(m)$ (`decompCount`), $s(m)$ (`totalDecompCount`), and $d(m)$ (`cumulDecompCount`, Definition 4.3).
   - Recursive identity `decompCount_rec`, vanishing bounds (`decompCount_eq_zero_of_gt_log`, `decompCount_eq_zero_of_lt_log_sub_one`, `decompCount_eq_zero_of_sum_two_pow`), and the finite support sum `totalDecompCount_eq_tsum` (Lemma 4.4).
   - Bijection between $\{w \in S_\infty : \mathcal{LF}_2(w) = m\}$ and $\bigsqcup_k S_k(m)$ proving finiteness (`finite_setOf_lehmerFactorialNormInf_eq`) and `# {w ∈ SymmInf | lehmerFactorialNormInf w = m} = totalDecompCount m` (`ncard_setOf_lehmerFactorialNormInf_eq`, Theorem 4.5).

5. **Recursion Relations, Tables & Graph Values (`Papers/arxiv_2111_03951/RecursionTheorem.lean`)**
   - Complete proof of Theorem 4.6 `(i)`–`(vii)`:
     - `(i)` `totalDecompCount_zero` ($s(0) = 1$)
     - `(ii)` `decompCount_one_zero`, `decompCount_one_of_pos` ($s_k(1) = \delta_{k,0}$)
     - `(iii)` `decompCount_two_zero`, `decompCount_two_one`, `decompCount_two_of_gt_one` ($s_k(2) = \delta_{k,1}$)
     - `(iv)` `decompCount_self_two_pow`, `decompCount_sub_one_two_pow`, `decompCount_two_pow_of_ne` ($s_k(2^m)$ for $m > 1$)
     - `(v)` `decompCount_self_blockVal`, `decompCount_sub_one_blockVal`, `decompCount_blockVal_of_ne` ($s_k(2^m + \dots + 2^j)$ for $m > 1, 0 \le j < m$)
     - `(vi)` `decompCount_self_blockVal_add`, `decompCount_sub_one_blockVal_add`, `decompCount_blockVal_add_of_ne` ($s_k(2^m + \dots + 2^j + r)$ for $2 \le j < m$ and $0 < r < 2^{j-1}$)
     - `(vii)` `decompCount_self_two_pow_add`, `decompCount_sub_one_two_pow_add`, `decompCount_two_pow_add_of_ne` ($s_k(2^m + r)$ for $m > 1, 0 < r < 2^{m-1}$)
   - Exact evaluations of $S_k(m)$ for $m = 1, \dots, 8$ (`table_decomposition_numbers`, Table 2) and $(s(m), d(m))$ for $m = 1, \dots, 16$ (`figure_graphs_sample`, Figure 1).

## Formalization Notes

- **0-indexed `Fin n` vs. 1-indexed `[n]`**: Permutations on $[n] = \{1, \dots, n\}$ are formalized on `Equiv.Perm (Fin n)` with 0-based indices $i \in \{0, \dots, n-1\}$. Accordingly, the 1-indexed formula $\mathcal{LF}_2(\sigma) = \sum_{j=1}^n (2^{n-j} - 2^{n-j-c_j(\sigma)})$ corresponds to $\sum_{i=0}^{n-1} (2^{n-1-i} - 2^{n-1-i-c_i(\sigma)})$, and the reversed Lehmer code is $k_i(\sigma) = c_{n-1-i}(\sigma)$.
- **Implicit index convention in Theorem 4.6(iv)**: The statement of Theorem 4.6(iv) uses $s_{m-1}(2^m)$ and inner sums up to $m-2$, which implicitly assumes $m \ge 1$ (and $m \ge 2$ for non-empty inner sums). The Lean formalization makes the $1 \le m$ guard explicit (`_hm : 1 ≤ m`) so natural-number subtraction `m - 1` does not underflow.
- **Minor source typographical clarifications**: In the source preprint (`arXiv:2111.03951v1`), three minor typographical slips appear in remarks and proofs and are read in their intended mathematical sense in the formalization:
  - In Remark 3.5, "$0 \le k_i \le i!$" is read as $0 \le k_i \le i$ for the factorial number system digits.
  - In Remark 3.5, "$\sigma \in \mathbb{N}$" is read as $\sigma \in S_n$.
  - At the end of the proof of Theorem 3.6(vii), "$c_{s+1}(s)$" is read as $c_{s+1}(\sigma)$.
