# Sequences of Linear Codes Where the Rate Times Distance Grows Rapidly (`arXiv:2110.01277v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2110.01277v1` by Faezeh Alizadeh, S. P. Glasby, and Cheryl E. Praeger.

## Formalization Notes

The notes below record typographical and formula discrepancies observed in the compiled LaTeX source `main.tex` (`arXiv:2110.01277v1`) relative to the formalized Lean 4 statements in `Papers/arxiv_2110_01277/`.

### 1. Index shift in Definition 4.6, Theorem 4.7, and denominator in proof (`main.tex:634, 650, 655, 668`)

- **Source text (`arXiv:2110.01277v1`)**: Immediately before Definition 4.6 (`main.tex:628`), the paper states that it selects for each $i$ the code $\mathrm{Code}_{\mathbb{F}}(B(i), j)$ with the largest $j$ from Proposition 4.5(b) (namely $j = 4i^2 - 6i + 1$) and replaces $i$ with $i + 1$. However, Definition 4.6 (`main.tex:634`) and Theorem 4.7 (`main.tex:650, 655`) write the upper index as $4i^2 - 2i - 1$. In addition, the proof of Theorem 4.7 (`main.tex:668`) writes $\frac{K_i D_i}{N_i} = \frac{4(i+1)i}{2i} = 2i$, printing denominator $2i$ rather than $2(i+1)$.
- **Note**: Substituting $i \mapsto i + 1$ into $4i^2 - 6i + 1$ yields
  $$4(i + 1)^2 - 6(i + 1) + 1 = 4i^2 + 8i + 4 - 6i - 6 + 1 = 4i^2 + 2i - 1,$$
  not $4i^2 - 2i - 1$. With the literal upper index $j = 4i^2 - 2i - 1$, Proposition 4.5(b) gives dimension $K_i^{\mathrm{lit}} = (2i + 1) + (4i^2 - 2i - 1) = 4i^2$ and length $N_i^{\mathrm{lit}} = 2(i + 1) D_i^{\mathrm{lit}}$, so for every $i \ge 1$ and every field $\mathbb{F}$:
  - $K_i^{\mathrm{lit}} = 4i^2 \ne 4(i+1)i$,
  - $\frac{K_i^{\mathrm{lit}} D_i^{\mathrm{lit}}}{N_i^{\mathrm{lit}}} = \frac{2i^2}{i+1} \ne 2i$, and
  - $\frac{2i^2}{i+1} \le 2i - 1 = \sqrt{K_i^{\mathrm{lit}}} - 1$, so the main inequality $\frac{k_i d_i}{n_i} > \sqrt{k_i} - 1$ of Theorem 1.1 does not hold (at $i = 1$, $\frac{2}{2} = 1 = \sqrt{4} - 1$; for $i \ge 2$, $\frac{2i^2}{i+1} < 2i - 1$).
- **Compiling Lean counterexamples (`Papers/arxiv_2110_01277/CodeSequence.lean`)**:
  - `Papers.arxiv_2110_01277.seqCodeLiteral` defines the literal sequence using $j = 4i^2 - 2i - 1$.
  - `Papers.arxiv_2110_01277.seqCodeLiteral_counterexample_forall` proves all three refutations for every field `F` and every `1 ≤ i`.
  - `Papers.arxiv_2110_01277.seqCodeLiteral_zmod2_one` verifies concretely for `F = ZMod 2` and `i = 1` that `seqCodeLiteral (ZMod 2) 1` has parameters `[16, 4, 4]` and `rateTimesDist = 1 = √4 - 1`.
- **Formalization resolution**: `seqCode` and `seqBasis` in `Papers/arxiv_2110_01277/CodeSequence.lean` use the repaired largest index $j = 4i^2 + 2i - 1$, under which Theorem 4.7 and Theorem 1.1 hold unconditionally for all `1 ≤ i` (`finrank_seqCode`, `hammingMinDist_seqCode`, `isUBounded_seqCode`, `rateTimesDist_seqCode`, `rateTimesDist_seqCode_bounds`, `exists_code_sequence_rateTimesDist`).

### 2. Missing square in prose identity after Proposition 4.5 (`main.tex:622`)

- **Source text (`arXiv:2110.01277v1`)**: `main.tex:622` writes: "In Proposition 4.5(b) we have $n_j = 2i d_j$ and $u_j (2i + j - 1) = (2i - 1) d_j$, respectively."
- **Note**: By Proposition 4.5(b), $u_j = (2i - 1) \prod_{\ell=1}^j (2i - 2 + \ell)$ and $d_j = \prod_{\ell=1}^j (2i - 1 + \ell)$, so the telescoping product gives
  $$u_j (2i + j - 1) = (2i - 1)^2 d_j,$$
  with $(2i - 1)^2$ rather than $2i - 1$. For example, at $i = 2$ and $j = 1$, we have $u_1 = 9$, $2i + j - 1 = 4$, and $d_1 = 4$, giving $u_1 (2i + j - 1) = 36 = 3^2 \cdot 4 \ne 12 = 3 \cdot 4$.
- **Compiling Lean verification (`Papers/arxiv_2110_01277/CodeSequence.lean`)**:
  - `Papers.arxiv_2110_01277.iterMatrixCode_u_mul_k` proves the corrected identity $u_j (2i + j - 1) = (2i - 1)^2 d_j$ for all `2 ≤ i` and `j : ℕ`.
  - `Papers.arxiv_2110_01277.iterMatrixCode_u_mul_k_literal_ne` proves $u_j (2i + j - 1) \ne (2i - 1) d_j$ for all `2 ≤ i` and `j : ℕ`.

### 3. Matrix product shape in Lemma 4.2(a) (`main.tex:479, 485`)

- **Source text (`arXiv:2110.01277v1`)**: Lemma 4.2(a) and its proof write $\mathcal{B}_i^T \mathcal{A}_1 \mathcal{B}_i = \mathcal{B}_i^T \mathcal{A}_1^{-1} \mathcal{B}_i = 0_{2 \times 2}$.
- **Note**: Since $\mathcal{B}_i \in \mathbb{F}^{2 \times 2i}$ has $2i$ columns, $\mathcal{B}_i^T \mathcal{A}_1 \mathcal{B}_i$ and $\mathcal{B}_i^T \mathcal{A}_1^{-1} \mathcal{B}_i$ are $(2i) \times (2i)$ matrices (`0_{2i \times 2i}`), matching the $(2,2)$-block $\mathcal{B}_i^T \mathcal{A}_1^{-1} \mathcal{B}_i + \mathcal{A}_i$ in the proof of Lemma 4.2(b) (`main.tex:500`). For every $i \ge 2$, the matrix dimension $2i$ differs from $2$.
- **Compiling Lean verification (`Papers/arxiv_2110_01277/MatrixFamily.lean`)**:
  - `Papers.arxiv_2110_01277.matB_mul_size_ne_two` proves `Fintype.card (Fin (2 * i)) ≠ Fintype.card (Fin 2)` for all `2 ≤ i`.
  - `Papers.arxiv_2110_01277.matB_transpose_mul_matA_one_mul_matB` and `Papers.arxiv_2110_01277.matB_transpose_mul_matA_one_inv_mul_matB` prove the identities with the exact dependent matrix type `Matrix (Fin (2 * i)) (Fin (2 * i)) F`.

## Source & Attribution

- **Title**: *Sequences of linear codes where the rate times distance grows rapidly*
- **Author(s)**: Faezeh Alizadeh, S. P. Glasby, Cheryl E. Praeger
- **Copyright**: Copyright © 2021 Faezeh Alizadeh, S. P. Glasby, Cheryl E. Praeger (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.01277 (`arXiv:2110.01277v1`); arXiv cs.IT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, construction, lemma, proposition, theorem, remark, and the binary Reed–Muller example in `main.tex` (`arXiv:2110.01277v1`) is formalized in `namespace Papers.arxiv_2110_01277` on shared coding-theoretic carriers (`TauCeti.LinearCode`, `Set.hammingMinDist`, `hammingNorm`, `hammingDist`, and `TauCeti.reedMullerCode`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no additional axioms or external hypotheses.

Following standard coding-theoretic convention, `[n, k, d]`-linear codes with ordered basis `B = (a_1, ..., a_k)` and boundedness inequality `u ≥ d(1 + k⁻¹)` carry the nontriviality condition `1 ≤ k` so that `d(C)` (minimum distance between distinct codewords) and `k⁻¹` are well-defined. Three typographical formula discrepancies in Section 4 of `arXiv:2110.01277v1`—most notably the index substitution `4(i + 1)^2 - 6(i + 1) + 1 = 4i^2 + 2i - 1` (printed as `4i^2 - 2i - 1` in Definition 4.6 and Theorem 4.7)—are documented with compiling counterexamples and amended statements in `## Formalization Notes`.

## Module Map

- `Papers/arxiv_2110_01277/Defs.lean`: Code rate `codeRate`, rate-times-distance invariant `rateTimesDist`, elementary upper bounds (`rateTimesDist_le_min`, `rateTimesDist_le_card`), unique nearest-codeword decoding below `d / 2`, $u$-boundedness (`IsUBounded`, `IsBounded`; Definition 3.1), and the cyclic block construction (`nextBasisVecs`, `nextCode`; Construction 3.2).
- `Papers/arxiv_2110_01277/BoundedConstruction.lean`: Parameters and $u$-boundedness criteria for single-step (`nextBasis`, `finrank_nextCode`, `le_hammingMinDist_nextCode`, `hammingMinDist_nextCode_of_isUBounded`, `isUBounded_nextCode_iff`; Proposition 3.3) and recursive applications (`iterLen`, `iterCode`, `iterBasis`, `finrank_iterCode`, `le_hammingMinDist_iterCode`, `hammingMinDist_iterCode_of_isUBounded`, `isUBounded_iterCode_iff`, `rateTimesDist_iterCode`; Definition 3.4, Proposition 3.5, Remark 3.6), plus $s$-fold direct-sum and diagonal repetition codes (`directSumPow`, `diagRepCode`).
- `Papers/arxiv_2110_01277/MatrixFamily.lean`: Recursive matrix families `matA` and `matB` (Definition 4.1), entry and null-product formulas and determinant identity `det_matA` (Lemma 4.2), and column Hamming weights and partial column sums (`hammingNorm_matA_col`, `matA_col_pair_add`, `sum_matA_col_init`, `hammingNorm_sum_matA_col_init`; Lemma 4.3).
- `Papers/arxiv_2110_01277/CodeSequence.lean`: Matrix-column codes `matrixCode` and bases `matrixCodeBasis` (Definition 4.4), two-parameter bounded family properties (Proposition 4.5 and amended identity `iterMatrixCode_u_mul_k`), the main code sequence `seqCode` and `seqBasis` (amended Definition 4.6), exact parameters and linear growth `rateTimesDist_seqCode` (Theorem 4.7), main existence theorem `exists_code_sequence_rateTimesDist` (Theorem 1.1), and literal-formula counterexamples (`seqCodeLiteral_counterexample_forall`, `seqCodeLiteral_zmod2_one`, `iterMatrixCode_u_mul_k_literal_ne`).
- `Papers/arxiv_2110_01277/ReedMullerExample.lean`: Binary Reed–Muller dimension and `rateTimesDist` formulas (`finrank_reedMullerCode_zmod_two`, `rateTimesDist_reedMullerCode_zmod_two`), balanced subsequence `RM(2r + 1, r)` (`reedMuller_balanced_params`, `rateTimesDist_reedMuller_balanced`, `rateTimesDist_reedMuller_balanced_isBigO`), and Stirling-based asymptotic equivalence for `RM(m, ⌊m / 3⌋ + 1)` (`reedMuller_third_asymptotic`, `reedMuller_third_rhs_eq`, `reedMuller_third_isBigO`; Example 2.1).
- `## Formalization Notes`: Documentation of typographical formula discrepancies in `arXiv:2110.01277v1` and their formal counterexamples.
