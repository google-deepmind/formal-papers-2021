# Repeated Sums and Binomial Coefficients (`arXiv:2102.12391v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Every mathematical theorem, lemma, and corollary in the compiled source of Roudy El Haddad, *Repeated Sums and Binomial Coefficients* (`arXiv:2102.12391v2`, `Repeated_Sums_2.tex`), holds unconditionally as stated and is formalized with its full statement strength. The notes below record minor index-domain conventions and informal proof-exposition slips encountered while translating `arXiv:2102.12391v2` into Lean 4.

### 1. Domain Conventions at Boundary Indices (`q = 0`, `p = 0`, `m ≥ 1`)

- **Repeated binomial sums at $q = 0$ (``, ``, `Repeated_Sums_2.tex` lines 164–175 and 266–275)**:
  In the first expression of Theorem 2.2, the upper argument of the first binomial coefficient is written $(q - 1) + j$ for $1 \le j \le m$. Over $\mathbb{Z}$, $(q - 1) + j = q + j - 1 \ge 0$ for every $q \ge 0$ and $j \ge 1$; in Lean's natural-number arithmetic (`ℕ`), writing `q + j - 1` avoids truncated subtraction at $q = 0$. In the second symmetric expression of Theorem 2.2, the lower argument $(q - 1) - k$ is nonnegative when $q \ge k + 1$ (`theorem_2_2_symm`), while for $q \le k$ (including $q = 0$) the paper's Remark 2.1 convention sets out-of-range binomial coefficients to $0$, matching the first expression.
- **Repeated binomial-harmonic sums at $p = 0$ (``, `Repeated_Sums_2.tex` lines 848–856)**:
  For $k \in \mathbb{N}^*$ (`k + 1` in Lean) and $0 \le j \le k - 1$, the index $(p - 1) + m + k - j$ equals $p + m + k - j - 1 \ge 0$ over $\mathbb{Z}$ for all $p \ge 0$; writing `p + m + (k + 1) - j - 1` in `ℕ` preserves exactness at $p = 0$.
- **Lower bound $n \ge k$ in `` (`Repeated_Sums_2.tex` lines 325–332)**:
  For $k \in \mathbb{N}^*$, expressing $\binom{n}{k}$ as a $k$-fold repeated sum of ones over $[1, n - k + 1]$ or $[0, n - k]$ uses the natural-number range condition $n \ge k$ (`hkn : k + 1 ≤ n`).
- **Order $m \ge 1$ in `` (`Repeated_Sums_2.tex` lines 526–532)**:
  The identity $\sum_{N=1}^n \Delta^m x_{N,k}^{(\delta)} = \Delta^{m-1} x_{n,k}^{(\delta)}$ uses $\Delta^{m-1}$, so $m \in \mathbb{N}^*$ (`m + 1` in `lemma_3_3`).

### 2. Minor Proof-Exposition Notes

- **Inductive step for $p = m + 1$ in `` (`Repeated_Sums_2.tex` lines 409–439)**:
  The statement $\Delta^m x_n = \sum_{j=0}^p (-1)^j \binom{p}{j} \Delta^{m-p} x_{n-j}$ holds for all $0 \le p \le m$. In the informal proof, induction is performed on $m$ with $p$ held fixed, which covers $0 \le p \le m$ at step $m + 1$ but omits the boundary case $p = m + 1$. In `RepeatedSequences.lean` (`theorem_explicitVariation1`), the theorem is proved for all $0 \le p \le m$ by applying the $p$-th alternating-sum expansion to $\Delta^{m-p} x$.
- **Cross-reference in the proof of `` (`Repeated_Sums_2.tex` lines 650–652)**:
  The one-line proof of Theorem 3.5 cites Corollary 2.3 (which evaluates repeated binomial sums starting at $0$) rather than Theorem 3.1 / Corollary 2.4 with $q = 1$ (which evaluates repeated sums of ones starting at $1$ as $\binom{n+m-1}{m}$). The statement of Theorem 3.5 itself is unaffected and proved directly in `RepeatedSequences.lean` (`theorem_3_5`).

## Source & Attribution

- **Title**: *Repeated Sums and Binomial Coefficients*
- **Author(s)**: Roudy El Haddad
- **Copyright**: Copyright © 2021 Roudy El Haddad (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2102.12391 (`arXiv:2102.12391v2`); DOI: https://doi.org/10.30538/psrp-odam2021.0057; Open Journal of Discrete Applied Mathematics Vol. 4 (2021), Issue 2, pp. 30-47
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, lemmas, theorems, corollaries, and worked examples in Sections 2–5 of `arXiv:2102.12391v2` (`Repeated_Sums_2.tex`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

All declarations live inside `namespace Papers.arxiv_2102_12391` and are built directly on canonical `Mathlib` types (`Nat.choose`, `Finset.Icc`, `harmonic`, `ℤ`, `ℚ`) together with the paper's core recursive operators (`repeatedSum`, `repeatedBiSeqSum`, `backwardDiff`, `iterBackwardDiff`, `IsRepeatedSequence`, `repeatedSeq`, `unityRepeatedSeq`).

## Module Index

- **`Papers/arxiv_2102_12391.lean`**: Top-level entry point re-exporting all submodules.
- **`Papers/arxiv_2102_12391/Defs.lean`**: Core definitions (`repeatedSum`, `repeatedBiSeqSum`, `backwardDiff`, `iterBackwardDiff`, `IsRepeatedSequence`, `repeatedSeq`, `unityRepeatedSeq`), evaluation/shift/composition API lemmas, and bridges to `Mathlib`'s `harmonic`.
- **`Papers/arxiv_2102_12391/BinomialSums.lean`** (Section 2):
  - `theorem_2_1` (partial hockey-stick sum $\sum_{i=q}^n \binom{i}{k} = \binom{n+1}{k+1} - \binom{q}{k+1}$)
  - `corollary_2_1`, `corollary_2_2` (boundary and shifted binomial sums)
  - `theorem_2_2`, `theorem_2_2_symm` (closed forms for repeated binomial sums)
  - `corollary_2_3`, `corollary_2_4`, `corollary_2_5`, `corollary_2_5_symm` (zero-lower-bound specialization, repeated sums of ones, and binomial convolution sums)
- **`Papers/arxiv_2102_12391/RepeatedSequences.lean`** (Section 3):
  - `theorem_3_1`, `theorem_3_3` (binomial coefficients as repeated sums of ones)
  - `theorem_explicitVariation1`, `corollary_explicitVariation2` (binomial expansion of the $m$-th backward difference)
  - `lemma_3_1`–`lemma_3_4` (boundary vanishing and iterated summation of backward differences)
  - `theorem_3_4`, `repeatedSeq_isRepeatedSequence`, `isRepeatedSequence_unique`, `corollary_3_1` (characterization, existence, and uniqueness of repeated sequences)
  - `theorem_3_5`, `corollary_3_2`, `theorem_3_6`, `corollary_3_3` (explicit binomial formulas for repeated sequences and their repeated sums), plus `example_3_1`–`example_3_5`
- **`Papers/arxiv_2102_12391/BinomialHarmonicSums.lean`** (Section 4):
  - `theorem_4_1`, `corollary_4_1` (reduction of single binomial-harmonic sums)
  - `theorem_4_2`, `corollary_4_2`, `corollary_4_3` (reduction of repeated binomial-harmonic sums and repeated harmonic sums)
- **`Papers/arxiv_2102_12391/RepeatedSums.lean`** (Section 5):
  - `theorem_5_variation_all`, `theorem_5_variation_partial` (complete and partial variation formulas for $S_{m,q,n+1}(a)$)
  - `theorem_5_1`, `corollary_5_1` (reduction of a general $m$-fold repeated sum to a single weighted sum)
  - `theorem_5_2`, `theorem_5_3`, `lemma_5_1`, `lemma_5_2`, `theorem_5_4` (repeated harmonic sum reductions and reciprocal-product harmonic identities)
  - `theorem_5_6`, `corollary_5_3`, `theorem_5_5`, `corollary_5_2` (reduction formulas for repeated binomial-sequence sums)

See `## Formalization Notes` for minor formalization and proof-exposition notes.
