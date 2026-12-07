# A Class of Simple Rearrangements of the Alternating Harmonic Series

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Maxim Gilula, *"A Class of Simple Rearrangements of the Alternating Harmonic Series"* (`arXiv:2107.01364v1`).

## Formalization Notes

- **Canonical carriers**: Permutations on the positive integers are represented directly as `Equiv.Perm ℕ+` (with `Equiv.Perm ℕ+` order proved via `orderOf`), and series convergence is formulated via `Filter.Tendsto` on `Finset.Icc 1 N` and `Finset.range N` partial sums as well as unconditional `HasSum` for absolutely convergent block differences.
- **Algorithmic block permutations**: Rather than using opaque sequences, `Papers.arxiv_2107_01364.modBlockPerm` builds an explicit computable equivalence `Equiv.Perm ℕ+` via `finSigmaFinEquiv` and Euclidean division, selecting `p i` consecutive unused positive integers congruent to `i.val + 1` modulo `2 * N` in each cycle.
- **Concrete witnesses**: Asymmetric witness `(3, 1, 6, 2)` (`5 * Real.log 2 / 6`), introductory `(2, 1, 4, 2)` (`Real.log 2 / 4`), order-`3` cyclic witness `(![6, 10, 15], ![1, 2, 3])`, and Knopp `(1, 4)` (`0`) verify joint consistency of all hypotheses on non-degenerate parameters.

The items below record statement discrepancies identified in the compiled LaTeX source of Maxim Gilula, *"A Class of Simple Rearrangements of the Alternating Harmonic Series"*, `arXiv:2107.01364v1` (`main.tex`), along with Lean 4 counterexamples and sharp repaired characterizations.

### 1. Bijectivity Hypotheses in the Remark Following Theorem 1

- **Source location**: `arXiv:2107.01364v1`, Section 2, remark immediately following Theorem 1 (`main.tex`, line 128).
- **Source statement**: *"The conditions $b<a, d<c$ are artificial and only help simplify the proof, but the divisibility condition on $d-b$ is necessary and sufficient for bijectivity."*
- **Note**:
  1. Even under the standing bounds $b < a$ and $d < c$, the divisibility condition $\gcd(a, c) \nmid (d - b)$ fails to be necessary when $(a, b) = (c, d)$: in that diagonal case, $\gcd(a, a) = a \mid 0 = d - b$, yet the piecewise definition reduces to the identity map $\phi(n) = n$ on $\mathbb{N}^+$, which is bijective.
  2. When $b \ge a$ or $d \ge c$, the formula for $\phi$ can leave $\mathbb{N}^+$ altogether (and under truncated subtraction on $\mathbb{N}^+$ fails injectivity), so $b < a$ and $d < c$ are required for $\phi$ to define a self-map $\mathbb{N}^+ \to \mathbb{N}^+$.
- **Lean witnesses (`Papers/arxiv_2107_01364/Permutations.lean`)**:
  - Diagonal exception `(a, b, c, d) = (2, 1, 2, 1)`: `Papers.arxiv_2107_01364.bijective_residueSwapMap_two_one_two_one` proves bijectivity (as `id`), while `Papers.arxiv_2107_01364.gcd_two_two_dvd_one_sub_one` proves `(Nat.gcd 2 2 : ℤ) ∣ (1 : ℤ) - 1`.
  - Codomain exit & non-injectivity when $b \ge a$ at `(a, b, c, d) = (2, 3, 4, 2)`: `Papers.arxiv_2107_01364.residueSwapInt_two_three_four_two_one` shows `residueSwapInt 2 3 4 2 1 = -2 ∉ ℕ+`, and `Papers.arxiv_2107_01364.not_bijective_residueSwapMap_two_three_four_two` shows `¬ Function.Bijective (residueSwapMap 2 3 4 2)` (both `1` and `3` map to `2`), even though $\gcd(2, 4) = 2 \nmid (2 - 3)$.
- **Formalization**:
  - `Papers.arxiv_2107_01364.bijective_residueSwapMap_iff` (`Papers/arxiv_2107_01364/Permutations.lean`): for $a, b, c, d \in \mathbb{N}^+$ with $b < a$ and $d < c$, `residueSwapMap a b c d` is bijective on $\mathbb{N}^+$ if and only if $\gcd(a, c) \nmid (d - b) \lor (a = c \land b = d)$.
  - `Papers.arxiv_2107_01364.bijective_residueSwapMap_iff_of_ne`: for distinct pairs $(a, b) \ne (c, d)$ satisfying $b < a$ and $d < c$, $\gcd(a, c) \nmid (d - b)$ is necessary and sufficient for bijectivity.

### 2. Nonnegativity and Closure of the Auxiliary Ratio in Section 2.2(B)

- **Source location**: `arXiv:2107.01364v1`, Section 2.2(B) (`main.tex`, lines 219–221).
- **Source statement**: To establish density in $\mathbb{R}$ of the involution rearrangement shifts, the text writes: *"In order to prove this, one needs to prove density of, e.g., $\frac{\log(n/m)}{m} + \frac{\log(m/n)}{n}$ in $\mathbb{R}$ for $n, m \in \mathbb{N}$."*
- **Note**: Because $\log(m/n) = -\log(n/m)$, the auxiliary quantity factors as
  \[
    \frac{\log(n/m)}{m} + \frac{\log(m/n)}{n} = \log\!\left(\frac{n}{m}\right)\left(\frac{1}{m} - \frac{1}{n}\right) \ge 0
  \]
  for all $m, n \in \mathbb{N}^+$ (both factors have the same sign when $m \le n$ or $n \le m$). Thus its values are always nonnegative, omit $(-\infty, 0)$, and have topological closure $[0, \infty)$ rather than $\mathbb{R}$.
- **Lean witnesses (`Papers/arxiv_2107_01364/Density.lean`)**:
  - `Papers.arxiv_2107_01364.symmetricLogRatio_nonneg`: `0 ≤ symmetricLogRatio m n` for all `m, n : ℕ+`.
  - `Papers.arxiv_2107_01364.symmetricLogRatio_ne_neg_one`: `symmetricLogRatio m n ≠ -1` for all `m, n : ℕ+`.
  - `Papers.arxiv_2107_01364.not_dense_symmetricLogRatio`: `¬ Dense {x : ℝ | ∃ m n : ℕ+, symmetricLogRatio m n = x}`.
  - `Papers.arxiv_2107_01364.closure_range_symmetricLogRatio`: `closure {x : ℝ | ∃ m n : ℕ+, symmetricLogRatio m n = x} = Set.Ici (0 : ℝ)`.
- **Formalization**: The density theorem of Section 2.2(B) holds unconditionally without this auxiliary lemma: using the admissible families $(6m + 3, 1, 6n, 2)$ (for $(0, \infty)$) and $(6m + 3, 2, 6n, 1)$ (for $(-\infty, 0)$) directly yields density of the shifts, target values, and converged rearranged series limits in all of $\mathbb{R}$ (`Papers.arxiv_2107_01364.dense_involutionRearrangementShift`, `Papers.arxiv_2107_01364.dense_involutionRearrangementValue`, and `Papers.arxiv_2107_01364.dense_rearrangedAltHarmonic_limits`).

### Minor Typographical Note

- **Section 2.3 (`main.tex`, line 269)**: The text reads *"and $2a$ terms that are $d \bmod b$"*, where $d \bmod c$ is meant, as confirmed by the explicitly listed elements $2ack + d, 2ack + c + d, \dots, 2ack + (2a - 1)c + d$ on line 270.

## Source & Attribution

- **Title**: A Class of Simple Rearrangements of the Alternating Harmonic Series
- **Author**: Maxim Gilula
- **Source**: [`arXiv:2107.01364v1`](https://arxiv.org/abs/2107.01364) (`https://arxiv.org/abs/2107.01364`), published in *Amer. Math. Monthly* **125** (2018), no. 3, 245–256, DOI [`10.1080/00029890.2017.1409571`](https://doi.org/10.1080/00029890.2017.1409571)
- **Copyright**: Copyright © 2018 Maxim Gilula (retained under the source license; arXiv submission 2021-07-03)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), [`https://creativecommons.org/licenses/by/4.0/`](https://creativecommons.org/licenses/by/4.0/) (legal code: [`https://creativecommons.org/licenses/by/4.0/legalcode`](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source preprint and this adapted formalization are provided without warranties of any kind; see the disclaimer of warranties in Section 5 of CC BY 4.0 ([`https://creativecommons.org/licenses/by/4.0/legalcode`](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2107_01364.lean`, `Papers/arxiv_2107_01364/*.lean`, and `README.md`) is an AI-generated adaptation derived from `main.tex` (`arXiv:2107.01364v1`), translating the definitions, theorems, and proofs into Lean 4. No endorsement by or affiliation with the original author or copyright holder is implied.

## Scope

This formalization covers all definitions, propositions, theorems, corollaries, algorithmic block rearrangements, and examples in the compiled text of `arXiv:2107.01364v1` (`main.tex`). All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero extra axioms.

Two mathematical statement discrepancies in informal remarks of `arXiv:2107.01364v1` (lines 128 and 219–221 of `main.tex`) are documented alongside compiling Lean counterexamples and adjusted formulations in `## Formalization Notes`.

## Section-to-Module Mapping

| Source section (`arXiv:2107.01364v1`) | Topic | Module | Key declarations |
|:--- |:--- |:--- |:--- |
| §1 (lines 62, 68–90) | Alternating harmonic series & `(2, 1, 4, 2)` intro example | [`Permutations.lean`](Papers/arxiv_2107_01364/Permutations.lean), [`Density.lean`](Papers/arxiv_2107_01364/Density.lean), [`Rearrangements.lean`](Papers/arxiv_2107_01364/Rearrangements.lean) | `Papers.arxiv_2107_01364.introSwapPerm`, `Papers.arxiv_2107_01364.orderOf_introSwapPerm`, `Papers.arxiv_2107_01364.not_summable_abs_altHarmonicTerm`, `Papers.arxiv_2107_01364.tendsto_altHarmonic_introSwapPerm` |
| §2, Theorem 1 (lines 111–127) | Two-class involution rearrangements | [`Permutations.lean`](Papers/arxiv_2107_01364/Permutations.lean), [`Density.lean`](Papers/arxiv_2107_01364/Density.lean), [`Rearrangements.lean`](Papers/arxiv_2107_01364/Rearrangements.lean) | `Papers.arxiv_2107_01364.residueSwapPerm`, `Papers.arxiv_2107_01364.orderOf_residueSwapPerm`, `Papers.arxiv_2107_01364.involutionRearrangementValue`, `Papers.arxiv_2107_01364.tendsto_altHarmonic_residueSwapPerm` |
| §2, Remark (line 128) | Exact bijectivity criteria & boundary examples | [`Permutations.lean`](Papers/arxiv_2107_01364/Permutations.lean) | `Papers.arxiv_2107_01364.bijective_residueSwapMap_iff`, `Papers.arxiv_2107_01364.bijective_residueSwapMap_iff_of_ne`, `Papers.arxiv_2107_01364.bijective_residueSwapMap_two_one_two_one`, `Papers.arxiv_2107_01364.residueSwapInt_two_three_four_two_one`, `Papers.arxiv_2107_01364.not_bijective_residueSwapMap_two_three_four_two` |
| §2.1, Proposition 1 | Block-summation convergence equivalence | [`DigammaMultiplication.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/SpecialFunctions/DigammaMultiplication.lean) | `Finset.sum_range_mul_eq_sum_sum_digamma_multiplication`, `Filter.tendsto_sum_range_iff_tendsto_sum_range_blocks`, `Filter.tendsto_sum_range_of_hasSum_blocks`, `Real.not_tendsto_sum_range_neg_one_pow_despite_blocks` |
| §2.1, Proposition 2 | Harmonic AP sums, shifted digamma asymptotics, Gauss multiplication | [`DigammaMultiplication.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/SpecialFunctions/DigammaMultiplication.lean) | `Real.sum_range_one_div_mul_add_of_pos`, `Real.tendsto_digamma_add_sub_log`, `Complex.sum_range_digamma_add_div`, `Real.sum_range_digamma_add_div_of_pos`, `Real.sum_range_two_mul_alternating_digamma` |
| §2.1, Proposition 3 & Corollary 1 | Balanced rational-block series & alternating digamma sum | [`DigammaMultiplication.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/SpecialFunctions/DigammaMultiplication.lean) | `Real.summable_abs_ratBlock_series`, `Real.hasSum_ratBlock_series`, `Real.tendsto_sum_Icc_alternatingHarmonic`, `Real.sum_Icc_alternating_digamma_eq_log_two` |
| §2.2(A) (lines 207–215) | Odd `a, c` invariance & direct equation (1) proof | [`Density.lean`](Papers/arxiv_2107_01364/Density.lean), [`Permutations.lean`](Papers/arxiv_2107_01364/Permutations.lean), [`Rearrangements.lean`](Papers/arxiv_2107_01364/Rearrangements.lean) | `Papers.arxiv_2107_01364.involutionRearrangementValue_odd`, `Papers.arxiv_2107_01364.sum_Icc_nat_sub_sum_Icc_nat_perm_eq_sum_filter_lt`, `Papers.arxiv_2107_01364.tendsto_sum_Icc_sub_residueSwapPerm_of_odd`, `Papers.arxiv_2107_01364.tendsto_altHarmonic_residueSwapPerm_of_odd` |
| §2.2(B) (lines 217–222) | Density of involution rearrangements in `ℝ` & `symmetricLogRatio` analysis | [`Density.lean`](Papers/arxiv_2107_01364/Density.lean), [`Rearrangements.lean`](Papers/arxiv_2107_01364/Rearrangements.lean) | `Papers.arxiv_2107_01364.dense_involutionRearrangementShift`, `Papers.arxiv_2107_01364.dense_involutionRearrangementValue`, `Papers.arxiv_2107_01364.dense_rearrangedAltHarmonic_limits`, `Papers.arxiv_2107_01364.symmetricLogRatio_nonneg`, `Papers.arxiv_2107_01364.not_dense_symmetricLogRatio`, `Papers.arxiv_2107_01364.closure_range_symmetricLogRatio` |
| §2.2(C) (lines 223–235) | Non-vanishing at `0` & direct `(1, 4)` Euler–Mascheroni proof | [`Density.lean`](Papers/arxiv_2107_01364/Density.lean), [`Rearrangements.lean`](Papers/arxiv_2107_01364/Rearrangements.lean), [`BlockRearrangements.lean`](Papers/arxiv_2107_01364/BlockRearrangements.lean) | `Papers.arxiv_2107_01364.involutionRearrangementValue_ne_zero`, `Papers.arxiv_2107_01364.rearrangedAltHarmonic_limit_ne_zero`, `Papers.arxiv_2107_01364.knoppPerm`, `Papers.arxiv_2107_01364.tendsto_knoppPerm_one_four_direct` |
| §2.2(D) (lines 75, 236–251) | Digamma `(1, 4)` proof, Knopp `(p₁, p₂)`, and mod-`2N` Claim | [`BlockRearrangements.lean`](Papers/arxiv_2107_01364/BlockRearrangements.lean) | `Papers.arxiv_2107_01364.modBlockPerm`, `Papers.arxiv_2107_01364.modBlockRearrangementValue`, `Papers.arxiv_2107_01364.tendsto_modBlockPerm`, `Papers.arxiv_2107_01364.tendsto_knoppPerm`, `Papers.arxiv_2107_01364.tendsto_knoppPerm_one_four` |
| §2.3 (lines 258–322) | `2ac` block decomposition & proof of Theorem 1 | [`Permutations.lean`](Papers/arxiv_2107_01364/Permutations.lean), [`Rearrangements.lean`](Papers/arxiv_2107_01364/Rearrangements.lean) | `Papers.arxiv_2107_01364.sum_block_residueSwapPerm`, `Papers.arxiv_2107_01364.tendsto_sum_range_altHarmonic_residueSwapPerm` |
| §2.4, Corollary 2 (lines 328–347) | Order-`m` cyclic residue permutations & series evaluation | [`Permutations.lean`](Papers/arxiv_2107_01364/Permutations.lean), [`Density.lean`](Papers/arxiv_2107_01364/Density.lean), [`BlockRearrangements.lean`](Papers/arxiv_2107_01364/BlockRearrangements.lean) | `Papers.arxiv_2107_01364.cyclicResiduePerm`, `Papers.arxiv_2107_01364.orderOf_cyclicResiduePerm`, `Papers.arxiv_2107_01364.cyclicRearrangementValue`, `Papers.arxiv_2107_01364.sum_block_cyclicResiduePerm_paired`, `Papers.arxiv_2107_01364.tendsto_cyclicResiduePerm` |
