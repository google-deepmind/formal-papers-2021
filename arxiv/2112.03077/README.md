# Products of Integers with Few Nonzero Digits (`arXiv:2112.03077`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Products of integers with few nonzero digits* by Hajime Kaneko and
Thomas Stoll (`arXiv:2112.03077`).

## Formalization Notes

The notes below record statement discrepancies found during the Lean 4 formalization of Hajime Kaneko
and Thomas Stoll, *Products of integers with few nonzero digits*
(`main.tex`, `arXiv:2112.03077`).

### 1. Lower bound on `c` in the `k = 3, ℓ = m = 2` infinite family (Section 2, L148)

- **Source location**: `main.tex` (`arXiv:2112.03077`), Section 2, line 148:
  > There is an obvious infinite solution set for $k=3$ and $\ell=m=2$ for (1), namely,
  > $a=b=2^{c}+1$ for $c\geq 1$.
- **Note**: Under the standing conditions of (1) (`a, b ≥ 1` odd, `s(a) = 2`,
  `s(b) = 2`), the boundary value `c = 1` gives `a = b = 2^1 + 1 = 3`, whose product is
  `3 * 3 = 9 = 2^3 + 1`, so `s(a * b) = 2 ≠ 3`. The reason is that `(2^c + 1)^2 = 2^{2c} + 2^{c+1} + 1`
  has distinct binary bit positions `2c > c + 1 > 0` precisely when `c ≥ 2`, whereas at `c = 1` the
  exponents `2c = c + 1 = 2` collide and produce a carry `2^2 + 2^2 = 2^3`.
- **Lean 4 counterexample (`Papers/arxiv_2112_03077/BoundK3.lean`)**:
  - `NumberTheory.FewNonzeroDigits.three_mul_three_popcount_eq_two`: proves `(3 * 3).popcount = 2`.
  - `NumberTheory.FewNonzeroDigits.exists_ge_one_two_pow_add_one_sq_popcount_ne_three`: proves
    `∃ c : ℕ, 1 ≤ c ∧ Odd (2 ^ c + 1) ∧ (2 ^ c + 1).popcount = 2 ∧ ((2 ^ c + 1) * (2 ^ c + 1)).popcount ≠ 3`
    explicitly at `c = 1`.
- **Sharp amended statement (`Papers/arxiv_2112_03077/BoundK3.lean`)**:
  - `NumberTheory.FewNonzeroDigits.popcount_two_pow_add_one_sq_iff`: for every `1 ≤ c`,
    `((2 ^ c + 1) * (2 ^ c + 1)).popcount = 3 ↔ 2 ≤ c`.
  - `NumberTheory.FewNonzeroDigits.infinite_popcount_mul_eq_three_two_two`: proves infinitude of
    solutions `(2 ^ c + 1, 2 ^ c + 1)` with `c ≥ 2` for `(k, ℓ, m) = (3, 2, 2)`.
  - Theorem 2 (requiring `max ℓ m ≥ 3`) is unaffected.

## Source & Attribution

- **Title**: *Products of integers with few nonzero digits*
- **Authors**: Hajime Kaneko, Thomas Stoll
- **Copyright**: Copyright © 2021 Hajime Kaneko and Thomas Stoll (retained under CC BY 4.0)
- **Source**: <https://arxiv.org/abs/2112.03077> (`arXiv:2112.03077v1`, dated 2021-12-06; locked
  snapshot in `main.tex`; no `vN` version suffix or DOI is recorded
  in `SOURCE_LICENSE.txt`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0),
  <https://creativecommons.org/licenses/by/4.0/> (legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: The source work is provided without warranties of any kind (see
  Section 5 of CC BY 4.0 at <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2112_03077.lean`,
  `Papers/arxiv_2112_03077/*.lean`, `Papers/arxiv_2112_03077/README.md`, and
  `## Formalization Notes`) is an AI-generated adaptation that translates the mathematical
  definitions, lemmas, theorems, and proofs of the source preprint into Lean 4. A minor
  boundary-index discrepancy in Section 2 (`c = 1` vs `c ≥ 2` for `k = 3, ℓ = m = 2`) is
  documented in `## Formalization Notes`. No endorsement by, or affiliation with, the
  original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, lemmas, main theorems (Theorems 1–4), and structural
remarks in the compiled body of `main.tex` completely and
`sorry`-free, proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) using `Nat.popcount` and canonical Mathlib /
`TauCeti` / `PaperLib` binary arithmetic (`Finset.equivBitIndices`, `Nat.bitIndices`,
`Nat.digits`). Background literature results surveyed in Section 1 (such as Szalay's `s(a^2) = 3`
classification, Stolarsky's `liminf`, and higher-power finiteness results via the Subspace Theorem
or linear forms in logarithms) are neither invoked nor formalized here, as they are not used in the
proofs of Theorems 1–4.

## Module Inventory

- `Papers/arxiv_2112_03077.lean` — Umbrella re-export module for `'Papers.arxiv_2112_03077'`.
- `Papers/arxiv_2112_03077/BinaryCarry.lean` — Base-`2` digit counting vs `Nat.popcount`,
  submultiplicativity, `bitExp` canonical bit-exponent indexing, carry-propagation key lemma
  (`keylemma`), sharpness witness, and greedy monotone dyadic splits.
- `Papers/arxiv_2112_03077/BoundK2.lean` — Section 1 square remark (`s(a^2) = 2 → a = 3` for odd
  `a`), off-origin index set `offOriginFin`, and Theorem 1 (`a * b < 2 ^ (2 * ℓ * m - 4)`).
- `Papers/arxiv_2112_03077/BoundK3.lean` — Dyadic subset-sum lemmas, the `k = 3, ℓ = m = 2`
  infinite family (`2 ≤ c`), `c = 1` counterexample (`three_mul_three_popcount_eq_two`), and
  Theorem 2 (`a * b < 2 ^ (4 * ℓ * m - 13)`).
- `Papers/arxiv_2112_03077/InfiniteFamilyK4.lean` — Explicit polynomial family `(a0 n, bShift n N)`
  and Theorem 3 (infinitely many odd pairs with `s(a) = ℓ ≥ L`, `s(b) = m ≥ L`, `s(ab) = 4`).
- `Papers/arxiv_2112_03077/DyadicBlocks.lean` — Natural-indexed bit exponents `aExp`, off-origin
  grid `offOrigin`, Section 6 separation/additivity lemmas (),
  greedy block partition `greedyBlocks`, and block-count restriction.
- `Papers/arxiv_2112_03077/BoundK4.lean` — Cases 1–3 and Theorem 4
  (`min a b < 2 ^ (18 * ℓ * m)`).

## Source-to-Lean Correspondence

| Source location (`main.tex`) | Content | Lean declaration(s) |
|:--- |:--- |:--- |
| Section 1 (L109, L118) | Binary weight `s(n)`, `s(ab) ≤ s(a) s(b)` | `popcount_eq_count_nonzero_digits_two`, `popcount_mul_le` |
| Section 1 (L122) | `s(a^2) = 2 → a = 3` (odd `a`) | `eq_three_of_odd_of_popcount_sq_eq_two` |
| Section 2, Theorem 1 (L140–146) | Bound `ab < 2^{-4 + 2ℓm}` for `s(ab) = 2` | `popcount_mul_eq_two_lt` |
| Section 2 (L148) | `k = 3, ℓ = m = 2` family `a = b = 2^c + 1` (`c ≥ 2`) | `popcount_two_pow_add_one_sq`, `popcount_two_pow_add_one_sq_iff`, `infinite_popcount_mul_eq_three_two_two` |
| Section 2, Theorem 2 (L150–156) | Bound `ab < 2^{-13 + 4ℓm}` for `s(ab) = 3` | `popcount_mul_eq_three_lt` |
| Section 2, Theorem 3 (L160–163) | Infinite families with `s(ab) = 4` | `exists_infinite_popcount_mul_eq_four` |
| Section 2, Theorem 4 (L168–174) | Bound `min{a, b} < 2^{18ℓm}` for `s(ab) = 4` | `min_lt_two_pow_eighteen_mul_of_popcount_mul_eq_four` |
| Section 3, Lemma (L181–195) | Carry-propagation exponent bound | `keylemma`, `keylemma_sharpness_witness` |
| Section 3 (L199–241) | `a_1 = b_1` and Theorem 1 proof | `bitExp_one_eq_of_popcount_mul_eq_two`, `bitExp_last_add_bitExp_last_le_of_popcount_mul_eq_two`, `popcount_mul_eq_two_lt` |
| Section 4 (L243–438) | Cases `a_1 ≠ b_1` and `a_1 = b_1` (Cases 1–3) | `exists_subset_sum_two_pow_eq_two_pow`, `exists_subset_sum_two_pow_modEq`, `popcount_mul_eq_three_lt` |
| Section 5 (L440–467) | Polynomial identity `(X^9+1)` and shifts | `a0`, `b0`, `a0_mul_b0`, `bShift`, `popcount_a0_mul_bShift`, `exists_infinite_popcount_mul_eq_four` |
| Section 6, Lemmas (, L504–527) | Part separation & carry-free block sum | `not_same_part_of_abs_diff_ge`, `popcount_union_sum_eq_add_of_gap` |
| Section 6, `κ` & Lemma (, L528–588) | Greedy interval blocks & count pairs | `greedyBlocks`, `greedyBlocks_gap_gt`, `greedyBlocks_length_pair_mem` |
| Section 6 (L589–853) | Cases 1–3 and Theorem 4 proof | `min_lt_two_pow_eighteen_mul_of_popcount_mul_eq_four` |

## Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system PaperLib
lake exe axioms --module 'Papers.arxiv_2112_03077'
```
