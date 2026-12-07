# The Frobenius Problem for Generalized Repunit Numerical Semigroups

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Manuel B. Branco, Isabel Colaço, and Ignacio Ojeda,
*The Frobenius problem for generalized repunit numerical semigroups* (`arXiv:2112.01106`,
published in *Mediterranean Journal of Mathematics* **20**, 16 (2023),
DOI: `10.1007/s00009-022-02233-w`).

## Formalization Notes

All locations refer to `grepunit.tex` (`arXiv:2112.01106` v3).
Each counterexample below satisfies all standing assumptions of the paper (`b > 1`, `n > 1`,
`a > 0`, and `gcd(r_b(n), a) = 1`).

### 1. Signs of the maximal minors of `A` (Section 2, line 195)

- **Source text (`arXiv:2112.01106`, Section 2, line 195)**: states that "a direct computation
  shows that the maximal minors of `A` are `-a_1, a_2, -a_3, …, (-1)^n a_n`."
- **Note**: deleting the `(k + 1)`-th column (`0 ≤ k < n`) of the `(n - 1) × n`
  relation matrix `A` yields the minor `(-1)^(n - 1 - k) * a_{k+1}` rather than
  `(-1)^(k + 1) * a_{k+1}`. The stated signs match when `n` is even, whereas when `n` is odd the
  signs are opposite (`+a_1, -a_2, +a_3, …`).
- **Counterexample (`Presentation.lean`, `Papers.arxiv_2112_01106.erratum_maximalMinor_two_three_one`)**:
  for `(b, n, a) = (2, 3, 1)` (satisfying `1 < 2`, `1 < 3`, `0 < 1`, `gcd(r_2(3), 1) = 1`), the
  maximal minors of `A` are `[7, -8, 10]` rather than `[-7, 8, -10]`.
- **Amended theorem (`Presentation.lean`)**: `Papers.arxiv_2112_01106.det_relationMatrix_submatrix`.

### 2. Rank of the quotient group `ℤ^n / ℒ` (Section 2, line 195)

- **Source text (`arXiv:2112.01106`, Section 2, line 195)**: states that "`ℤ^n / ℒ` is a group
  of rank `n - 1`."
- **Note**: it is the relation submodule `ℒ ≤ ℤ^n` (spanned by the `n - 1`
  linearly independent rows of `A`) that has rank `n - 1`, whereas the quotient `ℤ^n / ℒ` has rank
  `n - (n - 1) = 1` (explicitly, `(Fin n → ℤ) ⧸ ℒ ≃+ ℤ × ZMod (gcd(r_b(n), a))`).
- **Counterexample (`Presentation.lean`, `Papers.arxiv_2112_01106.erratum_quotient_rank_two_three_one`)**:
  for `(b, n, a) = (2, 3, 1)`, `Module.finrank ℤ ((Fin 3 → ℤ) ⧸ relationSubmodule 2 3 1) = 1 ≠ 3 - 1`.
- **Amended theorems (`Presentation.lean`)**: `Papers.arxiv_2112_01106.finrank_relationSubmodule`
  (`rank(ℒ) = n - 1`), `Papers.arxiv_2112_01106.finrank_relationQuotient` (`rank(ℤ^n / ℒ) = 1`), and
  `Papers.arxiv_2112_01106.relationQuotientAddEquiv`.

### 3. Non-homogeneous binomials in `I_ℒ` avoiding `x_1` (Section 2, line 205)

- **Source text (`arXiv:2112.01106`, Section 2, line 205)**: asserts that "accordingly to the
  definition of `ℒ` the binomials in `I_ℒ` not involving `x_1` are homogeneous" (also invoked in
  the proof of Proposition 17 at Section 3, line 275).
- **Note**: although the first `n - 2` rows of `A` have zero entry sum, linear
  combinations involving the last row of `A` can eliminate `x_1` while changing total degree
  whenever `n ≥ 3`. (By contrast, for `n = 2`, any relation in `ℒ` avoiding the first coordinate is
  zero: `Papers.arxiv_2112_01106.eq_zero_of_latticeAddCon_not_zero`.)
- **Counterexample (`Presentation.lean`, `Papers.arxiv_2112_01106.erratum_nonhomogeneous_not_involving_x1`)**:
  for `(b, n, a) = (2, 3, 1)` (`a_1 = 7, a_2 = 8, a_3 = 10`) and any nontrivial commutative ring
  `R` (in particular any field), `(0, 5, -4) ∈ ℒ`, so `x_2^5 - x_3^4 ∈ I_ℒ` avoids `x_1` yet is
  not homogeneous (`5 ≠ 4`).
- **Formalization note on Proposition 17 (`Apery.lean`)**: the conclusion of Proposition 17
  (`S_a(b, n)` is homogeneous) remains true and is proved directly in
  `Papers.arxiv_2112_01106.isHomogeneousNumerical_grepunitSemigroup` via tuple potential
  normalization without using the line 205 claim.

### 4. Missing coprimality condition in Corollary 25 (Section 5, lines 414–416)

- **Source text (`arXiv:2112.01106`, Section 5, Corollary 25, lines 414–416)**: states
  `∑_{ω ∈ Ap(S_a(b, i))} ω = ∑_{j=2}^i ((b^i + b^{i-(j-1)}) / 2) * a_j^{(i)}` for every
  `i ∈ {2, …, n}` under the Section 5 assumptions (`b > 1`, `n > 1`, `a > 0`), without requiring
  `gcd(r_b(i), a) = 1`.
- **Note**: even when the paper's standing assumption `gcd(r_b(n), a) = 1` holds,
  an intermediate index `i ∈ {2, …, n - 1}` need not satisfy `gcd(r_b(i), a) = 1`. When
  `gcd(r_b(i), a) > 1`, `S_a(b, i)` is not a numerical semigroup and the Apéry-set sum identity
  fails. (At `i = n`, the standing hypothesis `gcd(r_b(n), a) = 1` holds and suffices for the genus
  derivation.)
- **Counterexample (`Genus.lean`, `Papers.arxiv_2112_01106.erratum_cor25_two_three_three`)**: for
  `(b, n, a) = (2, 3, 3)` (`1 < 2`, `1 < 3`, `0 < 3`, `gcd(r_2(3), 3) = gcd(7, 3) = 1`) at
  `i = 2 ∈ {2, 3}`, we have `gcd(r_2(2), 3) = gcd(3, 3) = 3 ≠ 1`, so `S_3(2, 2) = 3ℕ` is not a
  numerical semigroup, `Ap(S_3(2, 2), m(S_3(2, 2))) = {0}`, and the Apéry sum `0` differs from
  the formula value `18`.
- **Amended theorem (`Genus.lean`)**: `Papers.arxiv_2112_01106.sum_aperySet_grepunitSemigroup`,
  which adds the explicit hypothesis `Nat.Coprime (Nat.baseRepunit b i) a`.

### Statement conventions

- In Theorem 22(b) (Section 4, line 346) and Corollary 30 (Section 6, line 484), when `a > b^n - 1`
  the term `b^n - 1 - a` is negative, so the closed formulas for `F(S_a(b, n))` and
  `PF(S_a(b, n))` are stated in `ℤ`.

## Source & Attribution

- **Title**: *The Frobenius Problem for Generalized Repunit Numerical Semigroups*
- **Author(s)**: Manuel B. Branco, Isabel Colaço, Ignacio Ojeda
- **Copyright**: Copyright © 2021 Manuel B. Branco, Isabel Colaço, Ignacio Ojeda (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.01106 (`arXiv:2112.01106v3`); DOI: https://doi.org/10.1007/s00009-022-02233-w; Mediterranean Journal of Mathematics 20, 16 (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, lemmas, propositions, theorems, corollaries, and worked
examples in Sections 1–6 of `arXiv:2112.01106`, proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) and zero `sorry`s.

Four statement discrepancies found in the source text are documented—each with a compiling
counterexample satisfying all standing assumptions of the paper and an amended theorem—in
`## Formalization Notes`. In particular, Proposition 17 (homogeneity of `S_a(b, n)`) is proved
directly in Lean without relying on the Section 2 remark about binomials in `I_ℒ` avoiding `x_1`,
and Corollary 25 is formalized with its required intermediate coprimality condition
`gcd(r_b(i), a) = 1`.

## Section-to-Module Map

| Source section | Lean module | Main contents |
|:--- |:--- |:--- |
| Sections 1–2 (through Lemma 10) | [`Defs.lean`](Papers/arxiv_2112_01106/Defs.lean) | Base-`b` repunits `Nat.baseRepunit b l`, sequence `a_i`, submonoid `S_a(b, n)`, numerical semigroup criterion `gcd(r_b(n), a) = 1`, minimal generators `{a_1, …, a_n}`, Mersenne/repunit subfamilies, affine map closure, shifted-monoid criterion, generator syzygies |
| Section 2 (matrix, lattice, Corollary 11) | [`Presentation.lean`](Papers/arxiv_2112_01106/Presentation.lean) | Relation matrix `A`, relation lattice `ℒ ≤ ℤ^n`, maximal minors `(-1)^(n - 1 - k) a_{k+1}`, quotient decomposition `(Fin n → ℤ) ⧸ ℒ ≃+ ℤ × ZMod (gcd(r_b(n), a))`, ranks of `ℒ` and `ℤ^n / ℒ`, monoid isomorphism `S_a(b, n) ≃+ ℕ^n / ℒ`, toric ideal `I_ℒ`, Section 2 formalization notes counterexamples |
| Section 3 (Definition 12 – Corollary 19) | [`Apery.lean`](Papers/arxiv_2112_01106/Apery.lean) | Apéry coefficient set `R(b, i)`, recursive decomposition and cardinality `r_b(i)`, explicit Apéry set `Ap(S_a(b, n))`, homogeneity of `S_a(b, n)`, recursive descriptions of `Ap(S_a(b, i))` |
| Section 4 & Section 1 Frobenius formula | [`Frobenius.lean`](Papers/arxiv_2112_01106/Frobenius.lean) | Boundary Apéry elements `α_i`, monotonicity/antitonicity and dominance in `≤_{S_a(b, n)}` and `≤`, closed Frobenius formulas for `a < b^n - 1` and `a > b^n - 1`, concrete witnesses `(2, 3, 1)` and `(2, 3, 9)` |
| Section 5 & Section 1 genus formula | [`Genus.lean`](Papers/arxiv_2112_01106/Genus.lean) | Coordinate and weighted sums over `R(b, i)`, repaired Apéry-set sum with `(2, 3, 3)` counterexample, Selmer-type and closed formulas for `g(S_a(b, n))`, Example 27 (`(b, n, a) = (3, 4, 3)`, `g = 180`) |
| Section 6 (Proposition 28 – Wilf) | [`TypeWilf.lean`](Papers/arxiv_2112_01106/TypeWilf.lean) | Pairwise `≤_{S_a(b, n)}`-incomparability and maximality of `{α_2, …, α_n}` in `Ap(S_a(b, n))`, pseudo-Frobenius set `PF(S_a(b, n))`, type `t(S_a(b, n)) = n - 1`, Wilf's inequality for `S_a(b, n)` |
| Umbrella export | [`../arxiv_2112_01106.lean`](Papers/arxiv_2112_01106/) | Re-exports all six paper modules |

General numerical semigroup infrastructure used across Sections 3–6 (Apéry sets, Selmer's
formulas, embedding dimension, factorization length sets, homogeneity, affine closure, semigroup
order `≤_S`, pseudo-Frobenius numbers, type, and the Fröberg–Gottlieb–Häggkvist bound for Wilf's
inequality) lives in `PaperLib.NumberTheory.NumericalSemigroup` and
`TauCeti.NumberTheory.NumericalSemigroup.Basic`.

## Main Theorems

- `Papers.arxiv_2112_01106.isNumericalSemigroup_grepunitSemigroup_iff`: `S_a(b, n)` is a numerical
  semigroup if and only if `gcd(r_b(n), a) = 1`.
- `Papers.arxiv_2112_01106.minimalGenerators_grepunitSemigroup` and
  `Papers.arxiv_2112_01106.embeddingDimension_grepunitSemigroup`: minimal generating set
  `{a_1, …, a_n}` and embedding dimension `e(S_a(b, n)) = n`.
- `Papers.arxiv_2112_01106.toricIdeal_grepunitGen_eq_span`: binomial presentation `I_ℒ` of the
  toric ideal of `S_a(b, n)`.
- `Papers.arxiv_2112_01106.aperySet_grepunitSemigroup` and
  `Papers.arxiv_2112_01106.isHomogeneousNumerical_grepunitSemigroup`: explicit Apéry set via
  `R(b, n)` and homogeneity of `S_a(b, n)`.
- `Papers.arxiv_2112_01106.numericalFrobenius_grepunitSemigroup`: closed formula for
  `F(S_a(b, n))`.
- `Papers.arxiv_2112_01106.numericalGenus_grepunitSemigroup` and
  `Papers.arxiv_2112_01106.numericalGenus_grepunitSemigroup_sum_form`: closed formulas for
  `g(S_a(b, n))`.
- `Papers.arxiv_2112_01106.pseudoFrobeniusSet_grepunitSemigroup`,
  `Papers.arxiv_2112_01106.numericalType_grepunitSemigroup`, and
  `Papers.arxiv_2112_01106.isWilfNumerical_grepunitSemigroup`: `PF(S_a(b, n))`, type `n - 1`, and
  Wilf's inequality.

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2112_01106
```
