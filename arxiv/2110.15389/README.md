# Formalization of *Ley de Reciprocidad Cuadrática y aplicaciones* (`arXiv:2110.15389v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization (isolated inside `namespace Papers.arxiv_2110_15389`) of all compiled definitions, lemmas, propositions, theorems, corollaries, and worked examples from Mario Pérez Maletzki, *Ley de Reciprocidad Cuadrática y aplicaciones* (`arXiv:2110.15389v1`, `main.tex`). All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Structure

- `Papers/arxiv-2110.15389/QuadraticResidues.lean` — Quadratic residues modulo $m$, counting bounds, exact count $(p - 1)/2$ of nonzero quadratic residues modulo an odd prime $p$, multiplicative parity of residues and nonresidues, and the examples $p = 13$ and $m = 15$.
- `Papers/arxiv-2110.15389/Reciprocity.lean` — Legendre symbol, Wilson's theorem, Euler's criterion, first supplementary law $(-1 / p) = (-1)^{(p - 1)/2}$, Gauss's lemma, second supplementary law $(2 / p) = (-1)^{(p^2 - 1)/8}$, Eisenstein's lattice-point lemma, Law of Quadratic Reciprocity, and worked examples (`101`, `41`, `(911, 919)`, `(911, 929)`, `(919, 929)`, `(19, 859)`, `(877, 881)`).
- `Papers/arxiv-2110.15389/SumTwoSquares.lean` — Brahmagupta–Fibonacci identity, Fermat's theorem on primes $p \equiv 1 \pmod 4$ as sums of two squares, squarefree-times-square factorization, characterization of positive integers representable as a sum of two squares, and worked examples ($123456789$ and $987654321$).
- `Papers/arxiv-2110.15389/Applications.lean` — Completing-the-square reduction of general quadratic congruences $ax^2 + bx + c \equiv 0 \pmod m$, Schur's theorem on infinitely many prime divisors of nonconstant polynomials in $\mathbb{Z}[X]$, infinitude of primes $p \equiv 4 \pmod 5$, and absence of integer solutions to $y^2 + 3 = x^3 - x$.
- `Papers/arxiv-2110.15389.lean` — Top-level entry module re-exporting all four submodules.
- `## Formalization Notes` — Notes on minor typographical slips and tacit positivity/non-degeneracy conventions in `arXiv:2110.15389v1`.

## Summary of Formalized Results

| Source Location (`main.tex` in `arXiv:2110.15389v1`) | Lean Declaration(s) | Notes |
|:--- |:--- |:--- |
| Definition (`main.tex:50-52`) | `IsQuadraticResidue`, `isQuadraticResidue_def`, `isQuadraticResidue_iff` | Stated on `ZMod m` (`IsSquare (n : ZMod m)`) |
| Congruence invariance (`main.tex:57-58`) | `isSquare_zmod_congr`, `isQuadraticResidue_congr` | Congruence modulo $m$ preserves quadratic residuacity |
| Proposition (`main.tex:60-70`) | `card_squares_range_le`, `card_squares_range_le_of_even`, `card_squares_range_le_of_odd` | Upper bounds $\lfloor m/2 \rfloor + 1$ for even $m$ and $(m + 1)/2$ for odd $m$ |
| Theorem (`main.tex:76-83`) | `card_squares_Ico_prime`, `two_mul_card_squares_Ico_prime` | Exact count $(p - 1)/2$ of nonzero quadratic residues in $\{1, \dots, p - 1\}$ for odd prime $p$ |
| Examples (`main.tex:85-120`) | `card_squares_Ico_thirteen`, `card_squares_Ico_fifteen` | Exact square counts in $\{1, \dots, m - 1\}$ for $m = 13$ and $m = 15$ |
| Theorem (`prod-residuos`, `main.tex:124-134`) | `isSquare_mul_of_isSquare_of_isSquare`, `not_isSquare_mul_of_isSquare_of_not_isSquare`, `isSquare_mul_of_not_isSquare_of_not_isSquare`, `isSquare_mul_iff_of_prime` | Multiplicative parity law for units modulo an odd prime $p$ |
| Definition (`main.tex:137-144`) | `legendreSym_eq_ite`, `legendreSym_eq_one_iff`, `legendreSym_eq_neg_one_iff` | Uses canonical Mathlib `legendreSym p a` |
| Theorem (`main.tex:145-154`, Wilson) | `wilson_theorem` | $(p - 1)! \equiv -1 \pmod p$ for prime $p$ |
| Theorem (`main.tex:155-176`, Euler) | `euler_criterion`, `euler_criterion_eq_one_iff`, `euler_criterion_eq_neg_one_iff` | $(a / p) \equiv a^{(p - 1)/2} \pmod p$ for odd prime $p$ |
| Remark (`main.tex:178`) | `euler_criterion_mul_remark` | Multiplicativity $(ab / p) = (a / p)(b / p)$ |
| Corollary (`-1 res`, `main.tex:183-195`) | `legendreSym_neg_one_of_mod_four_eq_one`, `legendreSym_neg_one_of_mod_four_eq_three`, `legendreSym_neg_one` | First supplementary law for $(-1 / p)$ |
| Lemma (`lema-gauss`, `main.tex:196-212`) | `gaussCount`, `gauss_lemma` | $(a / p) = (-1)^n$ where $n$ counts least positive residues $> p/2$ |
| Corollary (`main.tex:213-231`) | `legendreSym_two_mod_eight`, `legendreSym_two` | Second supplementary law for $(2 / p)$ |
| Examples (`main.tex:234-262`, `267-329`, `369-407`) | `not_isSquare_two_mod_101`, `isSquare_two_mod_41`, `quadRes_911_919_example`, `quadRes_911_929_example`, `quadRes_919_929_example`, `not_isSquare_19_mod_859`, `quadRes_877_881_example` | Worked Legendre-symbol evaluations |
| Theorem (`main.tex:333-366`, QR) | `eisenstein_sum_formula`, `reciprocity_floor_sum_identity`, `quadratic_reciprocity`, `gauss_reciprocity_mod_four_eq_one`, `gauss_reciprocity_mod_four_eq_three` | Eisenstein lattice-point lemma and Law of Quadratic Reciprocity |
| Identity (`main.tex:415`) | `brahmagupta_fibonacci`, `nat_isSumTwoSq_mul` | Product of two sums of two squares is a sum of two squares |
| Theorem (`primo`, `main.tex:419-434`) | `odd_prime_isSumTwoSq_iff` | Odd prime $p$ is a sum of two squares iff $p \equiv 1 \pmod 4$ |
| Decomposition (`main.tex:436-437`) | `exists_squarefree_mul_sq` | Every $n > 0$ factors as $n = n_1 n_2^2$ with $n_1$ squarefree |
| Theorem (`main.tex:439-455`) | `isSumTwoSq_iff_of_squarefree_mul_sq` | Positive $n = n_1 n_2^2$ ($n_1$ squarefree) is a sum of two squares iff no prime $p \mid n_1$ satisfies $p \equiv 3 \pmod 4$ |
| Examples (`main.tex:456-485`) | `not_isSumTwoSq_123456789`, `isSumTwoSq_987654321` | Worked sum-of-two-squares tests for $123456789$ and $987654321$ |
| Section 3.2 (`main.tex:488-495`) | `quadratic_congruence_iff_four_mul`, `exists_quadratic_congruence_iff`, `exists_monic_quadratic_congruence_iff` | Reduction of $ax^2 + bx + c \equiv 0 \pmod m$ ($a \neq 0$) to $y^2 \equiv b^2 - 4ac \pmod{4am}$ |
| Theorem (`main.tex:501-507`, Euclid) | `euclid_infinitely_many_primes` | Infinitude of prime numbers |
| Proposition (`euclides-ext`, `main.tex:511-521`) | `schur_infinite_prime_divisors_poly` | Every nonconstant polynomial in $\mathbb{Z}[X]$ has infinitely many prime divisors |
| Consequence (`main.tex:523`) | `infinitely_many_primes_isSquare` | Infinitely many primes $q$ modulo which a given prime $p$ is a square |
| Theorem (`4mod5`, `main.tex:527-534`) | `infinitely_many_primes_mod_five_eq_four` | Infinitely many primes $p \equiv 4 \pmod 5$ |
| Proposition (`main.tex:551-568`) | `elliptic_curve_no_int_solutions` | No integers $x, y \in \mathbb{Z}$ satisfy $y^2 + 3 = x^3 - x$ |

## Formalization Notes

The notes below record minor typographical slips and tacit positivity or non-degeneracy conventions observed while formalizing Mario Pérez Maletzki, *Ley de Reciprocidad Cuadrática y aplicaciones* (`arXiv:2110.15389v1`, `main.tex`).

1. **Variable name in Definition (Residuo Cuadrático), `main.tex:51`**:
   The Spanish text writes *"Diremos que $m$ es un residuo cuadrático módulo $m$"*, repeating $m$ where the defined integer argument is $n$ (as confirmed by the accompanying display $x^2 \equiv n \pmod m$ and the following sentence). `Papers.arxiv_2110_15389.IsQuadraticResidue` takes `(m : ℕ) (n : ℤ)` in accordance with the display equation.

2. **Odd-prime hypothesis $p > 2$ in the residue-count theorem, `main.tex:76-78`**:
   The theorem states that there are $(p - 1)/2$ quadratic residues modulo $p$ without repeating $p > 2$ in the theorem header, relying on the standing hypothesis $m > 2$ introduced at `main.tex:72`. For $p = 2$, the unique nonzero residue class $1 \in (\mathbb{Z}/2\mathbb{Z})^\times$ is a square, whereas $(2 - 1)/2 = 0$ in integer division. `Papers.arxiv_2110_15389.card_squares_Ico_prime` states `(hp2 : p ≠ 2)` explicitly.

3. **Variable name and square-root sign in Euler's Criterion, `main.tex:158-159, 170, 173`**:
   The theorem statement (`main.tex:158-159`) writes *"si $n$ es un residuo cuadrático módulo $p$"* and *"si $n$ no es un residuo cuadrático módulo $p$"* for the integer denoted $a$ on `main.tex:157`, and the proof (`main.tex:170, 173`) writes $\sqrt{-a}$ for the additive inverse $-\sqrt{a}$ of a square root of $a$ modulo $p$. `Papers.arxiv_2110_15389.euler_criterion` uses `a` consistently and negates the root in `ZMod p`.

4. **Positivity convention $n > 0$ in the sum-of-two-squares characterization, `main.tex:439-441`**:
   Following the paper's convention $\mathbb{N} = \{1, 2, \dots\}$ (as seen in the prime-power factorization $n = p_1^{\alpha_1} \cdots p_k^{\alpha_k}$ on `main.tex:437`), the theorem characterizes numbers expressible as a sum of two squares in terms of the squarefree part $n_1$ of $n = n_1 n_2^2$. Over Lean's `ℕ` (which includes $0$), $0 = 3 \cdot 0^2$ admits the squarefree factor $n_1 = 3 \equiv 3 \pmod 4$ while $0 = 0^2 + 0^2$ is a sum of two squares. `Papers.arxiv_2110_15389.isSumTwoSq_iff_of_squarefree_mul_sq` makes the standing hypothesis `(hn0 : 0 < n)` explicit.

5. **Non-vanishing leading coefficient $a \neq 0$ and lifting condition in general quadratic congruences, `main.tex:492-494`**:
   Section 3.2 writes $ax^2 + bx + c \equiv 0 \pmod m \Leftrightarrow (2ax + b)^2 \equiv b^2 - 4ac \pmod{4am}$. For $a = 0$, the modulus $4am$ vanishes so $y^2 \equiv b^2 - 4ac \pmod 0$ becomes an integer equality rather than a congruence modulo $m$ (for instance, $a = 0, b = 2, c = 1, m = 3$ has no solution to $2x + 1 \equiv 0 \pmod 3$, whereas $y = 2$ solves $y^2 = 2^2 - 0$ in $\mathbb{Z}$). Moreover, for $a \neq 0$, a solution $y$ to $y^2 \equiv b^2 - 4ac \pmod{4am}$ corresponds to an integer $x$ via $y = 2ax + b$ if and only if $y \equiv b \pmod{2a}$ (for example, $a = 2, b = 1, c = 0, m = 3$ has $y = 7$ solving $7^2 \equiv 1 \pmod{24}$ without $7 \equiv 1 \pmod 4$, whereas $y = 1$ satisfies both $y^2 \equiv 1 \pmod{24}$ and $y \equiv 1 \pmod 4$, yielding $x = 0$). `Papers.arxiv_2110_15389.quadratic_congruence_iff_four_mul` and `Papers.arxiv_2110_15389.exists_quadratic_congruence_iff` state `(ha : a ≠ 0)` and the lifting condition `∃ x : ℤ, 2 * a * x + b ≡ y [ZMOD (4 * a * m)]` explicitly, while `Papers.arxiv_2110_15389.exists_monic_quadratic_congruence_iff` records the monic case $a = 1$ (where $y^2 \equiv b^2 - 4c \pmod{4m}$ automatically implies $y \equiv b \pmod 2$).

## Source & Attribution

- **Title**: *Ley de Reciprocidad Cuadrática y aplicaciones*
- **Author**: Mario Pérez Maletzki
- **arXiv Identifier & Version**: `arXiv:2110.15389v1` (<https://arxiv.org/abs/2110.15389>)
- **Original Copyright**: Copyright (c) 2021 the author(s).
- **Source License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`, <https://creativecommons.org/licenses/by/4.0/>; legal code at <https://creativecommons.org/licenses/by/4.0/legalcode>), provided without warranties as set forth in the license.
- **Adaptation & Non-Endorsement Notice**: This Lean 4 formalization is an AI-generated adaptation translating the mathematical definitions, theorem statements, proofs, and worked examples of `arXiv:2110.15389v1` into Lean 4. No endorsement by the original author is implied.
