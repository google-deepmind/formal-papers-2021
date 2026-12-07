# Solving Quadratic and Cubic Diophantine Equations using $2$-adic Valuation Trees

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2105.03352v1`, exported via `Papers.arxiv_2105_03352`
(`Papers/arxiv_2105_03352.lean`).

## Formalization Notes

This document records minor statement discrepancies identified while formalizing the compiled TeX
source `main.tex` of `arXiv:2105.03352v1` (Maila Brucal-Hallare,
Eva G. Goedhart, Ryan Max Riley, Vaishavi Sharma, and Bianca Thompson, *"Solving Quadratic and
Cubic Diophantine Equations using 2-adic Valuation Trees"*). For each item, we provide both a
compiling counterexample satisfying all standing assumptions of the paper and the sharp repaired
statement proved in Lean 4.

### 1. Theorem 1.2(a)(i) (``, `main.tex` line 168, `arXiv:2105.03352v1`)

- **Compiled statement**: For $D = 2(2j + 1)$ ($j \in \mathbb{Z}_{\ge 0}$) in the equation
  $x^3 + D = 2^c y$ with $y$ odd, item (a)(i) states that `"c = 0 or 1 and x is even or odd,
  respectively."`
- **Clarification**: The parity correspondence between $c \in \{0, 1\}$ and $x$ is transposed
  relative to Proposition 4.2(1) (`main.tex` lines 475–484) and Appendix Table 3 (`main.tex`
  line 997). When $x$ is odd, $x^3 + 2(2j + 1)$ is odd so $\nu_2(x^3 + D) = 0$ ($c = 0$); when $x$
  is even, $x^3 + 2(2j + 1) = 2(4n^3 + 2j + 1)$ has exact $2$-adic valuation $c = 1$. For instance,
  at $j = 0$ ($D = 2 \in \mathbb{Z}^+$), the positive odd-$y$ solutions $(x, y, c) = (1, 3, 0)$ and
  $(2, 5, 1)$ have $x = 1$ odd at $c = 0$ and $x = 2$ even at $c = 1$, and no integer solution with
  $y$ odd exists when $(c = 0, 2 \mid x)$ or $(c = 1, 2 \nmid x)$.
- **Lean declarations** (`Papers/arxiv_2105_03352/CubicMain.lean`):
  - Counterexample: `Papers.arxiv_2105_03352.cubicMain_part_a_i_swapped_parity_counterexample`
  - Repaired characterization: `Papers.arxiv_2105_03352.cubicMain_part_a_i_iff`

### 2. Theorem 1.2(a)(iii) (``, `main.tex` line 170) and Proposition 4.2(3) (``, `main.tex` lines 472, 496, `arXiv:2105.03352v1`)

- **Compiled statements**:
  1. Theorem 1.2(a)(iii) states that for $D = 2^{3k + i}$ with $i \in \{1, 2\}$ and
     $k \in \mathbb{Z}^+$, solutions have the form $x \equiv 2^\ell \pmod{2^{\ell + 1}}$ with
     $c = 3\ell$ for $\ell < k + i$, and $x \equiv 0 \pmod{2^{k + i}}$ with $c = 3k + i$ when
     $\ell = k + i$.
  2. Both Theorem 1.2(a) (`main.tex` lines 166–171) and Proposition 4.2 (`main.tex` lines 472–509,
     together with line 679) partition positive integers $D \notin \{2^{3k}(2j + 1) : k, j \ge 0\}$
     into (i) $D = 2(2j + 1)$, (ii) $D = 2^2(2j + 1)$, and (iii) $D = 2^{3k + i}$ ($k \ge 1$,
     $i \in \{1, 2\}$).
- **Clarification**:
  1. When $i = 2$, the threshold in Theorem 1.2(a)(iii) should be $k + 1$ rather than $k + i$
     (matching Proposition 4.2(3), `main.tex` lines 503–505, where the final branches are
     $x \equiv 2^k \pmod{2^{k + 1}}$ with $c = 3k$ and $x \equiv 0 \pmod{2^{k + 1}}$ with
     $c = 3k + i$). For $k = 1$, $i = 2$ ($D = 32$) and $\ell = 2 < k + i = 3$, taking $x = 4 > 0$
     gives $4 \equiv 2^2 \pmod{2^3}$ and $4^3 + 32 = 96 = 2^5 \cdot 3$, so $c = 5$ rather than
     $3\ell = 6$ (and $x^3 + 32 = 2^6 y$ has no integer solutions with $y$ odd, as shown in
     Figure 6 and Table 3 line 1010).
  2. For $k \ge 1$, positive integers $D \notin \{2^{3k}(2j + 1) : k, j \ge 0\}$ have the general
     form $D = 2^{3k + i}(2j + 1)$ with $i \in \{1, 2\}$ and $j \in \mathbb{Z}_{\ge 0}$; for
     example, $D = 48 = 2^{3 \cdot 1 + 1}(2 \cdot 1 + 1)$ is not covered when $j = 0$ is forced in
     case (iii). Because $2j + 1$ is odd, the exact $2$-adic valuation formula of Proposition 4.2(3)
     and the repaired solution characterization of Theorem 1.2(a)(iii) hold unchanged for all
     $D = 2^{3k + i}(2j + 1)$ ($k \ge 1$, $i \in \{1, 2\}$, $j \ge 0$), from which finiteness of
     the valuation tree and of solvable exponents $c$ follows for all
     $D \neq 2^{3k}(2j + 1)$.
- **Lean declarations** (`Papers/arxiv_2105_03352/CubicMain.lean`):
  - Threshold counterexample ($D = 32$): `Papers.arxiv_2105_03352.cubicMain_part_a_iii_bound_counterexample`
  - Odd-cofactor witness ($D = 48$): `Papers.arxiv_2105_03352.cubicFiniteCases_missing_odd_factor_witness`
  - Repaired general & pure-power characterizations:
    `Papers.arxiv_2105_03352.padicValInt_cube_add_two_pow_three_mul_add_mul_odd`,
    `Papers.arxiv_2105_03352.padicValInt_cube_add_two_pow_three_mul_add`,
    `Papers.arxiv_2105_03352.finite_cubicValuationTree_of_not_isInfiniteCubicParam`,
    `Papers.arxiv_2105_03352.cubicMain_part_a_finite`,
    `Papers.arxiv_2105_03352.cubicMain_part_a_iii_iff`,
    `Papers.arxiv_2105_03352.cubicMain_part_a_iii_pow_iff`

### 3. Section 2 Theorem (`main.tex` lines 397–409) and Table 1 Caption (``, `main.tex` line 946, `arXiv:2105.03352v1`)

- **Compiled statement**: Following Corollary 2.2 (``), the unlabelled theorem
  at lines 397–409 states that $x^2 + 7 = 2^c y$ with $y$ odd has solutions for all $c \ge 3$ and
  $c = 0$, and that from a solution $(x_{c - 1}, y_{c - 1}, c - 1)$ with $y_{c - 1}$ odd one obtains
  a solution at $c$ via $x_c = 2^{c - 2} - x_{c - 1}$ and $y_c = (x_c^2 + 7) / 2^c$ (with Table 1's
  caption describing the listed pairs as solutions with $y$ odd).
- **Clarification**: For every $c \ge 4$, when $x_{c - 1}^2 + 7 = 2^{c - 1} y_{c - 1}$ with
  $y_{c - 1}$ odd, setting $x_c = 2^{c - 2} - x_{c - 1}$ always makes $x_c^2 + 7$ divisible by
  $2^c$, so $y_c = (x_c^2 + 7) / 2^c$ is a positive integer satisfying $x_c^2 + 7 = 2^c y_c$.
  However, $y_c$ itself need not be odd: starting from $(x_5, y_5, 5) = (5, 1, 5)$ ($y_5 = 1$ odd),
  $x_6 = 2^4 - 5 = 11$ yields $y_6 = (11^2 + 7) / 2^6 = 2$, which is even (as listed in Table 1,
  where Corollary 2.2's even-$y$ branch $x_7 = x_6 = 11$ is then used at the next step). Between the
  two lifted residues $2^{c - 2} - x_{c - 1}$ and $2^{c - 2} + x_{c - 1}$, at least one always
  produces an odd quotient $y$ (at $c = 6$, $x'_6 = 2^4 + 5 = 21$ gives $y'_6 = 7$).
- **Lean declarations** (`Papers/arxiv_2105_03352/QuadSeven.lean`):
  - Solvability for $c = 0$ and $c \ge 3$: `Papers.arxiv_2105_03352.exists_isQuadTwoPowSol_seven_iff`,
    `Papers.arxiv_2105_03352.exists_pos_isQuadTwoPowSol_seven_iff`
  - Single-step integer quotient property: `Papers.arxiv_2105_03352.quadSeven_odd_step_spec`
  - Even-$y_6$ witness at $c = 6$: `Papers.arxiv_2105_03352.quadSeven_odd_step_even_counterexample_six`
  - Odd-$y$-preserving repair: `Papers.arxiv_2105_03352.quadSeven_odd_step_repaired_isQuadTwoPowSol`

### 4. Section 5 First and Second Theorems (`main.tex` lines 688 and 734, `arXiv:2105.03352v1`)

- **Compiled statements**:
  - First theorem of Section 5 (`main.tex` line 688, $x^2 + 1 = 2^c y$): `"If c = 1, y is even
    whenever x is odd."`
  - Second theorem of Section 5 (`main.tex` line 734, $x^2 + 3 = 2^c y$): `"If c = 2, y is even
    whenever x is odd."`
- **Clarification**: In both cases $y$ is always odd rather than even whenever $x = 2k + 1$ is odd
  (matching the solution formulas in line 690 and line 776 of the paper):
  - For $x^2 + 1 = 2^1 y$ with $x = 2k + 1$, $y = 2k^2 + 2k + 1$ is odd (e.g. $x = 1 \implies
    y = 1$).
  - For $x^2 + 3 = 2^2 y$ with $x = 2k + 1$, $y = k(k + 1) + 1$ is odd (e.g. $x = 1 \implies
    y = 1$, $x = 3 \implies y = 3$).
- **Lean declarations** (`Papers/arxiv_2105_03352/Examples.lean`):
  - Counterexamples: `Papers.arxiv_2105_03352.sq_add_one_c_one_odd_not_even_counterexample`,
    `Papers.arxiv_2105_03352.sq_add_three_c_two_odd_not_even_counterexample`
  - Repaired parity & full classifications: `Papers.arxiv_2105_03352.odd_of_sq_add_one_c_one_odd`,
    `Papers.arxiv_2105_03352.isQuadTwoPowSol_one_iff`, `Papers.arxiv_2105_03352.odd_of_sq_add_three_c_two_odd`,
    `Papers.arxiv_2105_03352.isQuadTwoPowSol_three_iff`

## Source & Attribution

- **Title**: Solving Quadratic and Cubic Diophantine Equations using 2-adic Valuation Trees
- **Authors**: Maila Brucal-Hallare, Eva G. Goedhart, Ryan Max Riley, Vaishavi Sharma, and
  Bianca Thompson
- **Copyright**: Copyright © 2021 Maila Brucal-Hallare, Eva G. Goedhart, Ryan Max Riley,
  Vaishavi Sharma, and Bianca Thompson (retained under CC BY 4.0)
- **Source**: <https://arxiv.org/abs/2105.03352> (formalized version: `arXiv:2105.03352v1`,
  submitted 2021-05-07)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`,
  <https://creativecommons.org/licenses/by/4.0/>; full legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: The original work is provided "as-is" without warranties of any
  kind, as set forth in Section 5 (Disclaimer of Warranties and Limitation of Liability) of
  CC BY 4.0 (<https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_2105_03352/`,
  `Papers/arxiv_2105_03352.lean`, and the accompanying documentation `README.md`
  constitute an AI-generated formalization adapted from `arXiv:2105.03352v1` by translating the
  paper's mathematical definitions, propositions, corollaries, theorems, and examples into formal
  Lean 4 statements and machine-checked proofs (together with minor statement clarifications noted
  in `## Formalization Notes`). No endorsement by or affiliation with the original authors or copyright holders
  is implied.

## Scope & Verification

All definitions, propositions, corollaries, theorems, worked examples, and appendix table entries
in `arXiv:2105.03352v1` are formalized unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero custom axioms, megatheorems, or conditional
conjecture hypotheses. Cited results from the $p$-adic valuation-tree literature — including the
Medina–Moll–Rowland $p$-adic root criterion for infinite polynomial valuation trees and the dyadic
quadratic valuation-tree classification of Almodovar et al. and Boultinghouse–Long–Kozhushkina–Trulen —
are proved from first principles under standard Lean axioms.

Four minor statement discrepancies in `arXiv:2105.03352v1` (transposed parity wording in
Theorem 1.2(a)(i), the $k + 1$ threshold and $(2j + 1)$ odd cofactor in Theorem 1.2(a)(iii) and
Proposition 4.2(3), even-$y_c$ steps along the single-branch recursion for $x^2 + 7 = 2^c y$, and
odd-vs-even wording for $y$ in the first two Section 5 examples) are documented with compiling
counterexamples and sharp amended theorems in [Formalization Notes](#formalization-notes).

## Module Overview

| Source section (`arXiv:2105.03352v1`) | Module | Contents |
|:--- |:--- |:--- |
| General $p$-adic polynomial valuation trees | `PaperLib.NumberTheory.Padics.PolynomialValuationTree` | Rooted integer congruence-class valuation trees, levelwise finiteness, and the Medina–Moll–Rowland $\mathbb{Z}_p$ root criterion |
| Section 1 (``, ``, ``) | `Papers/arxiv_2105_03352/Defs.lean` | Quadratic and cubic $2^c y$ Diophantine predicates (`c : ℕ` and `c : ℤ`), $2$-adic valuation bridges, positive-solution lifting, exhaustive parameter decompositions, and the $(x_c, y_c)$ recursion for $x^2 + 7$ |
| Section 2 (``, ``, ``) & Appendix Table 1 (``) | `Papers/arxiv_2105_03352/QuadSeven.lean` | Levels 1–3, all-level non-terminating branch residues $\{x_c, 2^\ell - x_c\}$, and all four level-$\ell$ branch residues of $x^2 + 7$, least-residue characterization, two-branch and odd-step recursions, exact solvability for $c = 0$ and $c \ge 3$, and all 24 rows of Table 1 |
| Section 1 (``), Section 3 (``), & Appendix Table 2 (``) | `Papers/arxiv_2105_03352/QuadraticMain.lean` | Complete $2$-adic valuation-tree classification for $x^2 + D$ ($D > 0$), exact solvable exponent sets for $D = 2^{2k}(8j + 7)$, Theorem 1.1(a)–(b), and all 28 sample rows of Table 2 |
| Section 1 (``), Section 4 (``, ``, ``), & Appendix Table 3 (``) | `Papers/arxiv_2105_03352/CubicMain.lean` | Dyadic Hensel lifting and infinite valuation trees for $x^3 + 2^{3k}(2j + 1)$, exact finite valuation formulas and tree finiteness for $D \neq 2^{3k}(2j + 1)$, Theorem 1.2(a)–(b), and all 20 sample rows of Table 3 |
| Section 5 (``, ``) | `Papers/arxiv_2105_03352/Examples.lean` | Complete solution classifications and valuation trees for $x^2 + 1 = 2^c y$, $x^2 + 3 = 2^c y$, $x^2 + 4 = 2^c y$, and $x^3 + 1 = 2^c y$ |
| Paper umbrella | `Papers/arxiv_2105_03352.lean` | Public re-export of all paper modules |
