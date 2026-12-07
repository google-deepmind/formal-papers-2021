# A Proof of Merca's Conjectures on Sums of Odd Divisor Functions (`arXiv:2107.07637`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Kaya Lakein and Anne Larsen, *A Proof of Merca's Conjectures on Sums of Odd Divisor Functions* (`arXiv:2107.07637`).

## Formalization Notes

Source checked: `main.tex` (`arXiv:2107.07637`, Kaya Lakein and Anne Larsen, *A Proof of Merca's Conjectures on Sums of Odd Divisor Functions*).

### 1. Modulus $m = 1$ in Parts (ii) and (iii)

- **Source location**: `main.tex` (`arXiv:2107.07637`), line 143 (standing assumption $m \in \mathbb{Z}^+$), Conjecture (ii)–(iii) (lines 167–168), and Proof lines 182 and 188.
- **Note**: Line 143 specifies that $m$ ranges over positive integers ($m \in \mathbb{Z}^+$), and Conjecture (ii)–(iii) state that congruences `\eqref{eq: conj2}` and `\eqref{eq: conj3}` hold for all $n \in \mathbb{Z}^+$ if and only if $m \in \{2, 3, 6\}$ and $m \in \{2, 4\}$, respectively. In the proof, lines 182 and 188 deduce from $6 \equiv 0 \pmod{m}$ and $4 \equiv 0 \pmod{m}$ that $m \in \{2, 3, 6\}$ and $m \in \{2, 4\}$. However, $m = 1 \in \mathbb{Z}^+$ also divides both $6$ and $4$, and every congruence modulo $1$ holds trivially (while the bilateral sums converge by finite support).
- **Lean counterexamples**:
  - `Papers.arxiv_2107_07637.holdsCongruenceTwo_one : HoldsCongruenceTwo 1`
  - `Papers.arxiv_2107_07637.holdsCongruenceThree_one : HoldsCongruenceThree 1`
  - `Papers.arxiv_2107_07637.not_unrestricted_merca_conjecture_two`
  - `Papers.arxiv_2107_07637.not_unrestricted_merca_conjecture_three`
- **Formalized repairs**:
  - **Restricted to $m \ge 2$**: `Papers.arxiv_2107_07637.merca_conjecture_two` ($m \ge 2 \implies m \in \{2, 3, 6\}$), `Papers.arxiv_2107_07637.merca_conjecture_three` ($m \ge 2 \implies m \in \{2, 4\}$), and `Papers.arxiv_2107_07637.merca_conjectures`.
  - **Full positive-integer domain $m \ge 1$**: `Papers.arxiv_2107_07637.merca_conjecture_two_pos` ($m \in \{1, 2, 3, 6\}$), `Papers.arxiv_2107_07637.merca_conjecture_three_pos` ($m \in \{1, 2, 4\}$), and `Papers.arxiv_2107_07637.merca_conjectures_pos`.

## Source & Attribution

- **Title**: *A Proof of Merca's Conjectures on Sums of Odd Divisor Functions*
- **Author(s)**: Kaya Lakein, Anne Larsen
- **Copyright**: Copyright © 2021 Kaya Lakein, Anne Larsen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.07637 (`arXiv:2107.07637v2`); arXiv math.NT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

- **Scope**: Every definition, congruence family, proof step, and theorem in `main.tex` (`arXiv:2107.07637`) is formalized inside `namespace Papers.arxiv_2107_07637`, built on canonical shared polygonal-number and $q$-series carriers (`Nat.genPolygonal`, `ArithmeticFunction.sigma`, `PowerSeries.pentagonalSeries`, `PowerSeries.signedPentagonalSeries`, `PowerSeries.ramanujanPhi`, `PowerSeries.ramanujanPsi`, `PowerSeries.lambertSeries`, and `PowerSeries.jacobi_triple_product`).
- **Sufficiency proofs included**: In addition to Lakein and Larsen's necessity arguments, the sufficiency cases cited from Mircea Merca (2021) ($m \in \{5, 6\}$ in Congruence (2), $m \in \{2, 3, 6\}$ in Congruence (3), and $m \in \{2, 4\}$ in Congruence (4)) are proved unconditionally from formal $q$-series identities.
- **Boundary note on $m = 1$**: For $m = 1 \in \mathbb{Z}^+$, congruences modulo $1$ in parts (ii) and (iii) hold trivially; see `## Formalization Notes`. Both the intended $m \ge 2$ theorem (`merca_conjectures`) and the exact $m \ge 1$ classification (`merca_conjectures_pos`) are proved.

## Module Map

- [Papers/arxiv_2107_07637.lean](Papers/arxiv_2107_07637/): Top-level entry module re-exporting all submodules.
- [Defs.lean](Papers/arxiv_2107_07637/Defs.lean): Sum-of-odd-divisors function `sigOdd`, parity characterization `odd_sigOdd_iff` and bridge `sigOdd_natCast_modEq_two_sigma` to `ArithmeticFunction.sigma`, injectivity of $P_5$, the congruence predicates `HoldsCongruenceOne`/`Two`/`Three`, finite-support truncation for $m \ge 3$, and divergence exclusion for $m \in \{1, 2\}$ in Congruence (2).
- [QSeriesCongruences.lean](Papers/arxiv_2107_07637/QSeriesCongruences.lean): Odd product $(q; q^2)_\infty$, logarithmic derivative identity $(q; q^2)_\infty S_{\mathrm{odd}}(q) = -q \frac{d}{dq}(q; q^2)_\infty$, and unconditional proofs of `holdsCongruenceOne_five`, `holdsCongruenceOne_six`, `holdsCongruenceTwo_six`/`_three`/`_two`, and `holdsCongruenceThree_four`/`_two`.
- [Necessity.lean](Papers/arxiv_2107_07637/Necessity.lean): Necessity proofs via $n = 3$ for Congruences (3) and (4), mod-2 power-series identity and representation-set parity $\sum_k \sigma_{\mathrm{odd}}(n - P_m(k)) \equiv a_m(n) + b_m(n) \pmod{2}$ for Congruence (2) ($m = 0$, $m = 3$, $m = 4$, and $m \ge 7$), and the $m = 1$ witnesses `holdsCongruenceTwo_one` and `holdsCongruenceThree_one`.
- [MainTheorem.lean](Papers/arxiv_2107_07637/MainTheorem.lean): Full characterizations (`merca_conjectures`, `merca_conjectures_pos`, `merca_conjecture_one`, `merca_conjecture_two`, `merca_conjecture_three`) and disproofs of the unrestricted $m > 0$ readings of parts (ii)–(iii).
