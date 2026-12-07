# Some Remarks on Sum of Euler's Totient Function (`arXiv:2101.02040v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Es-said En-naoui, *"Some remarks on sum of Euler's totient function"* (`arXiv:2101.02040v1`, `arxiv_five.tex`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Some remarks on sum of Euler's totient function*
- **Author(s)**: Es-said En-naoui
- **Copyright**: Copyright © 2020 Es-said En-naoui (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.02040 (`arXiv:2101.02040v1`); arXiv math.GM (2021; submitted 2020-12-28)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the accompanying [Formalization Notes](#formalization-notes) section are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Overview

All formalizable statements from the compiled source (`arxiv_five.tex`, `arXiv:2101.02040v1`) are formalized under standard Lean axioms under `namespace Papers.arxiv_2101_02040`, reusing `Nat.totient`, `Int.floor`, `Nat.floor`, `Real.logb`, and `Nat.log` together with `Nat.totientPartialSum` ($\Psi(n) = \sum_{k=1}^n \varphi(k)$) and `Nat.totientMulPartialSum`:

- **Section 1 (Euler's totient function and prime-multiple identities)**: characterizes $\varphi(n)$ on positive integers via coprime residue counts in $[1, n]$ (`totient_eq_card_Icc_coprime`) and proves the prime-multiple identity $\varphi(pm) = (p - 1)\varphi(m)$ when $\gcd(p, m) = 1$ and $\varphi(pm) = p\varphi(m)$ when $\gcd(p, m) \neq 1$ (`totient_prime_mul`).
- **Section 2 (Floor preliminaries and prime-multiple totient partial sums)**: establishes the integer-floor Galois equivalence $m \le x \iff m \le \lfloor x \rfloor$ (`int_le_iff_le_floor`), nested floor division $\lfloor \lfloor x \rfloor / m \rfloor = \lfloor x / m \rfloor$ (`floor_floor_div_natCast`), and $k$-fold iterated floor division $f^{[k]}(n) = \lfloor n / p^k \rfloor$ (`iterate_floorDivPrime`). Defines the coprime partial sum $\Upsilon(n, p)$ (`totientCoprimePartialSum`) and prime-multiple partial sum $\Delta(n, p)$ (`totientDvdPartialSum`), proves the partition $\Psi(n) = \Upsilon(n, p) + \Delta(n, p)$ (`totientPartialSum_eq_coprime_add_dvd`), the one-step recursion $\Delta(n, p) = (p - 1)\Psi(\lfloor n / p \rfloor) + \Delta(\lfloor n / p \rfloor, p)$ (`totientDvdPartialSum_rec`), and the closed-form formula $\Delta(n, p) = (p - 1)\sum_{\alpha=1}^{\lfloor \log_p(n) \rfloor} \Psi(\lfloor n / p^\alpha \rfloor)$ (`totientDvdPartialSum_eq_sum_floor_logb`, `totientDvdPartialSum_eq_sum_natLog`).
- **Remark 6 (following Theorem 5)**: formalizes the exact relation $\Delta(pn, p) = (p - 1)\Psi(n) + \Delta(n, p)$ (`totientDvdPartialSum_prime_mul`) and divided identity $\frac{\Delta(pn, p)}{p - 1} = \Psi(n) + \frac{\Delta(n, p)}{p - 1}$ (`cast_totientDvdPartialSum_prime_mul_div_rat`, `cast_totientDvdPartialSum_prime_mul_div_real`), together with the $p = 2$ specialization $\Delta(2n, 2) = \Psi(n) + \Delta(n, 2)$ (`totientDvdPartialSum_two_mul`), explicit counterexamples at $p = 3, n = 3$, and universal disproofs (`not_forall_totientDvdPartialSum_prime_mul_div_eq_rat`, `not_forall_totientDvdPartialSum_prime_mul_div_eq_real`) where the unscaled source display omits the $1 / (p - 1)$ factor on $\Delta(n, p)$ (see [Formalization Notes](#formalization-notes)).

## Source-to-Lean Correspondence

| Source item (`arxiv_five.tex`, `arXiv:2101.02040v1`) | Lean declaration (`Papers.arxiv_2101_02040`) | Module |
| :--- | :--- | :--- |
| Section 1, unnumbered display for $\varphi(n)$ on $\mathbb{N}^*$ | `totient_eq_card_Icc_coprime` | [Preliminaries.lean](Papers/arxiv_2101_02040/Preliminaries.lean) |
| Section 1, Proposition 1 | `totient_prime_mul`, `totient_prime_mul_of_coprime`, `totient_prime_mul_of_not_coprime`, `totient_prime_mul_all` | [Preliminaries.lean](Papers/arxiv_2101_02040/Preliminaries.lean) |
| Section 2, Corollary 2 | `int_le_iff_le_floor` | [Preliminaries.lean](Papers/arxiv_2101_02040/Preliminaries.lean) |
| Section 2, Proposition 3 | `floor_floor_div_natCast`, `natFloor_natFloor_div_natCast` | [Preliminaries.lean](Papers/arxiv_2101_02040/Preliminaries.lean) |
| Section 2, Proposition 4 (Equation `(1)`) | `floorDivPrime`, `iterate_floorDivPrime`, `iterate_floorDivPrime_eq_div`, `cast_iterate_floorDivPrime` | [Preliminaries.lean](Papers/arxiv_2101_02040/Preliminaries.lean) |
| Section 2, $\Upsilon(n, p)$ and $\Delta(n, p)$ | `totientCoprimePartialSum`, `totientDvdPartialSum` | [TotientPrimeSum.lean](Papers/arxiv_2101_02040/TotientPrimeSum.lean) |
| Section 2, Equation `(2)` | `totientPartialSum_eq_coprime_add_dvd`, `totientPartialSum_eq_coprime_add_dvd_all` | [TotientPrimeSum.lean](Papers/arxiv_2101_02040/TotientPrimeSum.lean) |
| Section 2, Equation `(4)` | `totientDvdPartialSum_rec`, `totientDvdPartialSum_rec_floor` | [TotientPrimeSum.lean](Papers/arxiv_2101_02040/TotientPrimeSum.lean) |
| Section 2, Theorem 5 (Equation `(3)`) | `totientDvdPartialSum_eq_sum_floor_logb`, `totientDvdPartialSum_eq_sum_natLog`, `totientDvdPartialSum_eq_sum_add_rem` | [TotientPrimeSum.lean](Papers/arxiv_2101_02040/TotientPrimeSum.lean) |
| Section 2, Remark 6 (repaired & $p=2$ case) | `totientDvdPartialSum_prime_mul`, `cast_totientDvdPartialSum_prime_mul_div_rat`, `cast_totientDvdPartialSum_prime_mul_div_real`, `totientDvdPartialSum_two_mul`, `totientDvdPartialSum_prime_mul_div_eq_iff` | [TotientPrimeSum.lean](Papers/arxiv_2101_02040/TotientPrimeSum.lean) |
| Section 2, Remark 6 counterexamples & disproofs ($p=3, n=3$) | `totientDvdPartialSum_prime_mul_div_ne_of_gt_two`, `not_totientDvdPartialSum_prime_mul_div_eq_rat`, `not_totientDvdPartialSum_prime_mul_div_eq_real`, `not_totientDvdPartialSum_prime_mul_div_eq_nat`, `not_forall_totientDvdPartialSum_prime_mul_div_eq_rat`, `not_forall_totientDvdPartialSum_prime_mul_div_eq_real` | [TotientPrimeSum.lean](Papers/arxiv_2101_02040/TotientPrimeSum.lean) |

## Formalization Notes

This section records verified statement discrepancies between the compiled source preprint `arxiv_five.tex` (`arXiv:2101.02040v1`, Es-said En-naoui, *"Some remarks on sum of Euler's totient function"*) and the Lean 4 formalization.

### 1. Missing Factor `1 / (p - 1)` in Remark 6 Following Theorem 5

- **Source location**: `arxiv_five.tex` (`arXiv:2101.02040v1`), Section 2, Remark 6 immediately following Theorem 5, lines 213–219.
- **Statement discrepancy**: Remark 6 states that for every prime number $p$,
  $$\frac{\Delta(pn, p)}{p - 1} = \Psi(n) + \Delta(n, p),$$
  and deduces for $p = 2$ that $\Delta(2n, 2) = \Psi(n) + \Delta(n, 2)$. By Equation `(4)` evaluated at $pn$ (using $\lfloor pn / p \rfloor = n$), the exact integer identity is
  $$\Delta(pn, p) = (p - 1)\Psi(n) + \Delta(n, p).$$
  Dividing both sides by $p - 1 \neq 0$ yields
  $$\frac{\Delta(pn, p)}{p - 1} = \Psi(n) + \frac{\Delta(n, p)}{p - 1}.$$
  The first displayed equation in the remark omits the denominator $p - 1$ on the second term $\Delta(n, p)$. Over $\mathbb{Q}$, the unscaled equality holds if and only if $p = 2$ or $n < p$ (`totientDvdPartialSum_prime_mul_div_eq_iff`). Consequently, the $p = 2$ specialization $\Delta(2n, 2) = \Psi(n) + \Delta(n, 2)$ in the second display of the remark holds unconditionally (since $p - 1 = 1$), while the general display fails for every prime $p > 2$ and every integer $n \ge p$ (`totientDvdPartialSum_prime_mul_div_ne_of_gt_two`).
- **Counterexample (`p = 3`, `n = 3`)**: Taking the prime $p = 3$ and the positive integer $n = 3$ (satisfying all standing assumptions of Section 2, including $n \ge 2$), we have
  - $\Delta(3 \cdot 3, 3) = \varphi(3) + \varphi(6) + \varphi(9) = 2 + 2 + 6 = 10$, so $\frac{\Delta(9, 3)}{3 - 1} = \frac{10}{2} = 5$;
  - $\Psi(3) + \Delta(3, 3) = (\varphi(1) + \varphi(2) + \varphi(3)) + \varphi(3) = (1 + 1 + 2) + 2 = 6$;
  - $5 \neq 6$ (and even with truncated natural-number division, $10 / 2 = 5 \neq 6$).

  Formalized counterexamples and disproofs in [TotientPrimeSum.lean](Papers/arxiv_2101_02040/TotientPrimeSum.lean):
  - `Papers.arxiv_2101_02040.not_totientDvdPartialSum_prime_mul_div_eq_rat` (over $\mathbb{Q}$),
  - `Papers.arxiv_2101_02040.not_totientDvdPartialSum_prime_mul_div_eq_real` (over $\mathbb{R}$),
  - `Papers.arxiv_2101_02040.not_totientDvdPartialSum_prime_mul_div_eq_nat` (over $\mathbb{N}$),
  - `Papers.arxiv_2101_02040.totientDvdPartialSum_prime_mul_div_ne_of_gt_two` (all primes $p > 2$ and $n \ge p$),
  - `Papers.arxiv_2101_02040.not_forall_totientDvdPartialSum_prime_mul_div_eq_rat` and `Papers.arxiv_2101_02040.not_forall_totientDvdPartialSum_prime_mul_div_eq_real` (universal disproofs under `p.Prime` and `2 ≤ n`).
- **Repaired statements formalized in Lean**:
  - `Papers.arxiv_2101_02040.totientDvdPartialSum_prime_mul`: $\Delta(pn, p) = (p - 1)\Psi(n) + \Delta(n, p)$,
  - `Papers.arxiv_2101_02040.cast_totientDvdPartialSum_prime_mul_div_rat` & `cast_totientDvdPartialSum_prime_mul_div_real`: $\frac{\Delta(pn, p)}{p - 1} = \Psi(n) + \frac{\Delta(n, p)}{p - 1}$,
  - `Papers.arxiv_2101_02040.totientDvdPartialSum_two_mul`: $\Delta(2n, 2) = \Psi(n) + \Delta(n, 2)$,
  - `Papers.arxiv_2101_02040.totientDvdPartialSum_prime_mul_div_eq_iff`: exact equivalence characterizing when the unscaled equality holds.
