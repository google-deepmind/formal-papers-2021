# Development of Sieve of Eratosthenes and Sieve of Sundaram's Proof

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ahmed Diab, *Development of sieve of Eratosthenes and sieve of Sundaram's
proof* (`arXiv:2102.06653`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Formalization Notes

Formalization notes for Ahmed Diab, *Development of sieve of Eratosthenes and sieve of Sundaram's
proof* (`arXiv:2102.06653`, `Development_of_sieve_of_Eratosthenes_and_sieve_of_Sundaram_s_proof.tex`).

### 1. Outer-Loop Cutoff Constant in Eq. (3.6) (`DSOS`)

- **Source location**: Section 3 (`Proof and development of sieve of Sundaram (DSOS)`), Eq. (3.6),
  line 251:
  $$k' = \left\lfloor \frac{\sqrt{2q' + 1}}{2} - 1 \right\rfloor.$$
- **Note**: Eq. (2.5) in Section 2 gives the outer-loop cutoff
  $k = \lfloor \sqrt{2q + 1}/2 - 1/2 \rfloor$, and the author's C++ listing for `DSOS` (line 278)
  likewise uses `- 0.5`. Replacing `- 1/2` by `- 1` in Eq. (3.6) underestimates the cutoff by `1`
  whenever $N = p^2$ is the square of an odd prime $p = 2r + 1$ (where
  $q' = \lfloor (N - 1)/2 \rfloor = 2(r^2 + r)$ and $\sqrt{2q' + 1}/2 - 1 = r - 1/2$, whose floor
  is $r - 1 < r$). Consequently, the multiples of $p$ are never eliminated and $p^2$ remains
  unmarked.
- **Lean counterexamples & repair** (`Papers/arxiv_2102_06653/SundaramSieve.lean`):
  - `erratum_dsosCutoffPaper_nine`: at $N = 9$ ($q' = 4$), `dsosCutoffPaperReal (d1Limit 9) = 0`,
    leaving $y = 4$ ($2y + 1 = 9$) unmarked.
  - `erratum_dsosCutoffPaper_twenty_five`: at $N = 25$ ($q' = 12$),
    `dsosCutoffPaperReal (d1Limit 25) = 1`, sieving only $i = 1$ ($2i + 1 = 3$) and leaving
    $y = 12$ ($2y + 1 = 25$) unmarked.
  - Using `d1Cutoff` (`- 1/2`, matching Eq. (2.5) and line 278 of the C++ code), both
    `dsosSetPrimes N` and `dsosPrimes N` equal `Nat.primesLE N` (`dsosSetPrimes_eq_primesLE`,
    `dsosPrimes_eq_primesLE`).

### 2. Upper Wheel-6 Index Limit in Eq. (4.2) (`D2SOE`)

- **Source location**: Section 4 (`Second development of SOE algorithm (D2SOE)`), Eq. (4.2)
  (line 313) and the `D2SOE` C++ listing (lines 397, 418, 428):
  $$n_{1m} = \left\lceil \frac{N - 2}{3} \right\rceil.$$
- **Note**: For every $N \in \mathbb{N}$, $\lceil (N - 2)/3 \rceil = \lfloor N/3 \rfloor$
  (`d2LimitPaper_eq_nat_div`), which does not equal the largest wheel-6 index $n_1$ satisfying
  $2\lfloor (3n_1 + 1)/2 \rfloor + 1 \le N$:
  - Iterating inclusively (`n₁ ≤ n_{1m}`) at $N = 6$ gives $n_{1m} = 2$, whose wheel-6 value is
    $2\lfloor (3 \cdot 2 + 1)/2 \rfloor + 1 = 7 > 6$.
  - Iterating strictly (`n₁ < n_{1m}`, as in lines 418 and 428 of the C++ listing) at $N = 11$
    gives $n_{1m} = 3$ and stops at $n_1 = 2$ (value $7$), omitting the prime $11$ (at $n_1 = 3$).
- **Lean counterexamples & repair** (`Papers/arxiv_2102_06653/SecondSieveFormulas.lean`,
  `Papers/arxiv_2102_06653/SecondSieve.lean`):
  - `erratum_d2LimitPaper_inclusive_six`: shows `d2LimitPaper 6 = 2` and `d2Val 2 = 7 > 6`.
  - `erratum_d2LimitPaper_strict_misses_eleven`: shows `11 ∈ Nat.primesLE 11` and
    `d2LimitPaper 11 = 3`, so a strict bound `n₁ < 3` skips index `3`.
  - Replacing `d2LimitPaper N` with `d2MaxIdx N = (2 * ((N - 1) / 2)) / 3` and an inclusive loop
    `1 ≤ n₁ ≤ d2MaxIdx N` characterizes `d2Val n₁ ≤ N` for all $N \ge 1$
    (`d2Val_le_iff_le_d2MaxIdx`) and yields `d2SetPrimes_eq_primesLE` and `d2soePrimes_eq_primesLE`.

### 3. Sequence-Classification Rule in Section 4 Item 4 (`D2SOE`)

- **Source location**: Section 4 (`Second development of SOE algorithm (D2SOE)`), Item 4 (line 360)
  and the subsequent sequence-switching sentence (line 365).
- **Note**: Item 4 states that adding `1` to the multiple's index $g$ and testing
  divisibility by `3` determines whether $g$ belongs to the second sequence $(3x - 1)$ or the
  first sequence $(3x + 1)$, and line 365 then branches on which sequence $g$ belongs to. In
  fact, divisibility of $p + 1$ by `3` tests whether the prime $p = \mathrm{d2Val}(b)$ satisfies
  $p \equiv 5 \pmod 6$ (odd $b$, `dvd_succ_d2Val_iff_odd`), as implemented in the C++ listing via
  `(p + 1) % 3 == 0` (line 411)—not whether $g + 1$ is divisible by `3`. Testing $3 \mid (g + 1)$
  misclassifies $g = \mathrm{d2Start}(b)$ and shifts into non-multiples of $p$.
- **Lean counterexamples & repair** (`Papers/arxiv_2102_06653/SecondSieveFormulas.lean`,
  `Papers/arxiv_2102_06653/SecondSieve.lean`):
  - `erratum_item4_mod3_counterexample_55`: for $p = 5, k = 1$, `d2Seq2 5 1 = 18` indexes $55$ in
    the second sequence, yet $\neg\, 3 \mid (18 + 1)$.
  - `erratum_item4_mod3_counterexample_121` and `erratum_item4_misclassified_eleven`: for $b = 3$
    ($p = 11$), `g = d2Start 3 = 40` indexes $121 = 11^2$ in the second sequence, yet
    $\neg\, 3 \mid (40 + 1)$; branching to `g + f₂ = 55` marks `d2Val 55 = 167`, which is prime.
  - `erratum_item4_mod3_counterexample_169` and `erratum_item4_misclassified_thirteen`: for $b = 4$
    ($p = 13$), `g = d2Start 4 = 56` indexes $169 = 13^2$ in the first sequence, yet
    $3 \mid (56 + 1)$; branching to `g + f₃ = 65` marks `d2Val 65 = 197`, which is prime.
  - Branching on the parity of $b$ (equivalently $3 \mid p + 1$, `dvd_succ_d2Val_iff_odd`) via
    `d2AltStart` / `d2CppAltStart` eliminates only composite multiples of $p$ and recovers all
    primes (`d2soePrimes_eq_primesLE`, `d2soeCppPrimes_eq_primesLE`).

### 4. Outer-Loop Ceiling Cutoff in Eq. (4.9) (`D2SOE`)

- **Source location**: Section 4 (`Second development of SOE algorithm (D2SOE)`), Eq. (4.9)
  (line 379) and the `D2SOE` C++ listing (line 402):
  $$h = \left\lceil \frac{\sqrt{2\lfloor (3e + 1)/2 \rfloor + 1} - 2}{3} \right\rceil.$$
- **Note**: Eq. (4.9)'s ceiling formula `d2CutoffReal e` evaluates to
  `d2CutoffPaper e = (Nat.sqrt (d2Val e - 1) + 1) / 3` (`d2CutoffPaper_eq_d2CutoffReal`). The
  sharp wheel-6 square-root bound satisfying $(2\lfloor(3n_1+1)/2\rfloor+1)^2 \le \mathrm{d2Val}(e)$
  is `d2MaxIdx (Nat.sqrt (d2Val e))`, whereas the tighter floor-quotient bound
  `d2Cutoff e = Nat.sqrt (d2Val e) / 3 = ⌊√(d2Val e) / 3⌋` bounds every such $n_1$ above
  (`le_d2Cutoff_of_sq_le`, `d2Val_d2Cutoff_le_sqrt_add_two`) while potentially exceeding
  `d2MaxIdx (Nat.sqrt (d2Val e))` by `1` (e.g., at $e = 3$, `d2Val 3 = 11` and `d2Cutoff 3 = 1`,
  yet $(2\lfloor(3\cdot 1+1)/2\rfloor+1)^2 = 25 > 11$). The cutoffs `d2Cutoff` and
  `d2CutoffPaper` satisfy `d2Cutoff e ≤ d2CutoffPaper e ≤ d2Cutoff e + 1`
  (`d2Cutoff_le_d2CutoffPaper`, `d2CutoffPaper_le_d2Cutoff_add_one`), differing by `1`
  precisely when `Nat.sqrt (d2Val e - 1) % 3 = 2` (equivalently, when `Nat.sqrt (d2Val e) % 3 = 2`
  and `d2Val e` is not a perfect square—starting at $e = 1$, where `d2Cutoff 1 = 0` and
  `d2CutoffPaper 1 = 1`, while agreeing at odd-index squares such as $e = 8$, `d2Val 8 = 25`,
  where `d2Cutoff 8 = d2CutoffPaper 8 = 1`, via `d2Cutoff_d2Start` and `d2CutoffPaper_d2Start`).
  In particular, at $N = 5$ (`d2CutoffPaper_d2MaxIdx_five`),
  `d2CutoffPaper (d2MaxIdx 5) = 1 > 0 = d1Cutoff (d1Limit 5)`, whereas
  `d2CutoffPaper (d2MaxIdx N) ≤ d1Cutoff (d1Limit N)` holds for all $N \ge 9$
  (`d2CutoffPaper_d2MaxIdx_le_d1Cutoff_d1Limit_of_nine_le`) and
  `d2Cutoff (d2MaxIdx N) ≤ d1Cutoff (d1Limit N)` holds for all $N \ge 1$
  (`d2Cutoff_d2MaxIdx_le_d1Cutoff_d1Limit`).
- **Lean formalization** (`Papers/arxiv_2102_06653/SecondSieveFormulas.lean`,
  `Papers/arxiv_2102_06653/SecondSieve.lean`):
  - `d2Eliminated`, `d2soeArray`, and `d2soeCppArray` directly use Eq. (4.9)'s `d2CutoffPaper`
    (`= d2CutoffReal`), and are proved identical to the tighter floor-quotient `d2Cutoff`
    (`⌊√(d2Val e) / 3⌋`) formulations
    (`d2Eliminated_cutoffReal_iff`, `d2Eliminated_cutoff_iff`, `d2soeArray_eq_tight_cutoff`,
    `d2soeCppArray_eq_tight_cutoff`), producing `Nat.primesLE N` for every $N \in \mathbb{N}$.

## Source & Attribution

- **Title**: *Development of sieve of Eratosthenes and sieve of Sundaram's proof*
- **Author(s)**: Ahmed Diab
- **Copyright**: Copyright © 2021 Ahmed Diab (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2102.06653 (`arXiv:2102.06653v2`); arXiv math.NT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

The preprint develops two prime-sieving algorithms derived from the classical Sieve of Eratosthenes
(`SOE`) by pre-eliminating multiples of `2` (`D1SOE`) and multiples of `2` and `3` (`D2SOE`),
uses `D1SOE` to prove the correctness of the Sieve of Sundaram (`SOS`), and derives an improved
prime-only / square-root-bounded variant (`DSOS`).

This formalization covers all mathematical formulas, set-theoretic sieves, and executable
boolean-array algorithms in Sections 1–4 of `arXiv:2102.06653` (excluding only the empirical C++
runtime benchmark table in Section 5, while formalizing the search-space and outer-loop cutoff
inequalities across `SOE`, `D1SOE`/`DSOS`, and `D2SOE`). Statement discrepancies in Eq. (3.6),
Eq. (4.2), and Section 4 Item 4 are documented with compiling counterexamples and amended definitions,
together with the relationship between Eq. (4.9)'s ceiling cutoff and the tighter floor-quotient
bound `⌊√(d2Val e) / 3⌋`, in `## Formalization Notes`.

## Module Map

| Module | Paper Section | Contents |
|:--- |:--- |:--- |
| [IndexMaps.lean](Papers/arxiv_2102_06653/IndexMaps.lean) | Section 1, Section 4 (Eq. 4.1) | Classical `SOE` rules (`N_f = R ^ 2`, `R_l = ⌊√N⌋`), set-theoretic and array-based `SOE` (`= Nat.primesLE N`), odd bijection `2n + 1`, and wheel-6 bijection `2⌊(3n₁ + 1)/2⌋ + 1` with inverse `⌈(p - 2)/3⌉`. |
| [FirstSieve.lean](Papers/arxiv_2102_06653/FirstSieve.lean) | Section 2 (Eqs. 2.1–2.5) | `D1SOE` limit `(N - 1) / 2`, first uncommon multiple `2(z ^ 2 + z)`, step `d = p`, outer-loop cutoff `⌊√(2q + 1)/2 - 1/2⌋`, and exactness of set-theoretic and array-based `D1SOE`. |
| [SundaramSieve.lean](Papers/arxiv_2102_06653/SundaramSieve.lean) | Section 3 (Eqs. 3.1–3.6) | Exact algebraic identity `i + j + 2ij = 2(i ^ 2 + i) + (j - i)(2i + 1)`, proof of the classical Sieve of Sundaram via `D1SOE`, counterexamples to Eq. (3.6) at `N = 9, 25`, and exactness of `DSOS`. |
| [SecondSieveFormulas.lean](Papers/arxiv_2102_06653/SecondSieveFormulas.lean) | Section 4 (Eqs. 4.2–4.9) | Wheel-6 limits (`d2LimitPaper` and repaired `d2MaxIdx`), first multiple `d2Start`, unconditional proof of `f₁ = 2p` for all `p : ℤ`, cross-sequence steps `f₂, f₃`, sequence transitions, cutoffs (`d2Cutoff` and `d2CutoffPaper`), and counterexamples to Eq. (4.2) and Item 4. |
| [SecondSieve.lean](Papers/arxiv_2102_06653/SecondSieve.lean) | Section 4, Section 5 | Set-theoretic and executable array-based `D2SOE` sieves (both forward `g + f₂` and C++ `g - f₃` variants, using `d2CutoffPaper` and proved identical to `d2Cutoff`) equal to `Nat.primesLE N`, plus search-space and cutoff inequalities. |

## Main Results

- `soeSetPrimes_eq_primesLE` and `soeArrayPrimes_eq_primesLE`: classical set-theoretic and
  array-based Sieve of Eratosthenes produce `Nat.primesLE N`.
- `d1SetPrimes_eq_primesLE` and `d1soePrimes_eq_primesLE`: first development (`D1SOE`) over odd
  indices produces `Nat.primesLE N`.
- `sosEliminated_iff_d1Eliminated`, `sosSetPrimes_eq_primesLE`, `dsosArray_eq_d1soeArray`, and
  `dsosPrimes_eq_primesLE`: proof of the Sieve of Sundaram via exact correspondence with `D1SOE`,
  and exactness of the improved `DSOS` sieve.
- `d2Step₁_eq_two_mul`: unconditional proof that `⌈(7p - 2)/3⌉ - ⌈(p - 2)/3⌉ = 2p` for all
  integers `p : ℤ` (extending the paper's finite check `1 ≤ p ≤ 10^{10}`).
- `d2SetPrimes_eq_primesLE`, `d2soePrimes_eq_primesLE`, and `d2soeCppPrimes_eq_primesLE`: second
  development (`D2SOE`) over wheel-6 indices produces `Nat.primesLE N` under both sequence-offset
  variants.
- `all_sieves_eq_primesLE`: simultaneous equality of all ten formalized set-theoretic and
  array-based prime sieves with `Nat.primesLE N` for every `N : ℕ`.
