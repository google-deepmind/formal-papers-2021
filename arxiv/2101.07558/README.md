# Sums of Consecutive Prime Squares (`arXiv:2101.07558v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the paper *"Sums of Consecutive Prime Squares"* by Janyarak Tongsomporn,
Saeree Wananiyakul, and Jörn Steuding (`arXiv:2101.07558v1`). All declarations live inside
`namespace Papers.arxiv_2101_07558`.

## Formalization Notes

All notes below apply to `arXiv:2101.07558v1` (`main.tex`). All Lean
declarations referenced below live in `namespace Papers.arxiv_2101_07558`. Both the main theorem
in Section 1 (lines 61–67) and the asymptotic natural-density-zero limit
$\lim_{x \to \infty} \mathrm{scp}(x) / x = 0$ (line 59) hold unconditionally and verbatim across
their stated domains ($x \ge 289$ and $x > 1$), as proved in
`Papers/arxiv_2101_07558/MainResults.lean` (`main_consecPrimeSqCount_bounds`,
`tendsto_consecPrimeSqCount_div_atTop`). Four intermediate proof steps in Section 2 exhibit
statement discrepancies documented below along with formal Lean witnesses on the paper's counting
functions and repaired intermediate statements.

### 1. Typographical subscript omission before display `(2)` (`main.tex` lines 100–103)

- **Source location**: `main.tex` (`arXiv:2101.07558v1`), Section 2,
  lines 100–103.
- **Note**: The prose introduces the fixed-length two-sided sum inequalities by
  writing *"for $n = \mathrm{scp}(x)$ we have $m p_n^2 \le p_n^2 + p_{n+1}^2 + \ldots +
  p_{n-1+m}^2 \le x < \ldots$"*, omitting the subscript $m$ on $n = \mathrm{scp}_m(x)$ (which
  appears in the immediately following display `(\ref{up1})` as $\mathrm{scp}_m(x) = n$, assuming
  $\mathrm{scp}_m(x) \ge 1$). At $x = 20$ and $m = 2$, $\mathrm{scp}(20) = 3$ (representing $4$,
  $9$, and $13$), whereas the third prime is $5$ and $2 \cdot 5^2 = 50 > 20$ (with $5^2 + 7^2 =
  74 > 20$ and $\mathrm{scp}_2(20) = 1$).
- **Lean witness and amended statement**: `errata_sec2_len_typo_counterexample` in
  `Papers/arxiv_2101_07558/ExplicitTable.lean`; repaired for $n = \mathrm{scp}_m(x) \ge 1$ in
  `consecPrimeSqSum_sandwich_of_lenCount_pos` (`Papers/arxiv_2101_07558/Defs.lean`).

### 2. Reversed rightmost inequality in display `(2)` (``, `main.tex` lines 105–108)

- **Source location**: `main.tex` (`arXiv:2101.07558v1`), Section 2,
  Equation `(2)` (``), lines 105–108.
- **Note**: For $x > m$, Equation `(2)` writes
  $$\mathrm{scp}_m(x) = n \le \pi(\sqrt{x/m}) < 1.2551 \, \frac{\sqrt{x/m}}{\frac{1}{2}\log(x/m)}
    \le 2.5102 \, \frac{(x/m)^{1/2}}{\log x}.$$
  For every integer $m \ge 2$ and real $x > m$, $1 < x / m < x$ implies $0 < \log(x/m) < \log x$,
  so replacing $\log(x/m)$ by the larger denominator $\log x$ strictly decreases the fraction rather
  than bounding it from above. Moreover, the composite inequality $\mathrm{scp}_m(x) \le
  2.5102 \, (x/m)^{1/2} / \log x$ itself fails at $m = 2, x = 650 > 2$, where $\mathrm{scp}_2(650) =
  7$ while $2.5102 \sqrt{325} / \log 650 \approx 6.9868 < 7$.
- **Lean witnesses and amended statements**: `errata_up1_rightmost_reversed` and
  `errata_up1_end_to_end_counterexample_650` in `Papers/arxiv_2101_07558/ExplicitTable.lean`.
  The valid first two inequalities of `(2)` are proved in
  `consecPrimeSqLenCount_le_primeCounting_sqrt_div` and
  `consecPrimeSqLenCount_lt_12551_div_half_log` (`Papers/arxiv_2101_07558/LowerBounds.lean`),
  and a sharp fixed-length upper bound retaining $\log\sqrt{x/m}$ via convexity of $(t \log t)^2$
  and Rosser's $n$-th prime inequality is proved in `consecPrimeSqLenCount_lt_jensen_rosser`
  (`Papers/arxiv_2101_07558/UpperBoundJensen.lean`), which recovers the main theorem's stated
  constant $10.9558$ across all $x > 1$.

### 3. Substitution of `Mx` into $\frac{1}{12} M^3 (\log M)^2$ (``, `main.tex` lines 130–133)

- **Source location**: `main.tex` (`arXiv:2101.07558v1`), Section 2,
  Equation `(3)` (``), lines 130–133.
- **Note**: After proving $\sum_{2 \le n \le M} (n \log n)^2 \ge \frac{1}{12} M^3
  (\log M)^2$ for $M \ge 4$, the text states that substituting
  $M = \lfloor 108^{1/3} x^{1/3} (\log x)^{-2/3} \rfloor$ into this lower bound yields a quantity
  slightly larger than $x$. Because $\log M = \frac{1}{3} \log x - \frac{2}{3} \log\log x + O(1) <
  \frac{1}{3} \log x$ for large $x$, the expression $\frac{1}{12} M^3 (\log M)^2$ actually falls
  strictly below $x$ (for example, at $x = 5000$, $M = 19$ and $\frac{1}{12} \cdot 19^3
  (\log 19)^2 \approx 4955.47 < 5000$). Nevertheless, the paper's unmodified formula `Mx` is a
  valid strict upper bound on block length for every $x > 1$, because the actual sum of the first
  $M(x)$ prime squares $\sum_{j=0}^{M(x)-1} p_j^2$ (using 0-indexed primes $p_0 = 2$ as in
  `Nat.nth Nat.Prime`) is asymptotically $\frac{1}{3} M^3 (\log M)^2 \sim 4x$ and strictly exceeds
  $x$ for all $x > 1$.
- **Lean witness and amended statement**: `errata_cutoff_cubic_log_lt_5000` in
  `Papers/arxiv_2101_07558/ExplicitTable.lean`; the direct inequality
  $x < \sum_{j=0}^{M(x)-1} p_j^2$ (0-indexed, $p_0 = 2$) and resulting vanishing
  $\mathrm{scp}_m(x) = 0$ for all $m \ge M(x)$ and $x > 1$ are proved in
  `lt_consecPrimeSqSum_zero_consecPrimeSqLenCutoff` and
  `consecPrimeSqLenCount_eq_zero_of_ge_cutoff` (`Papers/arxiv_2101_07558/LowerBounds.lean`).

### 4. Multi-length representation collisions in $\mathrm{scp}(x)$ vs $\sum_{1 \le m \le M} \mathrm{scp}_m(x)$ (`main.tex` line 137)

- **Source location**: `main.tex` (`arXiv:2101.07558v1`), Section 2,
  line 137.
- **Note**: The display writes $\mathrm{scp}(x) = \sum_{1 \le m \le M}
  \mathrm{scp}_m(x)$, whereas $\mathrm{scp}(x)$ counts representable integers $\le x$ without
  multiplicity (as noted on line 69) and the value sets for distinct block lengths $m_1 \ne m_2$ are
  not disjoint. In particular, using 0-indexed primes $p_0 = 2$ (matching `Nat.nth Nat.Prime`),
  $14{,}720{,}439$ has representations of both length $15$ ($\sum_{j=0}^{14} p_{159+j}^2 =
  941^2 + \dots + 1033^2 = 14{,}720{,}439$) and length $87$ ($\sum_{j=0}^{86} p_{31+j}^2 =
  131^2 + \dots + 647^2 = 14{,}720{,}439$) within $M(14{,}720{,}439) \ge 176$, making
  $\mathrm{scp}(14{,}720{,}439) < \sum_{1 \le m \le M(14{,}720{,}439)}
  \mathrm{scp}_m(14{,}720{,}439)$ strict. Only the union bound $\le$ is needed for the upper bound.
- **Lean witness and amended statement**: `errata_collision_14720439` in
  `Papers/arxiv_2101_07558/ExplicitTable.lean`; the union inequality $\mathrm{scp}(x) \le
  \sum_{1 \le m \le M(x)} \mathrm{scp}_m(x)$ is proved in
  `consecPrimeSqCount_le_sum_consecPrimeSqLenCount` (`Papers/arxiv_2101_07558/Defs.lean`) and
  `consecPrimeSqCount_le_sum_cutoff` (`Papers/arxiv_2101_07558/LowerBounds.lean`).

## Source & Attribution

- **Title**: Sums of Consecutive Prime Squares
- **Authors**: Janyarak Tongsomporn, Saeree Wananiyakul, Jörn Steuding
- **Source**: <https://arxiv.org/abs/2101.07558> (formalized version: `arXiv:2101.07558v1`, dated
  January 2021 / posted 19 January 2021)
- **Public Domain Dedication**: Dedicated to the public domain by the authors under the CC0 1.0
  Universal Public Domain Dedication.
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication
  (<https://creativecommons.org/publicdomain/zero/1.0/>; legal code:
  <https://creativecommons.org/publicdomain/zero/1.0/legalcode>).
- **Disclaimer of Warranties**: The source work is provided on an "as-is" basis, without warranties
  or conditions of any kind, express or implied (see Section 4(b) of the CC0 1.0 legal code).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2101_07558.lean` and
  `Papers/arxiv_2101_07558/*.lean`) and companion documentation (`README.md`) are an
  AI-generated formalization adapted from `arXiv:2101.07558v1`. No endorsement by or affiliation
  with the original authors is implied.

## Mathematical Scope

Every definition, theorem, intermediate estimate, motivating identity, and numerical table in
`arXiv:2101.07558v1` is formalized unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with no external axiomatic pillars or conditional hypotheses:

1. **Main explicit inequality chain and asymptotic density zero**:
   For $\mathrm{scp}(x)$ (`consecPrimeSqCount x`) counting the natural numbers $\le x$
   representable as sums of squares of one or more consecutive primes,
   $$2 \, \frac{x^{1/2}}{\log x} < \pi(\lfloor \sqrt{x} \rfloor_+) \le \mathrm{scp}(x) <
     10.9558 \, \frac{x^{2/3}}{(\log x)^{4/3}},$$
   where the far-left inequality holds for all $x \ge 289$ (with $289$ proved to be the exact least
   real threshold via `isLeast_primeCounting_sqrt_lowerBound_threshold`) and the middle and
   right-hand inequalities hold for all $x > 1$ (`main_consecPrimeSqCount_bounds`,
   `consecPrimeSqCount_two_sided_bounds`, `consecPrimeSqCount_bounds_of_one_lt`). From the
   upper bound follows $\lim_{x \to \infty} \mathrm{scp}(x) / x = 0$
   (`tendsto_consecPrimeSqCount_div_atTop`).
2. **Explicit prime bounds, length cutoff, and analytic upper bound**:
   The explicit two-sided prime-counting bounds $\frac{N}{\log N} < \pi(\lfloor N \rfloor_+) <
   1.2551 \frac{N}{\log N}$, the strict Rosser prime lower bound $p_n > (n + 1)\log(n + 1)$, the
   initial prime-square sum bounds, the validity of the length cutoff
   $M(x) = \lfloor 108^{1/3} x^{1/3} (\log x)^{-2/3} \rfloor$ across all $x > 1$, the power-sum
   integral bound $\sum_{1 \le m \le M} m^{-\alpha} < \frac{M^{1-\alpha} - \alpha}{1 - \alpha}$,
   and a direct convexity-and-telescoping upper bound establishing the constant $10.9558$ across
   $[5000, \infty)$ (repaired around intermediate algebraic discrepancies in Section 2 documented in
   `## Formalization Notes`).
3. **Motivating representations and complete classification below $5000$**:
   Verification of $2020 = 17^2 + 19^2 + 23^2 + 29^2$, $2189 = 13^2 + 17^2 + 19^2 + 23^2 + 29^2$ as
   the least consecutive prime square sum strictly exceeding $2020$, $2021 = 43 \cdot 47$, and exact
   set-equivalence between $\{k < 5000 \mid \text{representable}\}$ and the $91$-entry table in
   Section 3 ($\mathrm{scp}(5000) = 91$).

## Section-to-Module Mapping

| Paper Section (`arXiv:2101.07558v1`) | Lean Module | Key Declarations (in `Papers.arxiv_2101_07558`) |
|:--- |:--- |:--- |
| Section 1: *Motivation and the Main Result* | `Papers/arxiv_2101_07558/Defs.lean`, `Papers/arxiv_2101_07558/MainResults.lean`, `Papers/arxiv_2101_07558/ExplicitTable.lean` | `consecPrimeSqSum`, `IsConsecPrimeSqSum`, `consecPrimeSqCount`, `main_consecPrimeSqCount_bounds`, `consecPrimeSqCount_two_sided_bounds`, `tendsto_consecPrimeSqCount_div_atTop`, `consecPrimeSqSum_six_four_eq_2020`, `isLeast_gt_2020_isConsecPrimeSqSum`, `nth_prime_thirteen_mul_fourteen_eq_2021` |
| Section 2: *Proof of the Theorem* | `Papers/arxiv_2101_07558/Defs.lean`, `Papers/arxiv_2101_07558/LowerBounds.lean`, `Papers/arxiv_2101_07558/UpperBoundJensen.lean`, `Papers/arxiv_2101_07558/UpperBound.lean` | `consecPrimeSqLenCount`, `consecPrimeSqLenCutoff`, `div_log_lt_primeCounting_floor`, `primeCounting_floor_lt_12551_mul_div_log`, `consecPrimeSqLenCount_lt_12551_div_half_log`, `mul_log_lt_nth_prime`, `one_twelfth_mul_cube_mul_log_sq_le_sum_mul_log_sq`, `lt_consecPrimeSqSum_zero_consecPrimeSqLenCutoff`, `sum_Icc_rpow_neg_lt_div`, `consecPrimeSqLenCount_lt_jensen_rosser`, `consecPrimeSqLenCount_eq_zero_of_four_mul_lt`, `consecPrimeSqCount_lt_upperBound_of_5000_le` |
| Section 3: *Explicit Sums of Consecutive Prime Squares* | `Papers/arxiv_2101_07558/ExplicitTable.lean` | `consecPrimeSqSumsBelow5000`, `mem_consecPrimeSqSumsBelow5000_iff`, `consecPrimeSqCount_5000`, `consecPrimeSqCount_lt_upperBound_of_lt_5000` |
| Umbrella Re-export | `Papers/arxiv_2101_07558.lean` | Public re-export of all modules above |
