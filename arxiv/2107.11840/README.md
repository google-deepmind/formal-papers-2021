# `arxiv-2107.11840`: Correlation, Linear Complexity, and Maximum-Order Complexity

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Zhixiong Chen, Ana I. Gómez, Domingo Gómez-Pérez, and Andrew Tirkel,
*Correlation, Linear Complexity, Maximum order Complexity on Families of binary Sequences*,
[`arXiv:2107.11840v1`](https://arxiv.org/abs/2107.11840).

## Formalization Notes

All items below concern compiled statements in `main.tex`
(`arXiv:2107.11840v1`), Zhixiong Chen, Ana I. Gómez, Domingo Gómez-Pérez, and Andrew Tirkel,
*Correlation, Linear Complexity, Maximum order Complexity on Families of binary Sequences*.
Every mathematical discrepancy below is backed by a compiling counterexample on genuine sequence
carriers in [`Counterexamples.lean`](Papers/arxiv_2107_11840/Counterexamples.lean) and a proved repair under standard Lean
axioms.

### 1. Theorem 2 (`main.tex:187–197`): Missing Lower Bounds `T ≥ 2` and `t ≥ 2`

- **Source statement**: Theorem 2 requires only a $T$-periodic sequence and an integer $t > 0$
  satisfying $\sum_{i=0}^{\lfloor (t-1)/2 \rfloor} \binom{T}{i} \ge 2^L$, concluding that
  $\theta_k(\mathcal{S}) = T$ for some $1 < k \le t$.
- **Note**:
  1. At $T = 1$, there are no strictly increasing shift tuples $0 \le d_1 < d_2 < 1$ of order
     $k > 1$, so the periodic correlation set for $k > 1$ is empty while the all-zero sequence
     satisfies the binomial inequality for every $t > 0$.
  2. At $t = 1$, the conclusion interval $1 < k \le 1$ is empty; for any $T \ge 1$, the all-zero
     sequence satisfies $\sum_{i=0}^{0} \binom{T}{i} = 1 = 2^0$ yet admits no peak of order
     $1 < k \le 1$.
- **Counterexamples**:
  - `counterexample_thm2_period_one` (`Counterexamples.lean`)
  - `counterexample_thm2_t_eq_one` (`Counterexamples.lean`)
- **Formalization**: `exists_hasPeriodicFullPeak_of_sum_choose_ge` (`ComplexityCorrelation.lean`)
  adds `2 ≤ T` and `2 ≤ t`, and additionally covers the sphere-packing equality case via
  `TauCeti.IsPerfectCode.hammingMinDist_eq`. (In Table 1, the $m$-sequence period $2^\ell - 1 \ge 2$
  likewise requires `2 ≤ ℓ`, formalized in `exists_hasPeriodicFullPeak_mSequence`.)

### 2. Corollary 4 (`main.tex:258–267`): Strict `k < K` vs. Parity of `K`

- **Source statement**: For positive integers $K, N$ with $K^2 < N$, if $C_k(\mathcal{S}, N) < N/2$
  for every $k < K$, then $L(\mathcal{S}, N) > \frac{1}{2} K (\log N + 1 - \log K) - \frac{1}{2}
  \log K + \delta$ for an absolute constant $\delta$.
- **Note**: Theorem 3 (`main.tex:221–231`) produces a half peak of order
  $1 < k \le 2 t$, so applying it to $t = \lfloor K / 2 \rfloor$ requires excluding half peaks for
  **all** $1 < k \le 2 \lfloor K / 2 \rfloor$ (including $k = K$ when $K$ is even) and replaces $K$
  by $K - 1$ when $K$ is odd:
  - At $K = 2$, the alternating sequence $s_n = n \bmod 2$ has $C_1(\mathcal{S}, N) \le 1 < N / 2$
    for all $N \ge 8$ (hence no half peak for $k < 2$) yet $L(\mathcal{S}, N) \le 2$, refuting
    the bound for every $\delta \in \mathbb{R}$ as $N \to \infty$.
  - At odd $K = 3$, primitive binary $m$-sequences of period $N = 2^\ell - 1$ ($\ell = 2m$ large)
    satisfy $C_1, C_2 < N/2$ (no half peak for $k < 3$) while $L(\mathcal{S}, N) \le \ell$, whereas
    the claimed coefficient $3 / 2$ yields $\frac{3}{2} \log N \approx \frac{3 \log 2}{2} \ell >
    1.00 \ell$ (since $\log 2 > 2/3$), again refuting every $\delta \in \mathbb{R}$.
- **Counterexamples**:
  - `counterexample_cor4_K_eq_two` (`Counterexamples.lean`)
  - `counterexample_cor4_K_eq_three` (`Counterexamples.lean`)
- **Formalized repairs**:
  - Even `K ≥ 2` (`k ≤ K`): `nthLinearComplexity_gt_of_even_not_hasAperiodicHalfPeak` and
    `exists_const_nthLinearComplexity_gt_of_even_not_hasAperiodicHalfPeak`
    (`ComplexityCorrelation.lean`).
  - Odd `K ≥ 3` (`k < K`, with `K - 1`): `nthLinearComplexity_gt_of_odd_not_hasAperiodicHalfPeak`
    (`ComplexityCorrelation.lean`).

### 3. Theorem 5 (`main.tex:331–337`): Logarithm Base in Maximum-Order Complexity

- **Source note**: Theorem 5 states $M(\mathcal{S}, N) \le \log N - 2 \implies C_2(\mathcal{S}, N)
  \ge N / 2$, whereas the pigeonhole window count $2^M$ in its proof (`main.tex:346–354`) uses the
  base-2 logarithm $\log_2 N - 2$. Since $\ln N \le \log_2 N$ for $N \ge 1$, the natural-logarithm
  formulation also holds and is a weaker statement; `ComplexityCorrelation.lean` formalizes both
  `hasAperiodicHalfPeak_two_of_nthMaxOrderComplexity_le_logb` (base 2) and
  `hasAperiodicHalfPeak_two_of_nthMaxOrderComplexity_le_log` (natural logarithm).

### 4. Table 1 (`main.tex:295–316`): Binomial Thresholds in Rows 2–7

- **Rows 2–5 (Small Kasami, Gold codes, Large Kasami, 3-term trace, $T = 2^\ell - 1$)**: Table 1
  omits lower bounds on $\ell$. For small $\ell$, the Theorem 2 binomial inequality
  $\sum_{i=0}^{\lfloor (t-1)/2 \rfloor} \binom{2^\ell - 1}{i} \ge 2^L$ fails and holds only once
  $\ell$ passes the exact sharp threshold:
  - Small Kasami ($L = 3\ell/2$, $t = 5$): fails for even $\ell = 2$ ($7 < 8$; $\ell = 1$ already
    violates $T \ge 2$), holds for all $\ell \ge 4$.
  - Gold codes ($L = 2\ell$, $t = 7$): fails for $\ell \in \{1, 2\}$ ($2 < 4$, $8 < 16$), holds
    for all $\ell \ge 3$ (with equality $64 = 2^6$ at $\ell = 3$).
  - Large Kasami ($L = 5\ell/2$, $t = 9$): fails for $1 \le \ell \le 3$ ($8 < 32$ at even
    $\ell = 2$, $99 < 128$ at $\ell = 3$), holds for all $\ell \ge 4$.
  - 3-term trace ($L = 3\ell$, $t = 9$): fails for $1 \le \ell \le 4$ ($1941 < 4096$ at
    $\ell = 4$), holds for all $\ell \ge 5$.
- **Row 6 (5-term trace, $T = 2^\ell - 1$, $L = 5\ell$, bound $t = 11$)**: Theorem 2 requires
  $\sum_{i=0}^{\lfloor (11-1)/2 \rfloor} \binom{2^\ell - 1}{i} = \sum_{i=0}^5 \binom{2^\ell - 1}{i}
  \ge 2^{5\ell}$. In fact, for **every** $\ell \ge 1$, $\binom{T}{i} \le \binom{5}{i} T^i$ with
  strict inequality at $i = 1$, giving $\sum_{i=0}^5 \binom{2^\ell - 1}{i} < (T + 1)^5 = 2^{5\ell}$.
  Increasing the order bound from $11$ to $13$ ($r = 6$) restores the Theorem 2 inequality for all
  $\ell \ge 10$.
- **Row 7 (Welch–Gong, $\ell = 3m$, $T = 2^{3m} - 1$, $L = 2^m + 1$, bound $t = (2^m + 1) / (3m)$)**:
  With $r = \lfloor (t - 1)/2 \rfloor \le L / (2\ell)$, the general bound
  $\sum_{i=0}^r \binom{T}{i} \le (T + 1)^r$ yields $\sum_{i=0}^r \binom{2^{3m}-1}{i} \le
  2^{3mr} < 2^{2^m + 1}$ for **every** $m \ge 1$, so Theorem 2's hypothesis fails at $t = L / \ell$.
  For $m \in \{1, 2, 3\}$, $t = 3$ suffices; uniformly across **all** $m \ge 1$, replacing
  $L / \ell$ by $t = 2 \lfloor (2^m + 2m) / (2m) \rfloor + 1$ (scaling as $3 L / \ell + O(1)$)
  restores $\sum_{i=0}^{(t-1)/2} \binom{2^{3m}-1}{i} \ge 2^{2^m + 1}$.
- **Verified checks & repairs (`Counterexamples.lean`)**:
  - `counterexample_table1_small_kasami`, `table1_small_kasami_repaired`
  - `counterexample_table1_gold`, `table1_gold_repaired`
  - `counterexample_table1_large_kasami`, `table1_large_kasami_repaired`
  - `counterexample_table1_three_term_trace`, `table1_three_term_trace_repaired`
  - `counterexample_table1_five_term_trace`, `table1_five_term_trace_repaired`
  - `counterexample_table1_welch_gong`, `table1_welch_gong_small_m_repaired`,
    `table1_welch_gong_repaired`

### 5. Corollaries 6 and 7 (`main.tex:440–447, 502–509`): Missing Single-Period Upper Bound `N ≤ T` (`N ≤ p²`)

- **Source statements**: Corollary 6 (Hall's sextic sequence $\mathcal{H}$, period $T$) states only
  $N > 2 T^{1/2 + \varepsilon} (\log T)^2$, and Corollary 7 (Fermat threshold sequence
  $\mathcal{E}$, period $T = p^2$) states only $N > 2 p^{1 + \varepsilon} (\log p)^3$, without
  upper bounds on $N$.
- **Note**: Both underlying correlation bounds (Eq. (9) and Eq. (10)) require restricting to at
  most one period ($N \le T$ and $N \le p^2$, respectively). For any fixed period, periodicity caps
  linear complexity at $L(\mathcal{H}, N) \le T$ and $L(\mathcal{E}, N) \le p^2$ for all $N$, while
  $\log N$ and $(\log N)^2$ grow without bound and order-2 correlation develops a half peak at
  $N = 2 T$ (resp. $N = 2 p^2$). Moreover, when $N \le T$ (resp. $N \le p^2$), the lower-bound
  interval is non-vacuous specifically for $0 < \varepsilon < 1/2$ (resp. $0 < \varepsilon < 1$).
- **Minor proof note (`main.tex:452–454`)**: In Corollary 6's proof, the intermediate exponent
  $(14/3)^{\log T / 8}$ omits $\varepsilon$; with $K = 2 \lfloor \varepsilon \log T / 8 \rfloor$,
  $(14/3)^K \le T^{\varepsilon / 2}$ holds cleanly.
- **Counterexamples**:
  - `counterexample_fermat_unbounded_N` (`Counterexamples.lean`)
  - `counterexample_hall_unbounded_N` (`Counterexamples.lean`)
- **Formalized repairs & non-vacuity**:
  - `exists_const_nthLinearComplexity_fermatThresholdSeq_ge` and
    `exists_prime_fermatThresholdSeq_rpow_lt` (`FermatCorrelation.lean`)
  - `exists_const_nthLinearComplexity_hallSexticSeq_ge` and `exists_prime_hallSexticSeq_rpow_lt`
    (`HallComplexity.lean`)

### 6. Corollaries 8 and 9 (`main.tex:528–541`): Bit-Flip Perturbation Factor, Small-`N` Collapse, and Switch Budget in `K`-Error Linear Complexity

- **Source statements**:
  - Corollary 8 (`main.tex:528–530`): claims that for $N < T = p^2$, allowing at most $N / 6$
    entry switches, $L(\mathcal{E}', N) > \log N$.
  - Corollary 9 (`main.tex:539–541`): claims that for $N < T$, allowing at most $N / 6$ entry
    switches, $L(\mathcal{H}', N) > (\log N)^2$.
- **Discrepancies**:
  1. **Bit-flip correlation factor (`4 K` vs. `2 K`, generally `2 k K`)**: Changing $K$ entries on
     $\{0, \dots, N-1\}$ affects up to $k K$ terms in an order-$k$ correlation sum of $\pm 1$
     summands, shifting $C_k$ by up to $2 k K$ (`aperiodicCorrelation_bit_flip_le`). At order
     $k = 2$, $N / 6$ flips can increase $C_2$ by $4 (N / 6) = 2 N / 3 > N / 3$; concretely, at
     $N = 6$ a single flip ($1 = 6/6$) raises $C_2$ from $2$ to $5 > 6 / 2$
     (`counterexample_cor8_perturbation_factor`).
  2. **Missing asymptotic lower thresholds on $p, T, N$**: For small $N < T$ (or $N < p^2$), $N / 6$
     or even $0$ switches can annihilate linear complexity below $\log N$ or $(\log N)^2$:
     - `fermatThresholdSeq 3` at $N = 2 < 3^2$ has $0$ switches and $L = 0 < \log 2$
       (`counterexample_cor8_fermat_small_N`).
     - `fermatThresholdSeq 13` at $N = 6 < 13^2$ equals `1` only at $n = 3$ on `0..5`, so $1 = 6/6$
       switch gives $L = 0 < \log 6$ (`counterexample_cor8_fermat_thirteen_six`).
     - `hallSexticSeq 7 3` at $N = 6 < 7$ (`[0, 1, 0, 1, 0, 0]`) needs $1 = 6/6$ switch to become
       alternating (`L ≤ 2 < (log 6)^2`, `counterexample_cor9_hall_seven_six`).
     - `hallSexticSeq 19 10` at $N = 6 < 19$ (`[0, 1, 0, 0, 0, 0]`) needs $1 = 6/6$ switch to become
       all-zero (`L = 0 < (log 6)^2`, `counterexample_cor9_hall_nineteen_six`).
     - `hallSexticSeq 67 7` at $N = 6 < 67$ (`[0, 1, 0, 1, 0, 1]`) needs $0 \le 6/6$ switches and
       already has `L ≤ 2 < (log 6)^2` (`counterexample_cor9_hall_sixtyseven_six`).
  3. **Corollary 9 switch budget ($O(N / \log N)$ vs. $N / 6$) and implied constant**: Controlling
     only $C_2$ via Corollary 4 yields $\Omega(\log N)$ linear complexity, not $\Omega((\log N)^2)$.
     Obtaining $\Omega((\log N)^2)$ requires excluding half peaks up to order $K \asymp \varepsilon
     \log T$, which requires at most $O(N / \log N)$ bit switches (e.g. $\le N / (2 \log N)$) under
     the $2 k M$ perturbation bound and yields $c (\log N)^2 \le L(\mathcal{H}', N)$ with an
     $\varepsilon$-dependent constant $c > 0$ (even with $0$ switches at $N = T$, Eq. (9) and
     Corollary 4 cannot exceed $\approx 0.426 (\log N)^2$ with coefficient $1$).
- **Formalized repairs & non-vacuity**:
  - Corollary 8: `kErrorLinearComplexity_fermatThresholdSeq_gt` and
    `exists_prime_kErrorLinearComplexity_fermatThresholdSeq` (`FermatCorrelation.lean`, allowing up
    to $N / 10$ switches for $200 p (\log p)^3 < N \le p^2$).
  - Corollary 9: `exists_const_kErrorLinearComplexity_hallSexticSeq_ge` and
    `exists_prime_kErrorLinearComplexity_hallSexticSeq` (`HallComplexity.lean`, allowing up to
    $N / (2 \log N)$ switches for sufficiently large $T \equiv 1 \pmod 6$ and
    $2 T^{1/2 + \varepsilon} (\log T)^2 < N \le T$).

## Source & Attribution

- **Title**: *Correlation, Linear Complexity, Maximum order Complexity on Families of binary Sequences*
- **Author(s)**: Zhixiong Chen, Ana I. Gómez, Domingo Gómez-Pérez, Andrew Tirkel
- **Copyright**: Copyright © 2021 Zhixiong Chen, Ana I. Gómez, Domingo Gómez-Pérez, Andrew Tirkel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.11840 (`arXiv:2107.11840v1`); arXiv cs.IT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All results in `Papers/arxiv_2107_11840/` and the companion reusable library modules under
`PaperLib/NumberTheory/ExponentialSum/` are proved unconditionally under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external `megatheorem`s,
and zero unproved conjecture assumptions.

All primary theorems, lemmas, corollaries, and proofs from `main.tex`
(`arXiv:2107.11840v1`) are formalized faithfully inside `namespace Papers.arxiv_2107_11840` on
canonical carriers (`prefixSeq`, `IsLFSRGenerated`, `linearComplexity` in `Basic.lean`, alongside
`TauCeti.sphere_packing_bound`, `Submodule.euclideanDual`, `ZMod.cyclotomicCoset`,
`FiniteField.traceAddChar`, `Stirling.stirlingSeq`, and `ZMod.norm_sum_mulChar_prod_*`). Where the
source preprint omits boundary conditions or sharp parameter constraints, the amended statements are
proved alongside explicit compiling counterexamples on genuine carriers (detailed in
`## Formalization Notes`).

For the two literature-comparison tables in the preprint:
- **Table 1**: binary $m$-sequences (`mSequence`) are constructed and proved to
  admit a periodic full peak at order $k \le 3$ for $\ell \ge 2$
  (`exists_hasPeriodicFullPeak_mSequence`); the small-$\ell$ boundary failures and sharp repaired
  binomial thresholds across all remaining rows (Small Kasami, Gold, Large Kasami, 3-term trace,
  5-term trace, and Welch–Gong) are proved in `Counterexamples.lean` (while the external code
  families cited from Golomb–Gong are not individually constructed).
- **Table 2**: states the comparative literature summary alongside
  Theorem 5 (`nthMaxOrderComplexity_gt_logb_sub_two_of_not_hasAperiodicHalfPeak` / `_gt_log_`),
  which applies uniformly whenever $C_2(\mathcal{S}, N) < N / 2$ and is instantiated concretely in
  Lean for both the Fermat quotient threshold sequence $\mathcal{E}$ and Hall's sextic residue
  sequence $\mathcal{H}$.

## Module Map

### Reusable Exponential-Sum Library (`PaperLib/NumberTheory/ExponentialSum/`)

| Module | Summary |
|:--- |:--- |
| `PaperLib.NumberTheory.ExponentialSum.WeightedLSeries` | Completely multiplicative weights, formal Euler-product $L$-series, and Lagrange-interpolation polynomiality (`ZMod.weightedMixedLPoly`). |
| `PaperLib.NumberTheory.ExponentialSum.WeightedKummerCover` | Kummer function-field covers $y^d = \prod_{a \in A} (X - a)^{e(a)}$ over $\mathbb{F}_p(X)$, local fibre trace sums, and constant-field closure. |
| `PaperLib.NumberTheory.ExponentialSum.WeightedPerelmuterSum` | Unconditional weighted Weil and Weil–Perelmuter character sum bounds (`ZMod.norm_sum_mulChar_prod_*_le`) with concrete sextic witnesses. |

### Paper Modules (`Papers/arxiv_2107_11840/`)

| File | Source Sections | Main Formalized Results |
|:--- |:--- |:--- |
| `Basic.lean` | §1, §2 (Eq. (1), Lemma 1) | `prefixSeq`, `IsLFSRGenerated`, `linearComplexity`, `nthLinearComplexity`, `IsNLFSRGenerated`, `nthMaxOrderComplexity`, `corrSum`, `aperiodicCorrelation`, `periodicCorrelation`, `aperiodicCorrelation_bit_flip_le`, Lemma 1 (`exists_ne_zero_hammingWeight_le_of_sum_choose_gt`, `exists_ne_zero_mem_euclideanDual_hammingWeight_le`). |
| `MSequence.lean` | §2 (Table 1 row 1) | `mSequence`, `mSequence_periodic`, `nthLinearComplexity_mSequence_le`, `mSequence_shift_add`, `exists_hasPeriodicFullPeak_mSequence`, `aperiodicCorrelation_mSequence_{one,two}_le`. |
| `ComplexityCorrelation.lean` | §2 (Theorems 2, 3, 5; Corollary 4) | Theorem 2, generalized Theorem 3, repaired even/odd Corollary 4, Theorem 5 (`logb 2` and `log` forms), and joint non-vacuity witness. |
| `FermatQuotient.lean` | §3 | `fermatQuotient`, `fermatThresholdSeq`, discrete Fourier inversion, Parseval identity, and $\ell^1$ spectral norm bounds. |
| `FermatCorrelation.lean` | §3 (Eq. (10), Corollaries 7–8) | Chen–Ostafe–Winterhof order-2 bound, Corollary 7 (`0 < ε < 1` non-vacuity), max-order complexity bounds, and amended Corollary 8 (`≤ N / 10` switches, nonzero-switch witness). |
| `HallSextic.lean` | §3 (Eqs. (7)–(9)) | `hallCyclotomicCoset`, `hallSupport`, `hallSexticSeq`, unconditional $(7/3)^k$ and Aly–Winterhof $(14/3)^k$ aperiodic correlation bounds, and `T = 7, g = 3` witness. |
| `HallComplexity.lean` | §3 (Corollaries 6, 9, max-order) | Corollary 6 (`0 < ε < 1/2` prime non-vacuity via Dirichlet's theorem), max-order complexity bounds, and amended Corollary 9 (`≤ N / (2 log N)` switches, nonzero-switch witness). |
| `Counterexamples.lean` | §2–§3 | Unconditional counterexamples on genuine carriers certifying every boundary condition and parameter discrepancy recorded in `## Formalization Notes`. |

## Verification

Build, lint, and axiom checks:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --root Papers
```
