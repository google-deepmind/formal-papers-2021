# Formalization of *Sums of divisors on arithmetic progressions* (`arXiv:2110.00237v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

This document records mathematical statement discrepancies identified while formalizing
Prapanpong Pongsriiam, *"Sums of divisors on arithmetic progressions"*, `arXiv:2110.00237v1`
(`main.tex`, 2021-10-01).

---

### 1. Divisor Count $\sigma_0(30n + 1)$ vs. $\sigma_0(30n)$ for $n \le 10^6$ in Example 2.7

- **Source location (`arXiv:2110.00237v1`, `main.tex`)**:
  - Section 2.2, Example 2.7 (`main.tex` lines 223–233), specifically the displayed claim on
    lines 224–227:
    $\sigma_s(30n+1) < \sigma_s(30n)$ for all $s \in \{-1, 0, 1/2, 1\}$ and $n \le 10^6$, together
    with the concluding sentence on lines 232–233 noting that for $s \in \{-1, 0, 1\}$ the smallest
    $m$ with $\sigma_s(30m+1) > \sigma_s(30m)$ appears to be very large.
- **Mathematical note**:
  For $s = -1$ and $s = 1$, $\sigma_s(30n+1) < \sigma_s(30n)$ holds throughout $1 \le n \le 10^6$,
  and for $s = 1/2$ the first reversal is indeed $m = 2338703 > 10^6$. For $s = 0$ (the
  divisor-counting function $\sigma_0 = \tau$), however, both strict inequality and non-strict
  inequality already fail well below $10^6$:
  1. At $n = 829$, $30 \cdot 829 + 1 = 24871 = 7 \cdot 11 \cdot 17 \cdot 19$ and
     $30 \cdot 829 = 24870 = 2 \cdot 3 \cdot 5 \cdot 829$ ($829$ prime) are both products of four
     distinct primes, so $\sigma_0(30 \cdot 829 + 1) = 16 = \sigma_0(30 \cdot 829)$.
  2. At $n = 12379$, $30 \cdot 12379 + 1 = 371371 = 7^2 \cdot 11 \cdot 13 \cdot 53$ and
     $30 \cdot 12379 = 371370 = 2 \cdot 3 \cdot 5 \cdot 12379$ ($12379$ prime) satisfy
     $\sigma_0(30 \cdot 12379 + 1) = 3 \cdot 2 \cdot 2 \cdot 2 = 24 > 16 = \sigma_0(30 \cdot 12379)$.
- **Lean counterexample declarations**:
  - [`Papers.arxiv_2110_00237.sigmaReal_zero_thirty_mul_829_eq`](Papers/arxiv_2110_00237/Examples.lean),
    [`Papers.arxiv_2110_00237.sigmaReal_zero_thirty_mul_12379_gt`](Papers/arxiv_2110_00237/Examples.lean),
    [`Papers.arxiv_2110_00237.not_forall_Icc_1e6_sigmaReal_thirty_add_one_lt`](Papers/arxiv_2110_00237/Examples.lean), and
    [`Papers.arxiv_2110_00237.not_forall_Icc_1e6_sigmaReal_thirty_add_one_le`](Papers/arxiv_2110_00237/Examples.lean) in
    [`Examples.lean`](Papers/arxiv_2110_00237/Examples.lean).
- **Formalized statement**:
  The strict inequality up to $10^6$ in Example 2.7 applies to $s \in \{-1, 1/2, 1\}$
  (excluding $s = 0$, where equality already occurs at $n = 829$ and strict reversal at $n = 12379$),
  while the infinite simultaneous reversal for all $s \in \{-1, 0, 1/2, 1\}$ holds unconditionally
  and is proved in [`Papers.arxiv_2110_00237.infinite_sigmaReal_thirty_add_one_gt_thirty`](Papers/arxiv_2110_00237/Examples.lean).

---

### 2. Printed Switch Index $h(6) = 9995$ in Example 2.18

- **Source location (`arXiv:2110.00237v1`, `main.tex`)**:
  - Section 2.4, Example 2.18 (`main.tex` lines 478–494), line 491, which defines
    $h(s)$ as the smallest positive integer $n$ such that $\sigma_s(5n + 1) > \sigma_s(2n + 29999)$
    and prints $h(6) = 9995$ (between $h(7) = 9981$ and $h(5) = 9883$).
- **Mathematical note**:
  At $s = 6$ and $n = 9955 < 9995$, we have $5 \cdot 9955 + 1 = 49776 = 2^4 \cdot 3 \cdot 17 \cdot 61$
  and $2 \cdot 9955 + 29999 = 49909 = 29 \cdot 1721$ ($1721$ prime), giving
  \[
    \sigma_6(49776) = 15\,472\,294\,974\,844\,589\,979\,165\,312\,200
    > 15\,455\,149\,488\,374\,945\,929\,383\,721\,684 = \sigma_6(49909),
  \]
  so $9995$ is not the least positive integer with $\sigma_6(5n + 1) > \sigma_6(2n + 29999)$
  (an apparent digit transposition of $9955$). Moreover, for $1 \le n \le 9951$ the zeta upper
  bound $\mathrm{Re}\,\zeta(6) = \pi^6 / 945 < 1.017344$ forces
  $\sigma_6(5n + 1) < \sigma_6(2n + 29999)$, and direct evaluation at $n = 9952, 9953, 9954$
  likewise yields $\sigma_6(5n + 1) < \sigma_6(2n + 29999)$, establishing $h(6) = 9955$.
- **Lean counterexample and amended statement**:
  - Counterexample:
    [`Papers.arxiv_2110_00237.sigmaReal_six_examA4_9955_gt`](Papers/arxiv_2110_00237/ExampleA4.lean) and
    [`Papers.arxiv_2110_00237.not_isLeast_ie2SwitchSet_six_9995`](Papers/arxiv_2110_00237/ExampleA4.lean) in
    [`ExampleA4.lean`](Papers/arxiv_2110_00237/ExampleA4.lean).
  - Amended statement:
    [`Papers.arxiv_2110_00237.isLeast_ie2SwitchSet_six_9955`](Papers/arxiv_2110_00237/ExampleA4.lean) (`IsLeast (ie2SwitchSet 6) 9955`),
    alongside exact characterizations [`Papers.arxiv_2110_00237.isLeast_ie2SwitchSet_of_thirteen_le`](Papers/arxiv_2110_00237/ExampleA4.lean)
    for all $s \ge 13$ and [`Papers.arxiv_2110_00237.isLeast_ie2SwitchSet_twelve`](Papers/arxiv_2110_00237/ExampleA4.lean),
    [`Papers.arxiv_2110_00237.isLeast_ie2SwitchSet_eleven`](Papers/arxiv_2110_00237/ExampleA4.lean),
    [`Papers.arxiv_2110_00237.isLeast_ie2SwitchSet_ten`](Papers/arxiv_2110_00237/ExampleA4.lean) for $s \in \{10, 11, 12\}$
    (with $s \in \{2, 3, 4, 5, 7, 8, 9\}$ proved in [`ExampleA4Low.lean`](Papers/arxiv_2110_00237/ExampleA4Low.lean)).

---

### Minor Typographical Notes in Proofs and Secondary Displays

- **Theorem 2.19 (`main.tex` line 511)**: The displayed conclusion writes
  $\sigma_s(r) < \sigma_r(r + 1)$ instead of $\sigma_s(r) < \sigma_s(r + 1)$, whereas line 509 and
  the proof on line 525 establish $\sigma_s(p) < \sigma_s(p + 1)$. Both the intended form
  [`Papers.arxiv_2110_00237.infinite_sigmaReal_consecutive_sign_changes`](Papers/arxiv_2110_00237/LargeExponentIE3.lean) and the
  literal subscript variant for large primes
  [`Papers.arxiv_2110_00237.infinite_sigmaReal_r_subscript_remark`](Papers/arxiv_2110_00237/LargeExponentIE3.lean) are proved
  in [`LargeExponentIE3.lean`](Papers/arxiv_2110_00237/LargeExponentIE3.lean).
- **Proof of Theorem 2.15(i) (`main.tex` line 440)**: The intermediate display
  writes $\zeta(s_0)^s / \zeta(s)$, which follows directly once $((an+b)/(cn+d))^s$ is bounded below
  by $\zeta(s_0)^s$ from $(an+b)/(cn+d) > \zeta(s_0)$ (or using $\zeta(s_0)^{s_0} / \zeta(s)$ from
  the preceding line); [`LargeExponentIE2.lean`](Papers/arxiv_2110_00237/LargeExponentIE2.lean) verifies the reversal bound
  directly.

## Source & Attribution

- **Title**: Sums of divisors on arithmetic progressions
- **Authors**: Prapanpong Pongsriiam
- **Copyright**: Copyright © 2021 Prapanpong Pongsriiam (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2110.00237v1 (`arXiv:2110.00237v1`, `main.tex`, publication date `2021-10-01`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — https://creativecommons.org/licenses/by/4.0/ (full legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original source work is provided under CC BY 4.0 without warranties of any kind, as set forth in Section 5 (Disclaimer of Warranties and Limitation of Liability) of https://creativecommons.org/licenses/by/4.0/legalcode.
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2110_00237.lean` and `Papers/arxiv_2110_00237/*.lean`) and companion documentation (`README.md`) constitute an AI-generated formalization adapted from the source preprint, translating its mathematical definitions, theorems, corollaries, and examples into machine-checked Lean 4 code. No endorsement by, or affiliation with, the original author or copyright holders is implied.
- **Umbrella module**: [`Papers/arxiv_2110_00237.lean`](Papers/arxiv_2110_00237/)

## Mathematical Scope

This directory formalizes Section 2 (and the Section 1 display for $\sigma(30n+1) < \sigma(30n)$) of Prapanpong Pongsriiam (`arXiv:2110.00237v1`, `main.tex`, `2021-10-01`) **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no additional axioms and no open-conjecture hypotheses:

1. **Proportional progressions ($ad = bc$, Section 2.1)**: Positive scaling existence (Remark, line 111), two-sided ratio bounds for $\sigma_s(an+b) / \sigma_s(cn+d)$ across all $s \in \mathbb{R}$ (Theorem 2.1), and strict domination when $0 < a < c$ and $a \mid c$ (Example 2.2).
2. **Non-proportional progressions with $|s| \le 1$ (Section 2.2)**: Construction of the uniform Dirichlet-progression witness sequence $(n_k)$ independent of $s$ (`Papers.arxiv_2110_00237.apDivisorZeroSeq`), convergence of ratios to $0$ and `EReal` limits $\liminf = 0$ and $\limsup = \top$ for $s \in [0, 1]$ (Theorem 2.4) and $s \in [-1, 1]$ (Theorem 2.5), and infinitely many simultaneous sign changes on any finite subset of $[-1, 1]$ (Corollary 2.6).
3. **Always-dominated progressions for $|s| > 1$ (IE1, Section 2.3)**: Uniform zeta-ratio bounds for $|s| > 1$ (Theorem 2.9), eventual and $N = 1$ dominance for $a \neq c$ (Theorem 2.10, Theorem 2.11), and explicit $s_0 > 1$ criteria together with infinite families under $ad > bc$ (Theorem 2.12) and $ad < bc$ (Theorem 2.13).
4. **Single sign change for $|s| > 1$ (IE2, Section 2.4)**: Uniform-$s_0$ switching criteria and exact switching at $M + 1$ (Theorem 2.15), together with the reversed-direction existential corollaries (Corollary 2.17).
5. **Infinitely many sign changes for $s > 0$ (IE3, Section 2.5)**: Explicit prime threshold and consecutive sign changes (Theorem 2.19), and infinitely many sign changes along equal-step coprime progressions (Theorem 2.20).
6. **Prime-divisor counting functions $\omega$ and $\Omega$ (Section 2)**: Zero-limit subsequence and `EReal` `liminf = 0` / `limsup = ⊤` for $\omega(an+b)/\omega(cn+d)$ and $\Omega(an+b)/\Omega(cn+d)$ (Theorem 2.21, `main.tex` lines 597–617).
7. **Examples (Section 1 line 91, Example 2.7, Example 2.14, Example 2.18)**: Elementary finite prime-support proofs of $\sigma_1(30n+1) < \sigma_1(30n)$ and $\sigma_{-1}(30n+1) < \sigma_{-1}(30n)$ for all $1 \le n \le 10^7$ and $\sigma_1(2n+5) < \sigma_1(6n+17)$ for all $1 \le n \le 10^6$; a kernel-verified branch-and-bound proof of $\sigma_{1/2}(30n+1) < \sigma_{1/2}(30n)$ for all $1 \le n < 2338703$ (in particular all $1 \le n \le 10^6$) combined with the explicit reversal witness $m = 2338703$ establishing exact minimality at $s = 1/2$; all infinite-family claims; the $n \le 4$ vs. $n = 5$ switch at $s = 1/2$; the $s \ge 3$ domination results; the $s_0 = 2$ and $s \ge 16$ switching results together with every exact switching index $h(s)$ for $s \in \{2, 3, \dots, 12\}$ and all $s \ge 13$ in Example 2.18; and Lean counterexamples and repairs for two numerical discrepancies ($s = 0$ in Example 2.7 and $h(6)$ in Example 2.18) are proved under standard Lean axioms.

Throughout `main.tex` (line 81), $\mathbb{N}$ denotes the positive integers $\{1, 2, 3, \dots\}$; this convention is made explicit via `1 ≤ n` (or `0 < a`, `0 < c`) in all Lean signatures. The motivating $\varphi$-function theorems of Jarden, Newman, Martin, and Aldaz–Bravo–Gutiérrez–Ubis cited in Section 1 (`main.tex` lines 83–88) and the exploratory open problems in Section 2 are outside scope; for the two verified numerical discrepancies in the examples, see [Formalization Notes](#formalization-notes).

## Section-to-Module Mapping

All declarations in `Papers/arxiv_2110_00237/` live in `namespace Papers.arxiv_2110_00237`.

| Paper section / item (`arXiv:2110.00237v1`) | Module | Principal Lean declarations |
|:--- |:--- |:--- |
| Real-exponent $\sigma_s(n)$, abundancy bounds, and $\mathrm{Re}\,\zeta(s)$ bounds | [`PaperLib/NumberTheory/ArithmeticFunction/SigmaReal.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumberTheory/ArithmeticFunction/SigmaReal.lean) | `ArithmeticFunction.sigmaReal`, `ArithmeticFunction.isMultiplicative_sigmaReal`, `ArithmeticFunction.sigmaReal_mul_le_mul`, `ArithmeticFunction.rpow_mul_sigmaReal_le_sigmaReal_mul`, `ArithmeticFunction.sigmaReal_div_rpow_le_re_riemannZeta`, `ArithmeticFunction.sigma_one_div_lt_prod_of_small_primes`, `Real.tendsto_re_riemannZeta_atTop` |
| §2.1: $ad = bc$ (Theorem 2.1, Example 2.2) | [`CaseProportional.lean`](Papers/arxiv_2110_00237/CaseProportional.lean) | `exists_pos_scaling_of_mul_eq`, `sigmaReal_div_bounds_of_mul_eq`, `exists_bounds_sigmaReal_div_of_mul_eq`, `sigmaReal_mul_lt_of_dvd_of_lt`, `sigmaReal_two_mul_lt_four_mul` |
| §2.2: $\lvert s \rvert \le 1$ (Theorem 2.4, Theorem 2.5, Corollary 2.6) | [`SmallExponent.lean`](Papers/arxiv_2110_00237/SmallExponent.lean) | `apDivisorZeroSeq`, `apDivisorZeroSeq_spec`, `tendsto_sigmaReal_div_apDivisorZeroSeq_Icc_zero_one`, `sigmaReal_div_small_exp_zero_one`, `sigmaReal_div_small_exp_neg_one_one`, `infinite_simultaneous_sign_changes_Icc_neg_one_one` |
| §2.3: $\lvert s \rvert > 1$, IE1 (Theorem 2.9, Theorem 2.10, Theorem 2.11, Theorem 2.12, Theorem 2.13) | [`LargeExponentIE1.lean`](Papers/arxiv_2110_00237/LargeExponentIE1.lean) | `exists_bounds_sigmaReal_div_of_one_lt_abs`, `exists_threshold_sigmaReal_gt_of_lt`, `exists_s0_forall_ge_one_sigmaReal_gt`, `forall_sigmaReal_lt_of_ad_gt_bc`, `forall_sigmaReal_lt_of_ad_lt_bc` |
| §2.4: $\lvert s \rvert > 1$, IE2 (Theorem 2.15, Corollary 2.17) | [`LargeExponentIE2.lean`](Papers/arxiv_2110_00237/LargeExponentIE2.lean) | `sigmaReal_ie2_uniform_s0`, `sigmaReal_ie2_exact_switch_of_zeta_bounds`, `sigmaReal_ie2_exact_switch`, `exists_ap_ie2_gt_then_lt`, `exists_ap_ie2_gt_then_lt_exact` |
| §2.5: $\lvert s \rvert > 1$, IE3 (Theorem 2.19, Theorem 2.20) | [`LargeExponentIE3.lean`](Papers/arxiv_2110_00237/LargeExponentIE3.lean) | `sigmaReal_prime_pred_gt`, `sigmaReal_prime_lt_succ`, `infinite_sigmaReal_consecutive_sign_changes`, `infinite_sigmaReal_ap_sign_changes_same_step` |
| §2: Prime-factor counts $\omega, \Omega$ (Theorem 2.21, lines 597–617) | [`PrimeCountingDivisors.lean`](Papers/arxiv_2110_00237/PrimeCountingDivisors.lean) | `tendsto_omega_Omega_div_apDivisorZeroSeq`, `omega_Omega_div_small_exp` |
| §1 line 91 & Examples (Example 2.7, Example 2.14) | [`Examples.lean`](Papers/arxiv_2110_00237/Examples.lean) | `sigmaReal_neg_one_thirty_add_one_lt_thirty_le_1e7`, `sigmaReal_one_thirty_add_one_lt_thirty_le_1e7`, `infinite_sigmaReal_thirty_add_one_gt_thirty`, `sigmaReal_half_thirty_mul_2338703_gt`, `sigmaReal_zero_thirty_mul_829_eq`, `sigmaReal_zero_thirty_mul_12379_gt`, `sigmaReal_one_two_add_five_lt_six_add_seventeen_le_1e6`, `sigmaReal_half_two_add_five_switch`, `sigmaReal_ex39_ge_three` |
| Example 2.7 at $s = 1/2$ ($n < 2338703$ & minimality) | [`Example37Half.lean`](Papers/arxiv_2110_00237/Example37Half.lean) | `sigmaReal_half_thirty_add_one_lt_thirty_of_lt`, `sigmaReal_half_thirty_add_one_lt_thirty_le_1e6`, `isLeast_sigmaReal_half_thirty_reversal` |
| Example 2.18 ($s \ge 10$ & $h(6)$ repair) | [`ExampleA4.lean`](Papers/arxiv_2110_00237/ExampleA4.lean) | `sigmaReal_examA4_part1`, `sigmaReal_examA4_part2_ge_16`, `isLeast_ie2SwitchSet_of_thirteen_le`, `isLeast_ie2SwitchSet_twelve`, `isLeast_ie2SwitchSet_eleven`, `isLeast_ie2SwitchSet_ten`, `isLeast_ie2SwitchSet_six_9955` |
| Example 2.18 ($s \in \{2, 3, 4, 5, 7, 8, 9\}$) | [`ExampleA4Low.lean`](Papers/arxiv_2110_00237/ExampleA4Low.lean) | `isLeast_ie2SwitchSet_nine`, `isLeast_ie2SwitchSet_eight`, `isLeast_ie2SwitchSet_seven`, `isLeast_ie2SwitchSet_five`, `isLeast_ie2SwitchSet_four`, `isLeast_ie2SwitchSet_three`, `isLeast_ie2SwitchSet_two` |
| Umbrella module | [`Papers/arxiv_2110_00237.lean`](Papers/arxiv_2110_00237/) | Re-exports all ten modules above |
