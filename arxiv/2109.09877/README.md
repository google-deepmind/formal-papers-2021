# Proof of a Conjectural Supercongruence Modulo $p^5$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record two typographical discrepancies identified in Guo-Shuai Mao and Zhi-Wei Sun, *Proof of a conjectural supercongruence modulo $p^5$* (`arXiv:2109.09877v1`), together with machine-checked Lean 4 counterexamples to the literal printed expressions and formal proofs of the amended formulas.

---

### 1. Extraneous $n!^2$ Factor in Equation (3.14)

- **Source location**: `arXiv:2109.09877v1`, Section 3, Equation (3.14) (`main.tex`, line 496).
- **Note**: In the multi-line derivation of $G(n, k)$ for $1 \le k \le n$, the second display line (line 495) writes
  $$G(n, k) = \frac{n^2 \binom{2n}{n} \left(\frac{1}{2}\right)_n \left(\frac{1}{2}\right)_{n-1} \left(\frac{1}{2} + n\right)_k \binom{n}{k}}{2^{4n - 4 - 2k} \, n!^2 \left(\frac{1}{2} + n - k\right)_{k-1} (2n + 2k - 1) \binom{2k}{k}}.$$
  Substituting $\left(\frac{1}{2}\right)_n = \binom{2n}{n} n! / 4^n$ and $n \left(\frac{1}{2}\right)_{n-1} = \binom{2n-2}{n-1} n! / 4^{n-1}$ cancels the $n!^2$ factor between numerator and denominator. The third display line (line 496) inadvertently retains $n!^2$ in the denominator:
  $$G(n, k) = \frac{n \binom{2n}{n}^2 \binom{2n - 2}{n - 1} \left(\frac{1}{2} + n\right)_k \binom{n}{k}}{2^{8n - 6 - 2k} \, n!^2 \left(\frac{1}{2} + n - k\right)_{k-1} (2n + 2k - 1) \binom{2k}{k}}.$$
- **Counterexample**: At $n = 3, k = 1$ (corresponding to $p = 5$, $n = (p + 1)/2$, $k = 1 \le (p - 1)/2$), $G(3, 1) = \frac{675}{8192}$, whereas the expression with $n!^2 = 36$ in the denominator equals $\frac{75}{32768}$. Formalized in [`WZPair.lean`](Papers/arxiv_2109_09877/WZPair.lean) as `Papers.arxiv_2109_09877.not_wzG_eq_pochhammer_div_factorial_sq`.
- **Formalized statement**: Omitting $n!^2$ from the denominator yields the exact identity for all $1 \le k \le n$, formalized and proved in [`WZPair.lean`](Papers/arxiv_2109_09877/WZPair.lean) as `Papers.arxiv_2109_09877.wzG_eq_pochhammer` (and used in the subsequent congruence derivation).

---

### 2. Power of $p$ on the Bernoulli Term in Lemma 3.9

- **Source location**: `arXiv:2109.09877v1`, Section 3, Lemma 3.9 (`main.tex`, line 487).
- **Note**: For primes $p > 3$, the printed statement of Lemma 3.9 reads
  $$\sum_{k=1}^{(p-1)/2} G\!\left(\frac{p+1}{2}, k\right) \equiv (-1)^{\frac{p-1}{2}} p^2 \left(q_p(2) - p q_p(2)^2 + p^2 q_p(2)^3 + \frac{7}{8} p^3 B_{p-3}\right) \pmod{p^5}.$$
  Expanding the outer $p^2$ factor would make the Bernoulli term $\frac{7}{8} p^5 B_{p-3} \equiv 0 \pmod{p^5}$. In the proof of Lemma 3.9 (line 530), the authors derive the actual congruence
  $$\sum_{k=1}^{(p-1)/2} G\!\left(\frac{p+1}{2}, k\right) \equiv (-1)^{\frac{p-1}{2}} p^2 \left(q_p(2) - p q_p(2)^2 + p^2 q_p(2)^3 + \frac{7}{8} p^2 B_{p-3}\right) \pmod{p^5},$$
  giving $\frac{7}{8} p^4 B_{p-3}$ overall, and substitute this $\frac{7}{8} p^4 B_{p-3}$ term on line 538 to deduce Theorem 1.1. Thus $p^3$ on line 487 is a typographical slip for $p^2$.
- **Counterexample**: At the prime $p = 5 > 3$ (where $B_2 = \frac{1}{6}$ and $q_5(2) = 3$), $\sum_{k=1}^2 G(3, k) = \frac{2775}{8192}$, whereas the printed expression with $p^3 B_{p-3}$ inside $p^2(\cdots)$ equals $15825 + \frac{21875}{48}$, whose difference is not divisible by $5^5$. Formalized in [`WZCongruences.lean`](Papers/arxiv_2109_09877/WZCongruences.lean) as `Papers.arxiv_2109_09877.not_sum_wzG_half_succ_modEq_printed_five`.
- **Formalized statement**: Replacing the inner $p^3 B_{p-3}$ by $p^2 B_{p-3}$ restores the exact modulo-$p^5$ congruence for every prime $p > 3$, formalized and proved in [`MainTheorem.lean`](Papers/arxiv_2109_09877/MainTheorem.lean) as `Papers.arxiv_2109_09877.sum_wzG_half_succ_modEq`.

## Source & Attribution

- **Title**: *Proof of a conjectural supercongruence modulo $p^5$*
- **Author(s)**: Guo-Shuai Mao, Zhi-Wei Sun
- **Copyright**: Copyright © 2021 Guo-Shuai Mao, Zhi-Wei Sun (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.09877 (`arXiv:2109.09877v1`); arXiv math.NT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` constitute an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a complete Lean 4 formalization of Guo-Shuai Mao and Zhi-Wei Sun, *Proof of a conjectural supercongruence modulo $p^5$* (`arXiv:2109.09877v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

The main result (Theorem 1.1) resolves the $m = 1$ case of Z.-W. Sun's Conjecture 22 by proving that for every prime $p > 3$,
$$\sum_{n=0}^{(p-1)/2} \frac{6n + 1}{256^n} \binom{2n}{n}^3 \equiv p (-1)^{(p-1)/2} + (-1)^{(p-1)/2} \frac{7}{24} p^4 B_{p-3} \pmod{p^5},$$
where $B_{p-3}$ denotes the $(p - 3)$-rd Bernoulli number, sharpening Van Hamme's modulo-$p^4$ supercongruence (Eq. (1.1)).

## Canonical Carriers & Libraries Used

All statements are formulated directly on canonical `Mathlib` and `PaperLib` types:

- **Rational $p$-adic congruence & integrality**: `Rat.QModEq` and `Rat.IsModIntegral` (`PaperLib.NumberTheory.Supercongruence.PadicCongruence`).
- **Bernoulli numbers & Kummer/von Staudt integrality**: `bernoulli` (`Mathlib.NumberTheory.Bernoulli`), together with `PaperLib.NumberTheory.BernoulliPolynomial.SunDuality`, `PaperLib.NumberTheory.MultipleZeta.FiniteBernoulli`, and `PaperLib.NumberTheory.Padics.KubotaLeopoldt` (used in [`BernoulliPowerSum.lean`](Papers/arxiv_2109_09877/BernoulliPowerSum.lean) to establish `isModIntegral_bernoulli_of_lt`, `isModIntegral_bernoulli_of_not_dvd`, and Kummer's congruence).
- **Fermat quotients, Wolstenholme & harmonic congruences**: `harmonic` (`Mathlib.NumberTheory.Harmonic.Defs`), together with `PaperLib.NumberTheory.Supercongruence.Wolstenholme` and `PaperLib.NumberTheory.Supercongruence.MorleyCongruence` (providing `NumberTheory.fermatQuotientRat`, `NumberTheory.quadraticHarmonic`, and classical Wolstenholme/harmonic congruences).
- **Rising factorials & Morley's congruence**: `NumberTheory.ratPochhammer` and `NumberTheory.morley_central_choose_modEq` (`PaperLib.NumberTheory.Supercongruence.MorleyCongruence`).

## Section-to-Module Mapping

Note: In Section 2 of the compiled preprint, Remark 2.2 follows Lemma 2.1 and shares the section theorem counter, so the subsequent lemmas are numbered Lemmas 2.3–2.10.

| Paper Reference (`arXiv:2109.09877v1`) | Lean Module | Key Declarations |
|---|---|---|
| Section 1, Eq. (1.1) | [`MainTheorem.lean`](Papers/arxiv_2109_09877/MainTheorem.lean) | `van_hamme_supercongruence_modEq_pow_four` |
| Section 1, Sun Conj. 22 at $m = 1$ | [`MainTheorem.lean`](Papers/arxiv_2109_09877/MainTheorem.lean) | `sun_conj22_m_eq_one_modEq` |
| Section 1 & 3, Theorem 1.1, Eq. (1.3) | [`MainTheorem.lean`](Papers/arxiv_2109_09877/MainTheorem.lean) | `sum_wzF_zero_half_modEq_pow_five`, `supercongruence_modEq_pow_five`, `theorem_1_1_instance_five`, `theorem_1_1_instance_seven` |
| Section 2, Definition of $H(s_1, \ldots, s_k; n)$ (`main.tex` lines 189–193) | [`AlternatingHarmonic.lean`](Papers/arxiv_2109_09877/AlternatingHarmonic.lean) | `altHarmonicSum`, `altHarmonicDepth`, `altHarmonicWeight` |
| Section 2, Lemma 2.1, Eq. (2.1) | [`AlternatingLemmas.lean`](Papers/arxiv_2109_09877/AlternatingLemmas.lean) | `glaisher_choose_modEq` |
| Section 2, Lemma 2.3 | [`AlternatingLemmas.lean`](Papers/arxiv_2109_09877/AlternatingLemmas.lean) | `carlitz_central_choose_modEq` |
| Section 2, Lemma 2.4, Eq. (2.2) | [`PowerSumLemmas.lean`](Papers/arxiv_2109_09877/PowerSumLemmas.lean) | `lehmer_congruence` |
| Section 2, Lemma 2.5 | [`PowerSumLemmas.lean`](Papers/arxiv_2109_09877/PowerSumLemmas.lean) | `altHarmonicSum_replicate_pred_prime` |
| Section 2, Lemma 2.6 | [`AlternatingLemmas.lean`](Papers/arxiv_2109_09877/AlternatingLemmas.lean) | `altHarmonicSum_singleton_half_prime` |
| Section 2, Lemma 2.7 | [`PowerSumLemmas.lean`](Papers/arxiv_2109_09877/PowerSumLemmas.lean) | `altHarmonicSum_pair_pred_prime` |
| Section 2, Lemma 2.8 | [`AlternatingLemmas.lean`](Papers/arxiv_2109_09877/AlternatingLemmas.lean) | `altHarmonicSum_tauraso_congruences` |
| Section 2, Lemma 2.9 | [`PowerSumLemmas.lean`](Papers/arxiv_2109_09877/PowerSumLemmas.lean) | `altHarmonicSum_pair_half_prime_odd` |
| Section 2, Lemma 2.10, Eq. (2.3) | [`AlternatingLemmas.lean`](Papers/arxiv_2109_09877/AlternatingLemmas.lean) | `altHarmonicSum_one_neg_one_pred_prime` |
| Section 3, WZ pair $F(n, k), G(n, k)$, Eqs. (3.1), (3.2), (3.14) | [`WZPair.lean`](Papers/arxiv_2109_09877/WZPair.lean) | `wzF`, `wzG`, `wzF_sub_eq_wzG_sub`, `sum_wzF_zero_half_odd`, `wzG_eq_pochhammer_half`, `wzG_eq_pochhammer` |
| Section 3, Lemma 3.1 | [`WZCongruences.lean`](Papers/arxiv_2109_09877/WZCongruences.lean) | `wzF_half_pred_diag_modEq` |
| Section 3, Lemma 3.2 | [`HarmonicKernelSums.lean`](Papers/arxiv_2109_09877/HarmonicKernelSums.lean) | `sum_kernel_modEq_cube` |
| Section 3, Lemma 3.3 | [`HarmonicKernelSums.lean`](Papers/arxiv_2109_09877/HarmonicKernelSums.lean) | `sum_kernel_mul_harmonic_modEq_sq` |
| Section 3, Lemma 3.4 | [`HarmonicKernelSums.lean`](Papers/arxiv_2109_09877/HarmonicKernelSums.lean) | `sum_kernel_mul_harmonic_two_mul_modEq_sq` |
| Section 3, Lemma 3.5 | [`QuadraticKernelSums.lean`](Papers/arxiv_2109_09877/QuadraticKernelSums.lean) | `sum_kernel_mul_harmonic_sq_modEq` |
| Section 3, Lemma 3.6 | [`QuadraticKernelSums.lean`](Papers/arxiv_2109_09877/QuadraticKernelSums.lean) | `sum_kernel_mul_harmonic_mul_harmonic_two_mul_modEq` |
| Section 3, Lemma 3.7 | [`QuadraticKernelSums.lean`](Papers/arxiv_2109_09877/QuadraticKernelSums.lean) | `sum_kernel_mul_harmonic_two_mul_sq_modEq` |
| Section 3, Lemma 3.8 | [`QuadraticKernelSums.lean`](Papers/arxiv_2109_09877/QuadraticKernelSums.lean) | `sum_kernel_mul_altHarmonicSum_two_two_mul_modEq`, `sum_kernel_mul_altHarmonicSum_two_modEq` |
| Section 3, Lemma 3.9 | [`WZCongruences.lean`](Papers/arxiv_2109_09877/WZCongruences.lean), [`MainTheorem.lean`](Papers/arxiv_2109_09877/MainTheorem.lean) | `sum_wzG_half_succ_modEq_kernel_expansion`, `sum_wzG_half_succ_modEq` |

Supporting helper modules [`BernoulliPowerSum.lean`](Papers/arxiv_2109_09877/BernoulliPowerSum.lean) and [`QuadraticHarmonicSums.lean`](Papers/arxiv_2109_09877/QuadraticHarmonicSums.lean) provide the Bernoulli valuation guards, reciprocal power-sum evaluations, and auxiliary harmonic sum congruences modulo $p$ and $p^2$ used across Sections 2 and 3.
