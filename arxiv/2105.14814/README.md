# A Note on Terai's Conjecture Concerning the Exponential Diophantine Equation $x^{2}+b^{y}=c^{z}$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Refik Keskin and Zafer Şiar, *"A Note on Terai's Conjecture Concerning the Exponential Diophantine Equation $x^{2}+b^{y}=c^{z}$"* (`arXiv:2105.14814v1`, submitted 2021-05-31).

## Formalization Notes

Theorem 1, Lemmas 2–4, and Corollary 5 in `main.tex` (`arXiv:2105.14814v1`, which loads `tcilatex` with a shared theorem/lemma/corollary counter) hold as stated, with the standard positive-exponent assumption made explicit in Lemma 2. Four minor proof/prose discrepancies and implicit assumptions were noted during formalization:

1. **Section 3 (lines 255–262), parity assumption `2 ∣ y` in Lemma 2 and `2 ∣ d`**: After deriving `((p^r + q^r)/2)^2 + ((p^r - q^r)/2)^2 = (m^2 + n^2)^k`, Section 3 applies Lemma 2 (Mordell, 1969) with `x = (p^r + q^r)/2`, `y = (p^r - q^r)/2`, `z = m^2 + n^2`, and writes `m^2 + n^2 = c^2 + d^2` with `2 ∣ d` and `x + i y = (c + i d)^k`. However, Lemma 2 assumes `2 ∣ y`, whereas when `m` is even, `n` is odd, and `r = k = 1`, we have `y = (p^r - q^r)/2 = v` odd and `2 ∣ u = x`, so `d` is odd rather than even.
   - *Counterexample*: `Papers.arxiv_2105_14814.errata_section3_gaussian_even_imag_counterexample` (`Papers/arxiv_2105_14814/MainTheorem.lean`) exhibits the valid Theorem 1 input `(m, n) = (6, 1)` (`(a, b, c) = (12, 35, 37)`, `p = 7`, `q = 5`) and the solution `(12, 2, 2)` (`r = k = 1`), where `2 ∤ (7 - 5)/2` and no `c, d : ℤ` with `2 ∣ d` satisfy `⟨6, 1⟩ = ⟨c, d⟩^1`.
   - *Repair*: `exists_gaussian_odd_pow_of_mordell` (`Papers/arxiv_2105_14814/MainTheorem.lean`) handles both `2 ∣ v` and `2 ∣ u` (rotating by `i = ω^k` when `2 ∣ u`) to produce coprime `c, d : ℤ` with `m^2 + n^2 = c^2 + d^2` and `⟨u, v⟩ = ⟨c, d⟩^k`, after which the oddness of `c ± d` needed on lines 307–309 follows directly from `Odd (c^2 + d^2)` without `2 ∣ d`.

2. **Abstract (lines 52–54) and Section 1 (lines 89–92), equivalence with `b` a product of two primes**: The abstract and introduction state *"we prove that Terai's conjecture is true when `b` is a product of two primes and `c ≡ 5 (mod 8)`. That is, we prove that [Theorem 1]"*, whereas Theorem 1 explicitly assumes `m + n` and `m - n` are both prime. Under `(a, b, c) = (2mn, m^2 - n^2, m^2 + n^2)`, a product of two primes `b = (m + n)(m - n)` can also arise with `m - n = 1` and `m + n = p q`.
   - *Counterexample*: `Papers.arxiv_2105_14814.errata_intro_two_primes_not_euclid_primes_counterexample` (`Papers/arxiv_2105_14814/MainTheorem.lean`) exhibits `(m, n) = (11, 10)`, yielding the positive primitive Pythagorean triple `(220, 21, 221)` with `2 ∣ 220`, `21 = 3 · 7` a product of two primes, and `221 ≡ 5 (mod 8)`, while neither `m + n = 21` nor `m - n = 1` is prime.
   - *Repair*: Theorem 1 (`eq_two_mul_and_two_of_sq_add_pow_eq_pow` and `teraiPythagoreanConjectureFor_euclid`) is proved under its stated hypotheses that both `m + n` and `m - n` are prime.

3. **Section 3 (line 218), Jacobi-symbol display sign typo**: Line 218 writes `(-(2n^2)^r / (m^2 + n^2)) = -(2 / (m^2 + n^2))^r = (-1)^r`, inserting an extraneous leading minus sign because `(-1 / (m^2 + n^2)) = +1` for `m^2 + n^2 ≡ 5 (mod 8)` and `-(2 / (m^2 + n^2))^r = -(-1)^r`.
   - *Counterexample*: `Papers.arxiv_2105_14814.errata_section3_jacobi_sign_typo` (`Papers/arxiv_2105_14814/MainTheorem.lean`) verifies at `(m, n, r) = (5, 2, 1)` that `jacobiSym (-((2 * 2^2)^1)) 29 = (jacobiSym 2 29)^1` while `-(jacobiSym 2 29)^1 ≠ (-1)^1`.

4. **Section 2 (lines 112–133), positive exponent in Lemma 2 (Mordell, 1969)**: Mordell's Gaussian-integer parametrization (`mordell_sq_add_sq_eq_pow` in `Papers/arxiv_2105_14814/Preliminaries.lean`) makes explicit the standard positive-exponent condition $0 < m$ so that $z > 0$ is genuinely a sum of two squares $u^2 + v^2$ (at $m = 0$, $1^2 + 0^2 = 3^0$ while $z = 3$ is not a sum of two squares).

## Source & Attribution

- **Title**: *A Note on Terai's Conjecture Concerning the Exponential Diophantine Equation $x^{2}+b^{y}=c^{z}$*
- **Author(s)**: Refik Keskin, Zafer Şiar
- **Copyright**: Copyright © 2021 Refik Keskin, Zafer Şiar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.14814 (`arXiv:2105.14814v1`, submitted 2021-05-31); arXiv math.NT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Let $(a, b, c)$ be a positive primitive Pythagorean triple with $a$ even and $b$ odd (`PythagoreanTriple.IsPosPrimitive` with `2 ∣ a`). Terai's (1993) conjecture (`Nat.TeraiPythagoreanConjecture`, specialized per triple by `Nat.TeraiPythagoreanConjectureFor a b c`) predicts that the exponential Diophantine equation

$$x^2 + b^y = c^z$$

has $(x, y, z) = (a, 2, 2)$ as its unique solution in positive integers. Under Euclid's parametrization $(a, b, c) = (2 m n, m^2 - n^2, m^2 + n^2)$ with coprime $m > n > 0$ of opposite parity, Keskin and Şiar prove Terai's conjecture when $c = m^2 + n^2 \equiv 5 \pmod{8}$ and both factors $m + n$ and $m - n$ of $b = m^2 - n^2 = (m + n)(m - n)$ are prime numbers.

All definitions, preliminary lemmas (Lemma 2 of Mordell 1969, Lemma 3 of Zhu–Le–Togbé 2012, and Lemma 4 of Cohn 1996, relying on the unified Bilu–Hanrot–Voutier 2001 / Abouzaid 2006 primitive divisor megatheorem `LehmerSequence.biluHanrotVoutier_ge_five` from `PaperLib`), Corollary 5, and Theorem 1 of `arXiv:2105.14814v1` are formalized in Lean.

## Module Structure & Source Mapping

All paper-specific declarations reside in `namespace Papers.arxiv_2105_14814` across the modules below:

| Paper Section & Item (`arXiv:2105.14814v1`) | Module | Main Lean Declarations |
|:--- |:--- |:--- |
| Section 1, Euclid parametrization (lines 83–88) | `Papers/arxiv_2105_14814/Preliminaries.lean` | `exists_euclid_of_isPosPrimitive`, `isPosPrimitive_of_euclid` |
| Section 2, Lemma 2 (Mordell, 1969) | `Papers/arxiv_2105_14814/Preliminaries.lean` | `mordell_sq_add_sq_eq_pow` |
| Section 2, Lemma 3 (Zhu–Le–Togbé, 2012) | `Papers/arxiv_2105_14814/Preliminaries.lean` | `zhu_le_togbe_sq_add_prime_even_pow_ne_two_mul_pow` |
| Section 2, Lemma 4 (Cohn, 1996) | `Papers/arxiv_2105_14814/Preliminaries.lean` | `cohn_two_mul_pow_eq_sq_add_one_iff` |
| Section 2, Corollary 5 | `Papers/arxiv_2105_14814/Preliminaries.lean` | `pow_ne_sq_add_succ_sq_of_odd` |
| Section 3, Jacobi parity & Euclid step | `Papers/arxiv_2105_14814/MainTheorem.lean` | `exists_even_exponents_and_odd_euclid` |
| Section 3, Prime-power splitting | `Papers/arxiv_2105_14814/MainTheorem.lean` | `not_sub_eq_one_of_prime_add_sub`, `sub_and_add_eq_prime_pow_and_pow_sum` |
| Section 3, Gaussian formulas & congruences | `Papers/arxiv_2105_14814/MainTheorem.lean` | `exists_gaussian_parametrization_and_two_mul_prime_pow`, `gaussian_dvd_prime_pow_and_abs_sq_sub_sq` |
| Section 3, Geometric sum & exponent collapse | `Papers/arxiv_2105_14814/MainTheorem.lean` | `sub_sq_dvd_odd_exp_of_gt_one`, `not_gt_one_and_gt_one_exponents`, `exponents_eq_one` |
| Section 1, Theorem 1 & Terai specialization | `Papers/arxiv_2105_14814/MainTheorem.lean` | `eq_two_mul_and_two_of_sq_add_pow_eq_pow`, `teraiPythagoreanConjectureFor_euclid` |
| Concrete intended-domain witnesses | `Papers/arxiv_2105_14814/MainTheorem.lean` | `teraiPythagoreanConjectureFor_20_21_29`, `teraiPythagoreanConjectureFor_12_35_37`, `teraiPythagoreanConjectureFor_36_77_85` |
| Formalization notes counterexamples | `Papers/arxiv_2105_14814/MainTheorem.lean` | `errata_section3_gaussian_even_imag_counterexample`, `errata_intro_two_primes_not_euclid_primes_counterexample`, `errata_section3_jacobi_sign_typo` |

### Intended-Domain Witnesses

- `teraiPythagoreanConjectureFor_20_21_29`: $(m, n) = (5, 2)$ (odd $m$, even $n$), establishing Terai's conjecture for $(20, 21, 29)$ with $b = 3 \cdot 7 = 21$ and $c = 29 \equiv 5 \pmod{8}$.
- `teraiPythagoreanConjectureFor_12_35_37`: $(m, n) = (6, 1)$ (even $m$, odd $n$), establishing Terai's conjecture for $(12, 35, 37)$ with $b = 5 \cdot 7 = 35$ and $c = 37 \equiv 5 \pmod{8}$.
- `teraiPythagoreanConjectureFor_36_77_85`: $(m, n) = (9, 2)$, establishing Terai's conjecture for $(36, 77, 85)$ where both $b = 7 \cdot 11 = 77$ and $c = 5 \cdot 17 = 85 \equiv 5 \pmod{8}$ are composite (lying outside prime and prime-power special cases).
