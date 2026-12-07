# On some new families of $k$-Mersenne and generalized $k$-Gaussian Mersenne numbers and their polynomials (`arXiv:2111.09592v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete, `sorry`-free Lean 4 formalization of Munesh Kumari, Jagmohan
Tanti, and Kalika Prasad's paper *On some new families of $k$-Mersenne and generalized
$k$-Gaussian Mersenne numbers and their polynomials* (`arXiv:2111.09592v1`, 2021-11-18), verified
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record statement and typographical discrepancies identified in the compiled LaTeX
source `MersenneSequence.tex` of `arXiv:2111.09592v1` (2021-11-18),
together with the corresponding Lean counterexamples and amended statements in
`namespace Papers.arxiv_2111_09592`.

### 1. Characteristic Equations (Section 1, Eq. (1.2), and Section 2.2, Eq. (2.5))

- **Compiled source location (`arXiv:2111.09592v1`)**:
  - `MersenneSequence.tex`, line 58 (``, Eq. (1.2)): $\lambda^2 - 3\lambda + 2\lambda = 0$.
  - `MersenneSequence.tex`, line 223 (``, Eq. (2.5)): $\lambda^2 - 3x\lambda + 2\lambda = 0$.
- **Observation**: Both displayed characteristic equations carry an extra factor of $\lambda$ on the
  constant term $+2$. For the recurrences $M_{n+2} = 3 M_{n+1} - 2 M_n$ and
  $M_{n+2}(x) = 3x M_{n+1}(x) - 2 M_n(x)$, the characteristic equations whose roots are
  $\lambda_1 = 2, \lambda_2 = 1$ and $\lambda_{1,2}(x) = (3x \pm \sqrt{9x^2 - 8})/2$ (as stated on
  line 230) are $\lambda^2 - 3\lambda + 2 = 0$ and $\lambda^2 - 3x\lambda + 2 = 0$.
- **Counterexamples and amended statements**:
  - `mersenneCharPoly_typo_not_root_two` (`MersenneNumbers.lean`) verifies $2^2 - 3(2) + 2(2) \ne 0$,
    while `charPoly_orderTwo_eq_mersenneCharPoly` and `mersenneCharPoly_eval_eq_zero_iff` verify
    $\lambda^2 - 3\lambda + 2 = 0$ has root set $\{2, 1\}$.
  - `mersennePoly_char_typo_counterexample` (`MersennePolynomials.lean`) verifies at $x = 1$ that
    $\lambda_1(1) = 2$ does not satisfy $\lambda^2 - 3x\lambda + 2\lambda = 0$, while
    `mersennePolyRoot1_char_eq` and `mersennePolyRoot2_char_eq` establish
    $\lambda_i(x)^2 - 3x\lambda_i(x) + 2 = 0$ for all $x \in \mathbb{C}$.

### 2. Missing Factor $x$ in Section 2.2 Enumerated Relations (3) and (6)

- **Compiled source location (`arXiv:2111.09592v1`)**:
  - `MersenneSequence.tex`, lines 332 and 335 (Section 2.2 enumerated items 3 and 6):
    $M_{2n+1}^{(2)}(x) = 3 M_{2n}^{(2)}(x) - 2 M_{2n-1}^{(2)}(x)$ and
    $M_{3n+1}^{(3)}(x) = 3 M_{3n}^{(3)}(x) - 2 M_{3n-1}^{(3)}(x)$.
- **Observation**: Unlike Theorem 2.7 immediately below (`MersenneSequence.tex`, line 347:
  $M_{sn+1}^{(s)}(x) = 3x M_{sn}^{(s)}(x) - 2 M_{sn-1}^{(s)}(x)$), items 3 and 6 omit the factor $x$
  multiplying $3 M_{2n}^{(2)}(x)$ and $3 M_{3n}^{(3)}(x)$. At $n = 1$, both left-hand sides equal
  $3x$ whereas both $x$-omitted right-hand sides equal the constant polynomial $3$.
- **Counterexamples and amended statements**:
  - `genMersennePoly_two_recurrence_typo_counterexample`,
    `genMersennePoly_two_recurrence_typo_counterexample_complex`,
    `genMersennePoly_three_recurrence_typo_counterexample`, and
    `genMersennePoly_three_recurrence_typo_counterexample_complex` (`MersennePolynomials.lean`)
    disprove the $x$-omitted identities at $n = 1$ over $\mathbb{Z}[X]$ and $\mathbb{C}[X]$.
  - `genMersennePoly_two_recurrence` and `genMersennePoly_three_recurrence` prove the sharp
    identities with $3 X$ for all $n \ge 1$.

### 3. Single-Block Bound on $a$ in Generalized Cassini Identities (Theorems 2.4, 2.9, 3.9, 3.15)

- **Compiled source location (`arXiv:2111.09592v1`)**:
  - `MersenneSequence.tex`, Theorem 2.4 (lines 190–196), Theorem 2.9 (lines 380–386), Theorem 3.9
    (lines 608–614), and Theorem 3.15 (lines 778–784).
- **Observation**: Each theorem splits into two branches ($a = 1$ and $a \ne 1$) without restricting
  the non-negative integer shift $a$ to a single $k$-block $0 \le a \le k$. Because
  $nk + (qk + 1) = (n + q)k + 1$, the Cassini combination is nonzero whenever $a \equiv 1 \pmod k$
  (for instance at $n = 2, k = 2, a = 3 \ne 1$, where $M_7^{(2)} M_5^{(2)} - (M_6^{(2)})^2 = -196$).
  In addition, lines 610 and 780 omit the superscript $(k)$ on the squared term $GM_{nk+a-1}^2$,
  which is written $(GM_{nk+a-1}^{(k)})^2$ in the accompanying proofs (lines 619, 625, 789, 796).
- **Counterexamples and amended statements**:
  - Counterexamples at $n = 2, k = 2, a = 3$: `genMersenne_cassini_unbounded_counterexample`
    (`MersenneNumbers.lean`), `genMersennePoly_cassini_unbounded_counterexample`
    (`MersennePolynomials.lean`), `genGaussMersenne_cassini_unbounded_counterexample`
    (`GaussianMersenne.lean`), and `genGaussMersennePoly_cassini_unbounded_counterexample` (plus
    `genGaussMersennePoly_cassini_missing_superscript_counterexample` at $n = 2, k = 2, a = 2$ in
    `GaussianMersennePolynomials.lean`).
  - Repaired single-block theorems ($0 \le a \le k$) and unrestricted periodic characterizations
    ($\forall a \in \mathbb{N}$): `genMersenne_cassini` / `genMersenne_cassini_general`,
    `genMersennePoly_cassini` / `genMersennePoly_cassini_general`, `genGaussMersenne_cassini` /
    `genGaussMersenne_cassini_general`, and `genGaussMersennePoly_cassini` /
    `genGaussMersennePoly_cassini_general`.

### 4. Exponent Shift in Shifted Gaussian $k = 2$ Cassini Identities (Theorems 3.8 and 3.14)

- **Compiled source location (`arXiv:2111.09592v1`)**:
  - `MersenneSequence.tex`, Theorem 3.8 (lines 596–607):
    $GM_{2(n+m-1)}^{(2)} - GM_{n+m} GM_{n+m-2} = (2^{n+m-1} - 2^{n+m-2}) + i(3 \cdot 2^{n+m-2})$.
  - `MersenneSequence.tex`, Theorem 3.14 (lines 764–777):
    $GM_{2(n+m-1)}^{(2)}(x) - GM_{n+m}(x) GM_{n+m-2}(x) = (2^{n+m-1} - 2^{n+m-2}) + i(x \cdot 3 \cdot 2^{n+m-2})$.
- **Observation**: Both proofs substitute $N = n + m - 1$ ($n + m > 1$) into the Gaussian Cassini
  identities (Theorems 3.3 and 3.11), where the powers of $2$ are $2^{N-1}$ and $2^{N-2}$. Under
  $N = n + m - 1$, these exponents evaluate to $N - 1 = n + m - 2$ and $N - 2 = n + m - 3$ rather
  than $n + m - 1$ and $n + m - 2$ (making the printed right-hand sides larger by a factor of $2$;
  for example at $n = 2, m = 1$, $GM_4^{(2)} - GM_3 GM_1 = 1 + 3i \ne 2 + 6i$).
- **Counterexamples and amended statements**:
  - `genGaussMersenne_two_sub_mul_typo_counterexample` (`GaussianMersenne.lean`) and
    `genGaussMersennePoly_two_sub_mul_typo_counterexample` (`GaussianMersennePolynomials.lean`)
    disprove the unshifted formulas at $n = 2, m = 1$.
  - `genGaussMersenne_two_sub_mul` and `genGaussMersennePoly_two_sub_mul` establish the exact
    identities with exponents $n + m - 2$ and $n + m - 3$ for all $n, m \ge 0$ with $n + m > 1$.

### 5. Isolated Entries in Tables 3 and 4 (Sections 3.2 and 3.4)

- **Compiled source location (`arXiv:2111.09592v1`)**:
  - `MersenneSequence.tex`, Table 3, line 560 ($GM_3^{(5)}$ printed as $-i/4$), and Table 4, line
    729 ($GM_3^{(5)}(x)$ printed as $-i/4$) and line 733 ($GM_5^{(2)}(x)$ printed as
    $(27x^3 - 3x^2 - 6x) + i(18x^2 - 2)$).
- **Observation**: For $n = 3, k = 5$ ($3 = 0 \cdot 5 + 3$), $GM_3^{(5)} = GM_0^2 GM_1^3 =
  (-i/2)^2 = -1/4$ (and likewise $GM_3^{(5)}(x) = -1/4$). For $n = 5, k = 2$ ($5 = 2 \cdot 2 + 1$),
  $GM_5^{(2)}(x) = GM_2(x) GM_3(x) = (3x + i)(9x^2 - 2 + 3ix) = (27x^3 - 9x) + i(18x^2 - 2)$.
- **Counterexamples and amended statements**:
  - `genGaussMersenne_five_three` and `genGaussMersenne_five_three_ne_paper_typo`
    (`GaussianMersenne.lean`); `genGaussMersennePoly_five_three`,
    `genGaussMersennePoly_five_three_ne_paper_typo`, `genGaussMersennePoly_two_five`, and
    `genGaussMersennePoly_two_five_ne_paper_typo` (`GaussianMersennePolynomials.lean`).

## Source & Attribution

- **Title**: *On some new families of $k$-Mersenne and generalized $k$-Gaussian Mersenne numbers and their polynomials*
- **Author(s)**: Munesh Kumari, Jagmohan Tanti, Kalika Prasad
- **Copyright**: Copyright © 2021 Munesh Kumari, Jagmohan Tanti, Kalika Prasad (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.09592 (formalized version: `arXiv:2111.09592v1`, 2021-11-18; `MersenneSequence.tex`); arXiv math.NT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

All definitions, propositions, theorems, low-index evaluation tables, and enumerated identities in
Sections 1, 2, and 3 of `arXiv:2111.09592v1` are formalized under standard Lean axioms inside
`namespace Papers.arxiv_2111_09592` (with zero custom axioms and zero external megatheorems):

1. **Classical Mersenne and Generalized $k$-Mersenne Numbers (`MersenneNumbers.lean`)**:
   - The recursive integer sequence $M_0 = 0$, $M_1 = 1$, $M_{n+2} = 3 M_{n+1} - 2 M_n$
     (`mersenneSeq`), identified both with `Mathlib`'s `mersenne` ($2^n - 1$) and with the Lucas
     sequence `LinearRecurrence.lucasU 3 2`.
   - Characteristic polynomial $\lambda^2 - 3\lambda + 2 = 0$, Binet formula $M_n = 2^n - 1^n$,
     Cassini's identity $M_n^2 - M_{n+1} M_{n-1} = 2^{n-1}$, and both formal (`PowerSeries ℚ`) and
     analytic (`HasSum` / `tsum` over `ℝ` and `ℂ` for $|x| < 1/2$) generating functions.
   - Generalized $k$-Mersenne numbers $M_n^{(k)} = (2^s - 1^s)^{k-r} (2^{s+1} - 1^{s+1})^r$ for
     $n = sk + r$ ($0 \le r < k$), Table 1, $k = 1, 2, 3$ specializations, three-term step
     relation, consecutive $k$-th power difference, shifted $k = 2$ Cassini identity, and both
     single-block ($a \le k$) and unrestricted periodic ($a \in \mathbb{N}$) generalized Cassini
     identities.
2. **Mersenne and Generalized $k$-Mersenne Polynomials (`MersennePolynomials.lean`)**:
   - Mersenne polynomials $M_0(X) = 0$, $M_1(X) = 1$, $M_{n+2}(X) = 3 X M_{n+1}(X) - 2 M_n(X)$
     over any commutative ring $R$ (`mersennePoly`), functoriality under ring homomorphisms, and
     identification with `LinearRecurrence.lucasU (3 * X) 2`.
   - Complex characteristic roots $\lambda_{1,2}(x) = (3x \pm \sqrt{9x^2 - 8}) / 2$, universal
     division-free Binet formulas, quotient Binet evaluation away from $9x^2 - 8 = 0$, and the
     polynomial Cassini identity $M_n(X)^2 - M_{n+1}(X) M_{n-1}(X) = 2^{n-1}$.
   - Generalized $k$-Mersenne polynomials $M_n^{(k)}(X)$ (`genMersennePoly`), complex Binet
     quotient product evaluation, Table 2, $k = 1, 2, 3$ identities, step relation, power
     difference, and generalized Cassini identities.
3. **Gaussian Mersenne and Generalized $k$-Gaussian Mersenne Numbers (`GaussianMersenne.lean`)**:
   - Gaussian Mersenne numbers $GM_0 = -i/2$, $GM_1 = 1$, $GM_{k+2} = 3 GM_{k+1} - 2 GM_k$ in
     $\mathbb{C}$ (`gaussMersenne`), decomposition $GM_{k+1} = M_{k+1} + i M_k$, Binet formulas
     $GM_n = (2^n - 1) + i(2^{n-1} - 1)$ (valid down to $n = 0$ via integer powers), Catalan's,
     Cassini's, and D'Ocagne's identities, and formal (`PowerSeries ℂ`) and analytic (`‖z‖ < 1/2`)
     generating functions.
   - Generalized $k$-Gaussian Mersenne numbers $GM_n^{(k)}$ (`genGaussMersenne`), Table 3,
     $k = 1, 2, 3$ specializations, step relation, power-difference identity, shifted $k = 2$
     Cassini identity, and generalized Cassini identities.
4. **Gaussian Mersenne and Generalized $k$-Gaussian Mersenne Polynomials (`GaussianMersennePolynomials.lean`)**:
   - Evaluation bridges at $X = 1$ (`mersennePoly_eval_one_eq_mersenneSeq`,
     `genMersennePoly_eval_one_eq_genMersenne`, `gaussMersennePoly_eval_one`).
   - Gaussian Mersenne polynomials $GM_0(X) = -i/2$, $GM_1(X) = 1$,
     $GM_{k+2}(X) = 3 X GM_{k+1}(X) - 2 GM_k(X)$ in $\mathbb{C}[X]$ (`gaussMersennePoly`),
     decomposition $GM_{k+1}(X) = M_{k+1}(X) + i M_k(X)$, Binet formulas for all $n \in \mathbb{N}$,
     and Cassini's identity.
   - Generalized $k$-Gaussian Mersenne polynomials $GM_n^{(k)}(X)$ (`genGaussMersennePoly`), Binet
     product evaluation, Table 4, $k = 1, 2, 3$ specializations, step relation, power difference,
     and shifted and generalized Cassini identities.

Several statement and typographical discrepancies noted during formalization (see
`## Formalization Notes`) are accompanied by concrete counterexamples to the unedited expressions
together with proofs of the amended identities.

## Section-to-Module Mapping

| Paper Section (`MersenneSequence.tex`) | Lean Module | Key Declarations (`Papers.arxiv_2111_09592`) |
|:--- |:--- |:--- |
| §1 Introduction (``, ``, ``, Thms. 1.1–1.2) | [`MersenneNumbers.lean`](Papers/arxiv_2111_09592/MersenneNumbers.lean) | `mersenneSeq`, `mersenneSeq_eq_natCast_mersenne`, `mersenneCharPoly`, `mersenneSeq_binet`, `mersenneSeq_cassini`, `mersennePowerSeries`, `hasSum_mersenneSeq_mul_pow_real` |
| §2.1 Generalized $k$-Mersenne numbers (``, ``, Table 1, Prop. 1, Thms. 2.1–2.4) | [`MersenneNumbers.lean`](Papers/arxiv_2111_09592/MersenneNumbers.lean) | `existsUnique_mersenne_div_mod`, `genMersenne`, `genMersenne_eq_mersenneSeq_pow`, `genMersenne_mul`, `genMersenne_mul_add_one`, `mersenneSeq_succ_pow_sub_pow`, `genMersenne_two_sub_mul`, `genMersenne_cassini`, `genMersenne_cassini_general` |
| §2.2 Mersenne & $k$-Mersenne polynomials (``, ``, ``, ``, Table 2, Prop. 2, Thms. 2.5–2.9) | [`MersennePolynomials.lean`](Papers/arxiv_2111_09592/MersennePolynomials.lean) | `mersennePoly`, `mersennePolyRoot1`, `mersennePolyRoot2`, `mersennePoly_eval_binet`, `mersennePoly_cassini`, `genMersennePoly`, `genMersennePoly_eval_binet`, `genMersennePoly_mul`, `genMersennePoly_mul_add_one`, `mersennePoly_succ_pow_sub_pow`, `genMersennePoly_cassini` |
| §3.1 Gaussian Mersenne numbers (``, Thms. 3.1–3.5) | [`GaussianMersenne.lean`](Papers/arxiv_2111_09592/GaussianMersenne.lean) | `gaussMersenne`, `gaussMersenne_binet`, `gaussMersenne_eq_two_zpow`, `gaussMersenne_catalan`, `gaussMersenne_cassini`, `gaussMersenne_docagne`, `gaussMersennePowerSeries`, `hasSum_gaussMersenne_mul_pow` |
| §3.2 Generalized $k$-Gaussian Mersenne numbers (``, ``, Table 3, Prop. 3, Thms. 3.6–3.9) | [`GaussianMersenne.lean`](Papers/arxiv_2111_09592/GaussianMersenne.lean) | `genGaussMersenne`, `genGaussMersenne_eq_gaussMersenne_pow`, `genGaussMersenne_mul`, `genGaussMersenne_mul_add_one`, `gaussMersenne_succ_pow_sub_pow`, `genGaussMersenne_two_sub_mul`, `genGaussMersenne_cassini` |
| §3.3 Gaussian Mersenne polynomials (``, Thms. 3.10–3.11) | [`GaussianMersennePolynomials.lean`](Papers/arxiv_2111_09592/GaussianMersennePolynomials.lean) | `gaussMersennePoly`, `gaussMersennePoly_add_two_eq_mersennePoly`, `gaussMersennePoly_eval_binet`, `gaussMersennePoly_cassini` |
| §3.4 Generalized $k$-Gaussian Mersenne polynomials (``, ``, Table 4, Prop. 4, Thms. 3.12–3.15) | [`GaussianMersennePolynomials.lean`](Papers/arxiv_2111_09592/GaussianMersennePolynomials.lean) | `genGaussMersennePoly`, `genGaussMersennePoly_eval_binet`, `genGaussMersennePoly_mul`, `genGaussMersennePoly_mul_add_one`, `gaussMersennePoly_succ_pow_sub_pow`, `genGaussMersennePoly_two_sub_mul`, `genGaussMersennePoly_cassini` |
| Root umbrella | [`../arxiv-2111.09592.lean`](Papers/arxiv_2111_09592/) | Re-exports all four modules above |
