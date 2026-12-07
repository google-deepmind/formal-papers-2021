# On sparsity of representations of polynomials as linear combinations of exponential functions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Dragos Ghioca, Alina Ostafe, Sina Saleh, and Igor E. Shparlinski,
*On sparsity of representations of polynomials as linear combinations of exponential functions*.

## Formalization Notes

All references below are to the compiled LaTeX manuscript `main.tex`
(Dragos Ghioca, Alina Ostafe, Sina Saleh, and Igor E. Shparlinski, *On sparsity of representations
of polynomials as linear combinations of exponential functions*, `arXiv:2102.01949v1`, *J. Lond. Math.
Soc.* 2022, DOI `10.1112/jlms.12554`).

---

### 1. Note

#### 1.1 Exponential sum denominator in Appendix A (Lemma A.1)

- **Source location**: `main.tex`, lines 1707–1721
  (Lemma A.1, Appendix A).
- **Literal statement**: For $a \in \mathbb{Z}$, $\vartheta \in \mathbb{Z}$ with $\vartheta \ge 2$,
  a prime $\ell$ with $t = \tau_\ell(\vartheta)$, and $\gcd(\ell, a\vartheta) = 1$,
  $$\left| \sum_{k=1}^{t} \mathbf{e}\!\left(\frac{a \vartheta^k}{t}\right) \right| \le \ell^{1/2}.$$
- **Note**: The phase denominator inside $\mathbf{e}(\cdot)$ is printed as $t$ rather than
  $\ell$. When $\ell = 17$, $\vartheta = 2$, and $a = 1$, all hypotheses hold ($\ell$ is prime,
  $\vartheta \ge 2$, $\gcd(17, 2) = 1$, and $t = \tau_{17}(2) = 8$), yet
  $2^3 \equiv 2^4 \equiv \cdots \equiv 2^8 \equiv 0 \pmod{8}$, so
  $$\sum_{k=1}^{8} \mathbf{e}\!\left(\frac{2^k}{8}\right) = i + (-1) + 1 + 1 + 1 + 1 + 1 + 1 = 5 + i,$$
  which has modulus $\sqrt{26} > \sqrt{17}$. (Whenever $t = \tau_\ell(\vartheta)$ divides
  $\vartheta^k$ for small $k$—for instance, when $\vartheta = 2$ and $t$ is a power of $2$—the
  tail terms $\mathbf{e}(a \vartheta^k / t)$ all equal $1$ and add constructively; the intended
  denominator $\ell$ is what is cited from [Kor72, Lemma 2] and used in the proof of
  Lemma A.2 on lines 1744–1754.)
- **Lean counterexample**: `Papers.arxiv_2102_01949.counterexample_lem_exp_sum_denom_t` in
  [`ExpCongruences.lean`](Papers/arxiv_2102_01949/ExpCongruences.lean).
- **Amended formal statement**: `Papers.arxiv_2102_01949.norm_sum_exp_pow_div_prime_le_sqrt` in
  [`ExpCongruences.lean`](Papers/arxiv_2102_01949/ExpCongruences.lean) proves the bound with the intended denominator
  $\ell$.

#### 1.2 Hypothesis `g ≥ 1` vs `g ≥ 2` in Section 3.1 (Lemma 3.1, Lemma 3.2)

- **Source location**: `main.tex`, lines 776–801
  (Lemma 3.1 and Lemma 3.2, Section 3.1).
- **Literal statement**: Both lemmas state "for any fixed $\alpha \ge 1/2$ satisfying equation (3.1)
  and any fixed integer $g \ge 1$" that $\gg z / \log z$ primes $\ell \le z$ satisfy
  $\tau_\ell(g) \ge \ell^\alpha$ (Lemma 3.1), and that dense sets $\mathcal{L}_z$
  of primes satisfy $P(\ell - 1) \ge z^\alpha$ and $P(\ell - 1) \mid \tau_\ell(g)$
  (Lemma 3.2).
- **Note**: Section 3.1 introduces the multiplicative order $\tau_\ell(g)$ for an integer
  $g \ge 2$ (line 751), whereas the two lemma statements widen the bound to $g \ge 1$. At $g = 1$,
  $\tau_\ell(1) = 1$ for every prime $\ell$, so for every $\alpha \ge 1/2$ and every prime
  $\ell \ge 2$ we have $\tau_\ell(1) = 1 < \sqrt{2} \le \ell^\alpha$ and (for $z > 1$)
  $P(\ell - 1) \ge z^\alpha > 1$ cannot divide $\tau_\ell(1) = 1$. Hence the counting sets in
  both lemmas are empty at $g = 1$.
- **Lean counterexamples**: `Papers.arxiv_2102_01949.counterexample_multOrder_ge_rpow_g_eq_one` and
  `Papers.arxiv_2102_01949.counterexample_maxPrimeFac_dvd_multOrder_g_eq_one` in
  [`SievingPrimes.lean`](Papers/arxiv_2102_01949/SievingPrimes.lean).
- **Amended formal statements**: `Papers.arxiv_2102_01949.exists_card_primes_multOrder_ge_rpow`,
  `Papers.arxiv_2102_01949.exists_card_primes_maxPrimeFac_dvd_multOrder`, and
  `Papers.arxiv_2102_01949.exists_sievingPrimeSet` in [`SievingPrimes.lean`](Papers/arxiv_2102_01949/SievingPrimes.lean) take $2 \le g$
  (matching line 751 and the main theorem).

#### 1.3 Coefficient sum bound in the Section 1.3 lower bound construction

- **Source location**: `main.tex`, lines 566–575 (Section 1.3).
- **Literal statement**: Defining $s$ as the largest integer with $s(s + 1)/2 \le m$ and
  considering squares $(g^{h_1} + \cdots + g^{h_s})^2$ with $h_i \le \frac{\log(N/s^2)}{2\log g}$,
  the text states that "for at least one choice $c_1, \dots, c_t > 0$ with $t \le m$ and
  $c_1 + \cdots + c_t \le s(s + 1)/2$ occurs at least $C_0 (\log N)^s$ times, for some constant
  $C_0 > 0$."
- **Note**: Expanding $(g^{h_1} + \cdots + g^{h_s})^2$ for distinct exponents
  $h_1 < \cdots < h_s$ yields $s$ diagonal terms $g^{2h_i}$ with coefficient $1$ and
  $\binom{s}{2}$ cross terms $2 g^{h_i + h_j}$ with coefficient $2$. Thus the expansion uses
  $t = s + \binom{s}{2} = s(s + 1)/2$ terms with positive coefficients whose sum is
  $$\sum_{i=1}^{t} c_i = s \cdot 1 + \binom{s}{2} \cdot 2 = s^2,$$
  which strictly exceeds $s(s + 1)/2$ whenever $s \ge 2$ (equivalently $m \ge 3$). Moreover, the
  literal requirement $c_1 + \cdots + c_t \le s(s + 1)/2$ cannot hold even for a different tuple
  $(c_1, \dots, c_t)$: when $m = 3$ and $g = 5$ (so the maximal $s$ with $s(s + 1)/2 \le 3$ is
  $s = 2$ and $s(s + 1)/2 = 3$), **every** $t \le 3$ and **every** positive integer tuple
  $c_1, \dots, c_t > 0$ with $\sum_{i=1}^{t} c_i \le 3$ produces strictly fewer than
  $C_0 (\log N)^2$ solutions $n \le N$ to $n^2 = \sum_{i=1}^{t} c_i 5^{k_i}$ for every $C_0 > 0$
  and sufficiently large $N$ (when $\sum c_i = 1$, $t = 1, c_1 = 1$ gives $O(\log N)$ solutions;
  when $\sum c_i \in \{2, 3\}$, reducing modulo $5$ forces all $k_i \ge 0$ and reducing modulo $4$
  gives $n^2 \equiv 2$ or $3 \pmod{4}$, yielding zero solutions).
- **Lean counterexample**: `Papers.arxiv_2102_01949.counterexample_lower_bound_coeff_sum_le` in
  [`SquareSparsity.lean`](Papers/arxiv_2102_01949/SquareSparsity.lean).
- **Amended formal statement**: `Papers.arxiv_2102_01949.exists_card_square_intPolyExpEq_ge_rpow` in
  [`SquareSparsity.lean`](Papers/arxiv_2102_01949/SquareSparsity.lean) proves the $\Omega((\log N)^s)$ lower bound with
  $\sum_{i=1}^{t} c_i = s^2$, preserving the intended conclusion that the optimal exponent grows
  at least like $\sqrt{2m}$.

---

### 2. Formalization and Proof Notes

The following minor notational or proof-level points do not alter the truth of any main theorem
or carry counterexamples:

- **Example 2.1 (`PolyApprox.lean`)**: The sequence $\{b_j\}_{j \ge 2}$ is defined
  for $j \ge 2$, while the following sentence writes "let $n$ be a positive integer" before forming
  $b_n$. We set `exampleExpSeq` to `0` for $j < 2$, prove
  `Papers.arxiv_2102_01949.example_transcendental_bound` for $n \ge 2$, and prove
  `Papers.arxiv_2102_01949.exists_lambda_approx_all_nat` (matching Section 1.3, lines 508–512)
  for all sufficiently large $n \in \mathbb{N}$ (`∀ᶠ n : ℕ in Filter.atTop`) using $k_n = 2^{b_n}$.
- **Sections 2.2–2.3 (`PolyApprox.lean`)**: Section 2.2 discusses $|\lambda| = 1$ and assumes
  without loss of generality $|\lambda| > 1$; the formalization uniformly treats $\lambda = 0$,
  $0 < |\lambda| < 1$ (by replacing $\lambda$ with $\lambda^{-1}$), $|\lambda| = 1$, $m = 0$, and
  arbitrary $B \in \mathbb{R}$. Section 2.3's display before equation (2.14) (line 725) also
  prints a stray $c_0 +$ inside $|\cdots|$; the proof of `Papers.arxiv_2102_01949.card_polyExpApproxFinset_le`
  uses the intended sum $\sum_{j=1}^{s+1} c_j \lambda^{k_j}$.
- **Lemma 3.2 constant dependence (`SievingPrimes.lean`)**: Lemma 3.2
  refers to $C_1, C_2 > 0$ as "absolute constants", whereas the proof
  constructs $C_1, C_2$ from the implied constant of equation (3.1), which depends on
  $\alpha$ (line 762). `Papers.arxiv_2102_01949.exists_sievingPrimeSet` quantifies $\exists C_1 > 1, \exists C_2 > 0$
  inside the fixed-$\alpha$ statement.
- **Proof of Lemma 3.5 (`SievingPrimes.lean`)**: Line 913 writes
  $\gcd(\ell - 1, r - 1) \le (\ell - 1)/P(\ell - 1)$, which holds when $P(\ell - 1) > P(r - 1)$,
  whereas by symmetry $\gcd(\ell - 1, r - 1) \le (r - 1)/P(r - 1)$ when $P(r - 1) > P(\ell - 1)$;
  both give $\gcd(\ell - 1, r - 1) \le C_1 z^{1 - \alpha}$, which is formalized in
  `Papers.arxiv_2102_01949.sumGcdPow_le`.
- **Parity relaxation in Section 4 (`CharacterSums.lean`)**: In Lemma 4.4,
  Corollary 4.5, and Lemma 4.6, our multivariate Jacobi-sum bound establishes
  the stronger untwisted bound $t_\ell \ell^{(m-1)/2}$ (resp. $t (\ell r)^{(m-1)/2}$) for all
  $b_1, \dots, b_m \in \mathbb{Z}$ without requiring $\gcd(\tau_\ell(\vartheta), 2) = 1$, and
  generalizes the statements in `CharacterSums.lean` accordingly (with explicit absolute constant
  $1$ in Lemma 4.6).

## Source & Attribution

- **Title**: On sparsity of representations of polynomials as linear combinations of exponential
  functions
- **Authors**: Dragos Ghioca, Alina Ostafe, Sina Saleh, and Igor E. Shparlinski
- **Source**: `arXiv:2102.01949v1` (<https://arxiv.org/abs/2102.01949>), *Journal of the London
  Mathematical Society* (2022, published 2022-02-06), DOI
  [10.1112/jlms.12554](https://doi.org/10.1112/jlms.12554)
- **Copyright Notice**: Original paper copyright © 2021–2022 Dragos Ghioca, Alina Ostafe, Sina
  Saleh, and Igor E. Shparlinski (retained under CC BY 4.0)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  <https://creativecommons.org/licenses/by/4.0/> (legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: The original work and this adapted formalization are provided
  without warranties of any kind (see Section 5 of CC BY 4.0 at
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Modifications / Adaptation Notice**: This Lean 4 formalization (the Lean modules under
  `Papers/arxiv_2102_01949/` and this `README.md`)
  is an AI-generated adapted work translated from the source LaTeX manuscript, including documented
  formal adjustments and counterexamples recorded in `## Formalization Notes`. No endorsement by or affiliation
  with the original authors or copyright holders is implied.

## Scope

All numbered theorems, lemmas, corollaries, and examples from the compiled LaTeX manuscript
(`main.tex`, before `\end{document}`) are formalized inside
`namespace Papers.arxiv_2102_01949` under [`Papers/arxiv_2102_01949/`](Papers/arxiv_2102_01949/):

- **Formalized results**:
  - The two-base transcendental counterexample and the polynomial-exponential sparsity bound
    $O((\log N)^m)$ (`PolyApprox.lean`).
  - All finite-field complete diagonal character sum bounds and CRT / completing-method incomplete
    Jacobi-exponential bounds (`CharacterSums.lean`).
  - All Appendix A Korobov subgroup exponential sum and exponential congruence bounds
    (`ExpCongruences.lean`, `SquareSieve.lean`).
  - Parameterized versions of all shifted-prime sieving-set constructions, divisor-count and
    shifted-prime gcd bounds, and the box and global square-sparsity theorems for any
    $\alpha \in [2/3, 1)$ satisfying `Nat.HasShiftedPrimeLargeFactor α`, together with their
    specializations at the Baker–Harman exponent $677/1000$ (`SievingPrimes.lean`,
    `SquareSieve.lean`, `SquareSparsity.lean`; note that `main.tex` `[BaHa98]` cites the 1998
    *Acta Arith.* **83** paper alongside Baker–Harman 1996, *Progr. Math.* **138**, 39–103).
  - The threshold characterization $1/2 < \gamma_m \iff 44 \le m$, the $\alpha \to 1^-$ limiting
    saving $\gamma_m(\alpha) \to m/(m+2)$, the corrected Section 1.3 lower bound with coefficient
    sum $s^2$, the $m = 2, g = 2$ tightness construction $(3 \cdot 2^j)^2 = 2^{2j} + 2^{2j+3}$,
    and all formalization notes counterexamples (`SquareSieve.lean`, `SquareSparsity.lean`,
    `SievingPrimes.lean`, `ExpCongruences.lean`).
- **Informal prose discussions**:
  - Section 1.3's qualitative remark citing Keates (1969) on the greatest prime factor of $j^2 + c$
    for $m = 2$ (its companion tightness example at $m = 2, g = 2$ is formalized).
  - Section 6's qualitative discussion of open extensions—mixed bases $g_i$ with coefficients of
    the same sign, $S$-unit sums, GRH exponent refinements, and higher perfect powers $n^\nu$ (the
    Sophie Germain limit $\gamma_m(\alpha) \to m / (m + 2)$ as $\alpha \to 1^-$ is formalized).

## Module & Source Mapping

All listed declarations belong to `namespace Papers.arxiv_2102_01949`.

| Paper Section / Results | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1.3 (Theorem 1.1), Section 2.1 (Example 2.1), Sections 2.2–2.3 | [`PolyApprox.lean`](Papers/arxiv_2102_01949/PolyApprox.lean) | `exampleExpSeq`, `exampleLambda`, `example_transcendental_bound`, `exists_lambda_approx_all_nat`, `HasPolyExpApprox`, `polyExpApproxFinset`, `card_polyExpApproxFinset_le`, `card_polyExpApproxFinset_pos_le`, `HasIntPolyExpEq`, `intPolyExpEqFinset`, `card_intPolyExpEq_le` |
| Section 3 (Lemma 3.1, Lemma 3.2, equation (3.2), Lemma 3.3, Lemma 3.5) | [`SievingPrimes.lean`](Papers/arxiv_2102_01949/SievingPrimes.lean) | `counterexample_multOrder_ge_rpow_g_eq_one`, `counterexample_maxPrimeFac_dvd_multOrder_g_eq_one`, `exists_card_primes_multOrder_ge_rpow`, `IsSievingPrimeSet`, `exists_sievingPrimeSet`, `bakerHarmanAlpha`, `exists_sievingPrimeSet_bakerHarman`, `omegaIn`, `sum_omegaIn_expForm_sieving_le`, `sumGcdPow`, `sumGcdPow_le` |
| Section 4 (Lemma 4.1, Lemma 4.2, Lemma 4.3, Lemma 4.4, Corollary 4.5, Lemma 4.6) | [`CharacterSums.lean`](Papers/arxiv_2102_01949/CharacterSums.lean) | `eExp`, `multOrder`, `norm_sum_quadChar_diagonal_pure_le`, `norm_sum_quadChar_diagonal_twist_le`, `exists_crt_split`, `sum_jacobi_exp_mul_eq_mul`, `norm_sum_legendre_exp_le`, `norm_sum_jacobi_exp_le`, `norm_sum_jacobi_incomplete_le` |
| Appendix A (Lemma A.1, Lemma A.2) | [`ExpCongruences.lean`](Papers/arxiv_2102_01949/ExpCongruences.lean) | `counterexample_lem_exp_sum_denom_t`, `norm_sum_exp_pow_div_prime_le_sqrt`, `expForm`, `congExpCount`, `congExpCount_period_le`, `congExpCount_le`, `congExpCount_sieving_le`, `congExpCount_sieving_of_le` |
| Sections 5.2–5.4, Section 1.3 ($\gamma_m > 1/2$), Section 6 ($\alpha \to 1^-$), Appendix A specialization | [`SquareSieve.lean`](Papers/arxiv_2102_01949/SquareSieve.lean) | `gammaAlpha`, `gammaExp`, `gammaAlpha_bakerHarman`, `half_lt_gammaExp_iff`, `tendsto_gammaAlpha_one_left`, `congExpCount_isSievingPrimeSet_le`, `squareExpBox`, `card_squareExpBox_le_of_hasShiftedPrimeLargeFactor` |
| Section 1.3 (Theorem 1.2, Corollary 1.3, lower bound, $m=2$ tightness), Section 5.1 | [`SquareSparsity.lean`](Papers/arxiv_2102_01949/SquareSparsity.lean) | `card_square_intPolyExpEq_eventually_le_of_hasShiftedPrimeLargeFactor`, `card_square_intPolyExpEq_eventually_le`, `card_square_intPolyExpEq_pos_eventually_le`, `sparseDigitSquareLEFinset`, `sparseDigitSquareFinset`, `card_sparseDigitSquareLEFinset_eventually_le`, `card_sparseDigitSquareFinset_eventually_le`, `exists_card_square_intPolyExpEq_ge_rpow`, `counterexample_lower_bound_coeff_sum_le`, `card_square_intPolyExpEq_m2_ge` |

## Source Notes & Discrepancies

Three literal statement discrepancies in `arXiv:2102.01949v1` were encountered during formalization
and are documented with compiling Lean counterexamples and amended statements in
`## Formalization Notes`.
