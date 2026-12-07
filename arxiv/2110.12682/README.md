# Congruence Modulo 4 for Andrews' Integer Partition with Even Parts Below Odd Parts

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of Dandan Chen and Rong Chen, *"Congruence modulo 4 for Andrews' integer partition with even parts below odd parts"* (`arXiv:2110.12682v1`).

## Formalization Notes

The notes below record two minor unstated congruence hypotheses in Section 2 of Dandan Chen and Rong Chen, *"Congruence modulo 4 for Andrews' integer partition with even parts below odd parts"* (`arXiv:2110.12682v1`, `main.tex`). Neither discrepancy affects the main theorems of the paper (Theorems 1.1, 1.3, 3.1, 3.6, and 4.2), because all applications in Sections 3–4 satisfy $n \equiv 2 \pmod{12}$ (and in particular $n = 2p$ with $p \equiv 1 \pmod 3$).

### 1. Fundamental-discriminant hypothesis in Theorem 2.2 (`main.tex`, Section 2)

- **Source statement**: For a squarefree positive integer $n$ with $t$ distinct prime factors, the paper writes
  $$h(-n) = 2^{t-1} k$$
  for a positive integer $k$ (the order of the principal genus).
- **Note**: Gauss's genus factorization holds for negative **fundamental discriminants** $-D$ (where $D \equiv 3 \pmod 4$ squarefree, or $D = 4m$ with $m \equiv 1, 2 \pmod 4$ squarefree), in which the exponent is the number of distinct prime factors of $D$. When $n > 0$ is squarefree with $n \equiv 1, 2 \pmod 4$, the imaginary quadratic field $\mathbb{Q}(\sqrt{-n})$ has fundamental discriminant $-4n$ (having $t + 1$ distinct prime factors including $2$ when $n \equiv 1 \pmod 4$, and $t$ distinct prime factors when $n \equiv 2 \pmod 4$ since $2 \mid n$), whereas the order of discriminant $-n$ does not exist because $-n \not\equiv 0, 1 \pmod 4$. For example, at $n = 5$ ($t = 1$), the fundamental discriminant is $-4 \cdot 5 = -20$ (with $2$ prime factors, $2$ and $5$) and $h(-20) = 2 = 2^{2 - 1} \cdot 1$, whereas $2^{1 - 1} \cdot 1 = 1$.
- **Formalization**:
  - `Papers.arxiv_2110_12682.gauss_genus_class_number_factorization` proves Gauss's exact genus factorization $\#(\mathrm{primitiveReducedForms}\ D) = 2^{\#D.\mathrm{primeFactors} - 1} \lvert\mathcal{G}_0(D)\rvert$ for every negative fundamental discriminant $-D$, and `Papers.arxiv_2110_12682.eight_dvd_card_primitiveReducedForms_twelve_mul_prod` deduces $8 \mid h(-3n)$ for $n = 2 \prod_{p \in P} p \equiv 2 \pmod{12}$ with $\#P \ge 2$ (where $-3n = -4 \cdot (6 \prod_{p \in P} p)$ is a fundamental discriminant with $\#P + 2 \ge 4$ distinct prime factors).
  - `Papers.arxiv_2110_12682.erratum_theh_counterexample_five` formally verifies the counterexample $n = 5$ ($t = 1$), proving $\#(\mathrm{primitiveReducedForms}\ 20) = 2$ and $2 \ne 2^{1 - 1} \cdot 1$ (since $\mathbb{Q}(\sqrt{-5})$ has fundamental discriminant $-20$ with $2$ prime factors rather than $-5$).

### 2. Residue condition $p \equiv 1 \pmod 3$ in Eq. (2.3) (`main.tex`, Section 2)

- **Source statement**: For a prime $p \ge 5$, Eq. (2.3) states
  $$h(-6p) \equiv \begin{cases} 4 \pmod 8 & \text{if } p \equiv 5, 7 \pmod 8, \\ 0 \pmod 8 & \text{otherwise.} \end{cases}$$
- **Note**: In the paper's proof, the authors set $n = 2p$ (with $n \equiv 2 \pmod{12}$, which forces $p \equiv 1 \pmod 3$), so $-3n = -6p$ has fundamental discriminant $-24p$. Without the hypothesis $p \equiv 1 \pmod 3$, the genus characters $\chi_{-3}$ and $\chi_{\pm 8}$ on the $4$ ambiguous reduced forms of discriminant $-24p$ yield $h(-24p) \equiv 4 \pmod 8$ if and only if $p \equiv 5, 7, 13, 17 \pmod{24}$ (equivalently, $\left(\frac{-3}{p}\right) \ne \left(\frac{-8}{p}\right)$, i.e., $p \equiv 5, 7 \pmod 8$ when $p \equiv 1 \pmod 3$, and $p \equiv 1, 5 \pmod 8$ when $p \equiv 2 \pmod 3$). In particular:
  - For $p = 17$ ($17 \equiv 1 \pmod 8$, $17 \equiv 2 \pmod 3$), $h(-24 \cdot 17) = 4 \equiv 4 \pmod 8$.
  - For $p = 23$ ($23 \equiv 7 \pmod 8$, $23 \equiv 2 \pmod 3$), $h(-24 \cdot 23) = 8 \equiv 0 \pmod 8$.
- **Formalization**:
  - `Papers.arxiv_2110_12682.card_primitiveReducedForms_six_mul_prime_mod_eight` establishes the unconditional exact characterization $\#(\mathrm{primitiveReducedForms}\ (24p)) \bmod 8 = 4 \iff p \bmod 24 \in \{5, 7, 13, 17\}$ (and $0$ otherwise) for every prime $p$ with $\gcd(6, p) = 1$.
  - `Papers.arxiv_2110_12682.card_primitiveReducedForms_six_mul_prime_mod_eight_of_mod_three_eq_one` recovers Eq. (2.3) verbatim under the paper's standing condition $p \equiv 1 \pmod 3$ (which holds in Theorem 3.1 because $2p \equiv 2 \pmod{12}$).
  - `Papers.arxiv_2110_12682.erratum_h6p_counterexample_seventeen` and `Papers.arxiv_2110_12682.erratum_h6p_counterexample_twentyThree` formally verify the two counterexamples $p = 17$ and $p = 23$.

## Source & Attribution

- **Title**: Congruence modulo 4 for Andrews' integer partition with even parts below odd parts
- **Authors**: Dandan Chen, Rong Chen
- **arXiv**: [arXiv:2110.12682](https://arxiv.org/abs/2110.12682) (`arXiv:2110.12682v1`, `math.NT`, submitted 2021-10-25)
- **Copyright**: Copyright (c) 2021 Dandan Chen and Rong Chen
- **Source License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Warranty Disclaimer**: The original work and this adapted formalization are provided without warranties of any kind (see [CC BY 4.0 legalcode, Section 5](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Adaptation & Non-Endorsement Notice**: This Lean 4 formalization is an AI-generated adaptation translating the mathematical definitions, statements, and proofs of `main.tex` into Lean 4 under `namespace Papers.arxiv_2110_12682`. No endorsement by the original authors is implied.

## Overview & Main Results

Andrews introduced $\mathcal{EO}(n)$, the number of integer partitions of $n$ in which every even part is strictly less than every odd part, and $\overline{\mathcal{EO}}(n)$, the number of partitions counted by $\mathcal{EO}(n)$ in which *only* the largest even part appears an odd number of times. Using modular-form generating series, binary quadratic form class numbers, the Cooper–Lam prime-square recurrence for $r_{1,1,3}(n)$, and analytic prime-power counting in arithmetic progressions, Chen and Chen prove an infinite family of Ramanujan-type congruences modulo $4$ for $\overline{\mathcal{EO}}(n)$ and show that $\overline{\mathcal{EO}}(n) \equiv 0 \pmod 4$ holds with natural density $1$.

Every theorem, proposition, lemma, and example in `main.tex` (`arXiv:2110.12682v1`) is formalized completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

| Source Reference | Lean Declaration(s) | Summary |
|:--- |:--- |:--- |
| Section 1 ($\mathcal{EO}(8)$, $\overline{\mathcal{EO}}(8)$) | `eoCount_eight`, `eoBarCount_eight` | $\mathcal{EO}(8) = 12$ and $\overline{\mathcal{EO}}(8) = 5$ |
| Eq. (1.1) | `eoBarSeries_eq_jacobiJ_div`, `eoBarSeries_zmod_four` | $\sum_{n \ge 0} \overline{\mathcal{EO}}(n) q^n = J_4^3 / J_2^2 \equiv J_2^2 J_4 \pmod 4$ |
| **Theorem 1.1** | `eoBarCount_progression_mod_four_eq_zero`, `eoBarInt_progression_mod_four_eq_zero` | $\overline{\mathcal{EO}}\!\left(p_1^2 \cdots p_{k+1}^2 n + \frac{p_1^2 \cdots p_k^2 p_{k+1}(3j + p_{k+1}) - 1}{3}\right) \equiv 0 \pmod 4$ for primes $p_i \ge 5$, $p_{k+1} \nmid j$, when $p_{k+1} \not\equiv 7, 13 \pmod{24}$ or $\left(\frac{3j}{p_{k+1}}\right) = -1$ |
| **Example 1.2** | `eoBarCount_twentyFive_mul_add_*`, `eoBarCount_fortyNine_mul_add_*` | $\overline{\mathcal{EO}}(25n + r) \equiv 0 \pmod 4$ ($r \in \{3, 13, 18, 23\}$) and $\overline{\mathcal{EO}}(49n + r) \equiv 0 \pmod 4$ ($r \in \{23, 30, 44\}$) |
| **Theorem 1.3** | `tendsto_card_eoBarCount_mod_four_eq_zero_div`, `tendsto_card_Icc_one_eoBarCount_mod_four_eq_zero_div` | $\lim_{N \to \infty} \frac{\#\{n \le N : \overline{\mathcal{EO}}(n) \equiv 0 \pmod 4\}}{N} = 1$ |
| Section 2 ($r_{1,3,3}(3n) = r_{1,1,3}(n)$) | `r133_three_mul` | Bijection $(x, y, z) \mapsto (y, z, x/3)$ on integral representations |
| **Lemma 2.1** (Eq. (2.2)) | `r113Card_eq_two_mul_card_primitiveReducedForms` | $r_{1,1,3}(n) = r_{1,3,3}(3n) = 2 h(-3n)$ for squarefree $n \equiv 2 \pmod{12}$ |
| **Theorem 2.2** | `gauss_genus_class_number_factorization`, `eight_dvd_card_primitiveReducedForms_twelve_mul_prod` | Gauss's genus factorization $h(-D) = 2^{t - 1} \lvert\mathcal{G}_0(-D)\rvert$ for fundamental discriminants $-D < 0$ (see `## Formalization Notes`) |
| Eq. (2.3) | `card_primitiveReducedForms_six_mul_prime_mod_eight`, `card_primitiveReducedForms_six_mul_prime_mod_eight_of_mod_three_eq_one` | Exact $h(-6p) \bmod 8$ congruence for primes $p \ge 5$ (see `## Formalization Notes`) |
| **Lemma 2.3** | `exists_abs_apPrimePowerCount_sub_le`, `apPrimePowerCount_isBigO` | $\gamma_{A,B}(N) = \frac{\pi^2}{6} \prod_{p \mid A} (1 + p^{-1}) \frac{N}{\log N} + O\!\left(\frac{N}{(\log N)^2}\right)$ for $0 < B < A$, $\gcd(A, B) = 1$ |
| **Theorem 3.1** | `eoACoeff_two_mul_prime_mod_four_eq_two`, `eoACoeff_two_mul_prime_mod_four_eq_zero`, `eoACoeff_two_mul_prod_mod_four_eq_zero` | Modulo-$4$ values of $A(2p)$ and $A(2 p_1 \cdots p_k)$ for $n \equiv 2 \pmod{12}$ |
| Section 3 (Cooper–Lam recurrence) | `r113Card_prime_sq_recurrence`, `eoACoeff_prime_sq_recurrence` | Cooper–Lam recurrence $A(p^2 n) + \left(\frac{-3n}{p}\right) A(n) + p A(n / p^2) = (p + 1) A(n)$ |
| **Lemmas 3.2–3.5** | `eoACoeff_prime_sq_mul_modEq_two`, `even_eoACoeff_prime_cubed_mul`, `eoACoeff_prime_pow_four_mul_modEq_two`, `eoACoeff_prime_sq_mul_modEq_four`, `eoACoeff_prime_cubed_mul_mod_four`, `eoACoeff_prime_pow_four_mul_modEq_four` | Prime-power congruences modulo $2$ and modulo $4$ for $A(p^r n)$ ($r \in \{2, 3, 4\}$) |
| **Theorem 3.6** | `odd_eoACoeff_iff`, `eoACoeff_mod_four_eq_two_iff` | Complete characterizations of $A(n) \equiv 1 \pmod 2$ and $A(n) \equiv 2 \pmod 4$ for $n \equiv 2 \pmod{12}$ |
| **Lemma 4.1** | `eoSmallACoeff_modEq_eoSmallBCoeff`, `eoSmallAInt_modEq_eoSmallBInt` | $a(n) \equiv b(n) \pmod 4$ |
| **Theorem 4.2** | `eoBarCount_modEq_eoACoeff`, `eoBarInt_modEq_eoAInt` | $\overline{\mathcal{EO}}(n) \equiv A(6n + 2) \pmod 4$ |
| **Lemma 4.3** | `card_eoBarCount_odd_le_sqrt`, `eventually_card_eoBarCount_mod_four_eq_two_le` | Upper bounds on $\#\{n \le N : \overline{\mathcal{EO}}(n) \equiv 1 \pmod 2\}$ and $\#\{n \le N : \overline{\mathcal{EO}}(n) \equiv 2 \pmod 4\}$ |

## Module Structure

- `Papers/arxiv_2110_12682.lean`: top-level umbrella importing all 10 leaf modules.
- `Papers/arxiv_2110_12682/Partitions.lean`: $\mathcal{EO}(n)$, $\overline{\mathcal{EO}}(n)$, parity vanishing, generating series $J_4^3 / J_2^2$, and the congruence modulo $4$.
- `Papers/arxiv_2110_12682/ThetaQuadraticSeries.lean`: ternary representation counts $r_{1,1,3}(n)$, $r_{1,3,3}(n)$, $a(n)$, $A(n)$, $b(n)$, Lemma 4.1, and Theorem 4.2.
- `Papers/arxiv_2110_12682/QuatModP.lean`: reduction modulo $p$ of maximal Eisenstein quaternion orders.
- `Papers/arxiv_2110_12682/VenkovAction.lean`: Venkov's action of norm-$p$ Eisenstein quaternions on primitive binary quadratic forms.
- `Papers/arxiv_2110_12682/VenkovOrbit.lean`: orbit decomposition on proper equivalence classes of discriminant $-12n$.
- `Papers/arxiv_2110_12682/EisensteinVenkov.lean`: Cooper–Lam prime-square recurrence for $r_{1,1,3}(n)$ and Lemma 2.1 ($r_{1,1,3}(n) = 2 h(-3n)$).
- `Papers/arxiv_2110_12682/GenusAndSquarefree.lean`: Gauss's genus factorization (Theorem 2.2), exact $h(-6p) \bmod 8$ congruence (Eq. (2.3)), and verified counterexamples (`## Formalization Notes`).
- `Papers/arxiv_2110_12682/ProgressionPrimePower.lean`: asymptotic evaluation of $\gamma_{A,B}(N)$ (Lemma 2.3) and specialization to $(A, B) = (6, 1)$.
- `Papers/arxiv_2110_12682/RecurrenceAndParity.lean`: Theorem 3.1, Lemmas 3.2–3.5, and Theorem 3.6.
- `Papers/arxiv_2110_12682/MainCongruencesAndDensity.lean`: Theorem 1.1, Example 1.2, Lemma 4.3, and Theorem 1.3.
