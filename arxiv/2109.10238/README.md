# Distribution of Square-Prime Numbers (`arXiv:2109.10238v4`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Raghavendra N. Bhat, *Distribution of Square-Prime Numbers* (`arXiv:2109.10238v4`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Lean Modules**: [`Defs.lean`](Papers/arxiv_2109_10238/Defs.lean), [`PellGaps.lean`](Papers/arxiv_2109_10238/PellGaps.lean), [`Asymptotics.lean`](Papers/arxiv_2109_10238/Asymptotics.lean), [`Conjectures.lean`](Papers/arxiv_2109_10238/Conjectures.lean) (namespace `Papers.arxiv_2109_10238.SquarePrime`)
- **Compiled Source**: `main.tex` (`arXiv:2109.10238v4`)
- **Formalization Notes**: `## Formalization Notes`

## Formalization Notes

The notes below record mathematical statement discrepancies identified while formalizing Raghavendra N. Bhat, *Distribution of Square-Prime Numbers*, in `main.tex` (`arXiv:2109.10238v4`, 2021-09-16, updated 2024-12-10; *Missouri J. Math. Sci.* 34(1): 121–126, May 2022). Each item cites the exact location in the compiled LaTeX source, provides compiling Lean counterexamples on square-prime numbers satisfying every standing assumption of the paper, and states the sharp amended theorem proved under standard Lean axioms.

---

### 1. Section 4, Pell Gap Theorem and Equation (4.1): Distinct Primes $P_1 \ne P_2$ and Difference vs. Consecutive Gap

- **Source location:** `main.tex` (`arXiv:2109.10238v4`), Section 4, third theorem and proof (lines 170–189):
  > *Theorem:* There are infinitely many pairs of SP numbers for any existing SP gap.
  >
  > *Proof excerpt (lines 175–188):* Writing $P_1 a^2 - P_2 b^2 = g$ and multiplying by $P_1$ yields the general Pell equation
  > $$x^2 - (P_1 P_2) y^2 = P_1 g \qquad \text{(Equation (4.1))}$$
  > with $x = P_1 k$, descending to $P_1 k^2 - P_2 y^2 = g$.
- **Statement discrepancy:** Two distinct issues arise in the proof and statement for $g > 1$:
  1. **Non-square discriminant requires $P_1 \ne P_2$:** The cited theorem on the general Pell equation $x^2 - d y^2 = m$ (L. J. Mordell, *Diophantine Equations*, Academic Press, 1969, Chapter 8, Theorem 2, p. 57) requires $d > 0$ *not* to be a perfect square. When $P_1 = P_2$, the coefficient $d = P_1 P_2 = P_1^2$ in Equation `(4.1)` is a square, and $(x - P_1 y)(x + P_1 y) = P_1 g > 0$ has only finitely many integer solutions `(x, y)`. (Note also a minor typographical omission at line 180, where $P_1 a^2 - (P_1 P_2) b^2 = P_1 g$ is written for $(P_1 a)^2 - (P_1 P_2) b^2 = P_1 g$ prior to substituting $x = P_1 a$ in line 184.)
  2. **Pell descent preserves the difference $g$, not absence of intermediate SP numbers:** Section 2, Item 4 (line 89) defines an *SP gap* as the difference between two *consecutive* SP numbers. Even when $(P_2 b^2, P_1 a^2)$ is a consecutive SP pair with $P_1 \ne P_2$ and gap $g > 1$, higher solutions $(x, y) = (P_1 k, y)$ of $x^2 - (P_1 P_2) y^2 = P_1 g$ yield SP pairs $(P_2 y^2, P_1 k^2)$ whose *difference* $P_1 k^2 - P_2 y^2$ equals $g$, but an unrelated SP number $q c^2$ can fall strictly between $P_2 y^2$ and $P_1 k^2$, so the pair need not be consecutive.
  - For $g = 1$ (`(27, 28) = (3 \cdot 3^2, 7 \cdot 2^2)`), the primes $7 \ne 3$ are distinct and no integer lies strictly between $u$ and $u + 1$, so difference $1$ and consecutive gap $1$ coincide, and the corollary on line 191 (infinitely many SP twins) holds unconditionally as stated.
- **Counterexamples ([`PellGaps.lean`](Papers/arxiv_2109_10238/PellGaps.lean)):**
  - *Equal primes ($P_1 = P_2 = 2$, $g = 10$):* `SquarePrime.areConsecutiveSP_578_588` and `SquarePrime.isSPGap_10` verify that $g = 10$ is an existing SP gap (`578 = 2 * 17^2` and `588 = 3 * 14^2` are consecutive SP numbers). For the SP pair $8 = 2 \cdot 2^2$ and $18 = 2 \cdot 3^2$ of difference $10$ with $P_1 = P_2 = 2$, Equation `(4.1)` becomes $x^2 - 4 y^2 = 20$ (solved by $(6, 2)$), and `SquarePrime.finite_pellForm_equal_primes_two_ten` together with `SquarePrime.finite_equal_prime_sp_diff_ten` proves that this equation has only finitely many solutions.
  - *Non-consecutive Pell iterate ($P_1 = 11 \ne 2 = P_2$, $g = 12$):* `SquarePrime.areConsecutiveSP_32_44` and `SquarePrime.isSPGap_12` verify that $(32, 44) = (2 \cdot 4^2, 11 \cdot 2^2)$ are consecutive SP numbers with gap $g = 12$ and distinct primes $11 \ne 2$. `SquarePrime.pellForm_638_136_solution` verifies that $(x, y) = (638, 136)$ (`638 = 11 * 58`) solves Equation `(4.1)` ($x^2 - 22 y^2 = 132$), generating the SP pair `36992 = 2 * 136^2` and `37004 = 11 * 58^2` of difference $12$; however, `SquarePrime.pellForm_32_44_not_areConsecutiveSP` proves `¬ AreConsecutiveSP 36992 37004` because `36999 = 4111 * 3^2` ($4111$ prime, $3 \ge 2$) is an SP number strictly between `36992` and `37004`.
- **Sharp amended statements ([`PellGaps.lean`](Papers/arxiv_2109_10238/PellGaps.lean)):**
  - `SquarePrime.infinite_pellForm_solutions`: whenever $p_1 \ne p_2$ are primes, $a, b \ge 2$, $g > 0$, and $p_2 b^2 + g = p_1 a^2$, Equation `(4.1)` has infinitely many integer solutions.
  - `SquarePrime.infinite_sp_pairs_of_distinct_primes` and `SquarePrime.infinite_sp_pairs_of_areConsecutiveSP_distinct_primes`: under the same hypotheses, there are infinitely many SP pairs $(u, v)$ satisfying $v = u + g$.
  - `SquarePrime.infinite_setOf_isSPTwin` and `SquarePrime.infinite_consecutiveSP_gap_one`: unconditionally, there are infinitely many SP twins (`IsSPTwin`) and infinitely many consecutive SP pairs of gap $1$.

---

### 2. Section 6, Theorem 6.1 (Last-Digit Theorem): Hurwitz Zeta Constant `- 100` Instead of `- 4`

- **Source location:** `main.tex` (`arXiv:2109.10238v4`), Section 6, derivation and Theorem 6.1 (lines 220–236):
  > *Theorem 6.1:* The asymptotic estimate of SP numbers ending in 1 is
  > $$\frac{1}{400}\frac{n}{\log n}\bigl(\zeta(2, 1/10) + \zeta(2, 9/10) + \zeta(2, 3/10) + \zeta(2, 7/10) - 4\bigr).$$
  > Using the process employed above, we find the same asymptotic estimate for SP numbers ending in 3, 7, and 9.
- **Statement discrepancy:** Two arithmetic slips occur in the derivation on lines 220–228 when converting $\sum_{\substack{a \ge 2 \\ a \equiv r \pmod{10}}} \frac{1}{a^2}$ into Hurwitz zeta values $\zeta(2, r/10) = \sum_{k=0}^\infty \frac{1}{(k + r/10)^2}$ for $r \in \{1, 9, 3, 7\}$:
  1. **Starting index $k = 0$ vs. $k = 1$ for $r \in \{9, 3, 7\}$:** Writing $a = 10 k + r$, the condition $a \ge 2$ excludes $k = 0$ **only** when $r = 1$ (since $a = 1$ is excluded from SP numbers). For $r \in \{3, 7, 9\}$, the $k = 0$ terms are $a = 3, 7, 9 \ge 2$, which yield valid SP numbers ending in $1$ (e.g., $9 p$ for $p \equiv 9 \pmod{10}$, such as $9 \cdot 19 = 171$ and $81 \cdot 11 = 891$) and must be retained in the sum.
  2. **Rescaling the $k = 0$ term for $r = 1$:** On lines 223–224, factoring $\frac{1}{100}$ out of $\sum_{k=1}^\infty \frac{1}{(10 k + 1)^2}$ gives
     $$\frac{1}{100}\sum_{k=1}^\infty \frac{1}{(k + 1/10)^2} = \frac{1}{100}\left(\zeta(2, 1/10) - \frac{1}{(1/10)^2}\right) = \frac{1}{100}\bigl(\zeta(2, 1/10) - 100\bigr),$$
     because the $k = 0$ summand of $\zeta(2, c)$ is $1/c^2 = 100$ at $c = 1/10$, rather than $1$.
  - Combining $r = 1$ ($\frac{1}{100}(\zeta(2, 1/10) - 100)$) with $r \in \{9, 3, 7\}$ ($\frac{1}{100}\zeta(2, r/10)$ with no $k = 0$ subtraction) replaces `- 4` by **`- 100`**. Since $\zeta(2, 1/10) + \zeta(2, 9/10) + \zeta(2, 3/10) + \zeta(2, 7/10) = 12\pi^2$, the true coefficient of $\frac{n}{\log n}$ for each last digit $d \in \{1, 3, 7, 9\}$ is
    $$\frac{12\pi^2 - 100}{400} = \frac{3\pi^2 - 25}{100} \approx 0.046088,$$
    whereas the `- 4` expression evaluates to $\frac{12\pi^2 - 4}{400} = \frac{3\pi^2 - 1}{100} \approx 0.286088$ — four times which ($\approx 1.14435$) exceeds the asymptotic density $\frac{\pi^2}{6} - 1 \approx 0.64493$ of *all* SP numbers combined.
- **Counterexamples ([`Asymptotics.lean`](Papers/arxiv_2109_10238/Asymptotics.lean)):**
  - `SquarePrime.not_spCountMod10_isEquivalent_sub_four` and `SquarePrime.not_spCountMod10Lt_isEquivalent_sub_four` prove for every $d < 10$ coprime to $10$ ($d \in \{1, 3, 7, 9\}$), and `SquarePrime.not_spCountMod10_one_isEquivalent_sub_four` specializes to $d = 1$, that neither `spCountMod10 d` nor `spCountMod10Lt d` is asymptotic to $\frac{\zeta(2, 1/10) + \zeta(2, 9/10) + \zeta(2, 3/10) + \zeta(2, 7/10) - 4}{400} \cdot \frac{n}{\log n}$.
  - `SquarePrime.four_mul_sub_four_gt_total_density` proves directly that $\frac{\pi^2}{6} - 1 < 4 \cdot \frac{\zeta(2, 1/10) + \zeta(2, 9/10) + \zeta(2, 3/10) + \zeta(2, 7/10) - 4}{400}$.
- **Sharp amended statements ([`Asymptotics.lean`](Papers/arxiv_2109_10238/Asymptotics.lean)):**
  - `SquarePrime.hurwitzZetaTwoMod10Sum_eq`: proves $\zeta(2, 1/10) + \zeta(2, 9/10) + \zeta(2, 3/10) + \zeta(2, 7/10) = 12\pi^2$.
  - `SquarePrime.spCountMod10_isEquivalent_hurwitz`, `SquarePrime.spCountMod10Lt_isEquivalent_hurwitz`, and `SquarePrime.spCountMod10_one_isEquivalent_hurwitz`: prove that for every $d < 10$ coprime to $10$ ($d \in \{1, 3, 7, 9\}$), the count of SP numbers ending in $d$ is asymptotic to
    $$\frac{\zeta(2, 1/10) + \zeta(2, 9/10) + \zeta(2, 3/10) + \zeta(2, 7/10) - 100}{400} \cdot \frac{n}{\log n}.$$
  - `SquarePrime.spCountMod10_isEquivalent_pi_sq` and `SquarePrime.spCountMod10Lt_isEquivalent_pi_sq`: give the equivalent closed form $\frac{3\pi^2 - 25}{100} \cdot \frac{n}{\log n}$.

---

### Minor Formalization Note (Not a Difference from the source text)

- **Strict (`< n`) vs. inclusive (`≤ n`) cutoff in Section 4 (lines 132 and 137–138):** The theorem statement on line 132 writes *"smaller than $n$"*, whereas line 137 defines $SP(n)$ as *"smaller than $n$"* and immediately equates it to the count of pairs $(a, p)$ with $a^2 p \le n$. Because $|SP_{\le}(n) - SP_{<}(n)| \le 1 = o(n / \log n)$, both counting functions satisfy the identical asymptotic formula and eventual prime comparison; both `SquarePrime.spCountLt` (`< n`) and `SquarePrime.spCount` (`≤ n`) are formalized.

## Source & Attribution

- **Title**: *Distribution of Square-Prime Numbers*
- **Author**: Raghavendra N. Bhat (Department of Mathematics, University of Illinois at Urbana–Champaign)
- **Copyright**: Copyright © 2021 Raghavendra N. Bhat, retained under the license below.
- **Source**: [https://arxiv.org/abs/2109.10238](https://arxiv.org/abs/2109.10238) (`arXiv:2109.10238v4`, submitted 2021-09-16, updated 2024-12-10; published in *Missouri Journal of Mathematical Sciences* 34(1): 121–126, May 2022, DOI: `10.35834/2022/3401121`).
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — canonical deed [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/), full legal code [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: The original work is provided "as-is" without warranties or conditions of any kind, as set forth in Section 5 of `CC BY 4.0` ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2109_10238/*.lean`) together with `README.md` are an AI-generated mathematical formalization adapted from `arXiv:2109.10238v4`, translating the paper's definitions, theorems, proofs, and open conjectures into Lean 4 and documenting two statement discrepancies with formal counterexamples and repaired statements in `## Formalization Notes`. No endorsement by, or affiliation with, the original author or copyright holder is implied.

## Mathematical Scope

All proved theorems, corollaries, identities, enumerations, and counterexamples in this directory compile in Lean 4 using only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero axiomatized external pillars:

- **Unconditionally proved results**:
  - **Sections 1–3**: definition of square-prime numbers $n = p a^2$ ($p$ prime, $a \ge 2$; OEIS A228056), computable decidability, unique $(p, a)$ factorization, non-closure of square-prime numbers under multiplication, infinitude of square-prime numbers, consecutive square-prime pairs, gaps, twins, exact verification of the 100 square-prime numbers in $[1, 549]$, and exact prime-counting sum decompositions.
  - **Section 4 (asymptotics and primes)**: asymptotic equivalence $SP(n) \sim (\zeta(2) - 1)\frac{n}{\log n} = (\frac{\pi^2}{6} - 1)\frac{n}{\log n}$ and eventual inequality $SP(n) < \pi(n)$, established under both the strict (`< n`) and inclusive (`≤ n`) counting conventions via the prime number theorem over $\mathbb{Q}$ and Chebyshev's explicit prime-counting upper bound.
  - **Section 4 (Pell equations and SP twins)**: general Pell equation infinitude for $x^2 - d y^2 = m$ ($d > 0$ non-square, $m \ne 0$), divisibility descent on Equation (4.1), repaired infinitude of square-prime pairs with difference $g$ whenever $p_2 b^2 + g = p_1 a^2$ with distinct primes $p_1 \ne p_2$, and **unconditional infinitude of square-prime twins** (`IsSPTwin`) from the base pair $(27, 28) = (3 \cdot 3^2, 7 \cdot 2^2)$.
  - **Section 6 (last-digit distribution)**: prime equidistribution modulo $10$ via the prime number theorem for arithmetic progressions, exact evaluation $\zeta(2, 1/10) + \zeta(2, 9/10) + \zeta(2, 3/10) + \zeta(2, 7/10) = 12\pi^2$, refutation of the literal `- 4` constant in Theorem 6.1, and proof of the sharp `- 100` / $\frac{3\pi^2 - 25}{100}$ asymptotic for every coprime last digit $d \in \{1, 3, 7, 9\}$.
- **Open conjectures and empirical remarks (Section 5)**:
  - The three open conjectures in Section 5 are formalized as `Prop` definitions (`SumOfTwoSPEventually`, `SumOfTwoSPFrom3931`, `SPSumOfTwoSPGt27`, and `SPBetweenConsecutiveSquaresGt500`) — never asserted as axioms. All concrete decompositions (`3931`, `4041`, `10216`, `153`, `637`), threshold sharpness bounds (`¬ IsSumOfTwoSP 3930`, `¬ IsSumOfTwoSP 27`, `¬ ∃ m, 1^2 < m ∧ m < 2^2 ∧ IsSquarePrime m`), the conditional implication `SumOfTwoSPFrom3931 → SPSumOfTwoSPGt27` (checking all square-prime numbers in $(27, 3931)$), small-square intervals $2 \le k \le 22$, and the existence of infinitely many intervals $(k^2, (k+1)^2)$ with $k^2 > 500$ containing a square-prime number are proved unconditionally under standard Lean axioms.
  - The remark on line 199/202 that these conjectures were tested numerically beyond $10^9$ is an empirical background note rather than a formal theorem and is not replicated as an in-kernel `10^9` search.

## Section-to-Module Mapping

All declarations reside in `namespace Papers.arxiv_2109_10238.SquarePrime`.

| Manuscript Location (`main.tex`) | Module | Main Lean Declarations (`Papers.arxiv_2109_10238.SquarePrime.*`) | Status |
|:--- |:--- |:--- |:--- |
| Abstract (L63–65) | [`Defs.lean`](Papers/arxiv_2109_10238/Defs.lean) | `IsSquarePrime`, `isSquarePrime_def`, `instDecidablePredIsSquarePrime`, `isSquarePrime_75`, `isSquarePrime_108`, `isSquarePrime_45` | Faithful |
| §2, Item 1 (L86) | [`Defs.lean`](Papers/arxiv_2109_10238/Defs.lean) | `infinite_setOf_isSquarePrime` | Faithful |
| §2, Item 2 (L87) | [`Defs.lean`](Papers/arxiv_2109_10238/Defs.lean) | `isSquarePrime_27`, `isSquarePrime_28`, `areConsecutiveSP_27_28`, `isSPTwin_27` | Faithful |
| §2, Item 3 (L88) | [`Defs.lean`](Papers/arxiv_2109_10238/Defs.lean) | `mul_sq_inj_of_prime`, `not_isSquarePrime_mul` | Faithful |
| §2, Item 4 (L89) | [`Defs.lean`](Papers/arxiv_2109_10238/Defs.lean) | `AreConsecutiveSP`, `IsSPGap`, `isSPGap_iff_exists_add` | Faithful |
| §2, Item 5 (L90–91) | [`Defs.lean`](Papers/arxiv_2109_10238/Defs.lean) | `IsSPTwin`, `areConsecutiveSP_succ_iff`, `isSPGap_one` | Faithful |
| §3, First 100 SP numbers (L114–122) | [`Defs.lean`](Papers/arxiv_2109_10238/Defs.lean) | `first100SP`, `first100SP_length`, `first100SP_pairwise_lt`, `filter_isSquarePrime_Icc_549`, `card_isSquarePrime_Icc_549`, `spCount_549` | Faithful |
| §4, Exact sum formula (L137–138) | [`Defs.lean`](Papers/arxiv_2109_10238/Defs.lean) | `spCount`, `spCountLt`, `spCount_eq_sum_primeCounting`, `spCount_eq_sum_Icc_sqrt_primeCounting` | Faithful |
| §4, Density theorem (L131–160) | [`Asymptotics.lean`](Papers/arxiv_2109_10238/Asymptotics.lean) | `spCountLt_isEquivalent_zeta`, `spCount_isEquivalent_zeta`, `spCountLt_isEquivalent_pi_sq`, `spCount_isEquivalent_pi_sq` | Faithful |
| §4, Prime comparison corollary (L162–168) | [`Asymptotics.lean`](Papers/arxiv_2109_10238/Asymptotics.lean) | `eventually_spCountLt_lt_primeCounting'`, `eventually_spCount_lt_primeCounting` | Faithful |
| §4, Pell gap theorem & Equation (4.1) (L170–189) | [`PellGaps.lean`](Papers/arxiv_2109_10238/PellGaps.lean) | `infinite_generalPell_solutions`, `not_isSquare_mul_of_prime_ne`, `dvd_x_of_pellForm`, `infinite_pellForm_solutions`, `infinite_sp_pairs_of_distinct_primes`, `infinite_sp_pairs_of_areConsecutiveSP_distinct_primes`, `finite_pellForm_equal_primes_two_ten`, `pellForm_32_44_not_areConsecutiveSP` | Repaired (see `## Formalization Notes`) |
| §4, Infinite SP twins corollary (L191) | [`PellGaps.lean`](Papers/arxiv_2109_10238/PellGaps.lean) | `infinite_setOf_isSPTwin`, `infinite_consecutiveSP_gap_one` | Faithful |
| §5, First conjecture & examples (L201–203) | [`Conjectures.lean`](Papers/arxiv_2109_10238/Conjectures.lean) | `IsSumOfTwoSP`, `SumOfTwoSPEventually`, `SumOfTwoSPFrom3931`, `SumOfTwoSPFrom3931.sumOfTwoSPEventually`, `isSumOfTwoSP_3931`, `isSumOfTwoSP_4041`, `isSumOfTwoSP_10216`, `not_isSumOfTwoSP_3930` | Faithful |
| §5, Second conjecture & implication (L205–207) | [`Conjectures.lean`](Papers/arxiv_2109_10238/Conjectures.lean) | `SPSumOfTwoSPGt27`, `isSquarePrime_153`, `isSumOfTwoSP_153`, `not_isSumOfTwoSP_27`, `spSumOfTwoSPGt27_of_sumOfTwoSPFrom3931` | Faithful |
| §5, Third conjecture & remarks (L209–211) | [`Conjectures.lean`](Papers/arxiv_2109_10238/Conjectures.lean) | `SPBetweenConsecutiveSquaresGt500`, `isSquarePrime_637`, `exists_sp_between_625_676`, `spBetweenConsecutiveSquaresGt500_iff_two_le`, `infinite_squares_with_sp_between` | Faithful |
| §6, Theorem 6.1 & `3, 7, 9` remark (L218–236) | [`Defs.lean`](Papers/arxiv_2109_10238/Defs.lean), [`Asymptotics.lean`](Papers/arxiv_2109_10238/Asymptotics.lean) | `spCountMod10`, `spCountMod10_eq_sum_primeCountMod10`, `tendsto_primeCountMod10_div`, `hurwitzZetaTwoMod10Sum_eq`, `spLastDigitConstant_eq_pi_sq`, `spCountMod10_isEquivalent_hurwitz`, `spCountMod10Lt_isEquivalent_hurwitz`, `spCountMod10_one_isEquivalent_hurwitz`, `spCountMod10_isEquivalent_pi_sq`, `not_spCountMod10_isEquivalent_sub_four` | Repaired (see `## Formalization Notes`) |
