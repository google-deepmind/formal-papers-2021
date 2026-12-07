# Formalization of `arXiv:2112.11725`: The Explicit Formula and Parity for Some Generalized Euler Functions

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete, `sorry`-free Lean 4 formalization of Shichun Yang, Qunying
Liao, Shan Du, and Huili Wang, *"The Explicit Formula and Parity for Some Generalized Euler
Functions"* (`arXiv:2112.11725`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with no external axioms or megatheorems.

## Formalization Notes

All notes below concern the compiled text of `main.tex`
(`arXiv:2112.11725`, December 22, 2021).

1. **Overlapping first-branch condition in Theorem 4.1 (Equation (16),
   `main.tex`, lines 391–399)**
   - *Discrepancy*: For $n = 2^\alpha 3^\beta > 12$ ($n \neq 24$), line 395 states the first
     branch formula $\varphi_{12}(n) = \frac{1}{2}(3^{\beta - 2} - (-1)^{\alpha + \beta})$ under
     the condition "$\alpha = 0$, or $\alpha \ge 1, \beta \ge 2$", which overlaps with the second
     branch $2^{\alpha - 2} \cdot 3^{\beta - 2}$ ("if $\alpha \ge 2, \beta \ge 2$") on line 396.
     As the proof on lines 411–442 establishes, the first branch applies when $\alpha = 0$ or
     $(\alpha = 1 \wedge \beta \ge 2)$, whereas $\alpha \ge 2 \wedge \beta \ge 2$ falls in the
     second branch.
   - *Compiling counterexample*:
     `Papers.arxiv_2112_11725.thm_4_1_literal_first_branch_counterexample`
     (`Papers/arxiv-2112.11725/ExplicitTwelveSmooth.lean`) exhibits $\alpha = 2, \beta = 2$
     ($n = 36 > 12$, $n \neq 24$), where the unedited first-branch expression evaluates to
     $\frac{1}{2}(3^0 - (-1)^4) = 0$ while $\varphi_{12}(36) = 1$.
   - *Repaired formalization*: `Papers.arxiv_2112_11725.ratCast_generalizedTotient_twelve_two_pow_three_pow`
     uses the disjoint condition $\alpha = 0 \lor (\alpha = 1 \wedge 2 \le \beta)$ in the first
     branch.

2. **Intermediate parity remark in the proof of Theorem 5.2 (`main.tex`,
   line 886)**
   - *Discrepancy*: The statement of Theorem 5.2 itself (lines 840–854) is exact and includes the
     row $3 p^\alpha$ for $p \equiv 5, 7 \pmod{12}$ on line 847. In the proof, however, Case 1(A)
     for $\alpha = 0, \beta = 1$ (line 886) treats $n = 3 p_1^\alpha$ with $p_1 \equiv 7 \pmod{12}$
     and writes that $\varphi_{12}(n) = \frac{1}{6} p_1^{\alpha - 1}(p_1 - 1)$ is always even.
     Because $p_1 \equiv 7 \pmod{12}$ implies $p_1 \equiv 3 \pmod{4}$ and $(p_1 - 1) / 2$ is
     odd, $\frac{1}{6} p_1^{\alpha - 1}(p_1 - 1)$ is in fact always odd (consistent with the
     Theorem 5.2 table on line 847).
   - *Compiling counterexample*:
     `Papers.arxiv_2112_11725.thm_5_2_prose_three_mul_seven_counterexample`
     (`Papers/arxiv-2112.11725/ParityTwelve.lean`) verifies at $p = 7, \alpha = 1$
     ($n = 21 = 3 \cdot 7^1$, $7 \equiv 7 \pmod{12}$) that $\varphi_{12}(21) = 1$ is odd.
   - *Formalized result*: `Papers.arxiv_2112_11725.odd_phi_twelve_single_prime_zero_one` and
     `Papers.arxiv_2112_11725.odd_generalizedTotient_twelve_iff` prove the exact equivalence
     matching Theorem 5.2's table.

3. **Quantifier order and falsity at $e = 5$ in Conjecture 6.1 (Section 6,
   `main.tex`, lines 998–1011)**
   - *Discrepancy*: Conjecture 6.1 writes "Let $e > 1$ be a given integer. For any integer $d > 2$
     with $\gcd(d, e) = 1$, there exist $u \in \mathbb{Q}$, $a_1, a_2, a_3, b_j \in \mathbb{Z}$,
     and $q_j \in \mathbb{P}$ such that ...". Taken in its literal quantifier order (allowing the
     scale $u$ and integer coefficients $a_i, b_j$ to depend on $d$), choosing $u = 1$, $a_1 = 0$,
     $a_2 = \lfloor d / e \rfloor$, $a_3 = 0$, $r = 1$, $b_1 = 0$, $q_1 = 3$, $\varepsilon_1 = 1$
     satisfies the equation trivially for every $e > 1$ and $d > 2$. Under the intended uniform
     reading (fixed parameters for odd $d$ and fixed parameters for even $d$, independent of $d$),
     the property holds for $e \in \{2, 3, 4, 6, 8, 12\}$ as noted on line 1010, but fails at
     $e = 5$. (Note also the minor index typo $b_i\,(1 \le j \le r)$ in prose vs. $b_j$ in the
     display on line 1001.)
   - *Compiling results and counterexample*:
     - Literal quantifier reading: `Papers.arxiv_2112_11725.pointwiseJacobiFloorConjectureAt`
       (`Papers/arxiv-2112.11725/Conjecture.lean`) proves the pointwise statement for every $e$
       (generalizing $e > 1$).
     - Uniform reading for small $e$:
       `Papers.arxiv_2112_11725.uniformJacobiFloorConjectureAt_{two,three,four,six,eight,twelve}`
       verify the uniform statement for $e \in \{2, 3, 4, 6, 8, 12\}$.
     - Uniform counterexample at $e = 5$:
       `Papers.arxiv_2112_11725.not_uniformJacobiFloorConjectureAt_five` and
       `Papers.arxiv_2112_11725.not_uniformJacobiFloorConjecture` refute the uniform conjecture at
       $e = 5$ by constructing three odd integers $d_1, d_2, d_3 > 2$ with $d_i \equiv 1 \pmod 8$,
       $d_i \equiv 1 \pmod{q_j}$ for all auxiliary primes $q_j \notin \{2, 5\}$, $d_1, d_3 \equiv
       1 \pmod 5$, and $d_2 \equiv 4 \pmod 5$, forcing $\lfloor d / 5 \rfloor$ to match a purely
       linear function on $d_1, d_2, d_3$ despite $d_2 \equiv 4 \pmod 5$.

## Source & Attribution

- **Title**: *The Explicit Formula and Parity for Some Generalized Euler Functions*
- **Author(s)**: Shichun Yang, Qunying Liao, Shan Du, Huili Wang
- **Copyright**: Copyright © 2021 Shichun Yang, Qunying Liao, Shan Du, Huili Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.11725v2 (`arXiv:2112.11725v2`); arXiv math.NT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every formalizable definition, lemma, theorem, and conjecture across Sections 1–6 of
`arXiv:2112.11725` (`main.tex`) is formalized inside
`namespace Papers.arxiv_2112_11725` under standard Lean axioms on canonical carriers
(`Nat.generalizedTotient`, `Nat.totient`, `ArithmeticFunction.moebius`, `jacobiSym`,
`ArithmeticFunction.cardFactors`, and `ArithmeticFunction.cardDistinctFactors`). Three minor
statement/prose discrepancies identified during formalization (the overlapping first-branch
hypothesis in Theorem 4.1, an intermediate parity remark in the proof of Theorem 5.2, and the
quantifier order vs. uniform truth of Conjecture 6.1) are documented with compiling Lean
counterexamples and sharp repaired/verified statements in
`## Formalization Notes`.

## Shared Mathematical Background Modules

- [`PaperLib.NumberTheory.ArithmeticFunction.GeneralizedEuler`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumberTheory/ArithmeticFunction/GeneralizedEuler.lean):
  Cai's generalized Euler totient `Nat.generalizedTotient`, Möbius inversion, prime-factor and
  prime-power splitting recurrences, Liao–Luo's divisibility identity, Jacobi-symbol floor
  identities for `e ∈ {4, 6, 8, 12}`, and the Möbius–Jacobi Euler product.
- [`PaperLib.NumberTheory.ArithmeticFunction.GeneralizedEulerSmall`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumberTheory/ArithmeticFunction/GeneralizedEulerSmall.lean):
  explicit closed-form formulas for `φ_3(n)`, `φ_4(n)`, and `φ_6(n)` (Cai–Shen–Hu 2013;
  Shen–Cai–Hu 2016).

## Paper Section-to-Module Mapping

| Paper Section / Labels | Module | Main Declarations |
|:--- |:--- |:--- |
| Sec. 1–2 (Eq. (1), Lemmas 2.1–2.6) | [`Basic.lean`](Papers/arxiv_2112_11725/Basic.lean) | `cast_generalizedTotient_eq_sum_moebius`, `ratCast_div_eight_of_odd`, `ratCast_div_twelve_of_coprime_six`, `sum_moebius_mul_jacobiSym_of_prod`, `ratCast_generalizedTotient_{three,four,six}_eq_of_prod`, `ratCast_generalizedTotient_eq_totient_div_of_prod` |
| Sec. 3 (Eq. (6), Theorem 3.1, Eq. (7)) | [`ExplicitEight.lean`](Papers/arxiv_2112_11725/ExplicitEight.lean) | `generalizedTotient_eight_two_pow`, `eight_mul_generalizedTotient_eight_of_odd`, `ratCast_generalizedTotient_eight_eq`, `ratCast_generalizedTotient_eight_eq_of_prod`, `generalizedTotient_eight_examples` |
| Sec. 4 (Theorem 4.1, Eq. (16)) | [`ExplicitTwelveSmooth.lean`](Papers/arxiv_2112_11725/ExplicitTwelveSmooth.lean) | `generalizedTotient_twelve_eq_zero_of_lt`, `generalizedTotient_twelve_{twelve,twenty_four,three_pow,two_mul_three_pow,two_pow_mul_three_pow_ge,two_pow_ge_four}`, `ratCast_generalizedTotient_twelve_two_pow_three_pow`, `thm_4_1_literal_first_branch_counterexample` |
| Sec. 4 (Theorem 4.2, Eq. (17)) | [`ExplicitTwelve.lean`](Papers/arxiv_2112_11725/ExplicitTwelve.lean) | `twelve_mul_generalizedTotient_twelve_of_coprime_six`, `ratCast_generalizedTotient_twelve_eq`, `ratCast_generalizedTotient_twelve_eq_of_prod`, `generalizedTotient_twelve_examples` |
| Sec. 5 (Theorem 5.1, single-prime cases) | [`ParityEightSinglePrime.lean`](Papers/arxiv_2112_11725/ParityEightSinglePrime.lean) | `IsOddPhiEightForm`, `isOddPhiEightForm_def`, `odd_totient_mod_sixteen`, `two_pow_dvd_totient_of_odd`, `two_pow_succ_dvd_totient_of_exists_mod_four`, `totient_mod_{eight,sixteen}_of_card_*_mod_four`, `odd_phi_eight_single_prime_alpha_{zero,one,two,three}` |
| Sec. 5 (Theorem 5.1, full equivalence) | [`ParityEight.lean`](Papers/arxiv_2112_11725/ParityEight.lean) | `odd_generalizedTotient_eight_iff` |
| Sec. 5 (Theorem 5.2, predicate & single-prime cases) | [`ParityTwelveSinglePrime.lean`](Papers/arxiv_2112_11725/ParityTwelveSinglePrime.lean) | `IsOddPhiTwelveForm`, `isOddPhiTwelveForm_def`, `odd_phi_twelve_single_prime_{zero_zero,one_zero,zero_one,two_zero,one_one,two_one}`, `even_phi_twelve_single_prime_other` |
| Sec. 5 (Theorem 5.2, full equivalence) | [`ParityTwelve.lean`](Papers/arxiv_2112_11725/ParityTwelve.lean) | `odd_generalizedTotient_twelve_iff`, `thm_5_2_prose_three_mul_seven_counterexample` |
| Sec. 6 (Conjecture 6.1, odd/even floor equations) | [`Conjecture.lean`](Papers/arxiv_2112_11725/Conjecture.lean) | `JacobiFloor{Odd,Even}Eq`, `{Pointwise,Uniform}JacobiFloorConjectureAt`, `pointwiseJacobiFloorConjectureAt`, `uniformJacobiFloorConjectureAt_{two,three,four,six,eight,twelve}`, `not_uniformJacobiFloorConjectureAt_five`, `not_uniformJacobiFloorConjecture` |
| Umbrella entrypoint | [`Papers/arxiv-2112.11725.lean`](Papers/arxiv_2112_11725/) | Re-exports all nine paper modules |
