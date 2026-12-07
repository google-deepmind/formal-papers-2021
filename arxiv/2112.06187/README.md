# On the $3$-adic Valuation of the Narayana Numbers

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, unconditional Lean 4 formalization under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`; zero external axioms and zero unproved hypotheses) of Russelle
Guadalupe's paper *On the $3$-adic valuation of the Narayana numbers* (`arXiv:2112.06187`).

## Source & Attribution

- **Title**: *On the $3$-adic valuation of the Narayana numbers*
- **Author(s)**: Russelle Guadalupe
- **Copyright**: Copyright © 2021 Russelle Guadalupe (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.06187 (`arXiv:2112.06187v2`); arXiv math.NT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Let $\{a_n\}_{n \ge 0}$ be the Narayana sequence defined by $a_0 = 0$, $a_1 = a_2 = 1$, and
$a_n = a_{n - 1} + a_{n - 3}$ for $n \ge 3$. Every definition, lemma, proposition, and theorem in
`Guadalupe_3AdicNarayana.tex` (`arXiv:2112.06187`) is formalized in `namespace Papers.arxiv_2112_06187`
and proved under standard Lean axioms:

1. **Section 2 — Preliminaries (`Papers/arxiv_2112_06187/Preliminaries.lean`)**:
   - Definition of `narayana` ($\{a_n\}_{n \ge 0}$) together with recurrence, positivity, and
     monotonicity lemmas (`narayana_rec`, `narayana_pos`, `narayana_mono`, `narayana_strictMonoOn`).
   - Lemma 2.1 ( → `padicValNat_factorial_bounds`): for every integer $m \ge 1$
     and prime $p$,
     $$\frac{m}{p - 1} - \left\lfloor \frac{\log m}{\log p} \right\rfloor - 1 \le \nu_p(m!) \le \frac{m - 1}{p - 1}.$$
   - Lemma 2.2 ( → `narayana_exp_bounds`, `supergoldenRatio_eq_rpow_radical`,
     with `Real.supergoldenRatio`, `Real.one_lt_supergoldenRatio`,
     `Real.pow_three_eq_sq_add_one_iff`, `Polynomial.supergoldenPoly`, and
     `Polynomial.irreducible_supergoldenPoly_rat`): irreducibility of $f(x) = x^3 - x^2 - 1$ over
     $\mathbb{Q}$, verification that Cardano's formula
     $$\alpha = \frac{1}{3}\left(1 + \sqrt[3]{\frac{29 - 3\sqrt{93}}{2}} + \sqrt[3]{\frac{29 + 3\sqrt{93}}{2}}\right)$$
     gives the unique real root $\alpha > 1$ of $f$, and the two-sided exponential bounds
     $\alpha^{n - 3} \le a_n \le \alpha^{n - 1}$ for all $n \ge 1$.
   - Lemma 2.3 ( → `narayana_add_eq`, `narayana_add_eq_sub`): for all integers
     $m \ge 3$ and $n \ge 0$,
     $$a_{m + n} = a_{m - 1} a_{n + 2} + a_{m - 3} a_{n + 1} + a_{m - 2} a_n = a_{m - 1} a_{n + 2} + (a_m - a_{m - 1}) a_{n + 1} + a_{m - 2} a_n.$$

2. **Section 3 — The $3$-adic Valuation (`Papers/arxiv_2112_06187/ThreeAdicValuation.lean`)**:
   - Proposition 3.1 (→ `narayana_eight_mul_three_pow_modEq`):
     congruences modulo $3^{n + 3}$ for $a_{8 s \cdot 3^n}$, $a_{8 s \cdot 3^n + 1}$, and
     $a_{8 s \cdot 3^n + 2}$ for all integers $s \ge 1$ and $n \ge 1$.
   - Theorem 1.1 ( → `padicValNat_three_narayana` and the seven residue-class
     theorems `padicValNat_three_narayana_eq_zero`, `padicValNat_three_narayana_eq_one`,
     `padicValNat_three_narayana_eq_two`, `padicValNat_three_narayana_modEq_twentyThree`,
     `padicValNat_three_narayana_modEq_twentyOne`, `padicValNat_three_narayana_modEq_zero`,
     `padicValNat_three_narayana_modEq_sixteen`): complete closed-form characterization of
     $\nu_3(a_n)$ for all integers $n \ge 1$.

3. **Section 4 — Factorial Narayana Numbers (`Papers/arxiv_2112_06187/FactorialDiophantine.lean`)**:
   - Intermediate logarithmic and finite-box bounds ( →
     `floor_factorial_bound_le_log_div_log_three`, `factorial_lt_half_pow`,
     `lt_three_add_mul_log_div_log_supergoldenRatio`, `narayana_eq_factorial_upper_bounds`),
     establishing $m \le 68$ and $n \le 630$ whenever $a_n = m!$ with $n \ge 1$ and $m \ge 6$.
   - Theorem 1.2 ( → `narayana_eq_factorial_iff`): the only solutions to
     $a_n = m!$ in positive integers $n$ and $m$ are
     $$(n, m) \in \{(1, 1), (2, 1), (3, 1), (4, 2), (7, 3)\}.$$

## Section-to-Module Mapping

| Source section | Lean module | Key declarations |
|:--- |:--- |:--- |
| Abstract & Section 1 (definitions & main statements) | `Papers/arxiv_2112_06187.lean` | Re-exports `narayana`, `padicValNat_three_narayana`, `narayana_eq_factorial_iff` |
| Section 2 (Preliminaries, Lemmas 2.1–2.3) | `Papers/arxiv_2112_06187/Preliminaries.lean` | `narayana`, `padicValNat_factorial_bounds`, `supergoldenRatio_eq_rpow_radical`, `narayana_exp_bounds`, `narayana_add_eq`, `narayana_add_eq_sub` |
| Section 3 (Proof of Theorem 1.1, Proposition 3.1) | `Papers/arxiv_2112_06187/ThreeAdicValuation.lean` | `narayana_eight_mul_three_pow_modEq`, `padicValNat_three_narayana` (+ 7 residue-class lemmas) |
| Section 4 (Proof of Theorem 1.2) | `Papers/arxiv_2112_06187/FactorialDiophantine.lean` | `floor_factorial_bound_le_log_div_log_three`, `lt_three_add_mul_log_div_log_supergoldenRatio`, `narayana_eq_factorial_upper_bounds`, `narayana_eq_factorial_iff` |
