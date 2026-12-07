# Formalization of *Proof of the integrality of Somos-5* (`arXiv:2105.03524`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Anton Enste's preprint *"Proof of the integrality of Somos-5"* (*"Simple proof of the integrality of the Somos-5 sequence"*, `arXiv:2105.03524`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Proof of the integrality of Somos-5* (metadata title: *Simple proof of the integrality of the Somos-5 sequence*)
- **Author(s)**: Anton Enste
- **Copyright**: Copyright © 2021 Anton Enste (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.03524 (`arXiv:2105.03524v1`, submitted 2021-05-07; arXiv math.NT (2021))
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all definitions, arithmetic lemmas, and main theorems of the compiled paper (`main.tex`) with zero `sorry`s and zero custom axioms:

1. **Somos-5 rational sequence (`somos5`) and natural-number projection (`somos5Nat`)**:
   Defined on $\mathbb{N} \to \mathbb{Q}$ by $a_0 = a_1 = a_2 = a_3 = a_4 = 1$ and
   $$a_n = \frac{a_{n-1} a_{n-4} + a_{n-2} a_{n-3}}{a_{n-5}} \qquad (n \ge 5),$$
   together with explicit verification of the first twelve terms $1, 1, 1, 1, 1, 2, 3, 5, 11, 37, 83, 274$.
2. **Elementary divisibility, gcd, and modular lemmas**:
   Euclid's lemma, multiplicative coprimality characterizations $\gcd(a, x) = \gcd(a, y) = 1 \iff \gcd(a, xy) = 1$ and $\gcd(a, x) = \gcd(a, y) = \gcd(b, x) = \gcd(b, y) = 1 \iff \gcd(ab, xy) = 1$, additive gcd invariance $\gcd(x, y) = 1 \iff \gcd(x + y, y) = 1$, and zero-congruence invariance $y \equiv 0 \pmod z \iff y \cdot b \equiv 0 \pmod z$ when $\gcd(b, z) = 1$.
3. **Predecessor coprimality and integrality**:
   Simultaneous induction proving that every term $a_n$ is a positive natural number (`somos5_isNat`, `somos5Nat_cast`), satisfies $a_{n-1} a_{n-4} + a_{n-2} a_{n-3} \equiv 0 \pmod{a_{n-5}}$ for all $n \ge 5$ (`somos5_modEq_zero`), is coprime to its two predecessors for all $n \ge 2$ (`somos5_coprime_two`, `somos5_rat_coprime_two`), and is coprime to its four predecessors for all $n \ge 4$ (`somos5_coprime_four`, `somos5_rat_coprime_four`).

## Module & Source Mapping

| Source item (`main.tex`) | Module | Lean declaration(s) |
|:--- |:--- |:--- |
| Definition (``, lines 50–57) | `Papers/arxiv_2105_03524/Somos5.lean` | `somos5`, `somos5_rec`, `somos5_first_twelve`, `somos5Nat` |
| Unlabelled Lemma (Euclid's Lemma, lines 59–62) | `Papers/arxiv_2105_03524/ArithmeticLemmas.lean` | `euclid_dvd_of_dvd_mul` |
| Lemma (``, lines 64–110) | `Papers/arxiv_2105_03524/ArithmeticLemmas.lean` | `gcd_mul_right_eq_one_iff` |
| Lemma (``, lines 112–138) | `Papers/arxiv_2105_03524/ArithmeticLemmas.lean` | `gcd_mul_eq_one_iff` |
| Lemma (``, lines 140–170) | `Papers/arxiv_2105_03524/ArithmeticLemmas.lean` | `gcd_add_self_left_eq_one_iff`, `gcd_add_self_right_eq_one_iff` |
| Theorem (parts a & b, lines 172–268) | `Papers/arxiv_2105_03524/Somos5.lean` | `somos5_coprime_step`, `somos5_coprime_two`, `somos5_rat_coprime_two`, `somos5_coprime_four`, `somos5_rat_coprime_four` |
| Lemma (``, lines 270–291) | `Papers/arxiv_2105_03524/ArithmeticLemmas.lean` | `mul_modEq_zero_iff_of_gcd_eq_one`, `modEq_zero_iff_of_mul_modEq` |
| Theorem (lines 292–344) | `Papers/arxiv_2105_03524/Somos5.lean` | `somos5_malouf_identity`, `somos5_malouf_modEq_zero`, `somos5_congruence_step`, `somos5_modEq_zero`, `somos5_dvd_num`, `somos5_isNat`, `somos5Nat_cast` |
| Public umbrella export | `Papers/arxiv_2105_03524.lean` | Re-exports `ArithmeticLemmas` and `Somos5` |
