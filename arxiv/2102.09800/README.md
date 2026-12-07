# Formalization of *A short characterization of the Octonions* (`arXiv:2102.09800v4`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Erwin Kleinfeld and Yoav Segev, *A short characterization of the Octonions*, Communications in Algebra 49 (2021), 3922–3933 (`arXiv:2102.09800v4`).

## Source & Attribution

- **Title**: *A short characterization of the Octonions*
- **Author(s)**: Erwin Kleinfeld, Yoav Segev
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2102.09800 (`arXiv:2102.09800v4`); DOI: https://doi.org/10.1080/00927872.2021.1943425; Communications in Algebra
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Map

Every compiled definition, hypothesis, intermediate lemma, proposition, theorem, and counterexample remark in `main.tex` (`arXiv:2102.09800v4`) is formalized in `namespace Papers.arxiv_2102_09800` and exported through [`Papers/arxiv_2102_09800.lean`](Papers/arxiv_2102_09800/):

- [`Papers/arxiv_2102_09800/Defs.lean`](Papers/arxiv_2102_09800/Defs.lean):
  - Definitions 2.1 (`assoc`, `comm`, `commCenterSet`), Remark 3.4 zero-divisor predicates (`IsNotLeftZeroDivisor`, `IsNotRightZeroDivisor`, `IsNotZeroDivisor`), Section 3 Hypotheses `(A)` and `(B)` (`HypA`, `HypB`), and Hypotheses 1.2 `(H1)`–`(H3)`, `(T1)`–`(T2)` (`HypH1`, `HypH2`, `HypH3`, `HypH3Unital`, `HypT1`, `HypT2`).
- [`Papers/arxiv_2102_09800/Preliminaries.lean`](Papers/arxiv_2102_09800/Preliminaries.lean):
  - Bridge lemmas for Definitions 2.1 and Hypotheses 1.2 (`isAlternative_iff_assoc`, `mem_nucleus_iff_left`, `mem_nucleus_iff_middle`, `mem_nucleus_iff_right`, `mem_assocCenter_iff_nucleus_comm`, `mem_commCenterSubring_iff_mem_commCenterSet`, `hypB_iff_commCenterSubring`, `hypH3_iff_unital`, `hypT2_iff_unitalSubring`).
  - Remark 3.4 equivalence (`not_zero_divisor_iff_left_and_right`), Facts 2.2 (`fact_2_2_1`, `fact_2_2_2`, `fact_2_2_3`), Lemma 2.3 (`lem_2_3_1`–`lem_2_3_3`), Lemma 2.4 (`lem_2_4_1`–`lem_2_4_5`), Lemma 2.5 (`lem_2_5`), Lemma 2.6 (`lem_2_6`, `lem_2_6_unital`), and Proposition 1.4(1)–(2) (`prop_1_4_1_of_hypH2`, `prop_1_4_1`, `prop_1_4_1_unital`, `prop_1_4_2`, `prop_1_4_2_unital`).
- [`Papers/arxiv_2102_09800/TripleCommutativity.lean`](Papers/arxiv_2102_09800/TripleCommutativity.lean):
  - Lemma 2.7 (`lem_2_7`, `lem_2_7_unital`), Proposition 1.4(3) (`prop_1_4_3`), and Remark 1.5(2) (`remark_1_5_2_associator_cube`, `remark_1_5_2_counterexample`, `remark_1_5_2_not_hypB` on `NonAssocRing.GoodaireRobinsonZMod3`).
- [`Papers/arxiv_2102_09800/ZeroDivisors.lean`](Papers/arxiv_2102_09800/ZeroDivisors.lean):
  - Lemma 3.1 (`lem_3_1_1`–`lem_3_1_3`), Lemma 3.2 (`lem_3_2`, `lem_3_2_left_and_right`), non-commutativity under `(B)` (`exists_comm_ne_zero_of_not_associative`), and Lemma 3.3 (`lem_3_3`, `lem_3_3_left_and_right`).
  - Theorem 1.1(a) (`thm_1_1_a_isNotZeroDivisor`, `thm_1_1_a`), Theorem 1.3(a) (`thm_1_3_a`, `thm_1_3_a_nonUnital`, `thm_1_3_a_unital`), and characteristic-not-`2` equivalence (`char_ne_two_iff_two_torsion_free`).
- [`Papers/arxiv_2102_09800/MainTheorems.lean`](Papers/arxiv_2102_09800/MainTheorems.lean):
  - Nontriviality of the commutative-associative center (`nontrivial_assocCenter_of_hypA_hypB`).
  - Theorem 1.1(b) and Theorem 1.1 (`thm_1_1_b`, `thm_1_1`, `thm_1_1_b_unital`, `thm_1_1_unital`) and Theorem 1.3(b) and Theorem 1.3 (`thm_1_3_b`, `thm_1_3`, `thm_1_3_b_nonUnital`, `thm_1_3_b_unital`, `thm_1_3_unital`), showing that when `R` has characteristic not `2`, its central quotient ring `NonAssocRing.CentralQuotient R` (`R // C`) is an `8`-dimensional Cayley–Dickson octonion division algebra over its center `NonAssocRing.CentralFractionRing R` (which is a field isomorphic to `NonAssocRing.assocCenter (NonAssocRing.CentralQuotient R)` and, when `R` is unital, to `FractionRing (NonAssocRing.assocCenter R)`).
  - Concrete non-degenerate instantiations on the integral Cayley–Dickson octonion ring `TauCeti.CayleyDickson ℍ[ℤ]` (`witness_cayleyDickson_int`) and the rational Cayley–Dickson octonion division algebra `TauCeti.CayleyDickson ℍ[ℚ]` (`witness_cayleyDickson_rat`).

### Reusable Mathematical Infrastructure in `PaperLib/`

General, paper-independent algebraic results used by the formalization live in `PaperLib/`:

- [`PaperLib/Algebra/NonAssociative/Kleinfeld.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Algebra/NonAssociative/Kleinfeld.lean): Artin's theorem for two-generated subrings, nucleus and commutative-center identities in alternative rings, Kleinfeld's theorem (`commCenterSubring_eq_assocCenter_of_three_torsion_free` / `kleinfeld` and `fourth_pow_commutator_mem_nucleus`), and the Goodaire–Robinson 7-dimensional commutative non-associative alternative algebra over `ZMod 3` (`NonAssocRing.GoodaireRobinsonZMod3`).
- [`PaperLib/Algebra/Octonion/CentralQuotient.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Algebra/Octonion/CentralQuotient.lean): Localization of an alternative ring without zero divisors at its nonzero commutative-associative center (`NonAssocRing.CentralQuotient` and `NonAssocRing.CentralFractionRing`), proving that `CentralFractionRing R` is a field isomorphic to `assocCenter (CentralQuotient R)` (and to `FractionRing (assocCenter R)` in the unital case) and that `CentralQuotient R` is a non-associative alternative domain.
- [`PaperLib/Algebra/Octonion/BruckKleinfeld.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Algebra/Octonion/BruckKleinfeld.lean): Cayley–Dickson octonion algebras (`NonAssocRing.CayleyDicksonOctonion`, built via `TauCeti.CayleyDickson.Double` and `NonAssocRing.cayleyDicksonDoubleEquiv`) and the Bruck–Kleinfeld theorem (`NonAssocRing.bruck_kleinfeld_octonion_division`, `NonAssocRing.bruck_kleinfeld_centralQuotient`) classifying non-associative alternative division rings of characteristic not `2` as `8`-dimensional Cayley–Dickson octonion algebras over their center.

## Scope & Verification

All statements and proofs in this formalization are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` placeholders and zero external axioms.

## Formalization Notes

None.
