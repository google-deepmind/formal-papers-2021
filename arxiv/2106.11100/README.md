# Alternative Rings Whose Associators Are Not Zero-Divisors (`arXiv:2106.11100v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of Erwin Kleinfeld and Yoav Segev, *Alternative rings whose associators are not zero-divisors*, `arXiv:2106.11100v2` (*Arch. Math.* 2021, DOI `10.1007/s00013-021-01646-5`), proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Alternative rings whose associators are not zero-divisors*
- **Author(s)**: Erwin Kleinfeld, Yoav Segev
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2106.11100 (`arXiv:2106.11100v2`); DOI: https://doi.org/10.1007/s00013-021-01646-5; Archiv der Mathematik (Rank #192)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Summary

Let $R$ be a proper (nonassociative, not necessarily unital) alternative ring whose nonzero associators $(x, y, z) = (xy)z - x(yz)$ are not zero divisors. Kleinfeld and Segev prove:

1. **Part (a)** (`Papers.arxiv_2106_11100.main_theorem_part_a`): $R$ has no zero divisors (`NoZeroDivisors R`), and its nucleus $N$ coincides with its commutative-associative center $C$ (`nucleus_le_and_eq_assocCenter_of_associator`).
2. **Part (b)** (`Papers.arxiv_2106_11100.main_theorem_part_b`): If moreover $\neg(\forall x \in R,\, 2 x = 0)$, then $F = \mathrm{CentralFractionRing}(R)$ is a field (the fraction field of $C$), and the central quotient ring $E = \mathrm{CentralQuotient}(R)$ ($R // C$) is an $8$-dimensional alternative division algebra over $F$ with center $\mathrm{assocCenter}(E) \simeq F$, isomorphic over $F$ to a Cayley--Dickson octonion algebra $\mathrm{CayleyDicksonOctonion}(F; \alpha, \beta, \gamma)$ for nonzero scalars $\alpha, \beta, \gamma \in F$. When $R$ is unital, $F$ and $\mathrm{assocCenter}(E)$ are canonically isomorphic to Mathlib's `FractionRing (assocCenter R)` (`Papers.arxiv_2106_11100.main_theorem_part_b_unital`).
3. **Remark 3.2 one-sided refinements** (`Papers.arxiv_2106_11100.main_theorem_leftZeroDivisor`, `Papers.arxiv_2106_11100.main_theorem_rightZeroDivisor`): Both parts hold assuming only that no nonzero associator of $R$ is a left zero divisor (respectively, assuming only that no nonzero associator of $R$ is a right zero divisor).

## Formalization Notes

None.

## Module Map

### `Papers/arxiv_2106_11100/`
- `Papers/arxiv_2106_11100.lean`: Root export module importing `MainTheorem` and `Preliminaries`.
- `Papers/arxiv_2106_11100/Preliminaries.lean`: Section 2 definitions (Definitions 2.1 (1)–(5)), associator and nuclear commutator identities (Lemma 2.2 (1)–(6)), left/right/two-sided zero-divisor definitions and Remark 3.2 one-sided refinements, Lemma 3.1 (1)–(3), Part (a) of the Main Theorem (`noZeroDivisors_of_associator_not_isZeroDivisor`), and non-vacuity/sharpness witnesses on `TauCeti.CayleyDickson ℍ[ℤ]`, `TauCeti.Octonion ℤ`, and `ℤ × ℤ`.
- `Papers/arxiv_2106_11100/MainTheorem.lean`: Section 1 and Section 3 Main Theorem (`main_theorem_part_a`, `main_theorem_part_b`, `main_theorem`), Remark 3.2 one-sided zero-divisor refinements (`main_theorem_leftZeroDivisor`, `main_theorem_rightZeroDivisor`), canonical embedding and fraction-field characterization (`main_theorem_fractionField_and_embedding`, `main_theorem_part_b_unital`), and the joint non-vacuity witness `cayleyDickson_quaternion_int_main_theorem_witness`.

### Upstream `PaperLib/` Dependencies
- `PaperLib/Algebra/NonAssociative/Alternative.lean`: Associators, alternative laws, left/middle/right nuclei, and associative center `NonAssocRing.assocCenter`.
- `PaperLib/Algebra/NonAssociative/Kleinfeld.lean`: Kleinfeld's fourth-power commutator nuclearity theorem (`NonAssocRing.sq_mul_sq_commutator_mem_nucleus`) and Smiley--Bruck--Kleinfeld nilpotency of associators in commutative alternative rings (`NonAssocRing.associator_sq_eq_zero_of_comm`).
- `PaperLib/Algebra/Octonion/CentralQuotient.lean`: Bruck--Kleinfeld central quotient `NonAssocRing.CentralQuotient R` ($R // C$) and central fraction field `NonAssocRing.CentralFractionRing R` of a non-unital nonassociative ring, center identification `NonAssocRing.assocCenterCentralQuotientEquiv`, and `FractionRing` equivalence for unital rings.
- `PaperLib/Algebra/Octonion/BruckKleinfeld.lean`: Cayley--Dickson octonion algebras `NonAssocRing.CayleyDicksonOctonion` and Bruck--Kleinfeld Theorem A for central quotients (`NonAssocRing.bruck_kleinfeld_centralQuotient`).

## Scope & Verification

All definitions, intermediate lemmas, and main theorems from `main.tex` (`arXiv:2106.11100v2`) are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.
