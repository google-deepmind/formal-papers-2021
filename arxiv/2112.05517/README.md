# $N$-Sociable Heronian Triangles (`arXiv:2112.05517v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Nart Shalqini, *$N$-sociable Heronian Triangles* (`arXiv:2112.05517v1`, *Pi Mu Epsilon Journal*, Vol. 15, No. 5, pp. 303–309, 2021).

## Overview & Scope

All definitions, lemmas, theorems, examples, and figure-based constructions of `arXiv:2112.05517v1` are formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on `EuclideanGeometry.HeronianTriangle` (`PaperLib/Geometry/Euclidean/HeronianTriangle.lean`).

An $n$-sociable Heronian cycle is a cyclic list $H_1, \dots, H_n$ of Heronian triangles (integer side lengths and positive integer area) such that at least one $H_i$ is not equable ($A(H_i) \ne p(H_i)$) and $A(H_i) = p(H_{i+1 \bmod n})$ for every $i$, considered up to cyclic rotation and triangle congruence. Shalqini proves that $(3, 25, 26)$ is the unique Heronian triangle with $A < p$ that can appear in an $n$-sociable cycle, and that every $n$-sociable Heronian cycle is built exclusively from copies of the unique amicable pair $u = (9, 12, 15) \to v = (3, 25, 26)$ and the equable triangle $w = (9, 10, 17)$.

## Module Map

| Paper Reference | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Definition 1 | `Papers.arxiv_2112_05517.Defs` | `IsSociableCycle`, `IsCycleRotated`, `IsCycleCongruent`, `areAmicable_triNineTwelveFifteen_triThreeTwentyFiveTwentySix` |
| Lemma 1 | `Papers.arxiv_2112_05517.Defs` | `exists_area_lt_perimeter_of_isSociableCycle` |
| Lemma 2 | `Papers.arxiv_2112_05517.Defs` | `area_sq_eq_perimeter_mul_half_sortedSub_prod`, `perimeter_dvd_area_sq_of_mem_isSociableCycle` |
| Theorem 1 | `Papers.arxiv_2112_05517.Defs` | `sortedSubC_dvd_two_pow_mul_add_pow` |
| Lemma 3 | `Papers.arxiv_2112_05517.Defs` | `sortedSubA_le_three_and_sortedSubB_le_nine` |
| Theorem 2 | `Papers.arxiv_2112_05517.BoundedCandidates` | `two_pow_sub_three_pow_ne_one`, `three_pow_sub_two_pow_eq_one_iff`, `candidate_triangles_of_area_lt_perimeter` |
| Area & perimeter steps in Theorem 3 | `Papers.arxiv_2112_05517.AreaClassifications` | `no_heronian_perimeter_six`, `heronian_perimeter_twelve_iff`, `no_heronian_area_sixteen`, `no_heronian_area_eighteen`, `no_heronian_area_sixtyeight`, `heronian_area_thirtySix_iff`, `heronian_area_fiftyFour_iff`, `heronian_area_twoHundredFour_iff`, `heronian_area_oneThousandSevenHundredThirtyFour_iff` |
| Theorem 3 | `Papers.arxiv_2112_05517.CycleClassification` | `unique_area_lt_perimeter_in_isSociableCycle`, `mem_isSociableCycle_isBuildingBlock` |
| Figure 1 | `Papers.arxiv_2112_05517.CycleClassification` | `unique_two_sociable_cycle`, `unique_three_sociable_cycle` |
| Conclusion, Equation (5), Figure 2, Figure 3 | `Papers.arxiv_2112_05517.CycleClassification` | `canonicalCycle`, `blockCycle`, `canonicalCycle_isSociableCycle`, `blockCycle_isSociableCycle`, `blockCycle_not_isCycleCongruent`, `replace_amicable_with_equable`, `replace_equable_with_amicable`, `five_sociable_cycles_classification` |

## Source & Attribution

- **Title**: *$N$-sociable Heronian Triangles*
- **Author**: Nart Shalqini
- **Publication**: *Pi Mu Epsilon Journal*, Vol. 15, No. 5, pp. 303–309, 2021
- **Source e-print**: `arXiv:2112.05517v1` (<https://arxiv.org/abs/2112.05517>)
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`, <https://creativecommons.org/licenses/by/4.0/>; legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>), provided without warranties.
- **Copyright notice**: Copyright (c) 2021 Nart Shalqini.
- **Adaptation & non-endorsement notice**: This Lean 4 formalization is an adapted work translating the definitions, theorem statements, and proofs of `arXiv:2112.05517v1` into Lean 4. No endorsement by the original author is implied.
