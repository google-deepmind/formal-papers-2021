# Construction of APN Permutations via Walsh Zero Spaces (`arXiv:2110.15582v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

This file records factual discrepancies identified in the compiled source of Benjamin Chase and Petr Lisoněk, *Construction of APN permutations via Walsh zero spaces* (`arXiv:2110.15582v1`, `main.tex`) during formalization under standard Lean axioms.

### 1. Section 6.1 WZ space count on $\mathbb{F}_{2^5}$ (`main.tex:820-821`)

- **Source statement**: In Section 6.1 (`main.tex`, lines 820–823), describing the 64 WZ spaces of $f(x) = x^3$ on $\mathbb{F}_{2^5}$ from Canteaut–Perrin, the paper writes: *"32 of them are obtained from Proposition 4.3 with $m = n = 5$, and the remaining 32 of them are obtained from Proposition 4.1 with $S = \mu \mathbb{F}_2$ where $\mu \in \mathbb{F}_{2^5}$."*
- **Note**: Proposition 4.3 (`prop_trace_subfield`) requires $\mu \in \mathbb{F}_{2^n}^*$, so there are only $2^5 - 1 = 31$ distinct WZ spaces obtained from Proposition 4.3 at $m = n = 5$ (and setting $\mu = 0$ collapses the space to $\{0\} \times \{0\}$, which has dimension $0 \ne 5$ and is not a WZ space).
- **Counterexample**: Proved under standard Lean axioms in `Papers.arxiv_2110_15582.f32_wzSpaces_counterexample_thirty_two` (`Papers/arxiv_2110_15582/F32WZSpaces.lean`): the family of Proposition 4.3 spaces over $\mu \in \mathbb{F}_{2^5}^*$ has cardinality $31 \ne 32$, and `not_isWZSpace_traceFullWZSpace_zero` shows that $\mu = 0$ does not produce a WZ space.
- **Formalization**: The 64th WZ space is the trivial WZ space $Z_{0b} = \{0\} \times \mathbb{F}_{2^5}$ (`trivialWZSpaceRight`), which is disjoint from both the 31 Proposition 4.3 spaces and the 32 Proposition 4.1 spaces $S = \mu \mathbb{F}_2$ ($\mu \in \mathbb{F}_{2^5}$, where $\mu = 0$ gives $Z_{a0} = \mathbb{F}_{2^5} \times \{0\}$). Together these yield $31 + 32 + 1 = 64$ pairwise distinct WZ spaces of $f(x) = x^3$ on $\mathbb{F}_{2^5}$, proved in `Papers.arxiv_2110_15582.f32_wzSpaces_card_sixty_four` and instantiated on `GaloisField 2 5` in `Papers.arxiv_2110_15582.f32_wzSpaces_card_sixty_four_galoisField_five`.

## Source & Attribution

- **Title**: *Construction of APN permutations via Walsh zero spaces*
- **Author(s)**: Benjamin Chase, Petr Lisonek
- **Copyright**: Copyright © 2021 Benjamin Chase, Petr Lisonek (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.15582 (`arXiv:2110.15582v1`); arXiv cs.IT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete, `sorry`-free Lean 4 formalization of every mathematical definition, example, lemma, proposition, corollary, and application in Benjamin Chase and Petr Lisoněk, *Construction of APN permutations via Walsh zero spaces* (`arXiv:2110.15582v1`).

All declarations live in `namespace Papers.arxiv_2110_15582`, are re-exported by `Papers/arxiv_2110_15582.lean`, and depend solely on **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with no external axioms or megatheorems.

One minor counting discrepancy in Section 6.1 (`main.tex:820-821`, claiming 32 rather than 31 WZ spaces from Proposition 4.3 at $m = n = 5$) is documented in `## Formalization Notes` together with both a formal counterexample (`f32_wzSpaces_counterexample_thirty_two`) and the repaired 64-space classification (`f32_wzSpaces_card_sixty_four` and `f32_wzSpaces_card_sixty_four_galoisField_five`).

## Module Map

| Module | Paper Section | Key Declarations |
| --- | --- | --- |
| `Defs.lean` | Sections 1–3 | `walshTransform`, `IsWalshZero`, `IsWZSpace` (Def. 2.1), `IntersectTrivially`, `trivialWZSpaceLeft`, `trivialWZSpaceRight`, `frobPow`, `goldInvPow`, `goldFracPow`, `IsICompatible` (Def. 3.2) |
| `CCZConstruction.lean` | Section 2 | `traceBilinForm`, `traceProdDualEquiv`, `prop_wz_disj` (Prop. 2.2), `exists_apn_perm_cczEquiv_of_trivially_intersecting` |
| `GoldWalshZeros.lean` | Section 3 | `isAPN_goldFunction_of_odd_coprime`, `prop_wz_test` (Prop. 3.1), `ex_triv_compa_*` (Ex. 3.3), `prop_subfield_compatible` (Prop. 3.4), `lemma_f8_linear` (Lem. 3.5), `cor_f8_compatible` (Cor. 3.6), `not_goldInvPow_eq_frobPow_of_three_lt` |
| `WZConstructions.lean` | Section 4 | `compWZSpace`, `prop_comp` (Prop. 4.1), `xiWZSpace`, `prop_xi` (Prop. 4.2), `traceSubfieldWZSpace`, `prop_trace_subfield` (Prop. 4.3), `traceFullWZSpace` |
| `TrivialIntersections.lean` | Sections 3, 5 | `prop_TI_0_n_n_2` (Prop. 5.1), `prop_TI_hard_1` (Prop. 5.2), `prop_TI_hard_2` (Prop. 5.3), `natCard_f8_two_dim_compatible`, `natCard_f8_three_dim_compatible`, `exists_witness_prop_TI_hard_1_galoisField_nine`, `exists_witness_prop_TI_hard_2_galoisField_nine` |
| `F32WZSpaces.lean` | Section 6.1 | `f32_wzSpaces_counterexample_thirty_two`, `f32_wzSpaces_card_sixty_four`, `f32_wzSpaces_card_sixty_four_galoisField_five` |
| `AlgebraicDegree.lean` | Section 6.2 | `algebraicDegree_mul_le`, `algebraicDegree_eq_of_isEAEquiv`, `sum_powerset_eq_zero_of_algebraicDegree_lt` |
| `DegreeFourAPN.lean` | Section 6.2 | `xiWZAdjoint`, `trace_mul_xiWZAdjoint`, `degFourPhi`, `degFourPhi_comp_three`, `degFourPerm`, `bijective_degFourPerm`, `isCCZEquiv_degFourPerm`, `isAPN_degFourPerm`, `algebraicDegree_degFourPerm_le` |
| `Section62.lean` | Section 6.2 | `four_le_algebraicDegree_degFourPerm`, `algebraicDegree_degFourPerm_eq_four`, `section6_2_apn_degrees_two_four_five`, `section6_2_apn_degrees_two_four_five_galoisField_nine` |
