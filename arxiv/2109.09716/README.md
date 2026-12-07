# Functions on Products of Pseudocompact Spaces (`arXiv:2109.09716`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Evgenii Reznichenko, *Functions on products of pseudocompact spaces*, Topology and its Applications 307 (2022) 107935 (`arXiv:2109.09716`).

## Formalization Notes

Source: Evgenii Reznichenko, *Functions on products of pseudocompact spaces*, `arXiv:2109.09716` (DOI: `10.1016/j.topol.2021.107935`).

None.

## Source & Attribution

- **Title**: *Functions on products of pseudocompact spaces*
- **Author(s)**: Evgenii Reznichenko
- **Copyright**: Copyright © 2021 Evgenii Reznichenko (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.09716 (`arXiv:2109.09716v2`); DOI: https://doi.org/10.1016/j.topol.2021.107935; Topology and its Applications, 307 (2022) 107935
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Status

All results of `arXiv:2109.09716` (`scfps.tex`) are formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Section 1 — Introduction & Sharpness Remarks**:
  - **Theorem 1(a) (``, Glicksberg 1959)** (`Theorem1.lean`): `extendsContinuously₂_of_isPseudocompact_prod`, `extendsContinuouslyPi_of_isPseudocompact`, `theorem_ti_a`.
  - **Theorem 1(b) (``) / Theorem 4 (``)** (`MainResults.lean`): `extendsSeparatelyContinuousPi_of_continuous_of_isPseudocompact`, `theorem_t3`, `theorem_ti_b`.
  - **Theorem 1(c) (``, Grothendieck 1952)** (`Grothendieck.lean`, `Corollary1.lean`, `Theorem1.lean`): `extendsSeparatelyContinuous₂_of_countablyCompact`, `extendsSeparatelyContinuousPi_of_countablyCompact`, `theorem_ti_c`.
  - **Section 1, Remark (a)** (`ProductSpaces.lean`): `exists_countablyCompact_not_isPseudocompact_prod`, `exists_countablyCompact_continuous_not_extendsContinuously₂`.
  - **Section 1, Remark (b)** (`RemarkB.lean`): `exists_isPseudocompact_separatelyContinuous_not_extendsSeparatelyContinuous₂`, constructed unconditionally via a self-contained Shakhmatov (1986) space $X_1$ and $X_2 = C_p(X_1, [0, 1])$.
- **Section 2 — Notation and Preliminaries**:
  - **Projections, splices, restrictions, currying, and $n$-separate continuity / $n$-$\beta$-extendability** (`Defs.lean`): `projSet`, `spliceSet`, `fiberRestrict`, `fiberRestrict_subset_eq`, `currySetHomeomorph`, `PointwiseSeparatelyContinuousMap`, `currySetSeparatelyContinuousHomeomorph`, `IsNSeparatelyContinuous`, `isNSeparatelyContinuous_one_iff_isSeparatelyContinuousPi`, `IsNBetaExtendable`, `ExtendsContinuously₂`, `ExtendsSeparatelyContinuous₂`, `ExtendsSeparatelyContinuous₃`, `ExtendsSeparatelyContinuousPi` (reusing `TopologicalSpace.SeparatelyContinuous`).
  - **Proposition 1 (``)** (`ProductSpaces.lean`, `PreissSimon.lean`, `Proposition1.lean`): full 6-way equivalence `proposition_p1_tfae` and `proposition_p1_isEberleinCompact_iff` (together with Preiss–Simon 1974 Corollary 6 `isClosed_of_eberleinCompactSpace_isPseudocompact` and pseudocompact $\times$ countably compact extension `extendsSeparatelyContinuous₂_of_isPseudocompact_countablyCompact`).
  - **Unlabelled Section 2 Proposition (`scfps.tex` lines 211–214) and Corollary 1 (``)** (`Corollary1.lean`): `extendsSeparatelyContinuousPi_of_countablyCompact_except`, `unlabelled_proposition_p2`, `corollary_c1`.
  - **Proposition (``, Reznichenko 1994 Prop. 1.12 / Reznichenko–Uspenskij 1998 Thm. 3.27)** (`MainResults.lean`): `extendsSeparatelyContinuous₂_of_continuous_of_isPseudocompact`.
- **Section 3 — Auxiliary Results**:
  - **Proposition (``)** (`MainResults.lean`): `isNBetaExtendable_two_of_isNSeparatelyContinuous_two`.
  - **Assertion 1 (``)** (`ProductSpaces.lean`, `Assertion1.lean`): countable-closure hull `countableClosureHull`, countable products of Eberlein compacta `eberleinCompactSpace_pi_nat`, intermediate extension lemma `assertion_a1_lemma`, ternary extension `assertion_a1`, and `assertion_a1_pi`.
  - **Assertion 2 (``)** (`Theorem2.lean`): `assertion_a2`.
  - **Assertion 3 (``) and Corollary 2 (``)** (`Assertion3.lean`): `eq_of_isSeparatelyContinuousPi_of_finite_of_dense`, `betaFactor`, `assertion_a3`, `corollary_c2`.
  - **Assertion 4 (``)** (`Theorem2.lean`): `assertion_a4`.
- **Section 4 — Main Results**:
  - **Theorem 2 (``)** (`Theorem2.lean`, `MainResults.lean`): `theorem_t1`, `extendsSeparatelyContinuousPi_of_isNBetaExtendable_two`.
  - **Theorem 3 (``)** (`MainResults.lean`): `extendsSeparatelyContinuousPi_of_isNSeparatelyContinuous_two`, `theorem_t2`.
  - **Theorem 4 (``)** (`MainResults.lean`): `extendsSeparatelyContinuousPi_of_continuous_of_isPseudocompact`, `theorem_t3`.
  - **Non-degenerate joint-hypothesis witnesses** (`MainResults.lean`): `nonVacuity_mainTheorems_unitInterval`, `nonVacuity_proposition_p1_unitInterval`.

## Module Map

- `Papers/arxiv_2109_09716.lean`: Root module re-exporting all 12 submodules below.
- `Papers/arxiv_2109_09716/Defs.lean`: Coordinate projections, splices, restrictions, currying homeomorphisms, separate continuity, $n$-separate continuity, and $n$-$\beta$-extendability.
- `Papers/arxiv_2109_09716/ProductSpaces.lean`: Stone–Čech homeomorphisms, countable-closure hull $Y_2$, compact-factor product permanence, Section 1 Remark (a) sharpness witness, and initial Proposition 1 implications.
- `Papers/arxiv_2109_09716/Assertion3.lean`: Uniqueness on dense subsets of finite products, modified factor spaces $Y_\alpha$, Assertion 3 (``), and Corollary 2 (``).
- `Papers/arxiv_2109_09716/PreissSimon.lean`: Preiss–Simon (1974) Corollary 6 and Proposition 1 `(c) → (f)`, `(c) → (e)`.
- `Papers/arxiv_2109_09716/Grothendieck.lean`: Binary Grothendieck extension theorem (`Theorem \ref{ti}(c)`, $n = 2$).
- `Papers/arxiv_2109_09716/Proposition1.lean`: Closure continuity for pseudocompact $\times$ countably compact products and the full 6-way equivalence of Proposition 1 (``).
- `Papers/arxiv_2109_09716/Corollary1.lean`: Unlabelled Section 2 Proposition (`lines 211–214`), Corollary 1 (``), and finite-product Grothendieck extension.
- `Papers/arxiv_2109_09716/Theorem1.lean`: Theorem 1(a) (Glicksberg's theorem) and Theorem 1(c) (Grothendieck's theorem).
- `Papers/arxiv_2109_09716/Assertion1.lean`: Countable products of Eberlein compacta and Section 3 Assertion 1 (``, including `assertion_a1_lemma`).
- `Papers/arxiv_2109_09716/Theorem2.lean`: Assertion 2 (``), Assertion 4 (``), and Theorem 2 (``).
- `Papers/arxiv_2109_09716/MainResults.lean`: Propositions `` and ``, Theorem 3 (``), Theorem 4 (``), Theorem 1(b) (``), and non-degenerate joint-hypothesis witnesses.
- `Papers/arxiv_2109_09716/RemarkB.lean`: Section 1 Remark (b) via Shakhmatov's (1986) pseudocompact space $X_1$ and $X_2 = C_p(X_1, [0, 1])$.
- `## Formalization Notes`: Formalization notes (`None.`).
