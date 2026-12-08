# On Small Types in Univalent Foundations (`arXiv:2111.00482v5`)

> This formalization is of v5 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *On Small Types in Univalent Foundations*
- **Author(s)**: Tom de Jong, Martín Hötzel Escardó
- **Copyright**: Copyright © 2021 Tom de Jong, Martín Hötzel Escardó (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.00482 (`arXiv:2111.00482v5`); DOI: https://doi.org/10.46298/lmcs-19(2:8)2023; Logical Methods in Computer Science, Volume 19, Issue 2 (May 4, 2023) lmcs:8643
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers Sections 2–6 of Tom de Jong and Martín Hötzel Escardó, *On Small Types in
Univalent Foundations* (`arXiv:2111.00482v5`)—where Sections 1 (Introduction), 7 (Conclusion), and 8
(Acknowledgements) contain prose discussion only—proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2111_00482`.

### Constructive and Univalent Representation in Lean 4

Because Lean 4 includes proof irrelevance (`Prop`), UIP (`Eq` on every type), and classical choice
(`Classical.choice`), the formalization represents the paper's constructive and univalent notions
faithfully without collapsing them to Lean's built-in `Prop` or classical smallness:

- **Subsingleton universes $\Omega_{\mathcal{U}}$ and $\Omega_{\lnot\lnot,\mathcal{U}}$**:
  Modeled as explicit `Type (u + 1)` carriers (`Omega`, `OmegaNotNot`) of subsingleton types in
  `Type u` modulo propositional extensionality, rather than Lean's impredicative `Prop`.
- **Smallness witnesses**: Modeled constructively as `SmallType.{v, u} X := Σ Y : Type v, Y ≃ X`
  and bridged to Mathlib's `Small.{v} X` via `nonempty_smallType_iff_small`.
- **Constructive separation of classical principles**: All declarations in
  `DeltaCompletePosets.lean` and all non-`DedekindReal` declarations in `LargenessOfPosets.lean`
  carry out Section 4's arguments on `Omega`, `OmegaNotNot`, `DecidableEq`, and `HasNotNotStableEq`
  entirely without invoking `Classical.choice` (the 8 `DedekindReal` declarations—`ofRat`,
  `ofRat.eq_1`, `holds_ofRat_lower`, `holds_ofRat_upper`, `zero_ne_one`, `hasNotNotStableEq`,
  `excludedMiddleOmega_of_positive_locallySmall_deltaComplete_dedekindReal`, and
  `excludedMiddleOmega_of_positive_locallySmall_boundedComplete_dedekindReal`—depend on
  `Classical.choice` transitively via Mathlib's `Rat` instances). In Sections 2–3 (including
  `SetReplacement.lean`) and Section 5.1,
  the data-level constructive core likewise avoids `Classical.choice`, while `Prop`-to-type bridges
  (such as `Omega.equivCarrierOfType`, `abstractSetQuotient_effective_equiv`,
  `setReplacement_of_hasSmallSetQuotients`, `setReplacement_iff_hasSmallSetQuotients`, and the
  `CategoryTheory.Groupoid` 1-type lemmas) as well as Sections 5.2–6 invoke `Classical.choice`.
- **Univalence and 1-types (Sections 2.3–2.4)**: Because Lean's built-in `Eq` satisfies UIP and is
  non-univalent (proved explicitly as `not_isUnivalentId_eq`), Section 2.3 models abstract
  equivalence-valued identity systems `IsUnivalentId` (inhabited by `EquivId`) and Section 2.4
  models genuine 1-types via Mathlib's `CategoryTheory.Groupoid` (`GroupoidRetraction`,
  `IsSetGroupoid`, and the non-set counterexample `SingleObj (ULift (Equiv.Perm Bool))`), along
  with Shulman's quasi-idempotent splitting proof that small types are closed under retracts.
- **Univalent ordinals (Section 5.2)**: Built on `PaperLib`'s canonical constructive ordinal
  carriers `ConstructiveOrdinal.ConstructivePreOrdinal`, `ConstructiveOrdinal.Simulation`, and
  `ConstructiveOrdinal.ConstructiveOrd` (bridged from Mathlib's `WellOrder` and `Ordinal`),
  matching univalent equality of ordinals modulo relation isomorphism (`RelIso`) without
  postulating an axiom.

## Formalization Notes

None.

## Module Structure

| Paper Section | Module | Main Contents |
| :--- | :--- | :--- |
| Section 2 preamble | `Papers/arxiv_2111_00482/Foundations.lean` | `Trunc` helpers, weakly constant fixed-point truncation `FixedPointTrunc`, `MereExists`, `MereOr`, `Omega`, `OmegaNotNot` |
| Sections 2.1–2.2 | `Papers/arxiv_2111_00482/SmallTypes.lean` | `SmallType`, `LocallySmall`, `PropositionalResizing`, `OmegaResizing`, `OmegaNotNotResizing`, resizing equivalences, `ExcludedMiddleType`, `WeakExcludedMiddleType`, `DeMorgansLawOmega` |
| Sections 2.3–2.4 | `Papers/arxiv_2111_00482/UnivalenceAndRetracts.lean` | `SmallId`, `IsUnivalentId`, `SmallQuot`, uniqueness of smallness under univalence, `Retraction`, `IsHoTTEmbedding`, `QuasiIdempotentSplitting`, closure of smallness under retracts & small maps, `GroupoidRetraction` & non-set counterexample |
| Sections 3.1–3.2 | `Papers/arxiv_2111_00482/TruncationsAndQuotients.lean` | `PropTrunc`, `VoevodskyTrunc` (and resizing universal property), `MapImage`, `IsHoTTSurjection`, `corestriction`, image induction, `TypeEquivRel`, resizing-free `SetQuotient` / `SetQuotientF`, effectiveness, universal property, and smallness of quotients vs. resizing |
| Sections 3.3–3.4 | `Papers/arxiv_2111_00482/SetReplacement.lean` | `AbstractSetQuotient` (characterized by universal property, deriving `ind`), `HasSetQuotients`, propositional truncations from indiscrete set quotients, automatic effectiveness, `SetReplacement`, `HasSmallSetQuotients`, equivalence of set replacement and small set quotients |
| Sections 4.1–4.2 | `Papers/arxiv_2111_00482/DeltaCompletePosets.lean` | `deltaFamily`, `DeltaComplete`, `SupLattice`, `BoundedComplete`, `DCPO`, `Powerset`, `NontrivialPoset`, `StrictlyBelow`, `IsPositiveElement`, `PositivePoset`, `WayBelow`, `IsCompact`, and constructive characterizations |
| Sections 4.3–4.4 | `Papers/arxiv_2111_00482/LargenessOfPosets.lean` | `deltaMap`, `LocallySmallOrder`, retract criteria for $\Omega_{\lnot\lnot,\mathcal{V}}$ and $\Omega_{\mathcal{V}}$, `SmallPoset`, largeness, decidable-equality & $\lnot\lnot$-stable equality examples (including `DedekindReal`), constructive excluded-middle reductions, specializations, and unspecified nontriviality/positivity |
| Section 5 preamble & §5.1 | `Papers/arxiv_2111_00482/LiftingAndTarski.lean` | Small sup-lattice infima duality, `Lifting` of propositions, maximal elements, `id`-fixed points, and infima in $\mathcal{L}_{\mathcal{V}}(P)$, and single-universe `TarskiGreatestFixpointPrinciple` |
| Section 5 preamble, §5.1–5.2 | `Papers/arxiv_2111_00482/OrdinalSuprema.lean` | Canonical `ConstructiveOrdinal` (`ConstructivePreOrdinal`, `ConstructiveOrd`), initial segments, simulations, small suprema of small ordinals via set quotients or set replacement, and refutation of large-carrier Tarski's theorem, infima duality, and Zorn's lemma |
| Section 6 | `Papers/arxiv_2111_00482/FamiliesAndSubsets.lean` | `HasSubsetSuprema` on lifting, `TotalSpace`, `iterateSubset` (`ℕ`, `Fin (m+1)`, and Kleene least fixed point), embeddings vs. small-total-space subsets, `CoveredSubset`, equivalence of covered-subset smallness and set replacement, equivalence of covered-subset and family completeness, and impredicative comparison |

## Related formalizations

- **TypeTopology (Agda formalization by Tom de Jong and Martín Hötzel Escardó)** ([https://github.com/martinescardo/TypeTopology](https://github.com/martinescardo/TypeTopology)) — Authors' original Agda formalization in TypeTopology accompanying arXiv:2111.00482 (Logical Methods in Computer Science 19(2:8), 2023); this Lean 4 package is an independent AI-generated formalization from the paper.
