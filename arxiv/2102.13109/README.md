# Monotone and cone preserving mappings on posets (`arXiv:2102.13109`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 formalization of Ivan Chajda and Helmut Länger, *Monotone and cone
preserving mappings on posets*, proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero unproved external pillars and zero open-conjecture assumptions.

## Source & Attribution

- **Title**: Monotone and cone preserving mappings on posets
- **Author(s)**: Ivan Chajda, Helmut Länger
- **Copyright**: Copyright © 2021 Ivan Chajda and Helmut Länger (retained under the Creative
  Commons Attribution 4.0 International license)
- **Source**: `arXiv:2102.13109v1` (staged LaTeX source `main.tex`,
  dated 2021-02-25), https://arxiv.org/abs/2102.13109
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0),
  https://creativecommons.org/licenses/by/4.0/ (legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original preprint and this adapted formalization are provided
  without warranties of any kind (see Section 5 of CC BY 4.0,
  https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_2102_13109/`,
  the umbrella module `Papers/arxiv_2102_13109.lean`, `Papers/arxiv_2102_13109/README.md`, and
  `## Formalization Notes` are an AI-generated formalization adapted from the source
  preprint, translating its definitions, lemmas, propositions, theorems, corollaries, and examples
  into verified Lean 4 statements and proofs. No endorsement by or affiliation with the original
  authors or copyright holders is implied.

## Scope & Overview

This formalization covers all definitions, remarks, lemmas, propositions, theorems, corollaries,
and concrete finite/infinite examples in the compiled body of `main.tex`
(Sections 2–5). General order-theoretic foundations reside in the leaf modules
`PaperLib.Order.ConePreserving.Basic`, `PaperLib.Order.ConePreserving.Semilattice`, and
`PaperLib.Order.ConePreserving.Quotient`, and all paper-specific posets, maps, and exact source
theorems live strictly inside `namespace Papers.arxiv_2102_13109`.

## Module Map

### Reusable Order-Theoretic Foundations (`PaperLib/Order/ConePreserving/`)

- `PaperLib/Order/ConePreserving/Basic.lean`: `IsUpperConePreserving`,
  `IsStrictlyUpperConePreserving`, and `IsStronglyUpperConePreserving`, implication hierarchy,
  constant-map characterization (`isUpperConePreserving_const_iff`), upper-set preservation
  (`IsUpperConePreserving.image_isUpperSet`), singleton collapse
  (`Nat.card_eq_one_of_forall_monotone_isUpperConePreserving`), injective principal-cone
  criterion, and separation witnesses.
- `PaperLib/Order/ConePreserving/Semilattice.lean`: Berrone's characterization of chains among
  join-semilattices, meet-semilattices, and lattices, directly decomposable product maps
  (`IsDirectlyDecomposable`), chain cone-preservation criteria, minimal-upper-bound and
  Descending Chain Condition obstructions, and strong upper cone preservation on ordinal sums
  `A ⊕ₗ C` of an antichain and a finite chain.
- `PaperLib/Order/ConePreserving/Quotient.lean`: strongly monotone maps (`IsStronglyMonotone`),
  $S$-equivalences (`Order.IsSEquivalence`), kernel $S$-equivalence theorem, quotient posets
  `Order.SEquivQuotient Θ` with strongly monotone projections, and order-isomorphism identification
  with Mathlib's quotient preorder (`Order.SEquivQuotient.orderIsoQuotient`).

### Paper Formalization (`Papers/arxiv_2102_13109/`)

- `Papers/arxiv_2102_13109/Defs.lean`: lower/upper cones (`lowerCone`, `upperCone`,
  `strictLowerCone`, `strictUpperCone`), two-element point-modification map (`twoElemMap`),
  complete-lattice order and carrier formulas for filters on `(UpperSet P)ᵒᵈ` (Section 2,
  Remark 2.1), and the concrete posets `Fig1El` (Example 2.4 / Fig. 1) and `Fig3El`
  (Example 5.5 / Fig. 3).
- `Papers/arxiv_2102_13109/ConePreserving.lean`: Section 2 (Remark 2.1, observation on binary
  cones, Lemmas 2.2–2.3, Example 2.4 / Fig. 1, Proposition 2.5) and Section 3 (Proposition 3.1,
  Theorem 3.2, covering remark, Remark 3.3, Theorem 3.4).
- `Papers/arxiv_2102_13109/ChainsAndSemilattices.lean`: Section 4 (Proposition 4.1, Theorem 4.2
  with meet-semilattice and lattice duals, Corollary 4.3, Lemma 4.4, Theorem 4.5, Corollary 4.6,
  Proposition 4.7).
- `Papers/arxiv_2102_13109/OrdinalSumsAndQuotients.lean`: Section 5 (Proposition 5.1, Example 5.2
  for Fig. 2(a)–(c) including the infinite-antichain swap witness `fig2cSwap`, Definition 5.3,
  Theorem 5.4, and Example 5.5 / Fig. 3 four-element quotient chain `fig3QuotientOrderIsoFin4`).
- `Papers/arxiv_2102_13109.lean`: top-level paper umbrella re-exporting all paper modules.
- `## Formalization Notes`: source discrepancy notes (`None.`).

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2102_13109'
```
