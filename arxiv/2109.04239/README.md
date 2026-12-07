# From the Sigma-Type to the Grothendieck Construction

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Iosif Petrakis, *"From the Sigma-type to the Grothendieck construction"* (`arXiv:2109.04239v1`, 2021-09-09).

## Source & Attribution

- **Title**: *From the Sigma-type to the Grothendieck construction*
- **Author(s)**: Iosif Petrakis
- **Copyright**: Copyright © 2021 Iosif Petrakis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.04239 (`arXiv:2109.04239v1` / `arXiv:2109.04239`); arXiv math.CT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, propositions, and theorems of Sections 2, 3, and 4 of `arXiv:2109.04239v1` — together with the inline Section 2 and Section 3 results on discrete fibrations, Yoneda slice categories, presheaf slice equivalences, discrete-category specialization, and constant-presheaf products — are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) at full universe polymorphism, without custom axioms, imported megatheorems, or conditional conjecture hypotheses. Section 1 provides introductory motivation and Section 5 outlines concluding remarks for future work.

The paper translates fundamental dependent-type equivalences for $\Sigma$-types in Martin-Löf Type Theory into strict isomorphisms of categories involving the contravariant Yoneda–Mac Lane category of elements $\Sigma(\mathcal{C}, P)$ (for type-valued presheaves $P : \mathcal{C}^{\mathrm{op}} \to \mathbf{Set}$) and the contravariant Grothendieck construction $\Sigma(\mathcal{C}, \mathcal{P})$ (for category-valued presheaves $\mathcal{P} : \mathcal{C}^{\mathrm{op}} \to \mathbf{Cat}$, represented canonically via `CategoryTheory.IndexedBundle`):

1. **Symmetry of iterated dependent sums** (`sigmaRightLeftIso`):
   $$\Sigma(\mathcal{C}, \Sigma^{\mathcal{D}, R}) \cong \Sigma(\mathcal{D}, \Sigma^{\mathcal{C}, R})$$
2. **Distributivity of $\Pi$ over $\Sigma$ / categorical axiom of choice** (`productCategoryIso`):
   $$\Pi(\mathcal{C}, \Sigma^{\mathcal{D}, R}) \cong \Sigma(\mathrm{Fun}(\mathcal{C}, \mathcal{D}), \Pi R)$$
3. **Associativity of the Grothendieck construction** (`sigmaIteratedIso`):
   $$\Sigma(\mathcal{C}, \Sigma^{\mathcal{P}, \mathcal{Q}}) \cong \Sigma(\Sigma(\mathcal{C}, \mathcal{P}), \mathcal{Q})$$

## Module Structure & Source Correspondence

All paper-specific declarations live under `namespace Papers.arxiv_2109_04239` and are re-exported by `Papers/arxiv_2109_04239.lean`:

| Paper section & items | Module | Main Lean declarations |
|:--- |:--- |:--- |
| Section 2: Definition 2.1, Proposition 2.2, Proposition 2.3, Definition 2.4, Proposition 2.5, Proposition 2.6, plus inline remarks | `Papers/arxiv_2109_04239/PresheafProductSet.lean` | `PresheafElements`, `PresheafElements.fst`, `PresheafElements.instIsDiscreteFibrationFst`, `PresheafElements.isoElementsOp`, `PresheafElements.yonedaIsoOver`, `PresheafElements.overPresheafEquiv`, `PresheafElements.map`, `presheafElementsFunctor`, `graphPresheaf`, `presheafProductSet`, `presheafProductSetEquivSections`, `piPresheaf`, `PresheafElements.pullbackPresheaf`, `PresheafElements.sndFamily`, `PresheafElements.sndSection` |
| Section 3: Definition 3.1, Proposition 3.2, Definition 3.3, Definition 3.4, Definition 3.5, Theorem 3.6, plus inline remarks | `Papers/arxiv_2109_04239/Distributivity.lean` | `CategoryTheory.IndexedBundle`, `indexedBundleTypeToCatIso`, `indexedBundleTypeToCatEquiv`, `constCatPresheaf`, `indexedBundleConstIso`, `fiberRightPresheaf`, `fiberLeftPresheaf`, `sigmaRightCatPresheaf`, `sigmaLeftCatPresheaf`, `sigmaRightLeftIso`, `catPresheafProductSet`, `IsAssociate`, `ProductCategory`, `acFunctor`, `caFunctor`, `productCategoryIso`, `productCategoryEquiv` |
| Section 4: Theorem 4.1 | `Papers/arxiv_2109_04239/Associativity.lean` | `fiberCatPresheaf`, `sigmaIteratedReindex`, `sigmaIteratedCatPresheaf`, `sigmaAssocFunctor`, `sigmaAssocInv`, `sigmaIteratedIso`, `sigmaIteratedEquiv` |
