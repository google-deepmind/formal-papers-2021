# On Coslices and Commas of Locally Finitely Presentable Categories

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Axel Osmond, *On coslices and commas of locally finitely presentable
categories* (`arXiv:2104.06537v1`).

## Formalization Notes

- **Section 2, proof of Lemma 2.11 (`CosliceLFP.tex`, lines 1330–1337, `arXiv:2104.06537v1`)**:
  - **Source proof step**: For an arrow $f : B \to C$ in a locally finitely presentable category $\mathcal{B}$, the proof defines the pushout functor
    \[
      \langle f, - \rangle: \mathcal{B}^2_\omega \downarrow f \longrightarrow \mathcal{G}_B \downarrow f
    \]
    sending $(k : K \to K',\, b : K \to B,\, b' : K' \to C)$ to the induced coslice morphism $\langle f, b' \rangle : b_* k \to f$, states *"From Lemma 2.7, we know that the pushout functor is full"*, and applies Lemma 1.6 (which requires fullness and essential surjectivity) to conclude that $\langle f, - \rangle$ is final (`cofinal`) and that $\mathcal{G}_B \downarrow f$ is filtered.
  - **Mathematical note**: Lemma 2.7 lifts a morphism between pushouts in $\mathcal{G}_B$ only after refining the domain presentation in the filtered category $\mathcal{B}^2_\omega \downarrow B$, rather than lifting directly between two fixed presentations in $\mathcal{B}^2_\omega \downarrow f$. Consequently, $\langle f, - \rangle$ need not be full. In $\mathcal{B} = \mathbf{Set}$ (`Type 0`, locally finitely presentable) at $B = \mathrm{Bool}$ and $C = \mathrm{Fin}\, 3$ with $f : \mathrm{Bool} \to \mathrm{Fin}\, 3$ sending $\mathrm{true} \mapsto 0$ and $\mathrm{false} \mapsto 1$, the presentations $y_1 = (\mathrm{id}_{\mathrm{PUnit}},\, * \mapsto \mathrm{true},\, * \mapsto 0)$ and $y_2 = (\mathrm{id}_{\mathrm{Empty}},\, !_{\mathrm{Bool}},\, !_{\mathrm{Fin}\, 3})$ in $\mathbf{Set}^2_\omega \downarrow f$ both push out to coslice objects isomorphic to $\mathrm{id}_{\mathrm{Bool}}$ over $f$, so $\mathrm{Hom}_{\mathcal{G}_{\mathrm{Bool}} \downarrow f}(\langle f, - \rangle(y_1),\, \langle f, - \rangle(y_2))$ is nonempty while $\mathrm{Hom}_{\mathbf{Set}^2_\omega \downarrow f}(y_1, y_2)$ is empty because $\mathrm{Hom}_{\mathbf{Set}}(\mathrm{PUnit}, \mathrm{Empty}) = \emptyset$.
  - **Lean counterexample**: `Papers.arxiv_2104_06537.Under.not_full_arrowToCosliceGenerator_boolToFin3` in `Papers/arxiv_2104_06537/CoslicePresentable.lean`.
  - **Resolution (statement of Lemma 2.11 unchanged)**: Expressing $f$ directly as the colimit over $\mathcal{B}^2_\omega \downarrow f$ of the pushed-out arrows $b_* k$ in $B \downarrow \mathcal{B}$ establishes without fullness that $\mathcal{G}_B$ is a filtered generator of $B \downarrow \mathcal{B}$, that $\langle f, - \rangle$ is final (`Papers.arxiv_2104_06537.Under.final_arrowToCosliceGenerator`), that $\mathcal{G}_B \downarrow f$ is filtered (`Papers.arxiv_2104_06537.Under.isFiltered_costructuredArrow_cosliceGenerator`), and that $\mathcal{G}_B$ is a dense generator of $B \downarrow \mathcal{B}$ (`Papers.arxiv_2104_06537.Under.isDense_cosliceGenerator_ι`). Lemma 2.11 and all subsequent results hold as stated under standard Lean axioms without any additional hypotheses.

## Source & Attribution

- **Title**: *On coslices and commas of locally finitely presentable categories*
- **Author(s)**: Axel Osmond
- **Copyright**: Copyright © 2021 Axel Osmond (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.06537 (`arXiv:2104.06537v1`); arXiv math.CT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Canonical Carriers

This directory formalizes Sections 1, 2, and 3 of `arXiv:2104.06537v1` (`CosliceLFP.tex`, lines
298–2245) in Lean 4 inside `namespace Papers.arxiv_2104_06537`, exported through
`Papers.arxiv_2104_06537`. Every declaration is proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with no external megatheorems or conditional hypotheses.

Categorical statements are formulated on canonical shared carriers from `Mathlib` and
`PaperLib`:

- Locally finitely presentable and finitely accessible categories and functors:
  `CategoryTheory.IsLocallyFinitelyPresentable`, `CategoryTheory.IsFinitelyAccessibleCategory`,
  `CategoryTheory.IsFinitelyPresentable`, `CategoryTheory.ObjectProperty.isFinitelyPresentable`,
  and `CategoryTheory.Functor.IsFinitelyAccessible`, together with completeness, adjoint functor
  criteria, and finite-diagram/arrow presentability in
  `PaperLib.CategoryTheory.Presentable.DiagramCategories`.
- Coslice, arrow, and comma categories: `CategoryTheory.Under`, `CategoryTheory.Arrow`,
  `CategoryTheory.Comma`, `CategoryTheory.WithInitial`, and
  `PaperLib.CategoryTheory.Adjunction.OverAdjunction`.
- Bicategories, pseudofunctors, and universal comma objects: `CategoryTheory.Bicategory`,
  `CategoryTheory.Pseudofunctor`, `CategoryTheory.Cat`, `CategoryTheory.LocallyDiscrete`, and
  `CategoryTheory.Bicategory.CommaCone` / `CategoryTheory.Bicategory.IsCommaObject` in
  `PaperLib.CategoryTheory.Bicategory.CommaObject`.

## Section-to-Module Mapping

| Source section (`CosliceLFP.tex`, `arXiv:2104.06537v1`) | Module | Principal results formalized |
|:--- |:--- |:--- |
| Section 1 (lines 298–404): Definitions 1.1–1.2, Remark | `Papers/arxiv_2104_06537/CosliceLimits.lean` | Arrow category section and adjoint triple `Arrow.rightFunc ⊣ Arrow.idFunc A ⊣ Arrow.leftFunc`, pointwise limits/colimits in `Arrow A`, coslice limits, cone-extended colimits via `Under.extendDiagram`, binary coproduct coequalizer formula, and concrete non-preservation witness in `Under (PUnit : Type 0)`. |
| Section 1 (lines 407–516): Lemma 1.3, Corollaries 1.4–1.5, Remark, Lemma 1.6 | `Papers/arxiv_2104_06537/CosliceColimits.lean` | Finality of `WithInitial.incl` for connected `I`, preservation of connected colimits, filtered colimits, and coequalizers by `Under.forget A`, explicit coequalizer cocones, and finality/filteredness along essentially surjective full functors. |
| Section 2 (lines 1382–1492) & Section 3 bicategorical setup | `Papers/arxiv_2104_06537/LFPMorphism.lean` | Morphisms `LFPMorphism` of locally finitely presentable categories, bicategory `LFPCat` and locally fully faithful pseudofunctor `LFPCat.forgetToCat`, Proposition 2.13 (`Under.codLFPMorphism`), and Proposition 2.15 (`Under.mapLFPMorphism`). |
| Section 2 (lines 555–921): Lemmas 2.1–2.2, Proposition 2.3, Definition 2.4, Lemmas 2.5–2.7 | `Papers/arxiv_2104_06537/CosliceGenerator.lean` | Testing filtered colimits, finitary right adjoints vs. left adjoints preserving finitely presentable objects, `(B^D)_ω ≌ (B_ω)^D` and `(Arrow B)_ω ≌ Arrow (B_ω)`, coslice generator `Under.CosliceGenerator B`, finite presentability in `Under B`, Anel's pushout factorization lemma, parallel-lift equalization, and triangle lifting. |
| Section 2 (lines 923–1129): Lemma 2.8, Corollary 2.9 | `Papers/arxiv_2104_06537/CosliceDiagramLift.lean` | Cobase-change functors `Under.cosliceGeneratorPushout`, lifting finite diagrams from `Under.CosliceGenerator B` to `Under.CosliceGenerator K` over finitely presentable `K`, and closure of `Under.CosliceGenerator B` under finite colimits in `Under B`. |
| Section 2 (lines 1131–1492): Lemmas 2.10–2.11, Theorem 2.12, Corollary 2.14 | `Papers/arxiv_2104_06537/CoslicePresentable.lean` | Retract closure of `Under.CosliceGenerator B`, dense filtered generation of `Under B` (plus non-fullness counterexample for presentation pushouts), local finite presentability of `Under B` with `(Under B)_ω ≌ Under.CosliceGenerator B`, `(Under K)_ω ≌ Under K_ω` for finitely presentable `K`, contravariant pseudofunctor `Under.coslicePseudofunctor`, and separation witnesses in `Under (ℕ : Type 0)`. |
| Section 3 (lines 1513–1574, 1975–2197): Propositions 3.6–3.7 | `Papers/arxiv_2104_06537/CommaAdjunctions.lean` | Coreflection-fibration factorization through `Comma.idSection`, explicit left adjoint `Comma.codLeftAdjoint` via initial arrows and unit pushouts (`Comma.codLFPMorphism`), `Comma.idSectionLFPMorphism`, initiality of `Comma.codToIdSectionInitial` in `StructuredArrow ((Comma.codLeftAdjoint F.dirImage).obj K) (Comma.idSection F.dirImage)`, `Comma.pi1LFPMorphism`, and `Comma.commaHom₂`. |
| Section 3 (lines 1553–1726, 1859–1868): Definition 3.1, Remark, Lemma 3.2 | `Papers/arxiv_2104_06537/CommaGenerator.lean` | Pointwise limits and filtered colimits in `Comma G (𝟭 B)`, fiber functor `Comma.fromUnder`, comma generator `Comma.CommaGenerator F`, essential smallness, and finite presentability of generator objects in `Comma F.dirImage (𝟭 B)`. |
| Section 3 (lines 1728–2240): Lemmas 3.3–3.4, Theorem 3.5, Remark, Theorem 3.8 | `Papers/arxiv_2104_06537/CommaPresentable.lean` | Dense filtered generation of `Comma F.dirImage (𝟭 B)`, retract closure of `Comma.CommaGenerator F`, local finite presentability of `Comma F.dirImage (𝟭 B)` with `(Comma F.dirImage (𝟭 B))_ω ≌ Comma.CommaGenerator F`, binary-coproduct non-preservation by `Comma.toArrow`, restricted `(-)_ω` factorization `Comma.codCompIdSectionInvImageOmegaIso`, universal comma object `LFPCat.commaCone F` in `LFPCat`, strict preservation by `LFPCat.forgetToCat`, and separation witnesses for `colim ⊣ Functor.const WalkingParallelPair`. |

## Source Notes

See `## Formalization Notes` for a note on an intermediate fullness step in the proof of Lemma 2.11
(`CosliceLFP.tex`, lines 1330–1337), accompanied by a counterexample in `Type 0` and an
unconditional proof of Lemma 2.11 as stated.
