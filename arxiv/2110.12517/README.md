# Salamander Lemma for Non-Abelian Group-Like Structures

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Salamander lemma for non-abelian group-like structures*
- **Author(s)**: Amartya Goswami
- **Copyright**: Copyright © 2021 Amartya Goswami (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.12517 (`arXiv:2110.12517v1`); *Journal of Algebra and its Applications*, 19 (2), (2020), pp. 2050022 (12 pages)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, axioms, intermediate lemmas, propositions, theorems, remarks, and corollaries of `arXiv:2110.12517v1` in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Axiomatic Context (`PaperLib.CategoryTheory.NoetherianForm.*`)**: Goswami–Janelidze subgroup forms and Noetherian forms (`Axioms 2.1–2.5`), functorial duality `(C, Sub) ↦ (Cᵒᵖ, Subᵒᵖ)`, fundamental consequences (`Lemmas 2.1–2.7`), relative normality `B ◁ A` and canonical subquotients `A / B`, induced subquotient morphisms and zigzag formulas (`Proposition 3.1`, `Corollary 3.3`), the subquotient exactness criterion (`Proposition 3.5`), and concrete models on `GrpCat`, `ModuleCat R`, `AddCommGrpCat`, and `(GrpCat)ᵒᵖ`.
- **Double Complexes & Salamander Lemma (`Papers.arxiv_2110_12517.*`)**: Double complexes `(X, δ_h, δ_v)` and the four homology objects `A_h`, `A_v`, `A_□`, `□A` (`Definitions 4.1–4.2`), the horizontal and vertical Salamander Lemma (`Theorem 4.3`, `Remarks 4.4–4.5`), Bergman's corollaries (`Corollaries 4.6–4.7`, diagrams `(a)`–`(d)`), and the $3 \times 3$ Lemma (`Theorem 4.8`) with concrete non-vacuity checks on `Perm (Fin 3)` and `ℤ`-modules.

## Section-to-Module Mapping

| Source Reference (`arXiv:2110.12517v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2, Axioms 2.1–2.5 (`ax1`–`ax5`) & Duality | `PaperLib.CategoryTheory.NoetherianForm.Basic` | `CategoryTheory.SubgroupForm`, `CategoryTheory.NoetherianForm`, `SubgroupForm.op`, `NoetherianForm.op` |
| Section 2, Relative Normality & Lemmas 2.1–2.7 (`A`, `A1`, `B`, `B1`, `C`, `B2`, `rml`) | `PaperLib.CategoryTheory.NoetherianForm.Consequences` | `NoetherianForm.IsEmbeddingOf.mono`, `IsEmbeddingOf.ker_eq_bot`, `IsProjectionOf.im_eq_top`, `isIso_iff_isEmbedding_and_isProjection`, `inv_sup_of_sup_le`, `isNormal_dir_of_isProjection`, `isConormal_inv_of_isEmbedding`, `restricted_modular_law_of_normal_conormal`, `NormalTo`, `subquotient` |
| Section 2, Concrete Group-Like Models | `PaperLib.CategoryTheory.NoetherianForm.Models` | `GrpCat.noetherianForm`, `ModuleCat.noetherianForm`, `AddCommGrpCat.noetherianForm`, `GrpCat.opNoetherianForm`, `GrpCat.not_isNormal_swap01Subgroup` |
| Section 3, Proposition 3.1 (`pro1`), Corollary 3.3 (`cor1`), Definition 3.4, Proposition 3.5 (`ext1`) | `PaperLib.CategoryTheory.NoetherianForm.Subquotient` | `NoetherianForm.subquotientMap`, `dir_subquotientMap`, `inv_subquotientMap`, `subquotientIncl`, `SubgroupForm.Exact`, `exact_subquotientMap_iff` |
| Section 4, Definitions 4.1–4.2 (`ho1`) | `Papers.arxiv_2110_12517.DoubleComplex` | `DoubleComplex`, `DoubleComplex.HorizHomologyDefined`, `VertHomologyDefined`, `LowerBoxDefined`, `UpperBoxDefined`, `horizHomology`, `vertHomology`, `lowerBox`, `upperBox` |
| Section 4, Theorem 4.3 (`slt`) & Remarks 4.4–4.5 | `Papers.arxiv_2110_12517.Salamander` | `DoubleComplex.salamanderMap1`–`salamanderMap5`, `salamander_exact_12`–`salamander_exact_45`, `salamander_exact_sequence`, `salamanderMap1_eq_comp`, `salamanderMap5_eq_comp`, `vertical_salamander_exact_sequence` |
| Section 4, Corollaries 4.6–4.7 (`cor1`, `cor2`) | `Papers.arxiv_2110_12517.Salamander` | `DoubleComplex.isIso_salamanderMap3_of_isTrivial`, `salamander_iso_horiz`, `salamander_iso_vert`, `cor2_a`–`cor2_d` |
| Section 4, Theorem 4.8 ($3 \times 3$ Lemma) | `Papers.arxiv_2110_12517.ThreeByThree` | `ThreeByThreeDiagram`, `ThreeByThreeDiagram.three_by_three_exact`, `nonabelianThreeByThreeDiagram_exact`, `moduleThreeByThreeDiagram_exact` |
