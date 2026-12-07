# Reconstructing Triangulations of 3-Manifolds from Their Intersection Matrix

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jorge L. Arocha and Jorge Fernández-Hidalgo, *Reconstructing triangulations of 3-manifolds from their intersection matrix* (`arXiv:2102.13230`), proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Factual notes on discrepancies observed in `arXiv:2102.13230` (*Reconstructing triangulations of 3-manifolds from their intersection matrix*, Jorge L. Arocha and Jorge Fernández-Hidalgo, 2021) under the paper's standing definitions in `shells.tex`.

### 1. Theorem 3.6 (`shells.tex`, lines 56–67) and Definition 3.4 Lifted Consequence (`shells.tex`, lines 31–38): Missing $k = 3$ $3$-Page Book Exclusion

- **Compiled claim**: Under Definition 3.1 (`shells.tex`, lines 7–10), a $2$-cyclic shell is a $2$-dimensional simplicial complex with $k \ge 3$ facets $\{H_0, \dots, H_{k-1}\}$ satisfying $|H_i \cap H_j| = 2$ when $j = i + 1$ or $(i, j) = (0, k - 1)$, and $|H_i \cap H_j| = 1$ otherwise. Theorem 3.6 (`shells.tex`, lines 56–67) states that all cyclic $2$-shells are $2CW_k$ ($k \ge 3$), $CE_5$, or $CE_6$, and Section 3 (`shells.tex`, lines 31–42) lifts this classification to lifted $3$-cyclic shells ($3CW_k$, $3CE_5$, $3CE_6$).
- **Counterexamples**: At $k = 3$, Definition 3.1 requires $|H_i \cap H_j| = 2$ for every distinct pair $0 \le i < j \le 2$, which is also satisfied when all three triangles share a single common edge (a $3$-page book) rather than forming a cone over a $3$-cycle (`2CW_3`):
  1. **`book2D` / `complexBook2D` (`Papers/arxiv_2102_13230/Shells2D.lean`)**: The facet family `book2D := ![{0, 1, 2}, {0, 1, 3}, {0, 1, 4}]` on `Fin 5` satisfies `IsCyclicShellFacets 2 3 book2D`, spans the $2$-dimensional complex `complexBook2D` (`isCyclicShell_complexBook2D`), and covers all $5$ vertices (`book2D_covers`), yet is not isomorphic to $2CW_3$ ($4$ vertices), $CE_5$ ($5$ facets), or $CE_6$ ($6$ facets) (`book2D_not_classification`).
  2. **`liftFacets book2D` (`Papers/arxiv_2102_13230/ShellsLift.lean`)**: Lifting `book2D` yields `liftFacets book2D` on `Option (Fin 5)` with $6$ vertices and $3$ tetrahedra sharing the common triangle `{none, some 0, some 1}`. It satisfies `IsCyclicShellFacets 3 3 (liftFacets book2D)` and covers `Option (Fin 5)` (`lift_book2D_covers`), yet is not isomorphic to $3CW_3$ ($5$ vertices), $3CE_5$ ($5$ facets), or $3CE_6$ ($6$ facets) (`lift_book2D_not_classification`).
- **Formalization**: When $k \ge 4$, two distinct non-adjacent pairs guarantee that no three facets share a $1$-simplex (for $n = 2$), so Theorem 3.6 holds unconditionally (`classification_twoCyclicShell_of_four_le`, `classification_lifted_threeCyclicShell_of_four_le`). For general $k \ge 3$, `classification_twoCyclicShell` and `classification_lifted_threeCyclicShell` add the sharp triple-intersection hypothesis `hno_book` (`(H i ∩ H j ∩ H l).card ≤ 1` for $n = 2$, `(H i ∩ H j ∩ H l).card ≤ 2` for $n = 3$).

### 2. Theorem 3.9 (`shells.tex`, lines 283–285): Missing $k = 3$ $3$-Page Book Exclusion

- **Compiled claim**: Theorem 3.9 (`shells.tex`, lines 283–285) states that the $3$-cyclic shells are $3CE_5, 3CE_6, CS_6, CF_8$, and $3CW_k$ for all $k \ge 3$.
- **Counterexample**: At $k = 3$, Definition 3.1 permits three tetrahedra sharing a single common $2$-simplex:
  - **`book3D` / `complexBook3D` (`Papers/arxiv_2102_13230/Shells3DCyclic.lean`)**: The facet family `book3D := ![{0, 1, 2, 3}, {0, 1, 2, 4}, {0, 1, 2, 5}]` on `Fin 6` satisfies `IsCyclicShellFacets 3 3 book3D`, spans the $3$-dimensional complex `complexBook3D` (`isCyclicShell_complexBook3D`), and covers all $6$ vertices (`book3D_covers`), yet is not isomorphic to $3CW_3$ ($5$ vertices), $3CE_5$ ($5$ facets), $3CE_6$ ($6$ facets), $CS_6$ ($6$ facets), or $CF_8$ ($8$ facets) (`book3D_not_classification`).
- **Formalization**: For $k \ge 4$, pairs with $|H_i \cap H_j| = 2$ exclude any shared $2$-simplex among three facets, so Theorem 3.9 holds unconditionally (`classification_threeCyclicShell_of_four_le`). For general $k \ge 3$, `classification_threeCyclicShell` adds the sharp triple-intersection guard `hno_book : ∀ i j l : Fin k, i ≠ j → j ≠ l → i ≠ l → (H i ∩ H j ∩ H l).card ≤ 2`. In Section 4 (`ConditionAndMain.lean`), closed $3$-manifold triangulations have at most two tetrahedra containing any $2$-simplex, so `hno_book` holds automatically even when $k = 3$, leaving Theorem 4.1, Lemma 4.9, and Main Theorem 1.6 unaffected.

## Source & Attribution

- **Title**: *Reconstructing triangulations of 3-manifolds from their intersection matrix*
- **Author(s)**: Jorge L. Arocha, Jorge Fernández-Hidalgo
- **Copyright**: Copyright © 2021 Jorge L. Arocha, Jorge Fernández-Hidalgo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2102.13230 (`arXiv:2102.13230v1`); arXiv math.GT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, observations, lemmas, corollaries, and theorems of `arXiv:2102.13230` under standard Lean axioms, modeling triangulations of closed $3$-manifolds as pure $3$-dimensional finite abstract simplicial complexes (`AbstractSimplicialComplex V`) whose vertex links are combinatorial $2$-spheres (`IsThreeManifoldTriangulation`, matching the paper's vertex-neighborhood condition and implying a boundaryless $3$-dimensional PL manifold structure on the geometric realization).

For $2$-cyclic, lifted $3$-cyclic, and $3$-cyclic shells with $k = 3$ facets (`classification_twoCyclicShell`, `classification_lifted_threeCyclicShell`, and `classification_threeCyclicShell`), the theorems include the sharp `hno_book` hypothesis excluding a $3$-page book sharing a common ridge (`1`-simplex for $n = 2$, `2`-simplex for $n = 3$); for all $k \ge 4$ (`classification_twoCyclicShell_of_four_le`, `classification_lifted_threeCyclicShell_of_four_le`, and `classification_threeCyclicShell_of_four_le`), no extra condition is required. See `## Formalization Notes` for the compiling $k = 3$ counterexamples (`book2D`, `liftFacets book2D`, and `book3D`).

## Module & Result Mapping

| Paper Section & Statement | Lean Module | Primary Declaration(s) |
|:--- |:--- |:--- |
| §1, Defs 1.1–1.3, Obs 1.4 | `Papers/arxiv_2102_13230/Defs.lean` | `simplicesOfDim`, `IsFacet`, `SimplicialIso`, `vertexNeighborhood`, `IsThreeManifoldTriangulation`, `IsThreeManifoldTriangulation.nonempty_homeomorph_vertexNeighborhood_sphere` |
| §1, Def 1.5 | `Papers/arxiv_2102_13230/Defs.lean` | `IsIntersectionPreserving`, `ExtendsToIso` |
| §1, Theorem 1.6 | `Papers/arxiv_2102_13230/ConditionAndMain.lean` | `extendsToIso_of_isIntersectionPreserving`, `extendsToIso_id_standardSuccSimplexBoundary_three` |
| §2, Def 2.1, Obs 2.2, Lemma 2.3 | `Papers/arxiv_2102_13230/Defs.lean`, `Extension.lean` | `facetExtension`, `iInter_facets_containing_eq_singleton`, `facetExtension_singleton_eq_of_extendsToIso` |
| §2, Theorem 2.4 | `Papers/arxiv_2102_13230/Extension.lean` | `exists_simplicialIso_of_singleton_facetExtension`, `extendsToIso_of_singleton_facetExtension` |
| §2, Lemmas 2.5–2.9, Obs 2.11, Cors 2.10 & 2.12 | `Papers/arxiv_2102_13230/Extension.lean` | `card_facetExtension_singleton_eq_one_of_bijective_faces`, `facetExtension_singleton_eq_iInter_triangles`, `card_iInter_triangles_in_facet_eq_one`, `card_iInter_edges_in_triangle_eq_one`, `iInter_triangles_in_facet_eq_iInter_edges_in_triangle`, `iInter_triangles_in_facet_eq_of_inter_card_three`, `exists_ridgeAdjacent_chain_facets_containing`, `iInter_triangles_in_facet_eq_of_mem` |
| §3, Defs 3.1, 3.3, 3.4, Obs 3.2 | `Papers/arxiv_2102_13230/Defs.lean`, `ThreeManifoldLinks.lean`, `ShellsLift.lean` | `IsCyclicShellFacets`, `IsLinealShellFacets`, `liftFacets`, `exists_threeCW_of_edge`, `exists_edge_of_spans_threeCW`, `classification_lifted_threeLinealShell`, `classification_lifted_threeCyclicShell`, `classification_lifted_threeCyclicShell_of_four_le`, `lift_book2D_not_classification` |
| §3, Theorems 3.5 & 3.6 | `Papers/arxiv_2102_13230/Shells2D.lean` | `classification_twoLinealShell`, `classification_twoCyclicShell`, `classification_twoCyclicShell_of_four_le`, `book2D_not_classification` |
| §3, Lemma 3.7 & Theorem 3.8 | `Papers/arxiv_2102_13230/Shells3D.lean` | `spansShell_threeLW_of_contains_threeLW5`, `spansShell_threeLW_of_subcomplex_threeLW5`, `spansShell_threeLW_of_spansShell_init`, `classification_threeLinealShell` |
| §3, Theorem 3.9 | `Papers/arxiv_2102_13230/Shells3DCyclic.lean` | `classification_threeCyclicShell`, `classification_threeCyclicShell_of_four_le`, `book3D_not_classification` |
| §4, Obs 4.2 | `Papers/arxiv_2102_13230/ThreeManifoldLinks.lean` | `not_isCombinatoriallyOrientable_complexCE5`, `not_isCombinatoriallyOrientable_complexCE6`, `not_spans_threeCE5`, `not_spans_threeCE6` |
| §4, Lemmas 4.3 & 4.6, Cors 4.5 & 4.8 | `Papers/arxiv_2102_13230/ExcludeNonWheels.lean` | `not_realizesModel_CS6_of_realizesModel_threeCW`, `not_spans_CS6_of_isIntersectionPreserving`, `not_realizesModel_CF8_of_realizesModel_threeCW`, `not_spans_CF8_of_isIntersectionPreserving` |
| §4, Theorem 4.1 & Lemma 4.9 | `Papers/arxiv_2102_13230/ConditionAndMain.lean` | `isCyclicShell_image_threeCW_of_isIntersectionPreserving`, `mapsSimplicesBijectively_of_isIntersectionPreserving` |
