# Line transversals in families of connected sets in the plane

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Daniel McGinnis and Shira Zerbib, *Line transversals in families of
connected sets in the plane* (`arXiv:2103.05565v2`, staged source dated 2021-03-09).

## Source & Attribution

- **Title**: Line transversals in families of connected sets in the plane
- **Author(s)**: Daniel McGinnis, Shira Zerbib
- **Copyright**: Copyright © 2021 Daniel McGinnis and Shira Zerbib (retained under the source
  license below).
- **Source**: [https://arxiv.org/abs/2103.05565](https://arxiv.org/abs/2103.05565)
  (`arXiv:2103.05565`, dated 2021-03-09; compiled LaTeX source in
  `main.tex` up to `\end{document}`).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0),
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (legal code:
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Disclaimer of Warranties**: The original work is licensed without warranties as provided in
  Section 5 of CC BY 4.0
  ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 formalization modules (`Papers/arxiv_2103_05565.lean`
  and `Papers/arxiv_2103_05565/*.lean`) and companion documentation (`README.md`) are an
  AI-generated formalization adapted from the source preprint by translating and formalizing its
  definitions, theorems, and proofs in Lean 4 (including the typographical correction noted in
  `## Formalization Notes` below). No endorsement by or affiliation with the original authors or
  copyright holders is implied.

## Formalization Notes

1. **Typographical discrepancy in the definition of a tight triple (`main.tex`, `arXiv:2103.05565`, dated 2021-03-09)**:
   - **Location**: Abstract (line 113) and Section 1, Introduction (line 132).
   - **Statement discrepancy**: In both locations, the compiled text defines a triple of sets
     $A, B, C \subseteq \mathbb{R}^2$ to be *tight* by the condition
     $$\mathrm{conv}(A \cup B) \cap \mathrm{conv}(A \cup C) \cap \mathrm{conv}(B \cap C) \neq \emptyset,$$
     writing $B \cap C$ rather than $B \cup C$ in the third factor. Immediately following the
     definition in Section 1 (lines 132 and 136), the paper states that every triple admitting a
     line transversal is tight and that tightness is preserved under replacing $A, B, C$ by their
     convex hulls. Under the literal $\mathrm{conv}(B \cap C)$ expression, whenever $B$ and $C$ are
     disjoint the third factor is empty, so even three disjoint collinear singletons fail the
     literal formula despite admitting a line transversal.
   - **Counterexample**: Formalized in `Papers/arxiv_2103_05565/Defs.lean` as
     `Papers.arxiv_2103_05565.exists_compact_connected_hasLineTransversal_not_isTightTripleLiteral`,
     which exhibits three compact, connected, disjoint collinear singletons $\{(-1, 0)\}$,
     $\{(0, 0)\}$, $\{(1, 0)\}$ in `EuclideanSpace ℝ (Fin 2)` that admit a line transversal (the
     horizontal axis) yet fail `Papers.arxiv_2103_05565.IsTightTripleLiteral`.
   - **Repaired definition and theorems**: Using Holmsen's standard symmetric definition
     $$\mathrm{conv}(A \cup B) \cap \mathrm{conv}(A \cup C) \cap \mathrm{conv}(B \cup C) \neq \emptyset$$
     (`Papers.arxiv_2103_05565.IsTightTriple`), all stated properties hold and are proved
     unconditionally under standard Lean axioms:
     - `Papers.arxiv_2103_05565.isTightTriple_of_hasLineTransversal` (`Defs.lean`),
     - `Papers.arxiv_2103_05565.isTightTriple_convexHull_iff` (`Defs.lean`),
     - `Papers.arxiv_2103_05565.colorful_tight_triples_pierced_by_three` and
       `Papers.arxiv_2103_05565.colorful_tight_triples_linePiercingNumber_le_three`
       (`MainTheorem.lean`),
     - `Papers.arxiv_2103_05565.colorful_tight_triples_pierced_by_three_through_of_finite`,
       `Papers.arxiv_2103_05565.colorful_tight_triples_pierced_by_three_of_finite_connected`, and
       `Papers.arxiv_2103_05565.colorful_tight_triples_linePiercingNumber_le_three_of_finite_connected`
       (`ConcludingRemarks.lean`).
     Moreover, `Papers.arxiv_2103_05565.isTightTriple_of_isTightTripleLiteral` verifies that the
     literal condition implies the symmetric definition, so the main theorems also hold a fortiori
     under the literal reading.

## Section-to-Module Map

| Source section | Lean module | Main declarations |
| :--- | :--- | :--- |
| Abstract & Section 1 (Definitions, basic lemmas) | `PaperLib/Geometry/Convex/Transversal/LinePiercing.lean` & `Papers/arxiv_2103_05565/Defs.lean` | `Convex.IsAffineLine`, `Convex.HasPropertyT`, `Convex.IsPiercedByLines`, `Convex.IsPiercedByLinesThrough`, `Convex.linePiercingNumber`, `Convex.IsTightTriple`, `Convex.exists_isTightTriple_not_hasTransversal`, `Papers.arxiv_2103_05565.IsAffineLine`, `Papers.arxiv_2103_05565.HasLineTransversal`, `Papers.arxiv_2103_05565.HasPropertyT`, `Papers.arxiv_2103_05565.IsPiercedByLines`, `Papers.arxiv_2103_05565.IsPiercedByLinesThrough`, `Papers.arxiv_2103_05565.linePiercingNumber`, `Papers.arxiv_2103_05565.IsTightTriple`, `Papers.arxiv_2103_05565.IsTightTripleLiteral`, `Papers.arxiv_2103_05565.isTightTriple_of_isTightTripleLiteral`, `Papers.arxiv_2103_05565.nonempty_inter_of_nonempty_inter_convexHull`, `Papers.arxiv_2103_05565.isTightTriple_of_hasLineTransversal`, `Papers.arxiv_2103_05565.isTightTriple_convexHull_iff`, `Papers.arxiv_2103_05565.exists_compact_connected_hasLineTransversal_not_isTightTripleLiteral` |
| Section 1 (Theorem 1.2, Colorful KKM) | `PaperLib/Topology/FixedPoint/ColorfulKKM.lean` & `Papers/arxiv_2103_05565/MainTheorem.lean` | `simplicialFace`, `gale_colorful_kkm_open`, `gale_colorful_kkm_open_fin`, `gale_colorful_kkm_closed`, `Papers.arxiv_2103_05565.colorful_kkm` |
| Section 2 (Compactness reduction) | `PaperLib/Geometry/Convex/Transversal/LinePiercing.lean` & `Papers/arxiv_2103_05565/CompactnessReduction.lean` | `Convex.isPiercedByLines_of_forall_finset`, `Papers.arxiv_2103_05565.isPiercedByLines_of_forall_finset` |
| Section 2 (Circle chords, regions, Figure 1 obstructions) | `Papers/arxiv_2103_05565/CircleArrangement.lean` | `Papers.arxiv_2103_05565.openUnitDisk`, `Papers.arxiv_2103_05565.circlePt`, `Papers.arxiv_2103_05565.halfDisk`, `Papers.arxiv_2103_05565.cumSum`, `Papers.arxiv_2103_05565.chordSegment`, `Papers.arxiv_2103_05565.circleRegion`, `Papers.arxiv_2103_05565.isOpen_circleRegion_cover`, `Papers.arxiv_2103_05565.mem_circleRegion_of_isConnected_disjoint_chords`, `Papers.arxiv_2103_05565.not_both_tight_of_circleRegion_six`, `Papers.arxiv_2103_05565.not_line_transversal_of_circleRegion_four` |
| Section 1 & Section 2 (Theorem 1.1 & corollaries) | `Papers/arxiv_2103_05565/MainTheorem.lean` | `Papers.arxiv_2103_05565.colorful_tight_triples_pierced_by_three`, `Papers.arxiv_2103_05565.colorful_tight_triples_linePiercingNumber_le_three`, `Papers.arxiv_2103_05565.tight_triples_pierced_by_three`, `Papers.arxiv_2103_05565.tight_triples_linePiercingNumber_le_three`, `Papers.arxiv_2103_05565.propertyT_three_pierced_by_three`, `Papers.arxiv_2103_05565.propertyT_three_linePiercingNumber_le_three`, `Papers.arxiv_2103_05565.exists_line_intersecting_one_third_of_tight_triples`, `Papers.arxiv_2103_05565.exists_line_intersecting_one_third_of_tight_triples_set`, `Papers.arxiv_2103_05565.exists_line_intersecting_one_third_of_propertyT_three`, `Papers.arxiv_2103_05565.exists_line_intersecting_one_third_of_propertyT_three_set`, `Papers.arxiv_2103_05565.exists_nondegenerate_colorful_tight_triples` |
| Section 3 (Concluding remarks & Theorem 3.1) | `Papers/arxiv_2103_05565/ConcludingRemarks.lean` | `Papers.arxiv_2103_05565.colorful_tight_triples_pierced_by_three_through_of_finite`, `Papers.arxiv_2103_05565.colorful_t4_pierced_by_two`, `Papers.arxiv_2103_05565.colorful_t4_linePiercingNumber_le_two`, `Papers.arxiv_2103_05565.propertyT_four_pierced_by_two`, `Papers.arxiv_2103_05565.propertyT_four_linePiercingNumber_le_two`, `Papers.arxiv_2103_05565.colorful_tight_triples_pierced_by_three_of_finite_connected`, `Papers.arxiv_2103_05565.colorful_tight_triples_linePiercingNumber_le_three_of_finite_connected`, `Papers.arxiv_2103_05565.colorfulT4Witness_nonVacuous_and_tight` |
| Umbrella re-export | `Papers/arxiv_2103_05565.lean` | Re-exports all paper modules above |

## Building

```bash
lake build
```
