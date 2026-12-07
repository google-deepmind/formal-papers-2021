# Relationships Between Circles Inscribed in Triangles and Related Curvilinear Triangles

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Stanley Rabinowitz, *"Relationships Between Circles Inscribed in Triangles and Related Curvilinear Triangles"*, `arXiv:2101.02593v1` (*Sangaku Journal of Mathematics*, 4(2020)9–27).

## Formalization Notes

1. **Swapped arc labels $\theta_1$ and $\theta_2$ in the prose statement of Theorem 4.2 (`sixCurvilinears.tex`, Section 4, ``, `arXiv:2101.02593v1`)**:
   - **Compiled statement**: For chords $AB$ and $CD$ of a circle intersecting at $E$, Theorem 4.2 writes $w_1 / w_2 = \tan(\theta_1 / 4) / \tan(\theta_2 / 4)$ where $w_1$ and $w_2$ are the inradii of skewed sectors $DEB$ and $AEC$, followed by the prose clause `where m(\arc{C}{A})=\theta_1 and m(\arc{D}{B})=\theta_2`.
   - **Note**: Assigning $\theta_1 = m(\arc{C}{A})$ and $\theta_2 = m(\arc{D}{B})$ swaps the two arc labels relative to Figure `fig:wwFormula` (`wwFormula.png`, which labels $\theta_1 = m(\arc{D}{B})$ and $\theta_2 = m(\arc{A}{C})$), the immediately following paragraph in Section 4 (which states $m(\arc{D}{B}) = \theta_1$), Theorem 4.1 (``), and the proof of Theorem 3.3 (``). Whenever $m(\arc{D}{B}) \ne m(\arc{C}{A})$, the literal prose statement evaluates to $\tan(\theta_2 / 4) / \tan(\theta_1 / 4)$ instead of $\tan(\theta_1 / 4) / \tan(\theta_2 / 4)$.
   - **Counterexample (`Papers.arxiv_2101_02593.wwFormula_text_counterexample` in `Papers/arxiv_2101_02593/TwoSkewedSectors.lean`)**: On the circle of radius $5$ centered at $(1, 2)$, let $A = (4, 6)$, $B = (-3, -1)$, $C = (-3, 5)$, and $D = (6, 2)$. Chords $AB$ and $CD$ intersect strictly at $E = (3/2, 7/2)$, with $\cos^2(\angle BCD) = 1/10 \ne 1/2 = \cos^2(\angle ADC)$, so $w_1 / w_2 \ne \tan(m(\arc{A}{C}) / 4) / \tan(m(\arc{D}{B}) / 4)$.
   - **Repair (`Papers.arxiv_2101_02593.wwFormula` in `Papers/arxiv_2101_02593/TwoSkewedSectors.lean`)**: Proves $w_1 / w_2 = \tan(\theta_1 / 4) / \tan(\theta_2 / 4)$ with $\theta_1 = \mathrm{arcAngle}\,C_{\mathrm{circ}}\,D\,B\,E$ (arc $DB$) and $\theta_2 = \mathrm{arcAngle}\,C_{\mathrm{circ}}\,A\,C\,E$ (arc $AC$), matching Figure `fig:wwFormula`.

## Source & Attribution

- **Title**: *Relationships Between Circles Inscribed in Triangles and Related Curvilinear Triangles*
- **Author(s)**: Stanley Rabinowitz
- **Copyright**: Copyright © The Author(s) (Stanley Rabinowitz); Sangaku Journal of Mathematics (SJM)
- **Source**: https://arxiv.org/abs/2101.02593 (`arXiv:2101.02593v1`); Sangaku Journal of Mathematics, 4(2020)9-27
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All 25 compiled mathematical results from `sixCurvilinears.tex` (`arXiv:2101.02593v1`) — 21 numbered theorems (`2.1–2.3`, `3.1–3.6`, `4.1–4.5`, `5.1–5.7`), 1 lemma (`3.1`), 1 corollary (`3.1`), the Section 1 (p. 10) existence and uniqueness of the inscribed circle of a skewed sector (`existsUnique_skewedSectorIncircle`), and the Section 1 Yamamoto right-triangle identity (`yamamoto_right_triangle_inradii`, together with its boundary specialization `skewedSectorInradius_of_mem_sphere`) — and their proofs are formalized inside `namespace Papers.arxiv_2101_02593` on `EuclideanSpace ℝ (Fin 2)` using `EuclideanGeometry.Sphere` and `Affine.Triangle`.

- **Formalization notes & Repairs**: As documented in `## Formalization Notes`, `wwFormula` repairs the $\theta_1 \leftrightarrow \theta_2$ prose label swap in Theorem 4.2 (`thm:wwFormula`) to agree with Figure `fig:wwFormula` and Theorem 4.1, alongside the counterexample `wwFormula_text_counterexample` to the literal prose statement.
- **Hypothesis & Source Boundaries**: Theorems 5.6 (`mixtiO`) and 5.7 (`inscribedO`) include the acute-triangle hypothesis (`AcuteAngled`) placing the circumcenter $O$ strictly inside $\triangle ABC$ and ensuring all six skewed sectors are non-degenerate. Uncompiled `\void{...}` draft blocks (`fig:smallTriangles`, `thm:4moreCircles`, `thm:centroid1`) and the non-theorem open question after Theorem 3.2 in `sixCurvilinears.tex` are excluded.

## Module Map

| Module | Contents & Source Correspondence |
|:--- |:--- |
| `Papers.arxiv_2101_02593` | Root re-export umbrella (`Papers/arxiv_2101_02593.lean`). |
| `Papers.arxiv_2101_02593.Defs` | Core geometric definitions: `Plane`, `IsSkewedSector`, `IsSkewedSectorIncircle`, `skewedSectorArc`, `oppositeArc`, `arcMidpoint`, `arcAngle`, `segmentHeight`, and `mkTriangle`. |
| `Papers.arxiv_2101_02593.IncircleExistence` | Existence, uniqueness, positivity, and symmetry of the inscribed circle of a skewed sector (`existsUnique_skewedSectorIncircle`, `skewedSectorIncircle`, `skewedSectorInradius`, `skewedSectorInradius_pos`, `skewedSectorInradius_symm`). |
| `Papers.arxiv_2101_02593.PlaneGeometry` | Foundational Euclidean geometry lemmas for `Plane`: coordinate area/inradius formulas, tangent/cosine half-angle identities, inscribed-angle theorem (`arcAngle_eq_two_mul_inscribed_angle`), and chord-intercept identities (`secondInter_chord_eq_right`). |
| `Papers.arxiv_2101_02593.WedgeAndYamamoto` | Section 1 Yamamoto right-triangle inradius identity (`yamamoto_right_triangle_inradii`, `fig:Yamamoto`), **Theorem 2.1** (`wedgeFormula`, `thm:wedgeFormula`), and boundary limit `skewedSectorInradius_of_mem_sphere`. |
| `Papers.arxiv_2101_02593.InradiusFormulas` | **Theorem 2.2** (`wrFormula`, `thm:wrFormula`) and **Theorem 2.3** (`wrFormula2`, `thm:wrFormula2`). |
| `Papers.arxiv_2101_02593.TwoSkewedSectors` | **Theorem 4.1** (`aichi1844Trig`, `thm:Aichi1844trig`), **Theorem 4.2** (`wwFormula`, `thm:wwFormula`, with prose-formalization note counterexample `wwFormula_text_counterexample`), **Theorem 4.3** (`rrFormula`, `thm:rrFormula`), and **Theorem 4.4** (`sagittaeFormula`, `thm:sagittae`). |
| `Papers.arxiv_2101_02593.SectorTriangleRelations` | **Theorem 3.1** (`ajimasTheorem`, `thm:AjimasTheorem`), **Theorem 3.2** (`fourCirclesOfCevian`, `thm:4circles`), **Theorem 3.3** (`aichi1844`, `thm:Aichi1844`), **Theorem 3.4** (`crossedChordsInradii`, `thm:crossedChords`), **Theorem 3.5** (`fourCirclesEqualAngles`, `thm:4circlesEqualAngles`), and **Theorem 4.5** (`sideNaEqualInradii`, `thm:side-Na`). |
| `Papers.arxiv_2101_02593.AltitudeGeometry` | Orthocenter geometry in acute triangles: `altitudeFoot`, `altitudeFoot_spec`, `inradius_BDH_eq_BDD'`, and `altitude_angle_eq_pi_div_two_sub`. |
| `Papers.arxiv_2101_02593.OrthocenterCircles` | **Lemma 3.1** (`fourHCircles`, `lemma:4Hcircles`), **Theorem 3.6** (`segsFourHCircles`, `thm:segs-4Hcircles`), **Corollary 3.1** (`corSegsFourH`, `cor:segs-4H`), **Theorem 5.3** (`segsH`, `thm:segs-H`), and **Theorem 5.5** (`sideH2`, `thm:side-H2`). |
| `Papers.arxiv_2101_02593.SixSkewedSectors` | **Theorem 5.1** (`mixtiH`, `thm:mixti-H`), **Theorem 5.2** (`mixtiI`, `thm:mixti-I`), **Theorem 5.4** (`segsM`, `thm:segs-M`), **Theorem 5.6** (`mixtiO`, `thm:mixti-O`), and **Theorem 5.7** (`inscribedO`, `thm:inscribed-O`). |
