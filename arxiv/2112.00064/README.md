# Acute Tours in the Plane (`arXiv:2112.00064`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

A complete, `sorry`-free Lean 4 (`v4.36.0`) formalization of Ahmad Biniaz, *Acute Tours in the Plane* (`arXiv:2112.00064`), proving the Fekete–Woeginger conjecture that every set of $n \ge 20$ points in the Euclidean plane ($n$ even) admits an acute spanning tour, constructible in linear time from an equitable orthogonal partition.

## Source & Attribution

- **Title**: *Acute Tours in the Plane*
- **Author(s)**: Ahmad Biniaz
- **Copyright**: Copyright © 2021 Ahmad Biniaz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.00064 (`arXiv:2112.00064v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Axioms

There are zero `sorry`, `admit`, `native_decide`, or custom axioms.

## Module Structure

| Module | Contents |
|---|---|
| `Papers/arxiv_2112_00064.lean` | Public re-export umbrella |
| `Papers/arxiv_2112_00064/Defs.lean` | Spanning tours, acute paths, closed quadrants, orthogonal equitable partitions, quadruples, hook orientations, and planar symmetries |
| `Papers/arxiv_2112_00064/EquitablePartition.lean` | Proof of Lemma 1 via smoothed orthogonal-line balances, IVT, compactness, and Hall's marriage theorem; rigid-motion reduction |
| `Papers/arxiv_2112_00064/Quadruples.lean` | Observation 1, Lemma 3, Lemma 4, convex case of Lemma 2, and the unconditional quadrant-quadruple dichotomy |
| `Papers/arxiv_2112_00064/Lemma2Note.lean` | Sharp repaired forms of Lemma 2 and the origin-center counterexample to its literal closed-quadrant statement |
| `Papers/arxiv_2112_00064/TourCase1.lean` | Opposite-quadrant path interleaving, balanced partition symmetries, and Case 1 tour construction |
| `Papers/arxiv_2112_00064/TourCase2.lean` | Case 2 bridge angles and tour construction (unifying Subcases 2.1 and 2.2) |
| `Papers/arxiv_2112_00064/MainTheorem.lean` | Theorem 1 (`main_thr`), step-counted linear-time tour builder (`buildAcuteTourLinear`, `buildAcuteTourLinear_spec`), and concrete non-vacuity witnesses |

## Theorem Mapping

Every compiled result in `main.tex` (up to `\end{document}` at line 301) is formalized on canonical Mathlib Euclidean carriers (`EuclideanSpace ℝ (Fin 2)`, `EuclideanGeometry.angle`, `ConvexIndependent`, `convexHull`, `AffineIsometryEquiv`), without assuming general position:

| Paper Reference (`main.tex`) | Lean Declaration (`Papers.arxiv_2112_00064.*`) |
|---|---|
| **Theorem 1** (lines 102–105) — existence | `main_thr` |
| **Theorem 1** (lines 104–105, 243) — linear-time construction from partition | `buildAcuteTourLinear`, `buildAcuteTourLinear_spec` |
| **Lemma 1** (lines 146–149) | `equitable_partition_lemma`, `exists_stdEquitablePartition_image` |
| **Lemma 2** (lines 204–212) — convex case | `convex_quadruple_lemma` |
| **Lemma 2** — sharp repaired forms (see Formalization Notes) | `convex_acute_quadruple_lemma_of_center_ne_zero`, `convex_acute_quadruple_lemma_strict` |
| **Lemma 2** — origin-center boundary counterexample | `not_convex_acute_quadruple_lemma_literal` |
| **Lemma 3** (lines 216–219) | `obtuse_quadruple_lemma`, `weakly_obtuse_quadruple_lemma` |
| **Lemma 4** (lines 224–227) | `obtuse_quadruple_lemma2`, `typeC_vertical_or_horizontal` |
| **Observation 1** (lines 233–236) | `opposite_quadrant_obs` |
| **Section 3.2, Case 1** (lines 256–259) | `case1TourList`, `case1TourList_isAcute`, `acuteTour_case1` |
| **Section 3.2, Case 2** (Subcases 2.1 & 2.2 unified via `case2TourList`, lines 261–290) | `case2TourList`, `case2_bridge_angles`, `case2TourList_isAcute`, `acuteTour_case2` |
| **Unconditional quadruple dichotomy** | `quadruple_dichotomy`, `quadruple_vertical_or_horizontal` |
| **Joint non-vacuity witnesses** | `nonvacuity_twenty_points`, `nonvacuity_concave_obtuse_quadruple` |

In Case 2 (`main.tex:281–290`), the single cyclic vertex ordering `p₁, p₂, q₁, q₃, q₄, q₂, [B₄/B₂], r₂, r₄, r₃, r₁, [B₃/B₁], p₃` (`case2TourList`) simultaneously covers both Subcase 2.1 (center $r_1$) and Subcase 2.2 (center $r_2$), because upwardness of $R$ directly yields both $\angle r_2 r_4 r_3 \le \pi / 2$ and $\angle r_4 r_3 r_1 \le \pi / 2$.

## Formalization Notes

- **Boundary nuance in Lemma 2 (`main.tex:135, 148, 204–212`, `arXiv:2112.00064`)**: Lemma 1 (`main.tex:148`) places points into *closed* quadrants determined by the two orthogonal lines $\ell_1, \ell_2$, and Section 2 (`main.tex:135`) defines a concave quadruple to be *concave-acute* when at least one of the three angles at its center is at most $\pi / 2$. Under those literal definitions, the proof of Lemma 2 (`main.tex:211`) states that $\angle p_1 p_2 p_3$ is obtuse when the center is $p_2 \in Q_2$, which admits a right-angle boundary case when $p_2$ lies at the intersection $(0, 0) = \ell_1 \cap \ell_2$ and $p_1, p_3$ lie on the positive $y$- and negative $x$-axes. Specifically, for the quadruple $p_1 = (0, 1) \in Q_1$, $p_2 = (0, 0) \in Q_2$, $p_3 = (-1, 0) \in Q_3$, $p_4 = (1, -1) \in Q_4$, the point $p_2 = \tfrac{1}{3}p_1 + \tfrac{1}{3}p_3 + \tfrac{1}{3}p_4$ is strictly inside $\triangle p_1 p_3 p_4$ and $\angle p_1 p_2 p_3 = \pi / 2 \le \pi / 2$, yet $\angle p_1 p_2 p_4 = \angle p_3 p_2 p_4 = 3\pi / 4 > \pi / 2$, so the quadruple is neither downward nor rightward (`Papers.arxiv_2112_00064.not_convex_acute_quadruple_lemma_literal`).
  - **Sharp repairs**: Lemma 2 holds unconditionally as stated once either (i) the intersection point $(0, 0) = \ell_1 \cap \ell_2$ is excluded (`Papers.arxiv_2112_00064.convex_acute_quadruple_lemma_of_center_ne_zero`), or (ii) concave-acute requires a strictly acute angle $< \pi / 2$ at the center (`Papers.arxiv_2112_00064.convex_acute_quadruple_lemma_strict`). The convex case (`Papers.arxiv_2112_00064.convex_quadruple_lemma`) holds unconditionally on closed quadrants with no extra hypothesis.
  - **Impact on Theorem 1**: None. Every closed-quadrant quadruple satisfies the unconditional trichotomy `Papers.arxiv_2112_00064.quadruple_dichotomy`—either both upward and downward, both leftward and rightward, or weakly concave-obtuse at its center with both opposite-quadrant center angles strictly greater than $\pi / 2$ (`IsTypeCQuadrantQuadruple`). Because the base-angle lemma (`weakly_obtuse_quadruple_lemma`), orientation lemma (`typeC_vertical_or_horizontal`), and Case 2 construction (`acuteTour_case2`) all hold for `IsTypeCQuadrantQuadruple`, **Theorem 1** (`main_thr` and `buildAcuteTourLinear_spec`) holds unconditionally for every even set of $n \ge 20$ points in the plane, including configurations containing $(0, 0)$ or collinear triples.
