# A characterization of the planes meeting a hyperbolic quadric of $\mathrm{PG}(3,q)$ in a conic

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Bikramaditya Sahu's paper *A characterization of the planes meeting a hyperbolic quadric of $\mathrm{PG}(3,q)$ in a conic* (`arXiv:2102.03813v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) for arbitrary finite fields $F = \mathbb{F}_q$ in all characteristics (both odd and even).

## Source & Attribution

- **Title**: *A characterization of the planes meeting a hyperbolic quadric of $\PG(3,q)$ in a conic*
- **Author(s)**: Bikramaditya Sahu
- **Copyright**: Copyright © 2021 Bikramaditya Sahu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2102.03813 (`arXiv:2102.03813`, pinned version `arXiv:2102.03813v1`); arXiv math.CO (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: 100% of the paper's compiled definitions, double-counting equations, lemmas, corollaries, and main characterization theorem (`main.tex`, `arXiv:2102.03813v1`) are formalized in `Papers.arxiv_2102_03813`, together with the converse secant-plane incidence verification and concrete witnesses in $\mathrm{PG}(3, 2)$ and $\mathrm{PG}(3, 3)$. All results hold over arbitrary finite fields without excluding characteristic $2$.

## Module Map

- [`Papers.arxiv_2102_03813.Defs`](Papers/arxiv_2102_03813/Defs.lean): projective planes (`finrank = 3`), lines (`finrank = 2`), incidence predicates `(P1)` and `(P2)`, `blackPoints`, `whitePoints`, `tangentPlanes`, `blackLines`, `planeBlackMultiplicity`, `secantPlanes`, and finite $\mathrm{PG}(3, q)$ subspace counting.
- [`Papers.arxiv_2102_03813.PointPlaneCounting`](Papers/arxiv_2102_03813/PointPlaneCounting.lean): Section 2 double-counting equations (1)–(5), divisibility of `|B|` (Lemma 2.1), constancy of `|π ∩ B|` on `𝒮` and tangent planes (Lemmas 2.2–2.3), bounds `1 ≤ r ≤ q - 1` (Corollary 2.4), exact determination `r = 1`, `|𝒮| = q^3 - q`, `|B| = (q + 1)^2` (Lemma 2.5), tangent plane counts and line-intersection sizes `{0, 1, 2, q + 1}` (Corollary 2.6, Lemma 2.7, Corollaries 2.8–2.9).
- [`Papers.arxiv_2102_03813.HyperbolicSecantPlanes`](Papers/arxiv_2102_03813/HyperbolicSecantPlanes.lean): Section 1 properties of secant and tangent planes of a hyperbolic quadric `𝒬`, verification of `(P1)` and `(P2)`, and concrete witnesses in $\mathrm{PG}(3, 2)$ and $\mathrm{PG}(3, 3)$.
- [`Papers.arxiv_2102_03813.BlackLines`](Papers/arxiv_2102_03813/BlackLines.lean): Section 3 decomposition of tangent-plane intersections into two intersecting black lines (Lemma 3.1) and proof that every black point lies on precisely two black lines (Lemmas 3.2–3.3).
- [`Papers.arxiv_2102_03813.Characterization`](Papers/arxiv_2102_03813/Characterization.lean): Section 4 `GQ(q, 1)` structure on `(blackPoints 𝒮, blackLines 𝒮)` and identification with a hyperbolic quadric via the Payne–Thas theorem (Lemma 4.1), identification `𝒮 = secantPlanes (blackPoints 𝒮)` (Lemma 4.2), Theorem 1.1 (`planes_meeting_hyperbolicQuadric_in_conic`), quadratic-form formulation, bidirectional equivalence, and uniqueness.

## Reusable Theory Modules

- [`PaperLib.LinearAlgebra.Projectivization.PlanarConic`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/LinearAlgebra/Projectivization/PlanarConic.lean): planar arcs, Bose's bound, characteristic-free irreducible planar conics, and finite-field equivalence with planar ovals.
- [`PaperLib.LinearAlgebra.Projectivization.HyperbolicQuadric`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/LinearAlgebra/Projectivization/HyperbolicQuadric.lean): characteristic-free Witt index, quaternary Witt-index-2 classification (`Klein` normal form and rulings), projective generalized quadrangles, and the Payne–Thas characterization of `GQ(q, 1)`.
