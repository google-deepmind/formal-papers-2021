# Formalization of `arXiv:2102.06688` (v1)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Klaus Metsch, *"The chromatic number of a two families of
generalized Kneser graphs related to finite generalized quadrangles and finite projective
$3$-spaces"* (`arXiv:2102.06688`, v1).

## Source & Attribution

- **Title**: *The chromatic number of a two families of generalized Kneser graphs related to finite generalized quadrangles and finite projective 3-spaces*
- **Author(s)**: Klaus Metsch
- **Copyright**: Copyright © 2021 Klaus Metsch (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2102.06688 (`arXiv:2102.06688v1`, v1); arXiv math.CO (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every compiled example, lemma, proposition, theorem, and corollary of `main.tex` is formalized and proved completely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms or `sorry`s.
- All declarations in `Papers/arxiv_2102_06688/` live inside `namespace Papers.arxiv_2102_06688` and are exported through `Papers/arxiv_2102_06688.lean`.
- For Section 4 (Theorem 4.2), instead of axiomatizing the full $d$-dimensional Theorem 2.2 of Metsch (*J. Geom.* 86, 2007), we prove directly under standard Lean axioms in `PaperLib.LinearAlgebra.Projectivization.LineMeetingBound` an elementary four-case bound in $\mathrm{PG}(3, q)$ ($2 N(A) \le 2(q^2 + q + 1) + 2|A|q^2 + (q^2 - 2q)$ and its dual for planes), which suffices directly to establish $\chi(\Gamma) = q^2 + q$ for all $q \ge 47$.
- In Section 2, Theorem 2.1 is formalized under the paper's standing thickness hypothesis ($s, t \ge 2$), explicitly invoked in the proof of Theorem 2.1 and stated in Theorem 1.3 and Corollary 2.2.

## Module Map

### Supporting `PaperLib` Modules
- `PaperLib.Combinatorics.BlockDesign.GeneralizedQuadrangleTwo`: parabolic quadric $Q(4, 2) \subseteq \mathrm{PG}(4, 2)$, isomorphism $Q(4, 2) \cong W(2)$, uniqueness of $\mathrm{GQ}(2, 2)$, ovoid and spread existence, and equivalence of $3 \times 3$ grids with hyperbolic hyperplane sections $Q^+(3, 2) \subseteq Q(4, 2)$.
- `PaperLib.LinearAlgebra.Projectivization.LineMeetingBound`: subspace incidence counts, double-counting identities, and elementary primal/dual line-meeting bounds in $\mathrm{PG}(3, F)$.

### Paper Modules (`Papers.arxiv_2102_06688`)
- `Papers.arxiv_2102_06688.GQDefs`: chambers `GQChamber`, opposition graph `gqOppGraph`, point/line stars `gqPointStar`/`gqLineStar`, cardinality formulas, and duality isomorphism `gqOppGraphDualIso`.
- `Papers.arxiv_2102_06688.GQMaximal`: Example 1.2 (`example_1_2_parabolicQ42`, `gqGridChamberSet`, self-duality) and Theorem 2.1 (`theorem_2_1_gq_maximal`).
- `Papers.arxiv_2102_06688.GQMain`: Corollary 2.2 (`corollary_2_2`) and Theorem 1.3 (`theorem_1_3_mainGQ`).
- `Papers.arxiv_2102_06688.PGDefs`: chambers `PGChamber`, opposition graph `pgOppGraph`, point/plane stars `pgPointStar`/`pgPlaneStar`, duality isomorphism `pgOppGraphDualIso`, and $\mathrm{PG}(3, F)$ incidence counts.
- `Papers.arxiv_2102_06688.PGLineBounds`: Lemma 3.2 (`lemma_3_2_point`, `lemma_3_2_plane`), Lemma 3.3 (`lemma_3_3_a`, `lemma_3_3_b`, `lemma_3_3_c`), Lemma 3.4 (`lemma_3_4`), Lemma 3.5 (`lemma_3_5`), and Lemma 3.6 (`lemma_3_6`).
- `Papers.arxiv_2102_06688.PGStability`: Theorem 3.1 (`theorem_3_1_stabilityA3`), Corollary 3.7 (`corollary_3_7_stability`), and Theorem 1.1(a)–(b) (`indepNum_pgOppGraph`, `theorem_1_1_a`, `theorem_1_1_b`).
- `Papers.arxiv_2102_06688.KleinQuadric`: hyperbolic quadric $Q^+(5, F)$, Greek/Latin planes, chamber opposition graph `qPlusFiveOppGraph`, and characteristic-free Klein correspondence isomorphism `kleinChamberGraphIso`.
- `Papers.arxiv_2102_06688.KleinStability`: Corollary 3.8 (`corollary_3_8_qPlusFive`, `indepNum_qPlusFiveOppGraph`, `qPlusFive_stability`).
- `Papers.arxiv_2102_06688.PGChromatic`: Example 4.1 (`example_4_1_colorable`, `example_4_1_chromaticNumber_le`), Theorem 4.2 (`theorem_4_2_chromaticNumber`), and Theorem 1.1 (`theorem_1_1_mainPG`).

## Formalization Notes

Source: Klaus Metsch, *"The chromatic number of a two families of generalized Kneser graphs related to finite generalized quadrangles and finite projective $3$-spaces"* (`arXiv:2102.06688`, v1, `main.tex`).
