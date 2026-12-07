# Formalization of `arXiv:2103.02034`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Nastaran Haghparast, Morteza Hasanvand, and Yumiko Ohno, *"The existence of uniform hypergraphs for which interpolation property of complete coloring fails"* (`arXiv:2103.02034v1`, `Manuscript.tex`).

## Source & Attribution

- **Title**: *The existence of uniform hypergraphs for which interpolation property of complete coloring fails*
- **Author(s)**: Nastaran Haghparast, Morteza Hasanvand, Yumiko Ohno
- **Copyright**: Copyright © 2021 Nastaran Haghparast, Morteza Hasanvand, Yumiko Ohno (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.02034 (`arXiv:2103.02034v1`); arXiv math.CO (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate constructions, and theorems from `Manuscript.tex` (Sections 1–4, including all eight hypergraph and planar triangulation figures) are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2103_02034`.

## Modules

| Module | Paper Coverage | Key Declarations |
| :--- | :--- | :--- |
| `Papers.arxiv_2103_02034` | Umbrella re-export | Imports all four paper modules |
| `Papers.arxiv_2103_02034.SmallThreeUniform` | Sec. 1 (Problems A and B), Sec. 3.1 (Theorem 3.1), Sec. 3.2 (Theorem 3.2, 15-vertex 3-regular) | `small9Hypergraph`, `thm_9v`, `edwards_rzazewski_problem_3`, `edwards_rzazewski_problem_4`, `cubic15Hypergraph`, `sec3_2_cubic_3_regular_interpolation_failure` |
| `Papers.arxiv_2103_02034.StrongerThreeUniform` | Sec. 1 (Theorem 1.3) & Sec. 3.3 (Theorem 3.3, `ψ ≥ 2χ`) | `stronger12Hypergraph`, `stronger12_not_hasCompleteColoring_four`, `stronger12_not_hasCompleteColoring_five`, `thm_stronger_PB`, `intro_stronger_interpolation_failure` |
| `Papers.arxiv_2103_02034.TriangulationCounterexample` | Sec. 1 (Conjecture 1.4), Sec. 4 (Theorem 4.1) | `tri12Graph`, `tri12SurfaceEmbedding`, `tri12FaceHypergraph`, `octahedron_pair_le_two`, `tri12_not_hasCompleteColoring_five`, `thm_triangulation`, `MatsumotoOhnoConjecture`, `not_matsumotoOhnoConjecture` |
| `Papers.arxiv_2103_02034.KUniformCounterexample` | Sec. 1 (Theorems 1.1 and 1.2), Sec. 2 (Theorem 2.1, all `k ≥ 3`) | `thm_graphs`, `seqAdjCount`, `seqEdge`, `kUniformHypergraph`, `kUniform_a1`, `kUniform_a2`, `kUniform_a3`, `kUniform_not_hasCompleteColoring`, `sec2_k_uniform_interpolation_failure`, `thm_k_9` |

## Reusable Library Extensions (`PaperLib/`)

- `PaperLib.Combinatorics.Hypergraph.CompleteColoring`: `Hypergraph.IsPairwiseIndepSet`, `Hypergraph.IsRainbowColoring`, `Hypergraph.strongChromaticNumber`, `Hypergraph.IsCompleteColoring`, `Hypergraph.HasCompleteColoring`, `Hypergraph.achromaticNumber`, `Hypergraph.HasCompleteInterpolation`, and `SimpleGraph.harary_hedetniemi_prins`.
- `PaperLib.Combinatorics.SurfaceEmbedding.FaceHypergraph`: `SimpleGraph.SurfaceEmbedding.faceHypergraph`, `SimpleGraph.SurfaceEmbedding.IsTriangulation`, `SimpleGraph.SurfaceEmbedding.IsPlanar`, `SimpleGraph.SurfaceEmbedding.IsPlanarTriangulation`, and `SimpleGraph.SurfaceEmbedding.isPlanar_iff_eulerChar_eq_two`.

## Theorem Correspondence

- **Theorem 1.1** (Harary–Hedetniemi–Prins 1967, Section 1): `Papers.arxiv_2103_02034.thm_graphs` (proved via `SimpleGraph.harary_hedetniemi_prins`).
- **Theorem 1.2** (Edwards–Rzazewski 2020, Section 1): `Papers.arxiv_2103_02034.thm_k_9`.
- **Problem A** and **Problem B** (Edwards–Rzazewski 2020, Section 1): `Papers.arxiv_2103_02034.edwards_rzazewski_problem_3`, `Papers.arxiv_2103_02034.edwards_rzazewski_problem_4`.
- **Theorem 1.3** (Section 1, `ψ ≥ 2χ`): `Papers.arxiv_2103_02034.intro_stronger_interpolation_failure`.
- **Conjecture 1.4** (Matsumoto–Ohno 2020, Section 1): `Papers.arxiv_2103_02034.MatsumotoOhnoConjecture` and disproof `Papers.arxiv_2103_02034.not_matsumotoOhnoConjecture`.
- **Theorem 2.1** (Section 2, all `k ≥ 3`): `Papers.arxiv_2103_02034.sec2_k_uniform_interpolation_failure`.
- **Theorem 3.1** (Section 3.1, order 9, Figures 1–2): `Papers.arxiv_2103_02034.thm_9v`.
- **Theorem 3.2** (Section 3.2, 15-vertex 3-regular, Figures 3–4): `Papers.arxiv_2103_02034.sec3_2_cubic_3_regular_interpolation_failure`.
- **Theorem 3.3** (Section 3.3, order 12, Figures 5–6): `Papers.arxiv_2103_02034.thm_stronger_PB`.
- **Theorem 4.1** (Section 4, order 12 planar triangulation face hypergraph, Figures 7–8): `Papers.arxiv_2103_02034.thm_triangulation`.

## Formalization Notes

- **Case C symmetry in Theorem 4.1 (`Papers.arxiv_2103_02034.tri12_not_hasCompleteColoring_five`)**: In the proof of Theorem 4.1 in Section 4, Case C ($v_4$ colored $c_5$) is summarized as analogous to Case B by exchanging $c_4$ and $c_5$ and invoking the symmetry of $H$. Because $w_1, w_3$ are fixed as $c_1, c_3$ while $w_4, w_5$ are colored $c_4, c_5$, the full symmetry between Case B and Case C simultaneously exchanges $c_4 \leftrightarrow c_5$ and $c_1 \leftrightarrow c_3$ (together with the corresponding vertices $v_1 \leftrightarrow v_3$, $w_1 \leftrightarrow w_3$, $v_5 \leftrightarrow v_6$, and $w_4 \leftrightarrow w_5$). In the Lean formalization, Case C is verified directly alongside Cases A and B.
