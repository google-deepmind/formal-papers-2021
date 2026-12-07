# Formalization of `arxiv-2105.07689`

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization of *Simplices and Regular Polygonal Tori in Euclidean Ramsey Theory* by Miltiadis
Karamanlis ([`arXiv:2105.07689v3`](https://arxiv.org/abs/2105.07689v3); staged source file
`Simplices_and_Regular_Polygonal_Tori_in_Euclidean_Ramsey_Theory_ArXiv_v3.tex`).

- **Lean library target**: `Papers_arxiv_2105_07689` ([`Papers/arxiv_2105_07689/`](Papers/arxiv_2105_07689/))
- **Proof completeness**: All definitions, lemmas, propositions, and theorems are formalized and
  proved without `sorry`, `admit`, `axiom`, or `native_decide` (Schoenberg's regular-expansion
  lemma is proved directly under standard Lean axioms via spectral bounds and Cholesky/Gram matrix
  factorization from `TauCeti.Analysis.Matrix.GramFactorization`).
- **Formalization notes**: One source statement note (Lemma 3.5) with two
  compiling counterexamples and its sharp adjusted formulation is documented under
  [Formalization Notes](#formalization-notes).

## Formalization Notes

Source: [`arXiv:2105.07689v3`](https://arxiv.org/abs/2105.07689v3) (staged source file `Simplices_and_Regular_Polygonal_Tori_in_Euclidean_Ramsey_Theory_ArXiv_v3.tex`)

### 1. One-Dimensional Polygonal Approximation (Lemma 3.5, `Simplices_and_Regular_Polygonal_Tori_in_Euclidean_Ramsey_Theory_ArXiv_v3.tex:180-186`)

1. **Source location**:
   `arXiv:2105.07689v3` (`Simplices_and_Regular_Polygonal_Tori_in_Euclidean_Ramsey_Theory_ArXiv_v3.tex:180-186`), Section 3.2, Lemma 3.5:
   > Let $\delta > 0$ and $X \subset \mathbb{R}$ with $|X| \geq 2$. Let $n_0 \in \mathbb{N}$ be such that
   > $n_0^{-1} \leq |x - x'| \leq n_0$ for every $x, x' \in X$ with $x \neq x'$.
   > Then for every $n \geq 2\pi n_0^3 \delta^{-1}$ the set $X$ is $\delta$-embeddable into a regular polygon $T_{m, r}$ with $m = n^3$ and $r = \frac{n_0 n}{2\pi}$.
   (Section 2, `Simplices_and_Regular_Polygonal_Tori_in_Euclidean_Ramsey_Theory_ArXiv_v3.tex:102-104`, defines $\mathbb{N} = \{1, 2, \dots\}$ and requires $m \geq 2$ for a regular $m$-gon $T_{m, r}$.)

2. **Counterexamples to the unguarded statement**:
   The statement omits both $2 \leq n$ and $n_0 \leq n$ (each independently used by the proof at lines 188–209: $2 \leq n$ so $m = n^3 \geq 2$ is a valid polygon order and $t \le \pi / n < 3$ in the $\sin^2 t - t^2$ estimate, and $n_0 \leq n$ so the grid discretization $j(x) \in \{0, \dots, n^2\}$ separates points spaced by at least $n_0^{-1}$):
   - **Failure of missing $2 \leq n$**: Take $X = \{0, 1\}$, $n_0 = 1$, $\delta = 10$, and $n = 1$. Every original hypothesis holds ($1 \in \mathbb{N}_{\ge 1}$, $|X| = 2$, $1 \leq |0 - 1| \leq 1$, and $2\pi \cdot 1^3 / 10 \leq 1$), yet $m = n^3 = 1 < 2$ violates the Section 2 definition of a regular polygon and $X$ cannot $\delta$-embed into any $1$-gon.
   - **Failure of missing $n_0 \leq n$ (even assuming $2 \leq n$)**: Take $X = \{k / 3 \mid k \in \{0, \dots, 9\}\} \subset \mathbb{R}$, $n_0 = 3$, $\delta = 1000$, and $n = 2$. Every original hypothesis plus $2 \leq n$ holds ($1/3 \leq |x - x'| \leq 3$ for distinct $x, x' \in X$, and $2\pi \cdot 3^3 / 1000 \leq 2$), yet $|X| = 10 > 8 = n^3$, so no injective map (hence no $\delta$-embedding) exists from $X$ into any regular $8$-gon.

3. **Compiling Lean disproofs** (standard Lean axioms only, in `Papers/arxiv_2105_07689/ToriDense.lean`):
   - [`Papers.arxiv_2105_07689.not_deltaEmbedsInto_one_dim_at_one`](Papers/arxiv_2105_07689/ToriDense.lean#L208-L239) (disproves the $n = 1$ case under all original hypotheses, for arbitrary regular $1$-gons).
   - [`Papers.arxiv_2105_07689.not_deltaEmbedsInto_one_dim_of_lt`](Papers/arxiv_2105_07689/ToriDense.lean#L245-L294) (disproves the $2 \leq n < n_0$ case under all original hypotheses plus $2 \leq n$, for arbitrary regular $8$-gons).

4. **Sharp adjusted theorem and downstream preservation** (in `Papers/arxiv_2105_07689/ToriDense.lean`):
   - [`Papers.arxiv_2105_07689.deltaEmbedsInto_regularPolygon_one_dim`](Papers/arxiv_2105_07689/ToriDense.lean#L569-L698) adds the exact missing hypotheses `(hn2 : 2 ≤ n)` and `(hn₀_le : n₀ ≤ n)` and proves both `IsRegularPolygonSet (n ^ 3) r (modelRegularPolygon (n ^ 3) r)` and `DeltaEmbedsInto δ X (modelRegularPolygon (n ^ 3) r)` for $r = n_0 n / (2\pi)$.
   - Downstream Proposition 3.6 ([`Papers.arxiv_2105_07689.finite_deltaEmbedsInto_mrRegularPolygonalTorus`](Papers/arxiv_2105_07689/ToriDense.lean#L838-L844)), Proposition 3.9, and Theorem 1.2 hold verbatim without additional hypotheses by choosing $n = \max(2, \max(n_0, \lceil 2\pi n_0^3 \delta_1^{-1} \rceil))$.
   - All remaining statements (Theorem 1.2, Lemma 3.1, Lemma 3.2, Proposition 3.3, Proposition 3.6, Lemma 3.8, Proposition 3.9, and Definitions 1.1, 3.4, and 3.7) hold verbatim in `arXiv:2105.07689v3` (which also resolved the earlier `v2` proof-text typos in Lemma 3.2 and Lemma 3.5 at `Simplices_and_Regular_Polygonal_Tori_in_Euclidean_Ramsey_Theory_ArXiv_v3.tex:147,188,193`).

## Source & Attribution

- **Title**: *Simplices and Regular Polygonal Tori in Euclidean Ramsey Theory*
- **Author(s)**: Miltiadis Karamanlis
- **Source**: [https://arxiv.org/abs/2105.07689](https://arxiv.org/abs/2105.07689) (latest arXiv record: [`arXiv:2105.07689v3`](https://arxiv.org/abs/2105.07689v3), 2022-07-08); DOI: [10.37236/10944](https://doi.org/10.37236/10944); Journal reference: Electronic Journal of Combinatorics, Volume 29, Issue 3 (2022)
- **Copyright**: Copyright © 2021–2022 Miltiadis Karamanlis (retained by the original author(s) / copyright holder(s) under CC BY 4.0).
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original preprint is provided under CC BY 4.0 subject to its disclaimer of warranties and limitation of liability (Section 5 of [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2105_07689/**/*.lean`) and accompanying `README.md` documentation are a modified, adapted work generated autonomously by AI from the source preprint: informal definitions, lemmas, and theorems were translated into Lean 4 declarations with machine-checked proofs (and formalization notes recorded under `## Formalization Notes`). Nothing in this formalization implies endorsement by, or affiliation with, the original authors or copyright holders.

## Module Map

| Module | Lines | Scope |
| :--- | ---: | :--- |
| [`Simplex.lean`](Papers/arxiv_2105_07689/Simplex.lean) | 621 | `EmbedsInto`, `IsSimplexSet`, `IsRegularSimplexSet`, `standardRegularSimplexVerts`, `standardRegularSimplexSet` |
| [`PolygonalTorus.lean`](Papers/arxiv_2105_07689/PolygonalTorus.lean) | 885 | `IsRegularPolygonSet` (on `Polygon.regular`), `modelRegularPolygon`, `L²` product coordinates (`blockTwoEquiv`, `flattenBlockTwoEquiv`, `appendBlockTwoEquiv`, `planarProduct`), regular / `m`-regular / `(m, r)`-regular polygonal tori |
| [`AlmostRegular.lean`](Papers/arxiv_2105_07689/AlmostRegular.lean) | 1,022 | Lemma 3.1, `MatrixRealizedBy`, `MatrixRealizedFrom`, `IsAlmostRegularMatrix`, Lemma 3.2, `IsAlmostRegularSimplex`, Proposition 3.3 |
| [`ToriDense.lean`](Papers/arxiv_2105_07689/ToriDense.lean) | 889 | Definition 3.4 (`IsDeltaEmbedding`, `DeltaEmbedsInto`), Lemma 3.5 counterexamples & sharp adjusted formulation, Proposition 3.6 |
| [`Schoenberg.lean`](Papers/arxiv_2105_07689/Schoenberg.lean) | 753 | Definition 3.7 (`IsRegularExpansionFamily`, `IsRegularExpansion`), product-simplex characterization, proof (under standard Lean axioms) of Lemma 3.8 |
| [`Main.lean`](Papers/arxiv_2105_07689/Main.lean) | 460 | Proposition 3.9, Theorem 1.2, and 3-4-5 scalene triangle joint witness |

## Source-to-Lean Theorem & Definition Correspondence

| Source item (`Simplices_and_Regular_Polygonal_Tori_in_Euclidean_Ramsey_Theory_ArXiv_v3.tex` lines) | Lean declaration(s) |
| :--- | :--- |
| Simplex definition (82) | `Papers.arxiv_2105_07689.IsSimplexSet`, `Papers.arxiv_2105_07689.simplex_isSimplexSet_range` |
| Isometric embedding (86 n.2) | `Papers.arxiv_2105_07689.EmbedsInto` |
| Definition 1.1 & `(m, r)` notation (89–92, 104) | `Papers.arxiv_2105_07689.IsRegularPolygonSet`, `Papers.arxiv_2105_07689.modelRegularPolygon`, `Papers.arxiv_2105_07689.planarProduct`, `Papers.arxiv_2105_07689.IsRegularPolygonalTorus`, `Papers.arxiv_2105_07689.IsMRegularPolygonalTorus`, `Papers.arxiv_2105_07689.IsMRRegularPolygonalTorus`, `Papers.arxiv_2105_07689.modelMRRegularTorus` |
| Theorem 1.2 (97–99) | `Papers.arxiv_2105_07689.IsSimplexSet.embedsInto_mRegularPolygonalTorus`, `Papers.arxiv_2105_07689.IsSimplexSet.embedsInto_regularPolygonalTorus`, `Papers.arxiv_2105_07689.simplex_embedsInto_regularPolygonalTorus` |
| Lemma 3.1 (116–118) | `Papers.arxiv_2105_07689.regularSimplex_embedsInto_modelMRRegularTorus`, `Papers.arxiv_2105_07689.IsRegularSimplexSet.embedsInto_mrRegularPolygonalTorus`, `Papers.arxiv_2105_07689.equilateralSimplex_embedsInto_mrRegularPolygonalTorus` |
| Matrix realization (130) | `Papers.arxiv_2105_07689.MatrixRealizedBy`, `Papers.arxiv_2105_07689.MatrixRealizedFrom` |
| Lemma 3.2 (134–140) | `Papers.arxiv_2105_07689.IsAlmostRegularMatrix.exists_realizedFrom_prod_regularSimplices` |
| Almost regular matrix & simplex (160) | `Papers.arxiv_2105_07689.IsAlmostRegularMatrix`, `Papers.arxiv_2105_07689.IsAlmostRegularSimplex` |
| Proposition 3.3 (164–166) | `Papers.arxiv_2105_07689.IsAlmostRegularSimplex.embedsInto_mRegularPolygonalTorus` |
| Definition 3.4 (176–178) | `Papers.arxiv_2105_07689.IsDeltaEmbedding`, `Papers.arxiv_2105_07689.DeltaEmbedsInto` |
| Lemma 3.5 (180–186) | `Papers.arxiv_2105_07689.deltaEmbedsInto_regularPolygon_one_dim` (adjusted; disproofs `Papers.arxiv_2105_07689.not_deltaEmbedsInto_one_dim_at_one`, `Papers.arxiv_2105_07689.not_deltaEmbedsInto_one_dim_of_lt`) |
| Proposition 3.6 (213–214) | `Papers.arxiv_2105_07689.deltaEmbedsInto_modelMRRegularTorus`, `Papers.arxiv_2105_07689.finite_deltaEmbedsInto_mrRegularPolygonalTorus` |
| Definition 3.7 (224–227) | `Papers.arxiv_2105_07689.IsRegularExpansionFamily`, `Papers.arxiv_2105_07689.IsRegularExpansion` |
| Product-simplex characterization (228–229) | `Papers.arxiv_2105_07689.isRegularExpansion_iff_isometry_prod_regularSimplex`, `Papers.arxiv_2105_07689.IsRegularExpansion.isSimplexSet` |
| Lemma 3.8 (230–232) | `Papers.arxiv_2105_07689.simplex_exists_regularExpansion`, `Papers.arxiv_2105_07689.IsSimplexSet.exists_regularExpansion` |
| Proposition 3.9 (238–240) | `Papers.arxiv_2105_07689.IsRegularExpansion.embedsInto_mRegularPolygonalTorus` |

## Intended-Domain Joint Non-Vacuity Witnesses

* `Papers.arxiv_2105_07689.triangle345Set_joint_main_witness` (`Main.lean`): constructs the 3-4-5
  scalene right triangle `{!₂[0, 0], !₂[3, 0], !₂[0, 4]} ⊆ ℝ²`, proves it is a simplex set yet
  neither a regular simplex set nor equilateral, exhibits a Euclidean simplex `X` whose regular
  expansion it is (`Papers.arxiv_2105_07689.IsRegularExpansion triangle345Set X`), verifies that
  `X` and `triangle345Set` satisfy Lemma 3.8, and exhibits an isometric
  embedding into a regular polygonal torus.
* Additional positive/negative/separating benchmarks appear across `Simplex.lean`,
  `PolygonalTorus.lean`, `AlmostRegular.lean`, `ToriDense.lean`, and `Schoenberg.lean`.
