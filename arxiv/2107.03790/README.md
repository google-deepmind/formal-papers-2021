# Formalization of "A separate continuous function not feebly continuous" (`arXiv:2107.03790`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

### 1. Coordinate Distinctness Hypothesis in Lemma 1 (``)

- **Source location**: `arXiv:2107.03790`, Section 2, Lemma 1 (``,
  `main.tex`, lines 77–84).
- **Source statement**: Lemma 1 assumes that $(x_0, y_0), \ldots, (x_n, y_n)$ in
  $\mathbb{Q} \times \mathbb{Q}$ are "different points" and asserts the existence of a
  continuous function $f \colon (\{x_n\} \times \mathbb{Q}) \cup (\mathbb{Q} \times \{y_n\})
  \to [0, 1]$ satisfying $f(x_n, y_n) = 1$, $f(x_n, y_i) = \xi_i$, and $f(x_i, y_n) = \eta_i$
  for all $0 \le i < n$ and given $\xi_i, \eta_i \in [0, 1)$.
- **Note**: Pairwise distinctness of the pairs $(x_i, y_i) \neq (x_j, y_j)$ in
  $\mathbb{Q} \times \mathbb{Q}$ allows two points to share a coordinate ($x_i = x_j$ or
  $y_i = y_j$ for $i \neq j$), causing the interpolation constraints on $(\{x_n\} \times
  \mathbb{Q}) \cup (\mathbb{Q} \times \{y_n\})$ to collide:
  - For $n = 1$, taking $(x_0, y_0) = (0, 1)$ and $(x_1, y_1) = (0, 0)$ (distinct points in
    $\mathbb{Q} \times \mathbb{Q}$) with $\xi_0 = \eta_0 = 0$ requires $f(x_1, y_1) = f(0, 0) = 1$
    and $f(x_0, y_1) = f(0, 0) = \eta_0 = 0$, which is impossible (`1 = 0`).
  - For $n = 2$, even when $(x_2, y_2)$ shares no coordinate with $(x_0, y_0)$ or $(x_1, y_1)$,
    taking $(x_0, y_0) = (0, 1)$, $(x_1, y_1) = (0, 2)$, $(x_2, y_2) = (1, 0)$ with $\eta_0 = 0$
    and $\eta_1 = 1/2$ requires $0 = f(x_0, y_2) = f(0, 0) = f(x_1, y_2) = 1/2$, which is
    again impossible.
- **Formalized counterexamples and repair**:
  - `Papers.arxiv_2107_03790.lemma1_literal_false_n1` and
    `Papers.arxiv_2107_03790.lemma1_literal_false_n2` in
    `Papers/arxiv_2107_03790/CrossExtension.lean` formalize both counterexamples.
  - Replacing "different points" with the condition that the first coordinates
    $x_0, \ldots, x_n$ are pairwise distinct (`Function.Injective x`) and the second coordinates
    $y_0, \ldots, y_n$ are pairwise distinct (`Function.Injective y`)—which is the exact
    hypothesis used in Section 1 (line 62) and Section 2 (line 99) of the paper—restores the
    result. `Papers.arxiv_2107_03790.exists_continuous_crossExtension` (for $\xi_i, \eta_i \in
    [0, 1]$) and `Papers.arxiv_2107_03790.exists_continuous_crossExtension_Ico` (for
    $\xi_i, \eta_i \in [0, 1)$) formalize the amended lemma.

## Source & Attribution

- **Title**: *A separate continuous function not feebly continuous*
- **Author(s)**: Wojciech Bielas
- **Copyright**: Copyright © 2021 Wojciech Bielas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.03790 (`arXiv:2107.03790v2`); arXiv math.GN (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This formalization verifies the complete mathematical argument of Wojciech Bielas's preprint *A separate continuous function not feebly continuous* (`arXiv:2107.03790`) in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **General definitions & characterizations**:
   - `PaperLib/Topology/ContinuousMap/FeeblyContinuous.lean`: `Topology.FeeblyContinuous` (a map `f : X → Y` between topological spaces is feebly continuous if `interior (f ⁻¹' U)` is nonempty for every nonempty open set `U ⊆ Y`), `Topology.feeblyContinuous_iff_dense_image` (generalizing Gentry and Hoyle's characterization), `Function.Surjective.feeblyContinuous_of_continuous`, homeomorphism invariance, and `Topology.not_feeblyContinuous_of_dense_not_dense_image`.
   - `PaperLib/Topology/DomainTopology/DirectedSpace.lean`: canonical `TopologicalSpace.SeparatelyContinuous` for maps `f : X × Y → Z` via continuity of all horizontal and vertical sections.

2. **Cross sets, finite intersections, and continuous extension** (`Papers/arxiv_2107_03790/CrossExtension.lean`):
   - `crossSet`, `verticalSection`, `horizontalSection`: rational crosses `({x} × ℚ) ∪ (ℚ × {y})` and product-set sections.
   - `crossSet_inter_iUnion_eq` and `crossSet_inter_iUnion_finite`: finiteness of the intersection of the `n`-th cross with the union of preceding crosses when coordinates are pairwise distinct.
   - `exists_continuous_crossExtension` and `exists_continuous_crossExtension_Ico` (Lemma 1, ``): continuous extension on `({x_n} × ℚ) ∪ (ℚ × {y_n})` taking value `1` at `(x_n, y_n)`, interpolating prescribed values at `(x_n, y_i)` and `(x_i, y_n)` for `i < n`, and having dense image on `{x_n} × ℚ`.
   - `lemma1_literal_false_n1` and `lemma1_literal_false_n2`: counterexamples showing why pairwise distinctness of coordinates (rather than merely pairwise distinctness of points in `ℚ × ℚ`) is required in Lemma 1 (see `## Formalization Notes`).

3. **Inductive gluing and the main counterexample** (`Papers/arxiv_2107_03790/MainConstruction.lean`):
   - `bijective_of_section_singletons` and `section_singletons_of_bijective`: equivalence between the paper's section-singleton / full-projection conditions on `A = {(x_n, y_n) | n ∈ ℕ}` and bijectivity of `x, y : ℕ → ℚ`.
   - `exists_separatelyContinuous_of_bijective`, `exists_separatelyContinuous_of_singleton_sections`, and `exists_separatelyContinuous_singleton_section_image` (Theorem 2, ``): recursive construction and gluing of cross extensions into a separately continuous map `f : ℚ × ℚ → [0, 1]` constant on `A` with dense image in `[0, 1]`.
   - `exists_dense_bijective_cross_seq`: back-and-forth construction of a dense subset `A = {(x_n, y_n) | n ∈ ℕ} ⊆ ℚ × ℚ` with bijective coordinate sequences whose crosses cover `ℚ × ℚ`.
   - `exists_separatelyContinuous_dense_witness`, `exists_separatelyContinuous_not_feeblyContinuous`, and `exists_separatelyContinuous_rangeFactorization_not_feeblyContinuous` (Corollary 3): existence of a separately continuous function `f : ℚ × ℚ → [0, 1]` and a dense subset `D ⊆ ℚ × ℚ` whose image `f '' D` is a singleton (not dense in `f '' univ` or `[0, 1]`), proving that `f` (and its surjective corestriction `Set.rangeFactorization f`) is not feebly continuous.

## Module Map

- `Papers/arxiv_2107_03790.lean` — root umbrella exporting all paper declarations.
- `Papers/arxiv_2107_03790/CrossExtension.lean` — cross sets, sections, finite intersection property, Lemma 1 (``), and counterexamples to the unamended distinct-points hypothesis.
- `Papers/arxiv_2107_03790/MainConstruction.lean` — inductive gluing (Theorem 2, ``), dense cross-section sequence construction, and main counterexample (Corollary 3).
- `## Formalization Notes` — statement discrepancy note and counterexample documentation for Lemma 1.

## Scope & Assumptions

Every theorem in `Papers.arxiv_2107_03790` is proved unconditionally in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry` or custom axioms. Background results mentioned only in the paper's introduction (such as Martin's theorem for Baire spaces) are outside the numbered results formalized here.
