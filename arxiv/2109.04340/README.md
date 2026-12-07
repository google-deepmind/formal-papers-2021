# Online Search for a Hyperplane in High-Dimensional Euclidean Space (`arXiv:2109.04340`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This package formalizes Antonios Antoniadis, Ruben Hoeksma, Sándor Kisfaludi-Bak, and Kevin Schewior, *"Online Search for a Hyperplane in High-Dimensional Euclidean Space"* (`arXiv:2109.04340`) in Lean 4 (`v4.36.0`). All definitions, intermediate lemmas, theorems, and sharpness counterexamples live inside `namespace Papers.arxiv_2109_04340` and are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Two boundary/regularity hypotheses omitted in the source text—closedness of `convexHull ℝ V` in the converse of Lemma 3 (`lem:aux`) and `d ≥ 2` in Lemma 6 (`lem:hamiltonian`) and Theorem 2 (`thm:upper`)—are documented in `## Formalization Notes` together with compiling counterexamples.

## Source & Attribution

- **Title**: *Online Search for a Hyperplane in High-Dimensional Euclidean Space*
- **Author(s)**: Antonios Antoniadis, Ruben Hoeksma, Sándor Kisfaludi-Bak, Kevin Schewior
- **Copyright**: Copyright © 2021 Antonios Antoniadis, Ruben Hoeksma, Sándor Kisfaludi-Bak, Kevin Schewior (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.04340 (`arXiv:2109.04340v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalized Results

Every theorem, proposition, and lemma in `main.tex` is formalized in `namespace Papers.arxiv_2109_04340`:

| Source claim (`main.tex`) | Lean declaration(s) | Summary |
| :--- | :--- | :--- |
| Section 1 observation (L94) | `no_constant_competitive_ratio_codim_ge_two` | If `𝒯` contains all nonempty affine subspaces of dimension `d' ≤ d - 2`, no `c`-competitive strategy exists for any `c : ℝ`. |
| Proposition 1 (`prop:equivalence`, L101–109) | `prop_equivalence`, `prop_equivalence_forall`, `exists_competitive_strategy_of_inspecting_closed_curve`, `exists_inspecting_curve_of_competitive_strategy`, `exists_inspecting_closed_curve_of_competitive_strategy` | Equivalence between length-`O(f(d))` closed sphere-inspecting curves and `O(f(d))`-competitive hyperplane search strategies (`12 * ℓ` with `α = 3 * ℓ`, and `2 * c + ε`). |
| Theorem 1 (`thm:lower`, L132–134) | `thm_lower`, `thm_lower_unit_interval` | Every continuous curve in `ℝ^d` inspecting `S^{d-1}` has arc length (`eVariationOn`) at least `2 * d`. |
| Theorem 2 (`thm:upper`, L136–138) | `thm_upper`, `thm_upper_counterexample_dim_one` | For every `d ≥ 2`, existence of a closed continuous curve inspecting `S^{d-1}` of exact arc length `(2 * d)^(3/2)`; at `d = 1`, every closed inspecting curve has length `≥ 4 > 2^(3/2)`. |
| Lemma 3 (`lem:aux`, L145–151) | `lem_aux`, `lem_aux_mp`, `lem_aux_mpr_closure`, `lem_aux_of_isCompact`, `lem_aux_of_finite`, `lem_aux_counterexample` | For `V ⊆ ℝ^d` with closed convex hull `P = convexHull ℝ V` (e.g., compact or finite `V`), `S^{d-1} ⊆ P ↔ InspectsSphere V`; bounded counterexample for all `d ≥ 2` without closedness. |
| Lemma 4 (`lem:hemicover`, L199–201) | `lem_hemicover`, `coveredByOpenHemispheres_add_one`, `add_one_le_of_coveredByOpenHemispheres` | For `d ≥ 1`, the minimum number of open hemispheres covering `S^{d-1}` is `d + 1`. |
| Lemma 5 (`lem:visibility`, L217–220) | `lem_visibility` | Every point `p ∈ S^{d-1}` is seen by some vertex (extreme point) of the scaled cross-polytope `C̄^d`. |
| Lemma 6 (`lem:hamiltonian`, L227–230) | `lem_hamiltonian`, `lem_hamiltonian_not_dim_one`, `polytopeGraph_scaledCrossPolytope_adj_iff` | For `d ≥ 2`, the `1`-skeleton `G(C̄^d)` is the cocktail party graph and is Hamiltonian; fails at `d = 1`. |
| Abstract / Conclusion bounds | `hyperplaneSearch_lower_bound`, `hyperplaneSearch_upper_bound`, `witness_dim_three` | Every `c`-competitive hyperplane search strategy in `ℝ^d` (`d ≥ 1`) satisfies `2 * d ≤ c`, and for `d ≥ 2` there exists a `(12 * (2 * d)^(3/2))`-competitive strategy. |

## Module Overview

- `Papers/arxiv_2109_04340/Defs.lean`: Euclidean visibility (`PointSees`, `SetSees`, `InspectsSphere`), unit-normal hyperplanes (`IsHyperplane`, `hyperplaneSet`) and equivalence with codimension-`1` affine subspaces, online search strategies and `c`-competitiveness (`Visits`, `hittingTime`, `IsCompetitiveFor`, `IsHyperplaneCompetitive`), open hemispheres (`openHemisphere`, `CoveredByOpenHemispheres`), cross-polytopes (`crossPolytope`, `scaledCrossPolytope`), and the geometric polytope `1`-skeleton (`polytopeGraph`, built on Mathlib `Set.extremePoints` and `Cslib.Polyhedra.IsPolytopeFace`).
- `Papers/arxiv_2109_04340/Auxiliary.lean`: Section 2 (`lem:aux`) visibility-hull equivalence, closure converse, compact/finite corollaries (reusing `TauCeti.Analysis.Convex.Caratheodory`'s `IsCompact.convexHull`), and the bounded counterexample for non-closed convex hulls.
- `Papers/arxiv_2109_04340/Equivalence.lean`: Section 1 (`prop:equivalence`) arc-length (`eVariationOn`) calculus, doubling-phase strategy construction, hitting-time supremum truncation, and asymptotic/uniform equivalences.
- `Papers/arxiv_2109_04340/LowerBound.lean`: Section 3 (`lem:hemicover`, `thm:lower`) cone-apex visibility equivalence for balls of radius `r < 1`, inductive open-hemisphere lower bound, simplex upper bound via Lemma 3, continuity of cumulative arc length, the `2 * d` lower bound, and the Section 1 codimension-`≥ 2` impossibility theorem (`no_constant_competitive_ratio_codim_ge_two`).
- `Papers/arxiv_2109_04340/UpperBound.lean`: Section 4 (`lem:visibility`, `lem:hamiltonian`, `thm:upper`) extreme-point and `1`-skeleton characterization of `C̄^d`, Hamiltonian cycle via `SimpleGraph.cycleGraph`, piecewise-linear closed tour of exact length `(2 * d)^(3/2)`, `d = 1` sharpness counterexamples, combined competitive-ratio bounds, and a `d = 3` joint non-vacuity witness.
- `Papers/arxiv_2109_04340.lean`: top-level module re-exporting all five submodules.

## Formalization Notes

1. **Closedness hypothesis in Lemma 3 (`lem:aux`, `main.tex:145-151`, `arXiv:2109.04340`).**
   The source states Lemma 3 for the convex hull `P` of an arbitrary point set `V ⊆ ℝ^d`. The forward implication `S^{d-1} ⊆ convexHull ℝ V → InspectsSphere V` (`Papers.arxiv_2109_04340.lem_aux_mp`) holds unconditionally for every `V`, and the converse holds up to closure (`S^{d-1} ⊆ closure (convexHull ℝ V)`, `Papers.arxiv_2109_04340.lem_aux_mpr_closure`). However, the source proof of `(ii) → (i)` (`main.tex:156`) invokes strict hyperplane separation of a point `p⋆ ∉ P` from `P`, which requires `P` to be closed. Without closedness, the literal converse fails in every dimension `d ≥ 2`: `Papers.arxiv_2109_04340.lem_aux_counterexample` proves that the bounded set `V = (S^{d-1} \ {e₀}) ∪ {e₀ + e₁}` sees every point of `S^{d-1}` while `e₀ ∉ convexHull ℝ V`. The sharp equivalence is formalized as `Papers.arxiv_2109_04340.lem_aux` under `IsClosed (convexHull ℝ V)`, with corollaries `Papers.arxiv_2109_04340.lem_aux_of_isCompact` and `Papers.arxiv_2109_04340.lem_aux_of_finite` covering all applications in the paper (a simplex in Lemma 4 and the vertices of `C̄^d` in Lemma 5).

2. **Dimension condition `d ≥ 2` in Lemma 6 (`lem:hamiltonian`, `main.tex:227-230`) and Theorem 2 (`thm:upper`, `main.tex:136-138`, `arXiv:2109.04340`).**
   Both statements omit an explicit lower bound on `d`, although the induction in the proof of Lemma 6 (`main.tex:232`) begins at `d = 2`. At `d = 1`, the scaled cross-polytope `C̄¹ = [-1, 1]` has only `2` vertices, so its `1`-skeleton graph `G(C̄¹)` admits no simple Hamiltonian cycle (`Papers.arxiv_2109_04340.lem_hamiltonian_not_dim_one`). Moreover, any closed curve in `ℝ¹` inspecting `S⁰ = {-1, 1}` must visit points `≥ 1` and `≤ -1` and return to its starting point, forcing arc length at least `4 > 2√2 = (2 · 1)^(3/2)` (`Papers.arxiv_2109_04340.four_le_length_of_closed_inspectsSphere_dim_one` and `Papers.arxiv_2109_04340.thm_upper_counterexample_dim_one`). Accordingly, `Papers.arxiv_2109_04340.lem_hamiltonian` and `Papers.arxiv_2109_04340.thm_upper` are formalized for all `d ≥ 2`.
