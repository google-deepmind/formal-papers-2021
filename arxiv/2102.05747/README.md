# A Better Lower Bound for Lower-Left Anchored Rectangle Packing (`arXiv:2102.05747`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of every definition, lemma, and theorem in Ruben Hoeksma and Matthew Maat,
*"A better lower bound for Lower-Left Anchored Rectangle Packing"* (`arXiv:2102.05747`), proved
unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *A better lower bound for Lower-Left Anchored Rectangle Packing*
- **Author(s)**: Ruben Hoeksma, Matthew Maat
- **Copyright**: Copyright © 2021 Ruben Hoeksma, Matthew Maat (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2102.05747 (`arXiv:2102.05747v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

All declarations live in `namespace Papers.arxiv_2102_05747` and are re-exported by the root
entry module `Papers/arxiv_2102_05747.lean`.

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2102_05747.Defs` | Unit square `U`, finite point sets containing `(0, 0)`, anchored rectangles, LLARPs, Bob's Problem (`optArea`, `IsOptimalLLARP`), compatible/sum orderings, and `GreedyPacking`. |
| `Papers.arxiv_2102_05747.Staircase` | Axis-aligned staircase polygons, Lebesgue measure identity, and the Dumitrescu–Tóth logarithmic area bound. |
| `Papers.arxiv_2102_05747.TilePacking` | The `TilePacking` tiling of `[0, 1)²`, Lemma 2.1, `β`-tiles, Lemma 3.1, triangles `Δ_i`/`Γ_i`, and Lemma 3.4. |
| `Papers.arxiv_2102_05747.SupportShapes` | Right/upper tips, main bodies, support parallelograms `A_i`/`B_i`, bounding hexagon, Lemma 3.2, and Lemma 3.3. |
| `Papers.arxiv_2102_05747.Charging` | Auxiliary triangles `C_i`, directed charging forest `G`, Lemma 3.5, and the global `A_i` area bound. |
| `Papers.arxiv_2102_05747.Symmetry` | Reflection `(x, y) ↦ (y, x)`, symmetric global `B_i` area bound, and Equation (1) (`areaBoundF`). |
| `Papers.arxiv_2102_05747.LowerBound` | Single-`β`, discrete multi-`β` (Appendix A), continuous integral bound (Equation (2)), certified rational arithmetic, and Theorem 3.6 (`≥ 0.1039`). |
| `Papers.arxiv_2102_05747.ApproxFamily` | Scoring-function properties, `worstCaseApproxRatio`, and exact analysis of the recursive `(4n + 1)`-point family `S_{n,ε}`. |
| `Papers.arxiv_2102_05747.Approximation` | Theorem 4.1 (`≤ 3/4` worst-case approximation ratio) and non-degenerate joint non-vacuity witnesses. |

## Correspondence with Source Paper (`main.tex`)

| Source Item (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2102_05747.*`) | Summary |
| :--- | :--- | :--- |
| Definition: Bob's Problem (`L210-213`) | `PointSet`, `AnchoredRect`, `LLARP`, `optArea`, `IsOptimalLLARP` | Maximum-area LLARP of a finite point set `S ⊂ [0, 1]²` containing `(0, 0)`. |
| `GreedyPacking` & ordering `≻_g` (`L215-247`) | `IsPointOrder`, `IsCompatibleOrder`, `IsSumOrder`, `IsGreedyPacking`, `exists_greedyPacking` | Greedy maximum-area rectangle placement along `g`-descending and `(x + y)`-descending orders. |
| Lemma 2.1 (``, `L249-253`) | `IsTilePacking`, `exists_tilePacking`, `lemma_tilepacking`, `greedyPacking_totalArea_ge_tilePacking` | At each point `p ∈ S`, `GreedyPacking` places a rectangle of area at least the `TilePacking` rectangle at `p`. |
| Lemma 3.1 (``, `L358-363`) | `IsBetaTile`, `Staircase.area_lt_of_beta`, `lemma_DT3_1` | Every `β`-tile with width `w` and height `h` has area `< (β / e^(β - 1)) · w · h`. |
| Lemma 3.2 (``, `L375-378`) | `tileMainBody`, `tileMainWidth`, `tileMainHeight`, `tileParallelogramA`, `tileParallelogramB`, `lemma_lb1_lt`, `lemma_lb1` | Area of a `β`-tile `t_i` bounded in terms of `area(A_i)` and `area(B_i)` (with both strict and non-strict forms). |
| Lemma 3.3 (``, `L437-440`) | `boundingHexagon`, `levelOneBetaTiles`, `lemma_lb2` | Total area of level-1 parallelograms `A_i` is at most `(2(1 + α)² + λ(2 + α)) / (2(1 + α)²)`. |
| Lemma 3.4 (``, `L503-506`) | `deltaTriangle`, `gammaTriangle`, `lemma_DT3_3_delta`, `lemma_DT3_3_gamma` | Interiors of `Δ_i` and `Γ_i` contain no points of `S`. |
| Lemma 3.5 (``, `L508-513`) | `triangleC`, `ReachesInG`, `paraADescendants`, `lemma_lb3`, `sum_tileParallelogramA_le` | For each level-1 `A_j`, all descendants `A_i` (`i ≠ j`) in the directed graph `G` have total area `≤ area(A_j) / (2(α - λ))`. |
| Equation (1) (``, `L656-670`) | `sum_tileParallelogramB_le`, `areaBoundF`, `betaTileArea_le_F` | Total area of all `β`-tiles is at most `F(β, λ, α)`. |
| Equation (2) & Appendix A (``, `L687-692`, `L878-946`) | `tilePacking_area_ge_single_beta`, `tilePacking_area_ge_discrete_beta`, `expIntegral_le_stieltjes`, `tilePacking_area_ge_integral` | Discrete finite-grid bound and continuous integral lower bound `1 / β₀ - areaBoundCoeff(λ, α) · ∫_{β₀}^∞ 1 / (β e^β) dβ`. |
| Theorem 3.6 (``, `L700-703`) | `theorem_lowerbound`, `greedyPacking_approxRatio_ge` | Every `GreedyPacking` solution under `(x + y)`-order covers area at least `0.1039` (`1039 / 10000`). |
| Theorem 4.1 (``, `L744-748`) | `IsSymmetricOnU`, `IsStrictMonoXOnU`, `IsStrictMonoYOnU`, `worstCaseApproxRatio`, `theorem_approx_func_family`, `theorem_approx_func` | For every symmetric scoring function `g` strictly increasing in both `x` and `y` on `U`, `GreedyPacking` with `≻_g` has worst-case approximation ratio at most `3 / 4`. |
| Joint Non-Vacuity Witnesses | `nonvacuity_theorem_lowerbound`, `nonvacuity_theorem_approx_func` | Concrete 5-point configuration (`S_{1, 1/8}`) and `g(x, y) = x + y` inhabiting all hypotheses of Theorems 3.6 and 4.1. |

## Implementation Notes

- **Certified numerical lower bound**: Rather than relying on floating-point numerical quadrature
  (Appendix B of the preprint), `theorem_lowerbound` establishes `1039 / 10000 ≤ R.totalArea` by
  applying the continuous integral formula (`tilePacking_area_ge_integral`) at the explicit
  rational triple `(β₀, λ, α) = (8.6142, 0.44581, 0.76975)`, upper-bounding
  `∫_{β₀}^∞ 1 / (β e^β) dβ` by a 4-term Stieltjes continued-fraction antiderivative
  (`expIntegral_le_stieltjes`) and lower-bounding `exp(β₀ - (3 + 2α)) = exp(40747 / 80000)^8`
  via a 7-term Taylor partial sum (`Real.sum_le_exp_of_nonneg`) using exact rational arithmetic
  (`norm_num`).
- **Two-dimensional Lebesgue measure**: Areas of anchored rectangles, staircases, support
  parallelograms, and the bounding hexagon are computed via Mathlib's product Lebesgue measure
  (`MeasureTheory.volume` on `ℝ × ℝ`), avoiding ad-hoc area axioms.
