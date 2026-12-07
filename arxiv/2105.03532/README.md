# Convex Envelopes for Ray-Concave Functions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:

> Javiera Barrera, Eduardo Moreno, and Gonzalo Muñoz, *Convex envelopes for ray-concave functions*, `arXiv:2105.03532v1` (Optimization Letters 16:2221–2240, 2022).

## Formalization Notes

### Formalization notes (`arXiv:2105.03532v1`)

Statement discrepancies and formalization notes observed while formalizing *Convex envelopes for ray-concave functions* (`ConvexEnvelopesReliability_arxiv.tex`, `arXiv:2105.03532v1`, compiled lines `1–1080` strictly before `\end{document}`). All counterexamples below are verified in [Errata.lean](Papers/arxiv_2105_03532/Errata.lean) on canonical Mathlib carriers satisfying every standing assumption of the manuscript.

### 1. Dimension-One Restriction for Theorem 1 and Extension of Lemma 3

- **Source location**: `ConvexEnvelopesReliability_arxiv.tex` (`arXiv:2105.03532v1`), line 156 (standing assumption), Theorem 1 (lines 187–195; proof invocation at line 787), and Lemma 3 (lines 655–662, proof lines 664–749).
- **Note**: In the proof of Lemma 3, around a point $v \in B_s \cap B_t$ with $v \neq 0$, the manuscript establishes midpoint convexity across adjacent regions. In dimension $n = 1$, when $0 \in \mathrm{int}(P)$, the origin $0$ separates the two full-dimensional regions $B_{0,+}$ and $B_{0,-}$ without satisfying $v \neq 0$, and there are no orthogonal directions to bypass $0$ by continuity. Lemma 3 itself as stated on line 656 restricts to $P \subset \mathbb{R}^n_+$ (where $0 \notin \mathrm{int}(P)$ holds automatically and `convexOn_raySecant_of_subset_nonneg` proves the statement unconditionally in every dimension), whereas Theorem 1 omits $P \subseteq \mathbb{R}^n_+$ and invokes regionwise-to-global convexity at line 787 for arbitrary polytopes $P \subset \mathbb{R}^n$ without excluding $n = 1$ with $0 \in \mathrm{int}(P)$. Consequently, in $n = 1$ with $0 \in \mathrm{int}(P)$, $g$ can be convex on each region and positively homogeneous without being globally convex on $P$.
- **Lean counterexample**: `Papers.arxiv_2105_03532.theorem_main_dim_one_counterexample` in [Errata.lean](Papers/arxiv_2105_03532/Errata.lean), taking $P = [-1, 1] \subseteq \mathbb{R}^1$ and $f(x) = -x^2$. Every stated hypothesis of Theorem 1, the standing nonempty-interior assumption, and regionwise convexity of `raySecant P f` on every `B ∈ fullDimRegions P` hold, yet `raySecant P f x = -|x|` is not convex on $P$, differs from `Convex.convexEnvelopeOf P f 0 = -1` at $0$, and is not the convex envelope of $f$ on $P$.
- **Formalized statement**: `convexOn_raySecant_of_forall_convexOn_regions` and `isConvexEnvelopeOn_raySecant` in [EnvelopeTheory.lean](Papers/arxiv_2105_03532/EnvelopeTheory.lean) incorporate the sharp condition `Module.finrank ℝ E ≠ 1 ∨ (0 : E) ∉ interior P`, and `convexOn_raySecant_of_subset_nonneg` records the unconditional Lemma 3 conclusion when $P \subseteq \mathbb{R}^n_+$.

### 2. Denominator Sign Discrepancy in the Locatelli Example

- **Source location**: `ConvexEnvelopesReliability_arxiv.tex` (`arXiv:2105.03532v1`), Section 4, Example 3, line 908 (lines 882–912).
- **Note**: After shifting $(x, y) \mapsto (x - 1, y)$ in the formula for $\hat{f}_{\mathrm{vex}}$ on line 901, the denominator $2(x + y)$ becomes $2((x - 1) + y) = 2(x + y - 1)$, whereas line 908 prints $2(x + y + 1)$ in the first branch ($y \geq 2(x - 1)$). The printed formula does not agree with the convex envelope of $f(x, y) = y / x$ on $P$: at $(2, 2) \in P$ it evaluates to $3 / 5$, while $f_{\mathrm{vex}}(2, 2) = 1$, and at $(1, 1) \in P$ it evaluates to $1 / 3$ rather than $1$.
- **Lean counterexample**: `Papers.arxiv_2105_03532.example_locatelli_printed_formula_counterexample` in [Errata.lean](Papers/arxiv_2105_03532/Errata.lean).
- **Formalized statement**: `Papers.arxiv_2105_03532.locatelliRepairedFormula`, `Papers.arxiv_2105_03532.locatelliRepairedFormula_eq_le`, and `Papers.arxiv_2105_03532.example_locatelli_convexEnvelope` in [BoxExamples.lean](Papers/arxiv_2105_03532/BoxExamples.lean), using denominator `2 * (x + y - 1)` (and strict inequality `2 * (x - 1) < y` to avoid `0 / 0` at `(1, 0)` while agreeing identically with the `≤`-guarded expression on `locatelliPolytope`).

### 3. Nondifferentiability at the Origin in the Reliability Example

- **Source location**: `ConvexEnvelopesReliability_arxiv.tex` (`arXiv:2105.03532v1`), Section 1, Example 1 (lines 100–102) and Section 4, Example 4 (Eq. (18), lines 953–998).
- **Note**: Section 4 applies Theorem 1 to $\hat{f}(x, y) = -\frac{xy}{x + y - xy}$ on $[0, u_x] \times [0, u_y] \subseteq [0, 1]^2$, although $\hat{f}$ is not differentiable at $(0, 0)$ (either globally or within $[0, 1]^2$): its directional derivative along $(t, 0)$ is $0$, whereas along $(t, t)$ it equals $-1 / 2$.
- **Lean counterexample**: `Papers.arxiv_2105_03532.example_prob_not_differentiable_at_zero` in [Errata.lean](Papers/arxiv_2105_03532/Errata.lean).
- **Formalized statement**: [RegionCalculus.lean](Papers/arxiv_2105_03532/RegionCalculus.lean) and [EnvelopeTheory.lean](Papers/arxiv_2105_03532/EnvelopeTheory.lean) relax global $C^1$ regularity on $P$ to `ContinuousOn f P` and `ContDiffOn ℝ 1 f (P \ {0})` in Lemma 2, Lemma 3, and `isConvexEnvelopeOn_raySecant`. Using this sharper version of Theorem 1, `example_prob_concaveEnvelope`, `example_prob_concaveEnvelope_triUpper`, and `example_prob_concaveEnvelope_triLower` in [Examples.lean](Papers/arxiv_2105_03532/Examples.lean) verify the printed closed-form concave envelopes.

### 4. Boundary Singularity at `x = 0` in the Section 4 Rational Example

- **Source location**: `ConvexEnvelopesReliability_arxiv.tex` (`arXiv:2105.03532v1`), Section 4, Example 5, lines 1000–1013.
- **Note**: For the printed rational function
  $$f(x, y) = -\frac{y \left(x^3 y^2 + 2 x^4 y - 3 x^3 y - x^2 y + x^5 - 3 x^4 + 2 x^3 - 2 x y^2 - y^3\right)}{x (x + y)^2}$$
  over $P = \{(x, y) \in \mathbb{R}^2_+ : 1 \leq x + y \leq 2\}$, line 1005 states that $\lim_{\varepsilon \to 0} f(\varepsilon, y)$ is linear. Because $f(x, y) = y^2 / x + x^2 y (x + y - 1)(2 - x - y) / (x + y)^2$, for every $y \in [1, 2]$ the limit satisfies $\lim_{\varepsilon \to 0^+} f(\varepsilon, y) = +\infty$. Moreover, $g(x, y) = y^2 / x$ cannot serve as a real-valued convex envelope on the closed polytope $P$: no real-valued extension $d(y)$ to the facet $x = 0$ makes $g$ convex on $P$, and for any boundary assignment $c(y)$ at $x = 0$, $y^2 / x$ fails `Convex.IsConvexEnvelopeOn` on $P$.
- **Lean counterexample**: `Papers.arxiv_2105_03532.not_convexOn_ratEnvelope_extension` and `Papers.arxiv_2105_03532.example_rational_boundary_singularity_and_counterexample` in [Errata.lean](Papers/arxiv_2105_03532/Errata.lean).
- **Formalized statement**: `Papers.arxiv_2105_03532.example_rational_isRayConcaveOn` and `Papers.arxiv_2105_03532.example_rational_convexEnvelope` in [Examples.lean](Papers/arxiv_2105_03532/Examples.lean) restrict to the open-boundary locus `ratPolytopePos = {p ∈ ratPolytope | 0 < p.1}`, on which $f$ is smooth, ray-concave, and has convex envelope $(x, y) \mapsto y^2 / x$.

## Source & Attribution

- **Title**: *Convex envelopes for ray-concave functions*
- **Author(s)**: Javiera Barrera, Eduardo Moreno, Gonzalo Muñoz
- **Copyright**: Copyright © 2021 Javiera Barrera, Eduardo Moreno, Gonzalo Muñoz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.03532 (`arXiv:2105.03532v1`); DOI: https://doi.org/10.1007/s11590-022-01852-2; Optimization Letters 16:2221-2240 (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and accompanying documentation (including [Formalization Notes](#formalization-notes)) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Context

- **Compiled source scope**: Covers all formalizable definitions, lemmas, theorems, corollary, and worked examples in `ConvexEnvelopesReliability_arxiv.tex` strictly before `\end{document}` (lines `1–1080`; draft comments and material after `\end{document}` are excluded). All paper-local declarations live in `namespace Papers.arxiv_2105_03532` on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`Convex.IsPolytope`, `Convex.IsFacet`, `Convex.IsConvexEnvelopeOn`, `Convex.convexEnvelopeOf`, `Convex.IsConcaveMajorantOn`, `Convex.IsConcaveEnvelopeOn`).
- **Sharp formulations and formalization notes**: Four statement discrepancies in `arXiv:2105.03532v1` are documented in [Formalization Notes](#formalization-notes) with explicit counterexamples in [Errata.lean](Papers/arxiv_2105_03532/Errata.lean) and sharp amended statements in [RegionCalculus.lean](Papers/arxiv_2105_03532/RegionCalculus.lean), [EnvelopeTheory.lean](Papers/arxiv_2105_03532/EnvelopeTheory.lean), [BoxExamples.lean](Papers/arxiv_2105_03532/BoxExamples.lean), and [Examples.lean](Papers/arxiv_2105_03532/Examples.lean):
  1. Theorem 1 (omitting `P ⊆ ℝ^n_+`) omits an exclusion of dimension `n = 1` with `0 ∈ int(P)` (`theorem_main_dim_one_counterexample`), and extending Lemma 3 beyond `P ⊆ ℝ^n_+` (line 787) requires the same exclusion; our statements incorporate the sharp condition `Module.finrank ℝ E ≠ 1 ∨ (0 : E) ∉ interior P` (which holds automatically when `P ⊆ ℝ^n_+`, recorded unconditionally in `convexOn_raySecant_of_subset_nonneg`).
  2. Section 4 Example 3 (Locatelli) prints denominator `2(x + y + 1)` instead of `2(x + y - 1)` on line 908 (`example_locatelli_printed_formula_counterexample`), repaired in `example_locatelli_convexEnvelope`.
  3. The 2D reliability function in Example 1 / Example 4 is not differentiable at `(0, 0)` (`example_prob_not_differentiable_at_zero`); Lemmas 2–3 and Theorem 1 are proved under `ContinuousOn f P` and `ContDiffOn ℝ 1 f (P \ {0})`, yielding `example_prob_concaveEnvelope`.
  4. Section 4 Example 5 (rational function) diverges as `ε → 0⁺` for `y ∈ [1, 2]` and admits no convex extension of `y² / x` to `x = 0` (`example_rational_boundary_singularity_and_counterexample`), repaired on `ratPolytopePos = {p ∈ ratPolytope | 0 < p.1}` in `example_rational_convexEnvelope`.
- **Generalizations and boundary clarifications**: [Regions.lean](Papers/arxiv_2105_03532/Regions.lean) sharpens the Section 3 remark (line 225) on swapped regions to `interior_regionPair_swap_eq_empty` (`interior (regionPair P F₂ F₁) = ∅ ∧ regionPair P F₂ F₁ ⊆ F₁ ∩ F₂` when `regionPair P F₁ F₂ ∈ fullDimRegions P`); [RegionCalculus.lean](Papers/arxiv_2105_03532/RegionCalculus.lean) drops the unnecessary `B ⊆ ℝ^n_+` hypothesis from Lemma 2; [BoxExamples.lean](Papers/arxiv_2105_03532/BoxExamples.lean) includes an unconditional non-degenerate `0 ∉ P` witness (`theorem_main_zero_notMem_witness`) jointly exercising the `0 ∉ P` branch of Theorem 1, Lemmas 1–3, Lemma 5, and Corollary 1; and [Examples.lean](Papers/arxiv_2105_03532/Examples.lean) applies Corollary 1 to 3D Cobb–Douglas on positive boxes (`example_cobbDouglas3_concaveOn_posBox`) and extends to `0 ≤ l i` (`example_cobbDouglas3_concaveOn_box`) by continuity.

## Module Map

| Module | Contents |
|:--- |:--- |
| [Defs.lean](Papers/arxiv_2105_03532/Defs.lean) | Pointwise `concaveEnvelopeOf` (paired with canonical `Convex.IsConcaveMajorantOn` / `Convex.IsConcaveEnvelopeOn`), `IsRayConcaveOn`, `IsPositivelyHomogeneousOn`, ray scalars/endpoints/secants, conical regions, normalized facet hyperplanes, compact ray attainment |
| [Regions.lean](Papers/arxiv_2105_03532/Regions.lean) | Uniqueness and existence of normalized facet hyperplane vectors, inverse-inner-product secant formulas, polyhedrality and finite closed cover of `fullDimRegions`, continuity of ray maps and `raySecant` |
| [RegionCalculus.lean](Papers/arxiv_2105_03532/RegionCalculus.lean) | Lemma 1 (convexity on each region), Lemma 2 (interior differentiability and gradient formula), local midpoint convexity across adjacent regions |
| [EnvelopeTheory.lean](Papers/arxiv_2105_03532/EnvelopeTheory.lean) | Lemma 3 (global convexity), Theorem 1 (main convex envelope theorem), Remark 1 (shift invariance), Lemmas 4–5 (homogeneity criteria), Corollary 1 (positively homogeneous convexity/concavity) |
| [BoxExamples.lean](Papers/arxiv_2105_03532/BoxExamples.lean) | Shared polytope/facet helpers, unconditional `0 ∉ P` non-vacuity witness (`theorem_main_zero_notMem_witness`), Example 1 (ray-concavity of reliability reduction), Example 2 (McCormick envelope of `-xy`), Example 3 (repaired Locatelli envelope) |
| [Examples.lean](Papers/arxiv_2105_03532/Examples.lean) | Example 4 (reliability concave envelope on boxes and triangles), Example 5 (repaired rational example on `x > 0`), Example 6 (3D Cobb–Douglas concavity) |
| [Errata.lean](Papers/arxiv_2105_03532/Errata.lean) | Explicit counterexamples for the four compiled-source statement discrepancies |

## Source-to-Lean Correspondence

All paper-local declarations below reside in `namespace Papers.arxiv_2105_03532`.

| Source item (`ConvexEnvelopesReliability_arxiv.tex`) | Lean declaration(s) |
|:--- |:--- |
| Section 1, Definition 1 (lines 73–79) | `Convex.convexEnvelopeOf`, `Convex.IsConcaveMajorantOn`, `Convex.IsConcaveEnvelopeOn`, `concaveEnvelopeOf`, `eqOn_concaveEnvelopeOf_of_isConcaveEnvelopeOn` |
| Section 1, Definition 2 (lines 84–86) | `raySet`, `IsRayConcaveOn` |
| Section 1, Example 1 (lines 100–102) | `probRelNeg`, `probBox`, `example_prob_isRayConcaveOn`, `example_prob_not_differentiable_at_zero` |
| Section 3, Definition 3 & continuity remark (lines 164–175) | `rayEntryScalar`, `rayExitScalar`, `rayEntry`, `rayExit`, `isRayConcaveOn_iff_concaveOn_segment`, `continuousOn_rayEntry`, `continuousOn_rayExit` |
| Section 3, Theorem 1 (lines 187–195) | `rayWeight`, `raySecant`, `isConvexEnvelopeOn_raySecant`, `isConvexEnvelopeOn_raySecant_of_contDiffOn`, `eqOn_convexEnvelopeOf_raySecant`, `theorem_main_zero_notMem_witness`, `theorem_main_dim_one_counterexample` |
| Section 3, Remark 1 (lines 196–198) | `isPositivelyHomogeneousOn_raySecant_iff_map_zero`, `isConvexEnvelopeOn_sub_const_iff` |
| Section 3, Definition 4 & subdivision (lines 207–249) | `rayCone`, `regionPair`, `regionOrigin`, `fullDimRegions`, `regionPair_eq_rayCone_inter`, `isPolytope_of_mem_fullDimRegions`, `finite_fullDimRegions`, `biUnion_fullDimRegions_eq`, `interior_regionPair_swap_eq_empty` |
| Section 3, Remark 2 (lines 250–263) | `IsOutHyperplaneVec`, `IsInHyperplaneVec`, `raySecant_eq_of_mem_regionOrigin`, `raySecant_eq_of_mem_regionPair`, `rayWeight_div_add_one_sub_div_eq_one` |
| Section 3.1, Lemma 1 (lines 406–513) | `convexOn_raySecant_of_mem_fullDimRegions` |
| Section 3.1, Lemma 2 (lines 517–645) | `hasGradientAt_raySecant_of_mem_interior_regionOrigin`, `hasGradientAt_raySecant_of_mem_interior_regionPair`, `hasGradientAt_raySecant_of_mem_interior_fullDimRegions` |
| Section 3.2, Lemma 3 (lines 655–782) | `local_midpoint_raySecant_of_regions`, `convexOn_raySecant_of_forall_convexOn_regions`, `convexOn_raySecant_of_subset_nonneg` |
| Section 3.3, Lemma 4 & shift remark (lines 802–815) | `isPositivelyHomogeneousOn_raySecant_iff_map_zero`, `raySecant_eq_inner_mul_rayExit_of_map_zero`, `convexEnvelopeOf_eq_add_const_of_sub` |
| Section 3.3, Lemma 5 (lines 817–836) | `isPositivelyHomogeneousOn_raySecant_iff_of_zero_notMem`, `isPositivelyHomogeneousOn_raySecant_iff_hyperplane_of_zero_notMem` |
| Section 3.3, Corollary 1 (lines 839–846) | `convexOn_of_isPositivelyHomogeneousOn`, `concaveOn_of_isPositivelyHomogeneousOn` |
| Section 4, Example 2 (McCormick, lines 854–880) | `box2`, `mccormickNegMul`, `example_mccormick_convexEnvelope` |
| Section 4, Example 3 (Locatelli, lines 882–912) | `locatelliPolytope`, `locatelliFn`, `locatelliPrintedFormula`, `example_locatelli_printed_formula_counterexample`, `locatelliRepairedFormula`, `example_locatelli_convexEnvelope` |
| Section 4, Example 4 (Reliability, Eq. (18), lines 953–998) | `probRel`, `probRelConcaveEnvelope`, `probTriUpper`, `probTriLower`, `example_prob_concaveEnvelope`, `example_prob_concaveEnvelope_triUpper`, `example_prob_concaveEnvelope_triLower` |
| Section 4, Example 5 (Rational, lines 1000–1013) | `ratPolytope`, `ratFn`, `not_convexOn_ratEnvelope_extension`, `example_rational_boundary_singularity_and_counterexample`, `ratPolytopePos`, `example_rational_isRayConcaveOn`, `example_rational_convexEnvelope` |
| Section 4, Example 6 (Cobb–Douglas, lines 1026–1033) | `cobbDouglas3`, `box3`, `example_cobbDouglas3_concaveOn_posBox`, `example_cobbDouglas3_concaveOn_box` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2105_03532
```
