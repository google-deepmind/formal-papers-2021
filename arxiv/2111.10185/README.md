# Formalization of `arXiv:2111.10185`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

**Loxodromes on Twisted Surfaces in Euclidean 3-Space**
*Mustafa Altın* (`arXiv:2111.10185v1`, submitted November 19, 2021)

## Source & Attribution

- **Title**: *Loxodromes on Twisted Surfaces in Euclidean 3-Space*
- **Author(s)**: Mustafa Altın
- **Copyright**: Copyright © 2021 Mustafa Altın (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.10185v1 (`arXiv:2111.10185v1`); arXiv math.DG
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope

This directory formalizes the mathematical definitions, equations, differential equations,
examples, closed-form solutions, and numerical arc-length and endpoint bounds from Sections 1 and 2
of `arXiv:2111.10185v1` (`LOXODROMES_ON_TWISTED_SURFACES_IN_EUCLIDEAN_3-SPACE.tex`).

- **Local statement repairs:** Two local statement discrepancies in the source preprint (a sign
  reversal in Equation `(2.8)` and the branch sign and interval image in Example 3) are formally
  disproved by counterexamples and repaired locally; all downstream theorems are proved for the
  sharp repaired statements. See [Formalization Notes](#formalization-notes).
- **Visualizations:** Figures 1–4 in the source (`lox.eps`, `fig1.eps`, `fig2.eps`, `fig3.eps`)
  are purely illustrative plots; their underlying surfaces, meridians, loxodrome curves, endpoint
  ranges, and arc lengths are formalized analytically and numerically.

---

## Module Architecture

All declarations reside strictly inside `namespace Papers.arxiv_2111_10185`:

| Module | Contents |
| :--- | :--- |
| [Papers/arxiv_2111_10185.lean](Papers/arxiv_2111_10185/) | Top-level umbrella importing all five modules. |
| [TwistedSurface.lean](Papers/arxiv_2111_10185/TwistedSurface.lean) | Euclidean inner product, norm, arc length, unit-speed reparametrization, angle cosine `(1.1)`–`(1.4)`; twisted surface parametrization `(1.5)` via `rotYLine` and `ParametricSurface.rotationZ`; `b = 0` revolution reduction; coordinate tangents `T_x`, `T_y`; first fundamental form `(2.1)` via `ParametricSurface.firstFundForm`; line element `(2.2)`–`(2.3)` and arc-length formulas `(2.4)`. |
| [LoxodromeODE.lean](Papers/arxiv_2111_10185/LoxodromeODE.lean) | `meridianCurve`, `parallelCurve`, `IsMeridianLoxodromeOn`, `IsParallelLoxodromeOn`; meridian loxodrome equations `(2.5)`–`(2.7)` and `(2.8)` with Erratum 1 disproofs (`erratum1_literal12_neg_ne_ex1`, `erratum1_literal12_neg_ne_ex2`) and repairs; parallel loxodrome equations `(2.19)`–`(2.21)` and `(2.22)`. |
| [ExampleNumerics.lean](Papers/arxiv_2111_10185/ExampleNumerics.lean) | Rigorous rational interval enclosures for `TauCeti.Real.legendreEc (2 / √5)` via three AGM steps (`1.17848 < E(2/√5) < 1.17850`), `ex1YMin`, `ex1YMax`, `ex1ArcLenVal`, `Real.arctan π` (`1.2626 < arctan π < 1.2627`), `ex2YMax`, `ex2ArcLenVal`, `ex3XAtPiDiv16`, `ex3XAtTwoPiDiv3`, and `ex3ArcLenVal`. |
| [MeridianExamples.lean](Papers/arxiv_2111_10185/MeridianExamples.lean) | Example 1 (`(2.9)`–`(2.13)`): elliptic-integral solution `ex1Y`, constant-angle meridian loxodrome proof, endpoint image on `(-2π, 2π)`, and exact + bounded arc length `∈ (41.833, 41.836)`. Example 2 (`(2.14)`–`(2.18)`): inverse-tangent solution `ex2Y`, constant-angle meridian loxodrome proof, endpoint image on `(-π, π)`, and exact + bounded arc length `∈ (7.142, 7.143)`. |
| [ParallelExample.lean](Papers/arxiv_2111_10185/ParallelExample.lean) | Example 3 (`(2.23)`–`(2.27)`): logarithmic solution `ex3X`, parallel loxodrome proofs on `(0, π/2)` and `(π/2, π)`, Erratum 2 slope-sign and range disproofs + sharp repairs, and exact + bounded arc length `∈ (3.4278, 3.4280)`. |

---

## Source-to-Lean Correspondence

| Source Equations | Lean Declarations (`Papers.arxiv_2111_10185`) |
| :--- | :--- |
| `(1.1)`–`(1.2)` Euclidean inner product & norm | `inner_eq_sum_three`, `norm_eq_sqrt_inner_self`, `norm_eq_sqrt_sum_sq` |
| `(1.3)` Arc length & unit-speed reparametrization | `arcLength`, `hasDerivAt_arcLength`, `exists_unitSpeed_reparam` |
| `(1.4)` Angle cosine | `cos_angle_eq_inner_div_norm`, `angle_eq_of_cos_eq` |
| `(1.5)` Twisted surface construction | `rotXZ`, `rotYLine`, `twistedSurface`, `twistedSurface_eq_rotations`, `twistedSurface_zero_twist` |
| `(2.1)` First fundamental form coefficients | `twistedG11`, `twistedG12`, `twistedG22`, `firstFundForm_twistedSurface_*`, `det_firstFundForm_twistedSurface` |
| `(2.2)`–`(2.4)` Line element & arc length | `firstFundForm_quadratic`, `twistedSurface_lineElement`, `norm_deriv_curveOnSurface_eq`, `arcLength_twistedSurface_xParam`, `arcLength_twistedSurface_yParam` |
| `(2.5)`–`(2.7)` Meridian loxodrome ODE | `cos_angle_meridian_eq`, `meridian_loxodrome_quadratic_iff`, `IsMeridianLoxodromeOn.quadratic_eq`, `isMeridianLoxodromeOn_of_cos_eq_and_quadratic`, `meridianSlope12'`, `meridian_quadratic_iff_slope12'` |
| `(2.8)` Expanded meridian ODE (Erratum 1) | `meridianSlope12Literal`, `meridianSlope12Repaired`, `meridianSlope12Repaired_eq_meridianSlope12'`, `erratum1_literal12_neg_ne_ex1`, `erratum1_repaired12_neg_eq_ex1`, `erratum1_literal12_neg_ne_ex2`, `erratum1_repaired12_neg_eq_ex2` |
| `(2.9)`–`(2.13)` Example 1 (`φ = π/6`) | `ex1Surface`, `ex1_meridianSlope_eq`, `ex1Y`, `hasDerivAt_ex1Y`, `log_ex1Y_eq_integral`, `ex1Loxodrome`, `ex1Loxodrome_isMeridianLoxodrome`, `ex1Y_image_Ioo`, `ex1Loxodrome_arcLength`, `ex1Loxodrome_arcLength_mem_Ioo` |
| `(2.14)`–`(2.18)` Example 2 (`φ = π/4`) | `ex2Surface`, `ex2_meridianSlope_eq`, `ex2Y`, `hasDerivAt_ex2Y`, `tan_ex2Y_div_two_eq_integral`, `ex2Loxodrome`, `ex2Loxodrome_isMeridianLoxodrome`, `ex2Y_image_Ioo`, `ex2Loxodrome_arcLength`, `ex2Loxodrome_arcLength_mem_Ioo` |
| `(2.19)`–`(2.22)` Parallel loxodrome ODE | `cos_angle_parallel_eq`, `parallel_loxodrome_quadratic_iff`, `IsParallelLoxodromeOn.quadratic_eq`, `isParallelLoxodromeOn_of_cos_eq_and_quadratic`, `parallelSlope24'`, `parallelSlope25`, `parallelSlope25_eq_parallelSlope24'`, `parallel_quadratic_iff_slope25` |
| `(2.23)`–`(2.27)` Example 3 (`θ = π/3`, Erratum 2) | `ex3Surface`, `ex3_parallelSlope25_eq`, `erratum2_slope_disproof`, `ex3_parallelTangent_pi_div_two`, `ex3X`, `hasDerivAt_ex3X`, `ex3X_eq_integral`, `ex3Loxodrome`, `ex3Loxodrome_isParallelLoxodrome_left`, `ex3Loxodrome_isParallelLoxodrome_right`, `erratum2_range_disproof`, `ex3X_image_eq`, `ex3Loxodrome_arcLength`, `ex3Loxodrome_arcLength_mem_Ioo` |

## Formalization Notes

This section records two local mathematical discrepancies identified when formalizing Mustafa
Altın, *Loxodromes on Twisted Surfaces in Euclidean 3-Space* (`arXiv:2111.10185v1`, source file
`LOXODROMES_ON_TWISTED_SURFACES_IN_EUCLIDEAN_3-SPACE.tex`). Both
discrepancies are repaired locally, and every downstream theorem in Examples 1–3 is proved on the
sharp repaired statements under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Branch Sign Reversal in Meridian Loxodrome Equation `(2.8)`

- **Source location:** Section 2, Equation `(2.8)` (`LOXODROMES_ON_TWISTED_SURFACES_IN_EUCLIDEAN_3-SPACE.tex:301–352`),
  applied in Example 1 (Equation `(2.10)`, lines 363–368) and Example 2 (Equation `(2.15)`, lines 423–427).
- **Discrepancy:** Equation `(2.7)` (lines 292–294) writes
  `dy/dx = (-2 g₁₁ g₁₂ sin² φ ∓ g₁₁ √(g₁₁ g₂₂ - g₁₂²) sin(2φ)) / (2 (g₁₂² - g₁₁ g₂₂ cos² φ))`.
  When rewriting `(2.7)` in `(2.8)` by factoring `-` outside the fraction while replacing
  `-2 g₁₁ g₁₂ sin² φ` with `+2 b sin φ (f g' - g f') · 2 g₁₁ sin φ`, the `∓` before
  `2 cos φ √(...)` was left as `∓` instead of flipping to `±`. Consequently, selecting the
  top branch (`-`) in literal `(2.8)` gives the `+` branch of `(2.7)` (`-` times the intended slope
  when `g₁₂ = 0`).
- **Counterexamples in Lean (`Papers/arxiv_2111_10185/LoxodromeODE.lean`):**
  - `Papers.arxiv_2111_10185.meridianSlope12Literal_eq_meridianSlope12'_neg`: literal `(2.8)`
    with branch parameter `s` equals `meridianSlope12'` with `-s`.
  - `Papers.arxiv_2111_10185.erratum1_literal12_neg_ne_ex1`: at the Example 1 point
    `f = id, g = 0, a = 0, b = 1/2, x = 0, y = 1, φ = π/6`, literal `(2.8)` with `s = -1` fails
    to equal `(2.10)` (`-√5 / (2 √3) ≠ +√5 / (2 √3)`).
  - `Papers.arxiv_2111_10185.erratum1_literal12_neg_ne_ex2`: at the Example 2 point
    `f = cos, g = sin, a = 1, b = 0, x = 0, y = 0, φ = π/4`, literal `(2.8)` with `s = -1`
    evaluates to `-2`, contradicting `(2.15)` (`2`).
- **Sharp repair:** Changing `∓` to `±` inside the parenthesized numerator of `(2.8)`
  (`Papers.arxiv_2111_10185.meridianSlope12Repaired`) restores exact branch-for-branch equality
  with `(2.7)` (`meridianSlope12Repaired_eq_meridianSlope12'`) and reproduces both `(2.10)`
  (`erratum1_repaired12_neg_eq_ex1`, `ex1_meridianSlope_eq`) and `(2.15)`
  (`erratum1_repaired12_neg_eq_ex2`, `ex2_meridianSlope_eq`) when `s = -1`.

---

### 2. Example 3: Branch Sign on `(π/2, π)` and Image Interval of `x(y)`

- **Source location:** Example 3, Equations `(2.24)`–`(2.27)`
  (`LOXODROMES_ON_TWISTED_SURFACES_IN_EUCLIDEAN_3-SPACE.tex:550–578`).

### 2a. Branch sign of `(2.22)` on `(π/2, π)` and singularity at `y = π/2`

- **Discrepancy:** Lines 550–554 state that taking `∓` as `-` in `(2.22)` gives
  `dx/dy = 2 √2 cot y tan θ` `(2.24)`. For `a = -1, b = 0, α(y) = (cos² y, 0, sin² y)`, we have
  `g₁₁ = sin⁴ y`, `g₁₂ = 0`, and `g₂₂ = 8 sin² y cos² y`, so the square root
  `√(g₁₁ g₂₂) = 2 √2 |sin³ y cos y|` produces `2 √2 |cos y / sin y| tan θ` in the `-` branch of
  `(2.22)`. On `(0, π/2)` this agrees with `(2.24)`, whereas on `(π/2, π)` (inside Example 3's domain
  `y ∈ (π/16, 2π/3)`) `cos y < 0`, so the `-` branch of `(2.22)` equals `-(2 √2 cot y tan θ)` and
  `(2.24)` corresponds instead to the `+` branch of `(2.22)`. At `y = π/2`, `T_y = 0` (`g₂₂ = 0`), so
  the parametrization is singular along that parallel. Both halves `(0, π/2)` and `(π/2, π)` of the
  curve `(2.27)` still cut parallels at constant angle `θ = π/3`.
- **Lean declarations (`Papers/arxiv_2111_10185/ParallelExample.lean`):**
  - `Papers.arxiv_2111_10185.ex3_parallelSlope25_eq`, `ex3_parallelSlope25_neg_eq_left`,
    `ex3_parallelSlope25_right_branches`: exact branch formulas on `(0, π/2)` and `(π/2, π)`.
  - `Papers.arxiv_2111_10185.erratum2_slope_disproof`: at `y = 2π/3`, `θ = π/3`, literal `(2.22)`
    with `s = -1` evaluates to `+2 √2`, contradicting `(2.24)` (`-2 √2`).
  - `Papers.arxiv_2111_10185.ex3_parallelTangent_pi_div_two`: `T_y = 0` at `y = π/2`.
  - `Papers.arxiv_2111_10185.ex3Loxodrome_isParallelLoxodrome_left` and
    `ex3Loxodrome_isParallelLoxodrome_right`: `ex3Loxodrome` is a `π/3`-parallel loxodrome on both
    `(0, π/2)` and `(π/2, π)`.

### 2b. Image interval of `x(y)` on `(π/16, 2π/3)`

- **Discrepancy:** Lines 572–573 state that for `θ = π/3` and `y ∈ (π/16, 2π/3)`,
  `x(y) = 2 √2 ln(sin y) tan(π/3)` satisfies `x ∈ (-8.00637, -0.704674)` (evaluating only the two
  endpoints `x(π/16) ≈ -8.00637` and `x(2π/3) ≈ -0.704674`). However, `sin y` attains its maximum
  `1` at the interior point `y = π/2 ∈ (π/16, 2π/3)`, where `x(π/2) = 0 ∉ (-8.00637, -0.704674)`.
- **Lean declarations (`Papers/arxiv_2111_10185/ParallelExample.lean`):**
  - `Papers.arxiv_2111_10185.erratum2_range_disproof`: proves
    `¬(ex3X (π / 3) '' Ioo (π / 16) (2 * π / 3) ⊆ Ioo (-8.00637 : ℝ) (-0.704674))`.
  - `Papers.arxiv_2111_10185.ex3X_image_eq`: proves the sharp image equality
    `ex3X (π / 3) '' Ioo (π / 16) (2 * π / 3) = Ioc ex3XAtPiDiv16 0` and enclosure
    `⊆ Ioc (-8.007 : ℝ) 0`.
