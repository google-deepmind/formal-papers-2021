module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christophe Renaudin, Matthieu Martin,
   "About evaluation metrics for contextual uplift modeling", arXiv:2107.00537 (v3),
   https://arxiv.org/abs/2107.00537v1. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2107_00537.VarianceReduction

import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Equal-AUUC Concave Curves and Empirical Piecewise-Linear Uplift Curves

This module formalizes Sections 4.3.2 and 4.5 of Christophe Renaudin and Matthieu Martin,
*About evaluation metrics for contextual uplift modeling* (`arXiv:2107.00537v3`), under standard
Lean axioms:

- **Section 4.3.2 (Equal-AUUC Concave Curves under QoI and RoI Constraints)**: return-on-investment
  slope `upliftRoI` and three explicit continuous, concave, piecewise-linear curves
  `qoiCurveBlue`, `qoiCurveRed`, `qoiCurvePurple` sharing the exact same area under the curve on
  `[0, 1]` while separating optimal model selection across unconstrained peak incremental gain,
  peak-RoI optimality, and decreasing minimum-RoI constraint thresholds.
- **Section 4.5 (Empirical Piecewise-Linear Uplift Curve & $\Delta\mathrm{AUNUC}$)**: the
  continuous piecewise-linear curve `empiricalUpliftCurvePL` interpolating `(k / N, empiricalV1)`
  knots, its continuity and knot evaluation, the random-policy baseline `randomBaseline`, and exact
  trapezoidal formulas for `empiricalAUNUC` and `deltaAUNUC`.

## Main declarations

- `Papers.arxiv_2107_00537.upliftRoI`, `Papers.arxiv_2107_00537.qoiCurveBlue`,
  `Papers.arxiv_2107_00537.qoiCurveRed`, `Papers.arxiv_2107_00537.qoiCurvePurple`,
  `Papers.arxiv_2107_00537.exists_three_concave_curves_same_auuc_distinct_qoi`.
- `Papers.arxiv_2107_00537.empiricalUpliftCurvePL`, `Papers.arxiv_2107_00537.randomBaseline`,
  `Papers.arxiv_2107_00537.empiricalAUNUC`, `Papers.arxiv_2107_00537.deltaAUNUC`,
  `Papers.arxiv_2107_00537.empiricalAUNUC_eq_trapezoidal`,
  `Papers.arxiv_2107_00537.deltaAUNUC_eq_sub_half`.

## Source correspondence

Source: `main.tex` (`arXiv:2107.00537v3`, lines 629–682 and
750–780).

- Section 4.3.2 (`main.tex` lines 629–682, Figures 3–4): `upliftRoI`, `qoiCurveBlue`,
  `qoiCurveRed`, `qoiCurvePurple`, `exists_three_concave_curves_same_auuc_distinct_qoi`.
- Section 4.5 (`\label{sec:aununc-emp}`, `main.tex` lines 750–780): `empiricalUpliftCurvePL`,
  `randomBaseline`, `empiricalAUNUC`, `deltaAUNUC`.

## Formalization notes

None.
-/

@[expose] public section

open MeasureTheory Finset Set
open scoped Topology

namespace Papers.arxiv_2107_00537

noncomputable section

/-! ### Part 1: Section 4.3.2 — Equal-AUUC Concave Curves with Distinct QoI/RoI Optima -/

section Section432QoICurves

/-- Return-on-investment (RoI) slope $V(r) / r$ measuring incremental positive outcomes per treated
fraction $r > 0$. -/
def upliftRoI (V : ℝ → ℝ) (r : ℝ) : ℝ :=
  V r / r

theorem upliftRoI_def (V : ℝ → ℝ) (r : ℝ) : upliftRoI V r = V r / r := rfl

@[simp, grind =] theorem upliftRoI_apply (V : ℝ → ℝ) (r : ℝ) : upliftRoI V r = V r / r := rfl

/-- Generic concave piecewise-linear curve on $[0, 1]$ defined as the lower envelope
$\min_{i} (a_i r + b_i)$ of finitely many affine functions (`min` of three lines). -/
def concaveThreeLineCurve (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) (r : ℝ) : ℝ :=
  min (a₁ * r + b₁) (min (a₂ * r + b₂) (a₃ * r + b₃))

theorem concaveThreeLineCurve_def (a₁ b₁ a₂ b₂ a₃ b₃ r : ℝ) :
    concaveThreeLineCurve a₁ b₁ a₂ b₂ a₃ b₃ r =
      min (a₁ * r + b₁) (min (a₂ * r + b₂) (a₃ * r + b₃)) := rfl

private theorem continuous_affine (a b : ℝ) : Continuous fun r : ℝ ↦ a * r + b :=
  (continuous_const.mul continuous_id).add continuous_const

private theorem concaveOn_affine (a b : ℝ) {s : Set ℝ} (hs : Convex ℝ s) :
    ConcaveOn ℝ s fun r : ℝ ↦ a * r + b := by
  have h1 : ConcaveOn ℝ s fun r : ℝ ↦ a * r :=
    (LinearMap.mul ℝ ℝ a).concaveOn hs
  exact h1.add (concaveOn_const b hs)

private theorem continuous_concaveThreeLineCurve (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) :
    Continuous (concaveThreeLineCurve a₁ b₁ a₂ b₂ a₃ b₃) :=
  (continuous_affine a₁ b₁).min ((continuous_affine a₂ b₂).min (continuous_affine a₃ b₃))

private theorem concaveOn_concaveThreeLineCurve (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) :
    ConcaveOn ℝ (Set.Icc 0 1) (concaveThreeLineCurve a₁ b₁ a₂ b₂ a₃ b₃) := by
  have hc : Convex ℝ (Set.Icc (0 : ℝ) 1) := convex_Icc 0 1
  exact (concaveOn_affine a₁ b₁ hc).inf
    ((concaveOn_affine a₂ b₂ hc).inf (concaveOn_affine a₃ b₃ hc))

/-- **Blue uplift curve** (highest unconstrained peak incremental gain): piecewise-linear concave
curve through $(0, 0)$, $(1/4, 3/4)$, $(3/4, 7/4)$, and $(1, 1/2)$ with area $1$. -/
def qoiCurveBlue (r : ℝ) : ℝ :=
  concaveThreeLineCurve 3 0 2 (1 / 4) (-5) (11 / 2) r

theorem qoiCurveBlue_def (r : ℝ) :
    qoiCurveBlue r = concaveThreeLineCurve 3 0 2 (1 / 4) (-5) (11 / 2) r := rfl

/-- **Red uplift curve** (highest peak-RoI at its maximum): piecewise-linear concave curve through
$(0, 0)$, $(1/4, 1)$, $(1/2, 11/8)$, and $(1, 15/16)$ with area $1$. -/
def qoiCurveRed (r : ℝ) : ℝ :=
  concaveThreeLineCurve 4 0 (3 / 2) (5 / 8) (-7 / 8) (29 / 16) r

theorem qoiCurveRed_def (r : ℝ) :
    qoiCurveRed r = concaveThreeLineCurve 4 0 (3 / 2) (5 / 8) (-7 / 8) (29 / 16) r := rfl

/-- **Purple uplift curve** (steepest initial RoI slope $8 > 4 > 3$): piecewise-linear concave
curve through $(0, 0)$, $(1/8, 1)$, $(1/2, 5/4)$, and $(1, 13/16)$ with area $1$. -/
def qoiCurvePurple (r : ℝ) : ℝ :=
  concaveThreeLineCurve 8 0 (2 / 3) (11 / 12) (-7 / 8) (27 / 16) r

theorem qoiCurvePurple_def (r : ℝ) :
    qoiCurvePurple r = concaveThreeLineCurve 8 0 (2 / 3) (11 / 12) (-7 / 8) (27 / 16) r := rfl

theorem continuous_qoiCurveBlue : Continuous qoiCurveBlue :=
  continuous_concaveThreeLineCurve _ _ _ _ _ _

theorem continuous_qoiCurveRed : Continuous qoiCurveRed :=
  continuous_concaveThreeLineCurve _ _ _ _ _ _

theorem continuous_qoiCurvePurple : Continuous qoiCurvePurple :=
  continuous_concaveThreeLineCurve _ _ _ _ _ _

theorem concaveOn_qoiCurveBlue : ConcaveOn ℝ (Set.Icc 0 1) qoiCurveBlue :=
  concaveOn_concaveThreeLineCurve _ _ _ _ _ _

theorem concaveOn_qoiCurveRed : ConcaveOn ℝ (Set.Icc 0 1) qoiCurveRed :=
  concaveOn_concaveThreeLineCurve _ _ _ _ _ _

theorem concaveOn_qoiCurvePurple : ConcaveOn ℝ (Set.Icc 0 1) qoiCurvePurple :=
  concaveOn_concaveThreeLineCurve _ _ _ _ _ _

@[simp, grind =] theorem qoiCurveBlue_zero : qoiCurveBlue 0 = 0 := by
  simp [qoiCurveBlue, concaveThreeLineCurve]; norm_num

@[simp, grind =] theorem qoiCurveRed_zero : qoiCurveRed 0 = 0 := by
  simp [qoiCurveRed, concaveThreeLineCurve]; norm_num

@[simp, grind =] theorem qoiCurvePurple_zero : qoiCurvePurple 0 = 0 := by
  simp [qoiCurvePurple, concaveThreeLineCurve]; norm_num

private theorem integral_affine_eq (a b x y : ℝ) :
    ∫ r in x..y, (a * r + b) = (a * y ^ 2 / 2 + b * y) - (a * x ^ 2 / 2 + b * x) := by
  have hderiv : ∀ r ∈ Set.uIcc x y,
      HasDerivAt (fun t : ℝ ↦ a * t ^ 2 / 2 + b * t) (a * r + b) r := fun r _ ↦ by
    have hd1 : HasDerivAt (fun t : ℝ ↦ a * t ^ 2 / 2) (a * (2 * r) / 2) r := by
      simpa using (((hasDerivAt_pow 2 r).const_mul a).div_const 2)
    have hd2 : HasDerivAt (fun t : ℝ ↦ b * t) b r := by
      simpa using (hasDerivAt_id r).const_mul b
    convert hd1.add hd2 using 1; ring
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_affine a b).intervalIntegrable x y)

private theorem integral_Icc_eq_intervalIntegral_zero_one (f : ℝ → ℝ) :
    ∫ r in Set.Icc 0 1, f r = ∫ r in (0 : ℝ)..1, f r := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]

private theorem qoiCurveBlue_eq_piece1 {r : ℝ} (hr1 : r ≤ 1 / 4) :
    qoiCurveBlue r = 3 * r := by
  simp only [qoiCurveBlue, concaveThreeLineCurve]
  have h1 : 3 * r + 0 ≤ 2 * r + 1 / 4 := by linarith
  have h2 : 3 * r + 0 ≤ -5 * r + 11 / 2 := by linarith
  linarith [min_eq_left (le_min h1 h2)]

private theorem qoiCurveBlue_eq_piece2 {r : ℝ} (hr0 : 1 / 4 ≤ r) (hr1 : r ≤ 3 / 4) :
    qoiCurveBlue r = 2 * r + 1 / 4 := by
  simp only [qoiCurveBlue, concaveThreeLineCurve]
  have h1 : 2 * r + 1 / 4 ≤ 3 * r + 0 := by linarith
  have h2 : 2 * r + 1 / 4 ≤ -5 * r + 11 / 2 := by linarith
  rw [min_eq_left h2, min_eq_right h1]

private theorem qoiCurveBlue_eq_piece3 {r : ℝ} (hr0 : 3 / 4 ≤ r) :
    qoiCurveBlue r = -5 * r + 11 / 2 := by
  simp only [qoiCurveBlue, concaveThreeLineCurve]
  have h1 : -5 * r + 11 / 2 ≤ 2 * r + 1 / 4 := by linarith
  have h2 : -5 * r + 11 / 2 ≤ 3 * r + 0 := by linarith
  rw [min_eq_right h1, min_eq_right h2]

private theorem qoiCurveRed_eq_piece1 {r : ℝ} (hr1 : r ≤ 1 / 4) :
    qoiCurveRed r = 4 * r := by
  simp only [qoiCurveRed, concaveThreeLineCurve]
  have h1 : 4 * r + 0 ≤ 3 / 2 * r + 5 / 8 := by linarith
  have h2 : 4 * r + 0 ≤ -7 / 8 * r + 29 / 16 := by linarith
  linarith [min_eq_left (le_min h1 h2)]

private theorem qoiCurveRed_eq_piece2 {r : ℝ} (hr0 : 1 / 4 ≤ r) (hr1 : r ≤ 1 / 2) :
    qoiCurveRed r = 3 / 2 * r + 5 / 8 := by
  simp only [qoiCurveRed, concaveThreeLineCurve]
  have h1 : 3 / 2 * r + 5 / 8 ≤ 4 * r + 0 := by linarith
  have h2 : 3 / 2 * r + 5 / 8 ≤ -7 / 8 * r + 29 / 16 := by linarith
  rw [min_eq_left h2, min_eq_right h1]

private theorem qoiCurveRed_eq_piece3 {r : ℝ} (hr0 : 1 / 2 ≤ r) :
    qoiCurveRed r = -7 / 8 * r + 29 / 16 := by
  simp only [qoiCurveRed, concaveThreeLineCurve]
  have h1 : -7 / 8 * r + 29 / 16 ≤ 3 / 2 * r + 5 / 8 := by linarith
  have h2 : -7 / 8 * r + 29 / 16 ≤ 4 * r + 0 := by linarith
  rw [min_eq_right h1, min_eq_right h2]

private theorem qoiCurvePurple_eq_piece1 {r : ℝ} (hr1 : r ≤ 1 / 8) :
    qoiCurvePurple r = 8 * r := by
  simp only [qoiCurvePurple, concaveThreeLineCurve]
  have h1 : 8 * r + 0 ≤ 2 / 3 * r + 11 / 12 := by linarith
  have h2 : 8 * r + 0 ≤ -7 / 8 * r + 27 / 16 := by linarith
  linarith [min_eq_left (le_min h1 h2)]

private theorem qoiCurvePurple_eq_piece2 {r : ℝ} (hr0 : 1 / 8 ≤ r) (hr1 : r ≤ 1 / 2) :
    qoiCurvePurple r = 2 / 3 * r + 11 / 12 := by
  simp only [qoiCurvePurple, concaveThreeLineCurve]
  have h1 : 2 / 3 * r + 11 / 12 ≤ 8 * r + 0 := by linarith
  have h2 : 2 / 3 * r + 11 / 12 ≤ -7 / 8 * r + 27 / 16 := by linarith
  rw [min_eq_left h2, min_eq_right h1]

private theorem qoiCurvePurple_eq_piece3 {r : ℝ} (hr0 : 1 / 2 ≤ r) :
    qoiCurvePurple r = -7 / 8 * r + 27 / 16 := by
  simp only [qoiCurvePurple, concaveThreeLineCurve]
  have h1 : -7 / 8 * r + 27 / 16 ≤ 2 / 3 * r + 11 / 12 := by linarith
  have h2 : -7 / 8 * r + 27 / 16 ≤ 8 * r + 0 := by linarith
  rw [min_eq_right h1, min_eq_right h2]

private theorem integral_split_two {f : ℝ → ℝ} (hf : Continuous f) (a b c d : ℝ) :
    ∫ r in a..d, f r =
      (∫ r in a..b, f r) + (∫ r in b..c, f r) + (∫ r in c..d, f r) := by
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable a b (μ := volume)) (hf.intervalIntegrable b c (μ := volume))
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable a c (μ := volume)) (hf.intervalIntegrable c d (μ := volume))
  linarith

theorem integral_qoiCurveBlue : ∫ r in Set.Icc 0 1, qoiCurveBlue r = 1 := by
  rw [integral_Icc_eq_intervalIntegral_zero_one,
    integral_split_two continuous_qoiCurveBlue 0 (1 / 4) (3 / 4) 1]
  have h1 : ∫ r in (0 : ℝ)..(1 / 4), qoiCurveBlue r =
      ∫ r in (0 : ℝ)..(1 / 4), (3 * r + 0) :=
    intervalIntegral.integral_congr fun r hr ↦ by
      rw [Set.uIcc_of_le (by norm_num)] at hr
      simpa using qoiCurveBlue_eq_piece1 hr.2
  have h2 : ∫ r in (1 / 4 : ℝ)..(3 / 4), qoiCurveBlue r =
      ∫ r in (1 / 4 : ℝ)..(3 / 4), (2 * r + 1 / 4) :=
    intervalIntegral.integral_congr fun r hr ↦ by
      rw [Set.uIcc_of_le (by norm_num)] at hr
      exact qoiCurveBlue_eq_piece2 hr.1 hr.2
  have h3 : ∫ r in (3 / 4 : ℝ)..1, qoiCurveBlue r =
      ∫ r in (3 / 4 : ℝ)..1, (-5 * r + 11 / 2) :=
    intervalIntegral.integral_congr fun r hr ↦ by
      rw [Set.uIcc_of_le (by norm_num)] at hr
      exact qoiCurveBlue_eq_piece3 hr.1
  rw [h1, h2, h3, integral_affine_eq, integral_affine_eq, integral_affine_eq]
  norm_num

theorem integral_qoiCurveRed : ∫ r in Set.Icc 0 1, qoiCurveRed r = 1 := by
  rw [integral_Icc_eq_intervalIntegral_zero_one,
    integral_split_two continuous_qoiCurveRed 0 (1 / 4) (1 / 2) 1]
  have h1 : ∫ r in (0 : ℝ)..(1 / 4), qoiCurveRed r =
      ∫ r in (0 : ℝ)..(1 / 4), (4 * r + 0) :=
    intervalIntegral.integral_congr fun r hr ↦ by
      rw [Set.uIcc_of_le (by norm_num)] at hr
      simpa using qoiCurveRed_eq_piece1 hr.2
  have h2 : ∫ r in (1 / 4 : ℝ)..(1 / 2), qoiCurveRed r =
      ∫ r in (1 / 4 : ℝ)..(1 / 2), (3 / 2 * r + 5 / 8) :=
    intervalIntegral.integral_congr fun r hr ↦ by
      rw [Set.uIcc_of_le (by norm_num)] at hr
      exact qoiCurveRed_eq_piece2 hr.1 hr.2
  have h3 : ∫ r in (1 / 2 : ℝ)..1, qoiCurveRed r =
      ∫ r in (1 / 2 : ℝ)..1, (-7 / 8 * r + 29 / 16) :=
    intervalIntegral.integral_congr fun r hr ↦ by
      rw [Set.uIcc_of_le (by norm_num)] at hr
      exact qoiCurveRed_eq_piece3 hr.1
  rw [h1, h2, h3, integral_affine_eq, integral_affine_eq, integral_affine_eq]
  norm_num

theorem integral_qoiCurvePurple : ∫ r in Set.Icc 0 1, qoiCurvePurple r = 1 := by
  rw [integral_Icc_eq_intervalIntegral_zero_one,
    integral_split_two continuous_qoiCurvePurple 0 (1 / 8) (1 / 2) 1]
  have h1 : ∫ r in (0 : ℝ)..(1 / 8), qoiCurvePurple r =
      ∫ r in (0 : ℝ)..(1 / 8), (8 * r + 0) :=
    intervalIntegral.integral_congr fun r hr ↦ by
      rw [Set.uIcc_of_le (by norm_num)] at hr
      simpa using qoiCurvePurple_eq_piece1 hr.2
  have h2 : ∫ r in (1 / 8 : ℝ)..(1 / 2), qoiCurvePurple r =
      ∫ r in (1 / 8 : ℝ)..(1 / 2), (2 / 3 * r + 11 / 12) :=
    intervalIntegral.integral_congr fun r hr ↦ by
      rw [Set.uIcc_of_le (by norm_num)] at hr
      exact qoiCurvePurple_eq_piece2 hr.1 hr.2
  have h3 : ∫ r in (1 / 2 : ℝ)..1, qoiCurvePurple r =
      ∫ r in (1 / 2 : ℝ)..1, (-7 / 8 * r + 27 / 16) :=
    intervalIntegral.integral_congr fun r hr ↦ by
      rw [Set.uIcc_of_le (by norm_num)] at hr
      exact qoiCurvePurple_eq_piece3 hr.1
  rw [h1, h2, h3, integral_affine_eq, integral_affine_eq, integral_affine_eq]
  norm_num

private theorem qoiCurveBlue_le_peak (r : ℝ) : qoiCurveBlue r ≤ 7 / 4 := by
  simp only [qoiCurveBlue, concaveThreeLineCurve]
  have hmid : min (2 * r + 1 / 4) (-5 * r + 11 / 2) ≤ 7 / 4 := by
    by_cases hr : r ≤ 3 / 4
    · exact (min_le_left _ _).trans (by linarith)
    · exact (min_le_right _ _).trans (by linarith)
  exact (min_le_right _ _).trans hmid

private theorem qoiCurveRed_le_peak (r : ℝ) : qoiCurveRed r ≤ 11 / 8 := by
  simp only [qoiCurveRed, concaveThreeLineCurve]
  have hmid : min (3 / 2 * r + 5 / 8) (-7 / 8 * r + 29 / 16) ≤ 11 / 8 := by
    by_cases hr : r ≤ 1 / 2
    · exact (min_le_left _ _).trans (by linarith)
    · exact (min_le_right _ _).trans (by linarith)
  exact (min_le_right _ _).trans hmid

private theorem qoiCurvePurple_le_peak (r : ℝ) : qoiCurvePurple r ≤ 5 / 4 := by
  simp only [qoiCurvePurple, concaveThreeLineCurve]
  have hmid : min (2 / 3 * r + 11 / 12) (-7 / 8 * r + 27 / 16) ≤ 5 / 4 := by
    by_cases hr : r ≤ 1 / 2
    · exact (min_le_left _ _).trans (by linarith)
    · exact (min_le_right _ _).trans (by linarith)
  exact (min_le_right _ _).trans hmid

private theorem qoiCurveBlue_at_peak : qoiCurveBlue (3 / 4) = 7 / 4 := by
  rw [qoiCurveBlue_eq_piece2 (by norm_num) le_rfl]; norm_num

private theorem qoiCurveRed_at_peak : qoiCurveRed (1 / 2) = 11 / 8 := by
  rw [qoiCurveRed_eq_piece2 (by norm_num) le_rfl]; norm_num

private theorem qoiCurvePurple_at_peak : qoiCurvePurple (1 / 2) = 5 / 4 := by
  rw [qoiCurvePurple_eq_piece2 (by norm_num) le_rfl]; norm_num

private theorem qoiCurveBlue_roi_le_max (r : ℝ) (hr : 0 < r) :
    upliftRoI qoiCurveBlue r ≤ 3 := by
  rw [upliftRoI_apply, div_le_iff₀ hr]
  have hle : qoiCurveBlue r ≤ 3 * r + 0 := min_le_left _ _
  linarith

private theorem qoiCurveRed_roi_le_max (r : ℝ) (hr : 0 < r) :
    upliftRoI qoiCurveRed r ≤ 4 := by
  rw [upliftRoI_apply, div_le_iff₀ hr]
  have hle : qoiCurveRed r ≤ 4 * r + 0 := min_le_left _ _
  linarith

private theorem qoiCurvePurple_at_eighth : qoiCurvePurple (1 / 8) = 1 := by
  rw [qoiCurvePurple_eq_piece1 le_rfl]; norm_num

private theorem sSup_peak_eq {f : ℝ → ℝ} {r₀ M : ℝ} (hr₀ : r₀ ∈ Set.Icc (0 : ℝ) 1)
    (hf_r₀ : f r₀ = M) (hf_le : ∀ r, f r ≤ M) :
    sSup (f '' Set.Icc 0 1) = M := by
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨M, ⟨r₀, hr₀, hf_r₀⟩⟩ ?_
    rintro y ⟨r, _, rfl⟩
    exact hf_le r
  · exact le_csSup ⟨M, fun _ ⟨r, _, hr_eq⟩ ↦ hr_eq ▸ hf_le r⟩ ⟨r₀, hr₀, hf_r₀⟩

private theorem sSup_roi_constrained_eq {V : ℝ → ℝ} {ρ r₀ M : ℝ}
    (hr₀ : r₀ ∈ Set.Ioc (0 : ℝ) 1) (hρ₀ : ρ ≤ upliftRoI V r₀) (hV₀ : V r₀ = M)
    (hbound : ∀ r ∈ Set.Ioc (0 : ℝ) 1, ρ ≤ upliftRoI V r → V r ≤ M) :
    sSup {y | ∃ r ∈ Set.Ioc (0 : ℝ) 1, ρ ≤ upliftRoI V r ∧ V r = y} = M := by
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨M, ⟨r₀, hr₀, hρ₀, hV₀⟩⟩ ?_
    rintro y ⟨r, hr, hρ, rfl⟩
    exact hbound r hr hρ
  · exact le_csSup ⟨M, fun _ ⟨r, hr, hρ, hr_eq⟩ ↦ hr_eq ▸ hbound r hr hρ⟩ ⟨r₀, hr₀, hρ₀, hV₀⟩

private theorem qoiCurvePurple_roi_bound_high {r : ℝ} (hr : r ∈ Set.Ioc (0 : ℝ) 1)
    (hρ : 8 ≤ upliftRoI qoiCurvePurple r) :
    qoiCurvePurple r ≤ 1 := by
  by_cases hr18 : r ≤ 1 / 8
  · rw [qoiCurvePurple_eq_piece1 hr18]; linarith
  · push Not at hr18
    rw [upliftRoI_apply, le_div_iff₀ hr.1] at hρ
    by_cases hr12 : r ≤ 1 / 2
    · have hval := qoiCurvePurple_eq_piece2 hr18.le hr12
      rw [hval] at hρ ⊢
      exfalso; linarith
    · push Not at hr12
      have hval := qoiCurvePurple_eq_piece3 hr12.le
      rw [hval] at hρ ⊢
      exfalso; linarith

private theorem qoiCurveRed_roi_bound_high {r : ℝ} (hr : r ∈ Set.Ioc (0 : ℝ) 1)
    (hρ : 8 ≤ upliftRoI qoiCurveRed r) : False := by
  have hle := qoiCurveRed_roi_le_max r hr.1
  linarith

private theorem qoiCurveBlue_roi_bound_high {r : ℝ} (hr : r ∈ Set.Ioc (0 : ℝ) 1)
    (hρ : 8 ≤ upliftRoI qoiCurveBlue r) : False := by
  have hle := qoiCurveBlue_roi_le_max r hr.1
  linarith

private theorem qoiCurveBlue_roi_bound_mid {r : ℝ} (hr : r ∈ Set.Ioc (0 : ℝ) 1)
    (hρ : 11 / 4 ≤ upliftRoI qoiCurveBlue r) :
    qoiCurveBlue r ≤ 11 / 12 := by
  rw [upliftRoI_apply, le_div_iff₀ hr.1] at hρ
  by_cases hr14 : r ≤ 1 / 4
  · rw [qoiCurveBlue_eq_piece1 hr14]; linarith
  · push Not at hr14
    by_cases hr34 : r ≤ 3 / 4
    · have hval := qoiCurveBlue_eq_piece2 hr14.le hr34
      rw [hval] at hρ ⊢
      linarith
    · push Not at hr34
      have hval := qoiCurveBlue_eq_piece3 hr34.le
      rw [hval] at hρ ⊢
      linarith

/-- Three explicit continuous, concave, piecewise-linear uplift curves vanishing at $0$ share the
exact same $\mathrm{AUNUC} = 1$, yet each uniquely dominates a distinct decision criterion:
(a) unconstrained peak incremental gain (`qoiCurveBlue`, $7/4 > 11/8 > 5/4$);
(b) peak-RoI at the curve maximum (`qoiCurveRed` at $1/2$ achieves $11/4 > 5/2 > 7/3$, strictly
beating both `qoiCurvePurple` and `qoiCurveBlue` at their respective peaks);
(c) high-RoI constrained optimization ($\rho = 8$ selects `qoiCurvePurple` with gain $1 > 0$),
while lowering the RoI threshold transitions optimal selection from `qoiCurvePurple` ($\rho = 8$)
to `qoiCurveRed` ($\rho = 11/4$, achieving $11/8 > 5/4 > 11/12$) and finally to `qoiCurveBlue`
($\rho = 0$ or $7/3$, achieving $7/4 > 11/8 > 5/4$). -/
theorem exists_three_concave_curves_same_auuc_distinct_qoi :
    ∃ (B R P : ℝ → ℝ),
      Continuous B ∧ Continuous R ∧ Continuous P ∧
      ConcaveOn ℝ (Set.Icc 0 1) B ∧ ConcaveOn ℝ (Set.Icc 0 1) R ∧
      ConcaveOn ℝ (Set.Icc 0 1) P ∧
      B 0 = 0 ∧ R 0 = 0 ∧ P 0 = 0 ∧
      (∫ r in Set.Icc 0 1, B r) = (∫ r in Set.Icc 0 1, R r) ∧
      (∫ r in Set.Icc 0 1, R r) = (∫ r in Set.Icc 0 1, P r) ∧
      (sSup (R '' Set.Icc 0 1) < sSup (B '' Set.Icc 0 1) ∧
        sSup (P '' Set.Icc 0 1) < sSup (B '' Set.Icc 0 1)) ∧
      (B (3 / 4) = sSup (B '' Set.Icc 0 1) ∧ R (1 / 2) = sSup (R '' Set.Icc 0 1) ∧
        P (1 / 2) = sSup (P '' Set.Icc 0 1) ∧
        upliftRoI B (3 / 4) < upliftRoI R (1 / 2) ∧
        upliftRoI P (1 / 2) < upliftRoI R (1 / 2)) ∧
      ((∃ r ∈ Set.Ioc (0 : ℝ) 1, (8 : ℝ) ≤ upliftRoI P r) ∧
        (∀ r ∈ Set.Ioc (0 : ℝ) 1, ¬ (8 : ℝ) ≤ upliftRoI R r) ∧
        (∀ r ∈ Set.Ioc (0 : ℝ) 1, ¬ (8 : ℝ) ≤ upliftRoI B r) ∧
        (let gain (ρ : ℝ) (V : ℝ → ℝ) : ℝ :=
            sSup {y | ∃ r ∈ Set.Ioc (0 : ℝ) 1, ρ ≤ upliftRoI V r ∧ V r = y};
          gain 8 P = 1 ∧
          gain (11 / 4) B < gain (11 / 4) R ∧ gain (11 / 4) P < gain (11 / 4) R ∧
          gain (7 / 3) R < gain (7 / 3) B ∧ gain (7 / 3) P < gain (7 / 3) B)) := by
  refine ⟨qoiCurveBlue, qoiCurveRed, qoiCurvePurple,
    continuous_qoiCurveBlue, continuous_qoiCurveRed, continuous_qoiCurvePurple,
    concaveOn_qoiCurveBlue, concaveOn_qoiCurveRed, concaveOn_qoiCurvePurple,
    qoiCurveBlue_zero, qoiCurveRed_zero, qoiCurvePurple_zero, ?_, ?_, ?_, ?_, ?_⟩
  · rw [integral_qoiCurveBlue, integral_qoiCurveRed]
  · rw [integral_qoiCurveRed, integral_qoiCurvePurple]
  · have hB : sSup (qoiCurveBlue '' Set.Icc 0 1) = 7 / 4 :=
      sSup_peak_eq ⟨by norm_num, by norm_num⟩ qoiCurveBlue_at_peak qoiCurveBlue_le_peak
    have hR : sSup (qoiCurveRed '' Set.Icc 0 1) = 11 / 8 :=
      sSup_peak_eq ⟨by norm_num, by norm_num⟩ qoiCurveRed_at_peak qoiCurveRed_le_peak
    have hP : sSup (qoiCurvePurple '' Set.Icc 0 1) = 5 / 4 :=
      sSup_peak_eq ⟨by norm_num, by norm_num⟩ qoiCurvePurple_at_peak qoiCurvePurple_le_peak
    rw [hB, hR, hP]; constructor <;> norm_num
  · have hB : sSup (qoiCurveBlue '' Set.Icc 0 1) = 7 / 4 :=
      sSup_peak_eq ⟨by norm_num, by norm_num⟩ qoiCurveBlue_at_peak qoiCurveBlue_le_peak
    have hR : sSup (qoiCurveRed '' Set.Icc 0 1) = 11 / 8 :=
      sSup_peak_eq ⟨by norm_num, by norm_num⟩ qoiCurveRed_at_peak qoiCurveRed_le_peak
    have hP : sSup (qoiCurvePurple '' Set.Icc 0 1) = 5 / 4 :=
      sSup_peak_eq ⟨by norm_num, by norm_num⟩ qoiCurvePurple_at_peak qoiCurvePurple_le_peak
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hB, qoiCurveBlue_at_peak]
    · rw [hR, qoiCurveRed_at_peak]
    · rw [hP, qoiCurvePurple_at_peak]
    · rw [upliftRoI_apply, upliftRoI_apply, qoiCurveBlue_at_peak, qoiCurveRed_at_peak]
      norm_num
    · rw [upliftRoI_apply, upliftRoI_apply, qoiCurvePurple_at_peak, qoiCurveRed_at_peak]
      norm_num
  · dsimp only
    have hP_high : sSup {y | ∃ r ∈ Set.Ioc (0 : ℝ) 1, 8 ≤ upliftRoI qoiCurvePurple r ∧
        qoiCurvePurple r = y} = 1 := by
      refine sSup_roi_constrained_eq ⟨by norm_num, by norm_num⟩ ?_ qoiCurvePurple_at_eighth
        fun r hr hρ ↦ qoiCurvePurple_roi_bound_high hr hρ
      rw [upliftRoI_apply, qoiCurvePurple_at_eighth]; norm_num
    have hR_mid : sSup {y | ∃ r ∈ Set.Ioc (0 : ℝ) 1, (11 / 4 : ℝ) ≤ upliftRoI qoiCurveRed r ∧
        qoiCurveRed r = y} = 11 / 8 := by
      refine sSup_roi_constrained_eq ⟨by norm_num, by norm_num⟩ ?_ qoiCurveRed_at_peak
        fun r _ _ ↦ qoiCurveRed_le_peak r
      rw [upliftRoI_apply, qoiCurveRed_at_peak]; norm_num
    have hB_mid : sSup {y | ∃ r ∈ Set.Ioc (0 : ℝ) 1, (11 / 4 : ℝ) ≤ upliftRoI qoiCurveBlue r ∧
        qoiCurveBlue r = y} ≤ 11 / 12 := by
      have hne : ({y | ∃ r ∈ Set.Ioc (0 : ℝ) 1,
          (11 / 4 : ℝ) ≤ upliftRoI qoiCurveBlue r ∧ qoiCurveBlue r = y}).Nonempty := by
        refine ⟨qoiCurveBlue (1 / 4), 1 / 4, ⟨by norm_num, by norm_num⟩, ?_, rfl⟩
        rw [upliftRoI_apply, qoiCurveBlue_eq_piece1 le_rfl]; norm_num
      refine csSup_le hne ?_
      rintro y ⟨r, hr, hρ, rfl⟩
      exact qoiCurveBlue_roi_bound_mid hr hρ
    have hP_mid : sSup {y | ∃ r ∈ Set.Ioc (0 : ℝ) 1, (11 / 4 : ℝ) ≤ upliftRoI qoiCurvePurple r ∧
        qoiCurvePurple r = y} ≤ 5 / 4 := by
      have hne : ({y | ∃ r ∈ Set.Ioc (0 : ℝ) 1,
          (11 / 4 : ℝ) ≤ upliftRoI qoiCurvePurple r ∧ qoiCurvePurple r = y}).Nonempty := by
        refine ⟨qoiCurvePurple (1 / 8), 1 / 8, ⟨by norm_num, by norm_num⟩, ?_, rfl⟩
        rw [upliftRoI_apply, qoiCurvePurple_at_eighth]; norm_num
      refine csSup_le hne ?_
      rintro y ⟨r, _, _, rfl⟩
      exact qoiCurvePurple_le_peak r
    have hB_low : sSup {y | ∃ r ∈ Set.Ioc (0 : ℝ) 1, (7 / 3 : ℝ) ≤ upliftRoI qoiCurveBlue r ∧
        qoiCurveBlue r = y} = 7 / 4 := by
      refine sSup_roi_constrained_eq ⟨by norm_num, by norm_num⟩ ?_ qoiCurveBlue_at_peak
        fun _ _ _ ↦ qoiCurveBlue_le_peak _
      rw [upliftRoI_apply, qoiCurveBlue_at_peak]; norm_num
    have hR_low : sSup {y | ∃ r ∈ Set.Ioc (0 : ℝ) 1, (7 / 3 : ℝ) ≤ upliftRoI qoiCurveRed r ∧
        qoiCurveRed r = y} ≤ 11 / 8 := by
      have hne : ({y | ∃ r ∈ Set.Ioc (0 : ℝ) 1,
          (7 / 3 : ℝ) ≤ upliftRoI qoiCurveRed r ∧ qoiCurveRed r = y}).Nonempty := by
        refine ⟨qoiCurveRed (1 / 2), 1 / 2, ⟨by norm_num, by norm_num⟩, ?_, rfl⟩
        rw [upliftRoI_apply, qoiCurveRed_at_peak]; norm_num
      refine csSup_le hne ?_
      rintro y ⟨r, _, _, rfl⟩
      exact qoiCurveRed_le_peak r
    have hP_low : sSup {y | ∃ r ∈ Set.Ioc (0 : ℝ) 1, (7 / 3 : ℝ) ≤ upliftRoI qoiCurvePurple r ∧
        qoiCurvePurple r = y} ≤ 5 / 4 := by
      have hne : ({y | ∃ r ∈ Set.Ioc (0 : ℝ) 1,
          (7 / 3 : ℝ) ≤ upliftRoI qoiCurvePurple r ∧ qoiCurvePurple r = y}).Nonempty := by
        refine ⟨qoiCurvePurple (1 / 8), 1 / 8, ⟨by norm_num, by norm_num⟩, ?_, rfl⟩
        rw [upliftRoI_apply, qoiCurvePurple_at_eighth]; norm_num
      refine csSup_le hne ?_
      rintro y ⟨r, _, _, rfl⟩
      exact qoiCurvePurple_le_peak r
    refine ⟨⟨1 / 8, ⟨by norm_num, by norm_num⟩, ?_⟩,
      fun r hr hρ ↦ qoiCurveRed_roi_bound_high hr hρ,
      fun r hr hρ ↦ qoiCurveBlue_roi_bound_high hr hρ,
      hP_high, ?_, ?_, ?_, ?_⟩
    · rw [upliftRoI_apply, qoiCurvePurple_at_eighth]; norm_num
    · linarith
    · linarith
    · linarith
    · linarith

end Section432QoICurves

/-! ### Part 2: Section 4.5 — Empirical Piecewise-Linear Uplift Curve and $\Delta\mathrm{AUNUC}$ -/

section EmpiricalAUNUC

/-- Continuous piecewise-linear empirical uplift curve on $[0, 1]$ interpolating between the
prefix values $\bigl(k/N, \widehat{V}_1(k)\bigr)$ and $\bigl((k+1)/N, \widehat{V}_1(k+1)\bigr)$
for $k < N$. On each subinterval $[k/N, (k+1)/N]$ (selected via `Nat.floor (r * N)` clamped to
`N - 1`), the curve has affine slope $N \cdot \bigl(\widehat{V}_1(k+1) - \widehat{V}_1(k)\bigr)$. -/
def empiricalUpliftCurvePL (N : ℕ) (ϕ : Equiv.Perm (Fin N)) (y t : Fin N → Bool)
    (r : ℝ) : ℝ :=
  if N = 0 then 0
  else
    let k := min (N - 1) (Nat.floor (max 0 r * (N : ℝ)))
    let v₀ := empiricalV1 N ϕ y t k
    let v₁ := empiricalV1 N ϕ y t (k + 1)
    v₀ + (r * (N : ℝ) - (k : ℝ)) * (v₁ - v₀)

theorem empiricalUpliftCurvePL_def (N : ℕ) (ϕ : Equiv.Perm (Fin N)) (y t : Fin N → Bool)
    (r : ℝ) :
    empiricalUpliftCurvePL N ϕ y t r =
      if N = 0 then 0
      else
        let k := min (N - 1) (Nat.floor (max 0 r * (N : ℝ)))
        let v₀ := empiricalV1 N ϕ y t k
        let v₁ := empiricalV1 N ϕ y t (k + 1)
        v₀ + (r * (N : ℝ) - (k : ℝ)) * (v₁ - v₀) := rfl

private theorem empiricalV1_succ {N : ℕ} (ϕ : Equiv.Perm (Fin N)) (y t : Fin N → Bool)
    {k : ℕ} (hk : k < N) :
    empiricalV1 N ϕ y t (k + 1) - empiricalV1 N ϕ y t k =
      (1 / (N : ℝ)) * v1Step (y (ϕ ⟨k, hk⟩)) (t (ϕ ⟨k, hk⟩)) := by
  rw [empiricalV1_def, empiricalV1_def]
  have hfilter :
      (Finset.univ.filter fun i : Fin N ↦ i.1 < k + 1) =
        insert ⟨k, hk⟩ (Finset.univ.filter fun i : Fin N ↦ i.1 < k) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hnotmem : (⟨k, hk⟩ : Fin N) ∉ Finset.univ.filter fun i : Fin N ↦ i.1 < k := by
    simp
  rw [hfilter, Finset.sum_insert hnotmem]
  ring

private theorem empiricalUpliftCurvePL_on_seg {N : ℕ} (hN : 0 < N) (ϕ : Equiv.Perm (Fin N))
    (y t : Fin N → Bool) {k : ℕ} (hk : k < N) {r : ℝ}
    (hr_lo : (k : ℝ) / (N : ℝ) ≤ r) (hr_hi : r ≤ ((k : ℝ) + 1) / (N : ℝ)) :
    empiricalUpliftCurvePL N ϕ y t r =
      empiricalV1 N ϕ y t k +
        (r * (N : ℝ) - (k : ℝ)) * (empiricalV1 N ϕ y t (k + 1) - empiricalV1 N ϕ y t k) := by
  have hN_ne : N ≠ 0 := hN.ne'
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hk_nonneg : (0 : ℝ) ≤ r := le_trans (div_nonneg (Nat.cast_nonneg k) hN_pos.le) hr_lo
  have hrN_lo : (k : ℝ) ≤ r * (N : ℝ) := (div_le_iff₀ hN_pos).mp hr_lo
  have hrN_hi : r * (N : ℝ) ≤ (k : ℝ) + 1 := (le_div_iff₀ hN_pos).mp hr_hi
  have hmax : max 0 r * (N : ℝ) = r * (N : ℝ) := by rw [max_eq_right hk_nonneg]
  rw [empiricalUpliftCurvePL_def, ite_eq_right hN_ne]
  dsimp only
  rw [hmax]
  rcases lt_or_eq_of_le hrN_hi with hlt | heq
  · have hfloor : Nat.floor (r * (N : ℝ)) = k := by
      rw [Nat.floor_eq_iff (mul_nonneg hk_nonneg hN_pos.le)]
      exact ⟨hrN_lo, hlt⟩
    have hmin : min (N - 1) (Nat.floor (r * (N : ℝ))) = k := by
      rw [hfloor]; omega
    rw [hmin]
  · have hfloor : Nat.floor (r * (N : ℝ)) = k + 1 := by
      rw [heq, show (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) by push_cast; ring, Nat.floor_natCast]
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk) with hkN | hkN_lt
    · have hmin : min (N - 1) (Nat.floor (r * (N : ℝ))) = k := by
        rw [hfloor]; omega
      rw [hmin]
    · have hmin : min (N - 1) (Nat.floor (r * (N : ℝ))) = k + 1 := by
        rw [hfloor]; omega
      rw [hmin, heq]
      push_cast
      ring

/-- Exact knot evaluation of `empiricalUpliftCurvePL` at `r = k / N` for `k ≤ N`. -/
@[simp] theorem empiricalUpliftCurvePL_knot {N : ℕ} (hN : 0 < N) (ϕ : Equiv.Perm (Fin N))
    (y t : Fin N → Bool) {k : ℕ} (hk : k ≤ N) :
    empiricalUpliftCurvePL N ϕ y t ((k : ℝ) / (N : ℝ)) = empiricalV1 N ϕ y t k := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rcases eq_or_lt_of_le hk with rfl | hk_lt
  · have hlast : k - 1 < k := Nat.sub_lt hN zero_lt_one
    have hlo : ((k - 1 : ℕ) : ℝ) / (k : ℝ) ≤ (k : ℝ) / (k : ℝ) := by
      refine div_le_div_of_nonneg_right ?_ hN_pos.le
      exact_mod_cast Nat.sub_le k 1
    have hhi : (k : ℝ) / (k : ℝ) ≤ (((k - 1 : ℕ) : ℝ) + 1) / (k : ℝ) := by
      have hcast : (((k - 1 : ℕ) : ℝ) + 1) = (k : ℝ) := by
        rw [Nat.cast_pred hN]; ring
      rw [hcast]
    rw [empiricalUpliftCurvePL_on_seg hN ϕ y t hlast hlo hhi]
    have hmul : (k : ℝ) / (k : ℝ) * (k : ℝ) - ((k - 1 : ℕ) : ℝ) = 1 := by
      rw [div_mul_cancel₀ _ hN_pos.ne', Nat.cast_pred hN]; ring
    have hsucc : k - 1 + 1 = k := Nat.sub_add_cancel hN
    rw [hmul, hsucc]
    ring
  · have hlo : (k : ℝ) / (N : ℝ) ≤ (k : ℝ) / (N : ℝ) := le_rfl
    have hhi : (k : ℝ) / (N : ℝ) ≤ ((k : ℝ) + 1) / (N : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) hN_pos.le
    rw [empiricalUpliftCurvePL_on_seg hN ϕ y t hk_lt hlo hhi,
      div_mul_cancel₀ _ hN_pos.ne', sub_self, zero_mul, add_zero]

@[simp] theorem empiricalUpliftCurvePL_zero {N : ℕ} (hN : 0 < N) (ϕ : Equiv.Perm (Fin N))
    (y t : Fin N → Bool) :
    empiricalUpliftCurvePL N ϕ y t 0 = 0 := by
  have hz := empiricalUpliftCurvePL_knot hN ϕ y t (Nat.zero_le N)
  simpa using hz.trans (empiricalV1_zero N ϕ y t)

@[simp] theorem empiricalUpliftCurvePL_one {N : ℕ} (hN : 0 < N) (ϕ : Equiv.Perm (Fin N))
    (y t : Fin N → Bool) :
    empiricalUpliftCurvePL N ϕ y t 1 = empiricalV1 N ϕ y t N := by
  have h1 := empiricalUpliftCurvePL_knot hN ϕ y t (le_refl N)
  rwa [div_self (Nat.cast_ne_zero.mpr hN.ne')] at h1

/-- Continuity of `empiricalUpliftCurvePL N ϕ y t` on `[0, 1]`, proved by gluing its affine pieces
across the partition `k / N` (`k ≤ N`) via `ContinuousOn` induction. -/
theorem continuousOn_empiricalUpliftCurvePL {N : ℕ} (hN : 0 < N) (ϕ : Equiv.Perm (Fin N))
    (y t : Fin N → Bool) :
    ContinuousOn (empiricalUpliftCurvePL N ϕ y t) (Set.Icc 0 1) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hseg : ∀ k < N, ContinuousOn (empiricalUpliftCurvePL N ϕ y t)
      (Set.Icc ((k : ℝ) / (N : ℝ)) (((k : ℝ) + 1) / (N : ℝ))) := fun k hk ↦ by
    let g : ℝ → ℝ := fun r ↦
      empiricalV1 N ϕ y t k +
        (r * (N : ℝ) - (k : ℝ)) * (empiricalV1 N ϕ y t (k + 1) - empiricalV1 N ϕ y t k)
    have hcont : Continuous g :=
      continuous_const.add (((continuous_id.mul continuous_const).sub continuous_const).mul
        continuous_const)
    refine hcont.continuousOn.congr fun r hr ↦ ?_
    exact empiricalUpliftCurvePL_on_seg hN ϕ y t hk hr.1 hr.2
  have hind : ∀ m ≤ N, ContinuousOn (empiricalUpliftCurvePL N ϕ y t)
      (Set.Icc 0 ((m : ℝ) / (N : ℝ))) := by
    intro m hm
    induction m with
    | zero =>
      simp only [Nat.cast_zero, zero_div]
      rw [Set.Icc_self (0 : ℝ)]
      exact continuousOn_singleton _ (0 : ℝ)
    | succ m ih =>
      have hm_lt : m < N := hm
      have ih' := ih (Nat.le_of_lt hm_lt)
      have hpiece := hseg m hm_lt
      have hm0 : (0 : ℝ) ≤ (m : ℝ) / (N : ℝ) := div_nonneg (Nat.cast_nonneg m) hN_pos.le
      have hm1 : (m : ℝ) / (N : ℝ) ≤ ((m + 1 : ℕ) : ℝ) / (N : ℝ) := by
        refine div_le_div_of_nonneg_right ?_ hN_pos.le
        exact_mod_cast Nat.le_succ m
      have hcast : ((m + 1 : ℕ) : ℝ) / (N : ℝ) = ((m : ℝ) + 1) / (N : ℝ) := by
        push_cast; ring
      rw [hcast] at hm1 ⊢
      have hunion : Set.Icc (0 : ℝ) (((m : ℝ) + 1) / (N : ℝ)) =
          Set.Icc 0 ((m : ℝ) / (N : ℝ)) ∪ Set.Icc ((m : ℝ) / (N : ℝ)) (((m : ℝ) + 1) / (N : ℝ)) :=
        (Set.Icc_union_Icc_eq_Icc hm0 hm1).symm
      rw [hunion]
      exact ContinuousOn.union_of_isClosed ih' hpiece isClosed_Icc isClosed_Icc
  have htop := hind N le_rfl
  rwa [div_self hN_pos.ne'] at htop

/-- Random-policy baseline line $r \mapsto r \cdot \widehat{V}_1(N)$ connecting $(0, 0)$ to the
terminal point $(1, \widehat{V}_1(N))$. -/
def randomBaseline (N : ℕ) (ϕ : Equiv.Perm (Fin N)) (y t : Fin N → Bool) (r : ℝ) : ℝ :=
  r * empiricalV1 N ϕ y t N

theorem randomBaseline_def (N : ℕ) (ϕ : Equiv.Perm (Fin N)) (y t : Fin N → Bool) (r : ℝ) :
    randomBaseline N ϕ y t r = r * empiricalV1 N ϕ y t N := rfl

/-- Empirical Area Under the Normalized Uplift Curve
$\mathrm{AUNUC} = \int_{[0, 1]} \widehat{V}_1^{\mathrm{PL}}(r)\,\mathrm{d}r$. -/
def empiricalAUNUC (N : ℕ) (ϕ : Equiv.Perm (Fin N)) (y t : Fin N → Bool) : ℝ :=
  ∫ r in Set.Icc 0 1, empiricalUpliftCurvePL N ϕ y t r

theorem empiricalAUNUC_def (N : ℕ) (ϕ : Equiv.Perm (Fin N)) (y t : Fin N → Bool) :
    empiricalAUNUC N ϕ y t = ∫ r in Set.Icc 0 1, empiricalUpliftCurvePL N ϕ y t r := rfl

/-- Empirical $\Delta\mathrm{AUNUC}$ measuring signed area between the piecewise-linear uplift
curve and the random-policy baseline on $[0, 1]$. -/
def deltaAUNUC (N : ℕ) (ϕ : Equiv.Perm (Fin N)) (y t : Fin N → Bool) : ℝ :=
  ∫ r in Set.Icc 0 1, (empiricalUpliftCurvePL N ϕ y t r - randomBaseline N ϕ y t r)

theorem deltaAUNUC_def (N : ℕ) (ϕ : Equiv.Perm (Fin N)) (y t : Fin N → Bool) :
    deltaAUNUC N ϕ y t =
      ∫ r in Set.Icc 0 1, (empiricalUpliftCurvePL N ϕ y t r - randomBaseline N ϕ y t r) := rfl

private theorem intervalIntegral_empiricalUpliftCurvePL_seg {N : ℕ} (hN : 0 < N)
    (ϕ : Equiv.Perm (Fin N)) (y t : Fin N → Bool) {k : ℕ} (hk : k < N) :
    ∫ r in ((k : ℝ) / (N : ℝ))..(((k + 1 : ℕ) : ℝ) / (N : ℝ)),
        empiricalUpliftCurvePL N ϕ y t r =
      (1 / (2 * (N : ℝ))) * (empiricalV1 N ϕ y t k + empiricalV1 N ϕ y t (k + 1)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let a : ℝ := (k : ℝ) / (N : ℝ)
  let b : ℝ := ((k + 1 : ℕ) : ℝ) / (N : ℝ)
  have hab : a ≤ b := div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hN_pos.le
  have hb_eq : b = ((k : ℝ) + 1) / (N : ℝ) := by simp [b]
  let v₀ := empiricalV1 N ϕ y t k
  let v₁ := empiricalV1 N ϕ y t (k + 1)
  have hcongr : ∫ r in a..b, empiricalUpliftCurvePL N ϕ y t r =
      ∫ r in a..b, ((N : ℝ) * (v₁ - v₀) * r + (v₀ - (k : ℝ) * (v₁ - v₀))) := by
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [Set.uIcc_of_le hab, hb_eq] at hr
    rw [empiricalUpliftCurvePL_on_seg hN ϕ y t hk hr.1 hr.2]
    dsimp only [v₀, v₁]
    ring
  rw [hcongr, integral_affine_eq]
  have hba : b - a = 1 / (N : ℝ) := by
    simp only [a, b]; push_cast; field_simp [hN_pos.ne']; ring
  have hba_add : b + a = (2 * (k : ℝ) + 1) / (N : ℝ) := by
    simp only [a, b]; push_cast; field_simp [hN_pos.ne']; ring
  have hdiff : ((N : ℝ) * (v₁ - v₀) * b ^ 2 / 2 + (v₀ - (k : ℝ) * (v₁ - v₀)) * b) -
      ((N : ℝ) * (v₁ - v₀) * a ^ 2 / 2 + (v₀ - (k : ℝ) * (v₁ - v₀)) * a) =
      (b - a) * ((N : ℝ) * (v₁ - v₀) * (b + a) / 2 + (v₀ - (k : ℝ) * (v₁ - v₀))) := by ring
  rw [hdiff, hba, hba_add]
  field_simp [hN_pos.ne']
  ring

/-- **Exact trapezoidal sum formula for `empiricalAUNUC`**:
$$\mathrm{AUNUC}(\phi) = \frac{1}{2 N} \sum_{k=0}^{N-1}
  \bigl(\widehat{V}_1(k) + \widehat{V}_1(k+1)\bigr).$$ -/
theorem empiricalAUNUC_eq_trapezoidal {N : ℕ} (hN : 0 < N) (ϕ : Equiv.Perm (Fin N))
    (y t : Fin N → Bool) :
    empiricalAUNUC N ϕ y t =
      (1 / (2 * (N : ℝ))) *
        ∑ k ∈ Finset.range N, (empiricalV1 N ϕ y t k + empiricalV1 N ϕ y t (k + 1)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [empiricalAUNUC_def, integral_Icc_eq_intervalIntegral_zero_one]
  let a : ℕ → ℝ := fun k ↦ (k : ℝ) / (N : ℝ)
  have ha0 : a 0 = 0 := by simp [a]
  have haN : a N = 1 := by simp [a, div_self hN_pos.ne']
  have hcont := continuousOn_empiricalUpliftCurvePL hN ϕ y t
  have hint : ∀ k < N, IntervalIntegrable (empiricalUpliftCurvePL N ϕ y t) volume
      (a k) (a (k + 1)) := fun k hk ↦ by
    refine ContinuousOn.intervalIntegrable (hcont.mono ?_)
    rw [Set.uIcc_of_le (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hN_pos.le)]
    exact fun r hr ↦ ⟨le_trans (div_nonneg (Nat.cast_nonneg k) hN_pos.le) hr.1,
      le_trans hr.2 ((div_le_one hN_pos).mpr (by exact_mod_cast Nat.succ_le_of_lt hk))⟩
  have hsum := intervalIntegral.sum_integral_adjacent_intervals hint
  rw [ha0, haN] at hsum
  rw [← hsum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  exact intervalIntegral_empiricalUpliftCurvePL_seg hN ϕ y t hk

/-- **Exact $\Delta\mathrm{AUNUC}$ formula**:
$$\Delta\mathrm{AUNUC}(\phi) = \mathrm{AUNUC}(\phi) - \frac{1}{2}\widehat{V}_1(N).$$ -/
theorem deltaAUNUC_eq_sub_half {N : ℕ} (hN : 0 < N) (ϕ : Equiv.Perm (Fin N)) (y t : Fin N → Bool) :
    deltaAUNUC N ϕ y t = empiricalAUNUC N ϕ y t - empiricalV1 N ϕ y t N / 2 := by
  have hcontPL : ContinuousOn (empiricalUpliftCurvePL N ϕ y t) (Set.Icc 0 1) :=
    continuousOn_empiricalUpliftCurvePL hN ϕ y t
  have hintPL : IntegrableOn (empiricalUpliftCurvePL N ϕ y t) (Set.Icc 0 1) volume :=
    hcontPL.integrableOn_Icc
  have hcontBase : Continuous (randomBaseline N ϕ y t) :=
    continuous_id.mul continuous_const
  have hintBase : IntegrableOn (randomBaseline N ϕ y t) (Set.Icc 0 1) volume :=
    hcontBase.continuousOn.integrableOn_Icc
  rw [deltaAUNUC_def, integral_sub hintPL hintBase, ← empiricalAUNUC_def,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  have hbase : ∫ r in (0 : ℝ)..1, randomBaseline N ϕ y t r = empiricalV1 N ϕ y t N / 2 := by
    have hrew : (fun r ↦ randomBaseline N ϕ y t r) =
        fun r ↦ empiricalV1 N ϕ y t N * r + 0 := by
      ext r; rw [randomBaseline_def]; ring
    rw [hrew, integral_affine_eq]
    ring
  rw [hbase]

end EmpiricalAUNUC


end

end Papers.arxiv_2107_00537
