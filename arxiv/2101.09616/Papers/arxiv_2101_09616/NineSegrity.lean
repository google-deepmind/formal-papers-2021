module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajay B. Harish, Vijay Nandurdikar, Shubham
   Deshpande, Stephanie Andress, "Mathematics of stable tensegrity structures",
   arXiv:2101.09616, https://arxiv.org/abs/2101.09616, DOI: https://doi.org/10.46298/jtcam.7337.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_09616.LinearizationStability
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Three-Rod Cylinder 9-Segrity Geometry, Tangency, and Perturbation Amplification

This module formalizes the three-rod, nine-string unit-cylinder tensegrity family ("9-segrity") of
`arXiv:2101.09616v4`, its rod and lateral cable squared-length functions, the lateral-pair sign
discrepancy on $\|q_0 - p_1\|^2$, first-order partial derivatives and tangency angles, second-order
cylinder isolation at $P$ ($\theta = 7\pi/6$) versus quadratic collapse at $Q$ ($\theta = \pi/6$),
$\sqrt{\delta}$ swinging-interval amplification under fabrication error $\delta$, and directional
monotonicity across all four sectors of the unrolled unit cylinder under standard Lean axioms.

## Main declarations

* **Unit-cylinder 3-rod, 9-string geometry**:
  - `Papers.arxiv_2101_09616.nineSegrityBase`, `Papers.arxiv_2101_09616.nineSegrityTop`,
    `Papers.arxiv_2101_09616.nineSegrityConfig`, `Papers.arxiv_2101_09616.nineSegrityPairs`:
    equilateral base vertices $p_0, p_1, p_2$ on the unit circle at $z = 0$, twisted equilateral
    top vertices $q_0, q_1, q_2$ at angle $\theta$ and height $h$, combined 6-vertex 3-rod
    configuration, and the 9 distinct-rod string endpoint pairs.
  - `Papers.arxiv_2101_09616.nineSegrityBase_one_eq_trig`,
    `Papers.arxiv_2101_09616.nineSegrityBase_two_eq_trig`,
    `Papers.arxiv_2101_09616.sqDist_nineSegrityBase`,
    `Papers.arxiv_2101_09616.dist_nineSegrityBase`,
    `Papers.arxiv_2101_09616.sqDist_nineSegrityTop`,
    `Papers.arxiv_2101_09616.not_collinear_nineSegrityConfig`,
    `Papers.arxiv_2101_09616.nineSegrityPairs_distinctRod`,
    `Papers.arxiv_2101_09616.nineSegrityPairs_sym2_injective`: trigonometric identities, unit
    radius, side length $\sqrt{3}$, non-collinearity, and string-pair admissibility.
* **Rod/cable squared-length functions and lateral-pair sign discrepancy**:
  - `Papers.arxiv_2101_09616.rodSqLen`, `Papers.arxiv_2101_09616.greenCableSqLen`,
    `Papers.arxiv_2101_09616.blueCableSqLen`, `Papers.arxiv_2101_09616.rodHeight`:
    squared lengths $2(1 - \cos\theta) + h^2$ and $2(1 - \cos(\theta \pm 2\pi/3)) + h^2$, and
    height $h(\theta, r) = \sqrt{r^2 - 2(1 - \cos\theta)}$.
  - `Papers.arxiv_2101_09616.sqDist_rod_eq_rodSqLen`,
    `Papers.arxiv_2101_09616.rodSqLen_rodHeight`,
    `Papers.arxiv_2101_09616.rodHeight_four_pos`,
    `Papers.arxiv_2101_09616.sqDist_nineSegrity_lateral_green`,
    `Papers.arxiv_2101_09616.sqDist_top0_base1_eq_coord`,
    `Papers.arxiv_2101_09616.coord_top0_base1_eq_blueCableSqLen`,
    `Papers.arxiv_2101_09616.sqDist_top0_base1_seven_pi_div_six_ne_greenCableSqLen`,
    `Papers.arxiv_2101_09616.blueCableSqLen_eq_greenCableSqLen_iff`: exact member squared
    distances, $r = 4$ height specialization, and complete resolution of the lateral-pair sign
    discrepancy.
* **First-order partial derivatives and tangency classification**:
  - `Papers.arxiv_2101_09616.hasDerivAt_rodSqLen_theta`,
    `Papers.arxiv_2101_09616.hasDerivAt_rodSqLen_height`,
    `Papers.arxiv_2101_09616.hasDerivAt_greenCableSqLen_theta`,
    `Papers.arxiv_2101_09616.hasDerivAt_blueCableSqLen_theta`,
    `Papers.arxiv_2101_09616.green_red_theta_deriv_eq_iff_Ico`,
    `Papers.arxiv_2101_09616.blue_red_theta_deriv_eq_iff_Ico`,
    `Papers.arxiv_2101_09616.two_mul_sin_seven_pi_div_six`,
    `Papers.arxiv_2101_09616.two_mul_sin_seven_pi_div_six_add_two_pi_div_three`,
    `Papers.arxiv_2101_09616.hasDerivAt_rod_and_green_theta_at_P`,
    `Papers.arxiv_2101_09616.linearized_rod_green_at_P`: partial derivatives, exact tangency
    angles $\theta \in \{\pi/6, 7\pi/6\}$ ($30^\circ, 210^\circ$) and
    $\theta \in \{5\pi/6, 11\pi/6\}$ ($150^\circ, 330^\circ$) on $[0, 2\pi)$, and degenerate 1D
    tangent line $\{ (2 h t, t) \mid t \in \mathbb{R} \}$ at $\theta_P = 7\pi/6$.
* **Second-order stability at $P$, collapse at $Q$, $\sqrt{\delta}$ amplification, and 4-sector
  monotonicity**:
  - `Papers.arxiv_2101_09616.greenCableSqLen_sub_rodSqLen`,
    `Papers.arxiv_2101_09616.blueCableSqLen_sub_rodSqLen`,
    `Papers.arxiv_2101_09616.greenCableSqLen_sub_at_P_of_rodSqLen_eq`,
    `Papers.arxiv_2101_09616.isolated_feasible_at_P`,
    `Papers.arxiv_2101_09616.green_curve_below_red_curve_at_P`,
    `Papers.arxiv_2101_09616.greenCableSqLen_sub_at_Q_of_rodSqLen_eq`,
    `Papers.arxiv_2101_09616.greenCableSqLen_le_at_Q_of_rodSqLen_eq`: exact trigonometric
    differences, strict isolation at $P$ ($+2\sqrt{3}$ second derivative), and quadratic collapse
    at $Q$ ($-2\sqrt{3}$ second derivative).
  - `Papers.arxiv_2101_09616.not_exists_feasible_near_P_of_neg_perturbation`,
    `Papers.arxiv_2101_09616.feasible_swinging_interval_near_P`,
    `Papers.arxiv_2101_09616.swinging_interval_width_and_sqrt_amplification`,
    `Papers.arxiv_2101_09616.sector_P_to_R_strictMono`,
    `Papers.arxiv_2101_09616.sector_Q_to_S_strictAnti`,
    `Papers.arxiv_2101_09616.sector_S_to_P_opposed_monotonicity`,
    `Papers.arxiv_2101_09616.sector_R_to_Q_opposed_monotonicity`: infeasibility for $\delta < 0$,
    $\sqrt{\delta}$ swinging-interval width $(2 / \sqrt{\sqrt{3}})\sqrt{\delta}$ and exact crossing
    pair for $\delta > 0$, and strict directional monotonicity on all four sectors.

## Source correspondence

* Section 6 opening (`Section6/section6.tex`, L1--35, Fig. 8, Eqs. (45)--(47)): `nineSegrityBase`,
  `nineSegrityTop`, `nineSegrityConfig`, `nineSegrityPairs`, `rodSqLen`, `rodHeight`,
  `sqDist_nineSegrityBase`, `sqDist_nineSegrityTop`, `not_collinear_nineSegrityConfig`,
  `nineSegrityPairs_distinctRod`, `two_mul_one_sub_cos_bounds`, `rodSqLen_rodHeight`,
  `rodHeight_four_pos`, `edgeModulus_nineSegrity_benchmark_four`.
* Subsection 6.1 (`Section6/section6.tex`, L36--83, Figs. 9--10, Eqs. (48)--(52)):
  `greenCableSqLen`, `blueCableSqLen`, `sqDist_rod_eq_rodSqLen`, `sqDist_nineSegrity_lateral_green`,
  `sqDist_top0_base1_eq_coord`, `coord_top0_base1_eq_blueCableSqLen`,
  `hasDerivAt_rodSqLen_theta`, `hasDerivAt_greenCableSqLen_theta`,
  `green_red_theta_deriv_eq_iff_Ico`, `two_mul_sin_seven_pi_div_six`,
  `two_mul_sin_seven_pi_div_six_add_two_pi_div_three`, `hasDerivAt_rod_and_green_theta_at_P`,
  `linearized_rod_green_at_P`, `greenCableSqLen_sub_at_P_of_rodSqLen_eq`, `isolated_feasible_at_P`,
  `green_curve_below_red_curve_at_P`, `greenCableSqLen_sub_at_Q_of_rodSqLen_eq`,
  `not_exists_feasible_near_P_of_neg_perturbation`, `feasible_swinging_interval_near_P`,
  `swinging_interval_width_and_sqrt_amplification`.
* Subsection 6.2 cylinder-unrolling analysis (`Section6/section6.tex`, L84--109, Figs. 11--13):
  `hasDerivAt_blueCableSqLen_theta`, `blue_red_theta_deriv_eq_iff_Ico`,
  `linearized_blue_at_P_along_tangent`, `sector_P_to_R_strictMono`,
  `sector_Q_to_S_strictAnti`, `sector_S_to_P_opposed_monotonicity`,
  `sector_R_to_Q_opposed_monotonicity`.

## Formalization Notes

* **Lateral cable sign in displayed squared-distance equation (`Section6/section6.tex` L41--44,
  `arXiv:2101.09616v4`)**: L41--43 states that the squared distance between $q_0 = (\cos\theta,
  \sin\theta, h)$ and $p_1 = (-1/2, \sqrt{3}/2, 0)$ satisfies $(\cos\theta + 1/2)^2 + (\sin\theta -
  \sqrt{3}/2)^2 + h^2 = 2 - 2\cos(\theta + 2\pi/3) + h^2$. Expanding the left-hand side gives
  $2 + \cos\theta - \sqrt{3}\sin\theta + h^2 = 2 - 2\cos(\theta - 2\pi/3) + h^2$
  (`blueCableSqLen θ h`), whereas $2 - 2\cos(\theta + 2\pi/3) + h^2$ (`greenCableSqLen θ h`) is the
  common squared length of the three actual lateral strings $(p_0, q_1)$, $(p_1, q_2)$, and
  $(p_2, q_0)$ of `nineSegrityPairs` (for $(p_2, q_0)$, the coordinate sum is $(\cos\theta + 1/2)^2
  + (\sin\theta + \sqrt{3}/2)^2 + h^2$). At $\theta = 7\pi/6$, $\|q_0 - p_1\|^2 = 2 + h^2$ while
  `greenCableSqLen (7 * Real.pi / 6) h = 2 - Real.sqrt 3 + h ^ 2`
  (`sqDist_top0_base1_seven_pi_div_six_ne_greenCableSqLen`), and the two expressions agree iff
  $\sin\theta = 0$ (`blueCableSqLen_eq_greenCableSqLen_iff`).
* **Prose point label in target-strip remark (`Section6/section6.tex` L108,
  `arXiv:2101.09616v4`)**: L108 writes "the strip $150^\circ < \theta < 210^\circ$ between $P$ and
  $Q$", whereas $Q$ denotes the $30^\circ$ ($\pi/6$) green-red tangency and $150^\circ$ ($5\pi/6$)
  is the blue-red tangency labeled $S$ on L106.
-/

@[expose] public section

open scoped InnerProductSpace BigOperators

namespace Papers.arxiv_2101_09616

/-! ### Trigonometric and `Fin 3` helpers -/

private lemma fin3_eq_zero_or_one_or_two (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  rcases i with ⟨_ | _ | _ | n, hn⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
  · omega

private lemma cos_two_pi_div_three : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
  ring

private lemma sin_two_pi_div_three : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]

private lemma cos_neg_two_pi_div_three : Real.cos (-2 * Real.pi / 3) = -1 / 2 := by
  rw [show -2 * Real.pi / 3 = -(2 * Real.pi / 3) by ring, Real.cos_neg, cos_two_pi_div_three]

private lemma sin_neg_two_pi_div_three : Real.sin (-2 * Real.pi / 3) = -Real.sqrt 3 / 2 := by
  rw [show -2 * Real.pi / 3 = -(2 * Real.pi / 3) by ring, Real.sin_neg, sin_two_pi_div_three]; ring

private lemma sq_sqrt_three : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

private lemma norm_sq_vec3 (x y z : ℝ) :
    ‖(!₂[x, y, z] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _),
    Fin.sum_univ_three]
  simp [Real.norm_eq_abs, sq_abs]

private lemma sub_vec3 (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    (!₂[x₁, y₁, z₁] : EuclideanSpace ℝ (Fin 3)) - !₂[x₂, y₂, z₂] =
      !₂[x₁ - x₂, y₁ - y₂, z₁ - z₂] := by
  ext c; fin_cases c <;> simp

private lemma cos_sin_sub_sq (α β z : ℝ) :
    (Real.cos α - Real.cos β) ^ 2 + (Real.sin α - Real.sin β) ^ 2 + z ^ 2 =
      2 * (1 - Real.cos (α - β)) + z ^ 2 := by
  rw [Real.cos_sub]; linear_combination Real.sin_sq_add_cos_sq α + Real.sin_sq_add_cos_sq β

private lemma one_sub_cos_eq_two_mul_sin_half_sq (x : ℝ) :
    1 - Real.cos x = 2 * Real.sin (x / 2) ^ 2 := by
  conv_lhs => rw [show x = 2 * (x / 2) by ring, Real.cos_two_mul]
  linear_combination -(2 : ℝ) * Real.sin_sq_add_cos_sq (x / 2)

private lemma abs_sin_le_abs_self (x : ℝ) : |Real.sin x| ≤ |x| := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx, abs_le]; refine ⟨?_, Real.sin_le hx⟩
    rcases le_or_gt x Real.pi with hpi | hpi
    · linarith [Real.sin_nonneg_of_nonneg_of_le_pi hx hpi]
    · linarith [Real.neg_one_le_sin x, Real.two_le_pi]
  · have hnx : 0 ≤ -x := neg_nonneg.mpr hx
    rw [← abs_neg x, ← abs_neg (Real.sin x), ← Real.sin_neg, abs_of_nonneg hnx, abs_le]
    refine ⟨?_, Real.sin_le hnx⟩
    rcases le_or_gt (-x) Real.pi with hpi | hpi
    · linarith [Real.sin_nonneg_of_nonneg_of_le_pi hnx hpi]
    · linarith [Real.neg_one_le_sin (-x), Real.two_le_pi]

/-! ### Part 1: Unit-cylinder 3-rod, 9-string geometry -/

/-- Equilateral base vertices $p_0, p_1, p_2 \in \mathbb{R}^3$ on the unit circle at $z = 0$. -/
noncomputable def nineSegrityBase : Fin 3 → EuclideanSpace ℝ (Fin 3) :=
  ![!₂[(1 : ℝ), 0, 0], !₂[(-1 / 2 : ℝ), Real.sqrt 3 / 2, 0], !₂[(-1 / 2 : ℝ), -Real.sqrt 3 / 2, 0]]

/-- Definitional unfolding of `nineSegrityBase`. -/
theorem nineSegrityBase_def :
    nineSegrityBase = ![!₂[(1 : ℝ), 0, 0], !₂[(-1 / 2 : ℝ), Real.sqrt 3 / 2, 0],
      !₂[(-1 / 2 : ℝ), -Real.sqrt 3 / 2, 0]] := rfl

/-- Evaluation of `nineSegrityBase` at vertex `0` ($p_0$). -/
@[simp, grind =] theorem nineSegrityBase_zero : nineSegrityBase 0 = !₂[(1 : ℝ), 0, 0] := rfl
/-- Evaluation of `nineSegrityBase` at vertex `1` ($p_1$). -/
@[simp, grind =]
theorem nineSegrityBase_one : nineSegrityBase 1 = !₂[(-1 / 2 : ℝ), Real.sqrt 3 / 2, 0] := rfl
/-- Evaluation of `nineSegrityBase` at vertex `2` ($p_2$). -/
@[simp, grind =]
theorem nineSegrityBase_two : nineSegrityBase 2 = !₂[(-1 / 2 : ℝ), -Real.sqrt 3 / 2, 0] := rfl

/-- Trigonometric form of base vertex $p_0 = (\cos 0, \sin 0, 0)$. -/
theorem nineSegrityBase_zero_eq_trig : nineSegrityBase 0 = !₂[Real.cos 0, Real.sin 0, 0] := by simp

/-- Trigonometric form of base vertex $p_1 = (\cos(2\pi/3), \sin(2\pi/3), 0)$. -/
theorem nineSegrityBase_one_eq_trig :
    nineSegrityBase 1 = !₂[Real.cos (2 * Real.pi / 3), Real.sin (2 * Real.pi / 3), 0] := by
  rw [nineSegrityBase_one, cos_two_pi_div_three, sin_two_pi_div_three]

/-- Trigonometric form of base vertex $p_2 = (\cos(-2\pi/3), \sin(-2\pi/3), 0)$. -/
theorem nineSegrityBase_two_eq_trig :
    nineSegrityBase 2 = !₂[Real.cos (-2 * Real.pi / 3), Real.sin (-2 * Real.pi / 3), 0] := by
  rw [nineSegrityBase_two, cos_neg_two_pi_div_three, sin_neg_two_pi_div_three]

/-- Every base vertex $p_i$ lies on the unit circle $x^2 + y^2 = 1$ in the plane $z = 0$. -/
theorem nineSegrityBase_unit_circle (i : Fin 3) :
    (nineSegrityBase i 0) ^ 2 + (nineSegrityBase i 1) ^ 2 = 1 ∧ nineSegrityBase i 2 = 0 := by
  rcases fin3_eq_zero_or_one_or_two i with rfl | rfl | rfl
  · simp
  · refine ⟨?_, by simp⟩
    simp only [nineSegrityBase_one, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination (1 / 4 : ℝ) * sq_sqrt_three
  · refine ⟨?_, by simp⟩
    simp only [nineSegrityBase_two, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination (1 / 4 : ℝ) * sq_sqrt_three

/-- Every base vertex $p_i$ has unit Euclidean norm $\|p_i\| = 1$. -/
theorem norm_nineSegrityBase (i : Fin 3) : ‖nineSegrityBase i‖ = 1 := by
  have hsq : ‖nineSegrityBase i‖ ^ 2 = 1 := by
    obtain ⟨hc, hz⟩ := nineSegrityBase_unit_circle i
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun c _ ↦ sq_nonneg _),
      Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]; rw [hz, hc]; ring
  nlinarith [norm_nonneg (nineSegrityBase i)]

/-- Distinct base vertices form an equilateral triangle with $\|p_i - p_j\|^2 = 3$. -/
theorem sqDist_nineSegrityBase {i j : Fin 3} (hij : i ≠ j) :
    ‖nineSegrityBase i - nineSegrityBase j‖ ^ 2 = 3 := by
  have h01 : ‖nineSegrityBase 0 - nineSegrityBase 1‖ ^ 2 = 3 := by
    rw [nineSegrityBase_zero, nineSegrityBase_one, sub_vec3, norm_sq_vec3]
    linear_combination (1 / 4 : ℝ) * sq_sqrt_three
  have h02 : ‖nineSegrityBase 0 - nineSegrityBase 2‖ ^ 2 = 3 := by
    rw [nineSegrityBase_zero, nineSegrityBase_two, sub_vec3, norm_sq_vec3]
    linear_combination (1 / 4 : ℝ) * sq_sqrt_three
  have h12 : ‖nineSegrityBase 1 - nineSegrityBase 2‖ ^ 2 = 3 := by
    rw [nineSegrityBase_one, nineSegrityBase_two, sub_vec3, norm_sq_vec3]
    linear_combination sq_sqrt_three
  rcases fin3_eq_zero_or_one_or_two i with rfl | rfl | rfl <;>
    rcases fin3_eq_zero_or_one_or_two j with rfl | rfl | rfl
  · exact (hij rfl).elim
  · exact h01
  · exact h02
  · rwa [norm_sub_rev]
  · exact (hij rfl).elim
  · exact h12
  · rwa [norm_sub_rev]
  · rwa [norm_sub_rev]
  · exact (hij rfl).elim

/-- Distinct base vertices lie at Euclidean distance $\sqrt{3}$ from one another. -/
theorem dist_nineSegrityBase {i j : Fin 3} (hij : i ≠ j) :
    ‖nineSegrityBase i - nineSegrityBase j‖ = Real.sqrt 3 := by
  rw [← Real.sqrt_sq (norm_nonneg _), sqDist_nineSegrityBase hij]

/-- Equilateral top vertices $q_0, q_1, q_2 \in \mathbb{R}^3$ on the unit cylinder at twist angle
$\theta$ and height $h$. -/
noncomputable def nineSegrityTop (θ h : ℝ) : Fin 3 → EuclideanSpace ℝ (Fin 3) :=
  ![!₂[Real.cos θ, Real.sin θ, h],
    !₂[Real.cos (θ + 2 * Real.pi / 3), Real.sin (θ + 2 * Real.pi / 3), h],
    !₂[Real.cos (θ - 2 * Real.pi / 3), Real.sin (θ - 2 * Real.pi / 3), h]]

/-- Definitional unfolding of `nineSegrityTop`. -/
theorem nineSegrityTop_def (θ h : ℝ) :
    nineSegrityTop θ h = ![!₂[Real.cos θ, Real.sin θ, h],
      !₂[Real.cos (θ + 2 * Real.pi / 3), Real.sin (θ + 2 * Real.pi / 3), h],
      !₂[Real.cos (θ - 2 * Real.pi / 3), Real.sin (θ - 2 * Real.pi / 3), h]] := rfl

/-- Evaluation of `nineSegrityTop θ h` at vertex `0` ($q_0$). -/
@[simp, grind =]
theorem nineSegrityTop_zero (θ h : ℝ) : nineSegrityTop θ h 0 = !₂[Real.cos θ, Real.sin θ, h] := rfl
/-- Evaluation of `nineSegrityTop θ h` at vertex `1` ($q_1$). -/
@[simp, grind =] theorem nineSegrityTop_one (θ h : ℝ) :
    nineSegrityTop θ h 1 = !₂[Real.cos (θ + 2 * Real.pi / 3), Real.sin (θ + 2 * Real.pi / 3), h] :=
  rfl
/-- Evaluation of `nineSegrityTop θ h` at vertex `2` ($q_2$). -/
@[simp, grind =] theorem nineSegrityTop_two (θ h : ℝ) :
    nineSegrityTop θ h 2 = !₂[Real.cos (θ - 2 * Real.pi / 3), Real.sin (θ - 2 * Real.pi / 3), h] :=
  rfl

/-- Every top vertex $q_i$ lies on the radius-$1$ cylinder $x^2 + y^2 = 1$ at height $z = h$. -/
theorem nineSegrityTop_unit_cylinder (θ h : ℝ) (i : Fin 3) :
    (nineSegrityTop θ h i 0) ^ 2 + (nineSegrityTop θ h i 1) ^ 2 = 1 ∧
      nineSegrityTop θ h i 2 = h := by
  rcases fin3_eq_zero_or_one_or_two i with rfl | rfl | rfl <;>
    exact ⟨by simp [Real.cos_sq_add_sin_sq], by simp⟩

/-- Distinct top vertices form an equilateral triangle with $\|q_i - q_j\|^2 = 3$. -/
theorem sqDist_nineSegrityTop (θ h : ℝ) {i j : Fin 3} (hij : i ≠ j) :
    ‖nineSegrityTop θ h i - nineSegrityTop θ h j‖ ^ 2 = 3 := by
  have h01 : ‖nineSegrityTop θ h 0 - nineSegrityTop θ h 1‖ ^ 2 = 3 := by
    rw [nineSegrityTop_zero, nineSegrityTop_one, sub_vec3, norm_sq_vec3, sub_self, cos_sin_sub_sq,
      show θ - (θ + 2 * Real.pi / 3) = -2 * Real.pi / 3 by ring, cos_neg_two_pi_div_three]; norm_num
  have h02 : ‖nineSegrityTop θ h 0 - nineSegrityTop θ h 2‖ ^ 2 = 3 := by
    rw [nineSegrityTop_zero, nineSegrityTop_two, sub_vec3, norm_sq_vec3, sub_self, cos_sin_sub_sq,
      show θ - (θ - 2 * Real.pi / 3) = 2 * Real.pi / 3 by ring, cos_two_pi_div_three]; norm_num
  have h12 : ‖nineSegrityTop θ h 1 - nineSegrityTop θ h 2‖ ^ 2 = 3 := by
    rw [nineSegrityTop_one, nineSegrityTop_two, sub_vec3, norm_sq_vec3, sub_self, cos_sin_sub_sq,
      show θ + 2 * Real.pi / 3 - (θ - 2 * Real.pi / 3) = 2 * Real.pi - 2 * Real.pi / 3 by ring,
      Real.cos_two_pi_sub, cos_two_pi_div_three]; norm_num
  rcases fin3_eq_zero_or_one_or_two i with rfl | rfl | rfl <;>
    rcases fin3_eq_zero_or_one_or_two j with rfl | rfl | rfl
  · exact (hij rfl).elim
  · exact h01
  · exact h02
  · rwa [norm_sub_rev]
  · exact (hij rfl).elim
  · exact h12
  · rwa [norm_sub_rev]
  · rwa [norm_sub_rev]
  · exact (hij rfl).elim

/-- Distinct top vertices lie at Euclidean distance $\sqrt{3}$ from one another. -/
theorem dist_nineSegrityTop (θ h : ℝ) {i j : Fin 3} (hij : i ≠ j) :
    ‖nineSegrityTop θ h i - nineSegrityTop θ h j‖ = Real.sqrt 3 := by
  rw [← Real.sqrt_sq (norm_nonneg _), sqDist_nineSegrityTop θ h hij]

/-- Six-vertex configuration $(p_0, q_0, p_1, q_1, p_2, q_2)$ of the unit-cylinder 9-segrity,
interleaving `rodEnd0 r = 2r` ($p_r$) and `rodEnd1 r = 2r + 1` ($q_r$) for each rod
$r \in \mathrm{Fin}\,3$. -/
noncomputable def nineSegrityConfig (θ h : ℝ) : Fin 6 → EuclideanSpace ℝ (Fin 3) :=
  ![nineSegrityBase 0, nineSegrityTop θ h 0, nineSegrityBase 1, nineSegrityTop θ h 1,
    nineSegrityBase 2, nineSegrityTop θ h 2]

/-- Definitional unfolding of `nineSegrityConfig`. -/
theorem nineSegrityConfig_def (θ h : ℝ) :
    nineSegrityConfig θ h = ![nineSegrityBase 0, nineSegrityTop θ h 0, nineSegrityBase 1,
      nineSegrityTop θ h 1, nineSegrityBase 2, nineSegrityTop θ h 2] := rfl

/-- Evaluation of `nineSegrityConfig θ h` at vertex `0` ($p_0$). -/
@[simp, grind =]
theorem nineSegrityConfig_zero (θ h : ℝ) : nineSegrityConfig θ h 0 = !₂[(1 : ℝ), 0, 0] := rfl
/-- Evaluation of `nineSegrityConfig θ h` at vertex `1` ($q_0$). -/
@[simp, grind =] theorem nineSegrityConfig_one (θ h : ℝ) :
    nineSegrityConfig θ h 1 = !₂[Real.cos θ, Real.sin θ, h] := rfl
/-- Evaluation of `nineSegrityConfig θ h` at vertex `2` ($p_1$). -/
@[simp, grind =] theorem nineSegrityConfig_two (θ h : ℝ) :
    nineSegrityConfig θ h 2 = !₂[(-1 / 2 : ℝ), Real.sqrt 3 / 2, 0] := rfl
/-- Evaluation of `nineSegrityConfig θ h` at vertex `3` ($q_1$). -/
@[simp, grind =] theorem nineSegrityConfig_three (θ h : ℝ) :
    nineSegrityConfig θ h 3 =
      !₂[Real.cos (θ + 2 * Real.pi / 3), Real.sin (θ + 2 * Real.pi / 3), h] := rfl
/-- Evaluation of `nineSegrityConfig θ h` at vertex `4` ($p_2$). -/
@[simp, grind =] theorem nineSegrityConfig_four (θ h : ℝ) :
    nineSegrityConfig θ h 4 = !₂[(-1 / 2 : ℝ), -Real.sqrt 3 / 2, 0] := rfl
/-- Evaluation of `nineSegrityConfig θ h` at vertex `5` ($q_2$). -/
@[simp, grind =] theorem nineSegrityConfig_five (θ h : ℝ) :
    nineSegrityConfig θ h 5 =
      !₂[Real.cos (θ - 2 * Real.pi / 3), Real.sin (θ - 2 * Real.pi / 3), h] := rfl

private lemma rodEnd0_fin3_eq :
    rodEnd0 (0 : Fin 3) = 0 ∧ rodEnd0 (1 : Fin 3) = 2 ∧ rodEnd0 (2 : Fin 3) = 4 :=
  ⟨Fin.ext (by simp), Fin.ext (by simp), Fin.ext (by simp)⟩

private lemma rodEnd1_fin3_eq :
    rodEnd1 (0 : Fin 3) = 1 ∧ rodEnd1 (1 : Fin 3) = 3 ∧ rodEnd1 (2 : Fin 3) = 5 :=
  ⟨Fin.ext (by simp), Fin.ext (by simp), Fin.ext (by simp)⟩

/-- First endpoint `rodEnd0 r` of rod `r` in `nineSegrityConfig θ h` is `nineSegrityBase r`. -/
@[simp, grind =]
theorem nineSegrityConfig_rodEnd0 (θ h : ℝ) (r : Fin 3) :
    nineSegrityConfig θ h (rodEnd0 r) = nineSegrityBase r := by
  rcases fin3_eq_zero_or_one_or_two r with rfl | rfl | rfl
  · rw [rodEnd0_fin3_eq.1, nineSegrityConfig_zero, nineSegrityBase_zero]
  · rw [rodEnd0_fin3_eq.2.1, nineSegrityConfig_two, nineSegrityBase_one]
  · rw [rodEnd0_fin3_eq.2.2, nineSegrityConfig_four, nineSegrityBase_two]

/-- Second endpoint `rodEnd1 r` of rod `r` in `nineSegrityConfig θ h` is
`nineSegrityTop θ h r`. -/
@[simp, grind =]
theorem nineSegrityConfig_rodEnd1 (θ h : ℝ) (r : Fin 3) :
    nineSegrityConfig θ h (rodEnd1 r) = nineSegrityTop θ h r := by
  rcases fin3_eq_zero_or_one_or_two r with rfl | rfl | rfl
  · rw [rodEnd1_fin3_eq.1, nineSegrityConfig_one, nineSegrityTop_zero]
  · rw [rodEnd1_fin3_eq.2.1, nineSegrityConfig_three, nineSegrityTop_one]
  · rw [rodEnd1_fin3_eq.2.2, nineSegrityConfig_five, nineSegrityTop_two]

/-- Whenever $h \ne 0$, all 6 vertices of `nineSegrityConfig θ h` are pairwise distinct. -/
theorem nineSegrityConfig_injective_of_ne_zero (θ : ℝ) {h : ℝ} (hh : h ≠ 0) :
    Function.Injective (nineSegrityConfig θ h) := by
  intro i j hij; by_contra hne
  rcases eq_rodEnd0_or_eq_rodEnd1 (n := 3) i with hi | hi <;>
    rcases eq_rodEnd0_or_eq_rodEnd1 (n := 3) j with hj | hj
  · rw [hi, hj, nineSegrityConfig_rodEnd0, nineSegrityConfig_rodEnd0] at hij
    have hsq := sqDist_nineSegrityBase (i := rodOfVertex (n := 3) i)
      (j := rodOfVertex (n := 3) j) fun hr ↦ hne (by rw [hi, hj, hr])
    rw [hij, sub_self, norm_zero] at hsq; norm_num at hsq
  · rw [hi, hj, nineSegrityConfig_rodEnd0, nineSegrityConfig_rodEnd1] at hij
    have hz := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hij
    rw [(nineSegrityBase_unit_circle _).2, (nineSegrityTop_unit_cylinder θ h _).2] at hz
    exact hh hz.symm
  · rw [hi, hj, nineSegrityConfig_rodEnd1, nineSegrityConfig_rodEnd0] at hij
    have hz := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hij
    rw [(nineSegrityTop_unit_cylinder θ h _).2, (nineSegrityBase_unit_circle _).2] at hz
    exact hh hz
  · rw [hi, hj, nineSegrityConfig_rodEnd1, nineSegrityConfig_rodEnd1] at hij
    have hsq := sqDist_nineSegrityTop θ h (i := rodOfVertex (n := 3) i)
      (j := rodOfVertex (n := 3) j) fun hr ↦ hne (by rw [hi, hj, hr])
    rw [hij, sub_self, norm_zero] at hsq; norm_num at hsq

/-- The 6 vertices of `nineSegrityConfig θ h` are non-collinear in $\mathbb{R}^3$ for every
$\theta$ and $h$, since the 3 base vertices already form a non-degenerate equilateral triangle. -/
theorem not_collinear_nineSegrityConfig (θ h : ℝ) :
    ¬ Collinear ℝ (Set.range (nineSegrityConfig θ h)) := by
  intro hcol; rw [collinear_iff_of_mem (Set.mem_range_self (0 : Fin 6))] at hcol
  obtain ⟨v, hv⟩ := hcol
  obtain ⟨r₁, hr₁⟩ := hv (nineSegrityConfig θ h 2) (Set.mem_range_self (2 : Fin 6))
  obtain ⟨r₂, hr₂⟩ := hv (nineSegrityConfig θ h 4) (Set.mem_range_self (4 : Fin 6))
  have h1x := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u 0) hr₁
  have h1y := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u 1) hr₁
  have h2x := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u 0) hr₂
  have h2y := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u 1) hr₂
  simp only [nineSegrityConfig_zero, nineSegrityConfig_two, nineSegrityConfig_four, vadd_eq_add,
    PiLp.add_apply, PiLp.smul_apply, PiLp.toLp_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one] at h1x h1y h2x h2y
  have hv0_ne : v 0 ≠ 0 := by intro hv0; rw [hv0] at h1x; norm_num at h1x
  have hr_eq : r₁ = r₂ := mul_right_cancel₀ hv0_ne (by linarith)
  rw [hr_eq] at h1y; linarith [show (0 : ℝ) < Real.sqrt 3 from Real.sqrt_pos.mpr (by norm_num)]

/-- Nine ordered string endpoint pairs $(i, j)$ ($i < j$, distinct rods) of the 3-rod 9-segrity,
representing $(p_0, p_1)$, $(p_0, p_2)$, $(p_0, q_1)$, $(p_1, p_2)$, $(p_1, q_2)$, $(q_0, p_2)$,
$(q_0, q_1)$, $(q_0, q_2)$, and $(q_1, q_2)$. -/
def nineSegrityPairs : Fin 9 → Fin 6 × Fin 6 :=
  ![(0, 2), (0, 4), (0, 3), (2, 4), (2, 5), (1, 4), (1, 3), (1, 5), (3, 5)]

/-- Definitional unfolding of `nineSegrityPairs`. -/
theorem nineSegrityPairs_def : nineSegrityPairs =
    ![(0, 2), (0, 4), (0, 3), (2, 4), (2, 5), (1, 4), (1, 3), (1, 5), (3, 5)] := rfl

/-- Evaluation of `nineSegrityPairs` at string `0` ($(p_0, p_1)$). -/
@[simp, grind =] theorem nineSegrityPairs_zero : nineSegrityPairs 0 = (0, 2) := rfl
/-- Evaluation of `nineSegrityPairs` at string `1` ($(p_0, p_2)$). -/
@[simp, grind =] theorem nineSegrityPairs_one : nineSegrityPairs 1 = (0, 4) := rfl
/-- Evaluation of `nineSegrityPairs` at string `2` ($(p_0, q_1)$). -/
@[simp, grind =] theorem nineSegrityPairs_two : nineSegrityPairs 2 = (0, 3) := rfl
/-- Evaluation of `nineSegrityPairs` at string `3` ($(p_1, p_2)$). -/
@[simp, grind =] theorem nineSegrityPairs_three : nineSegrityPairs 3 = (2, 4) := rfl
/-- Evaluation of `nineSegrityPairs` at string `4` ($(p_1, q_2)$). -/
@[simp, grind =] theorem nineSegrityPairs_four : nineSegrityPairs 4 = (2, 5) := rfl
/-- Evaluation of `nineSegrityPairs` at string `5` ($(q_0, p_2)$). -/
@[simp, grind =] theorem nineSegrityPairs_five : nineSegrityPairs 5 = (1, 4) := rfl
/-- Evaluation of `nineSegrityPairs` at string `6` ($(q_0, q_1)$). -/
@[simp, grind =] theorem nineSegrityPairs_six : nineSegrityPairs 6 = (1, 3) := rfl
/-- Evaluation of `nineSegrityPairs` at string `7` ($(q_0, q_2)$). -/
@[simp, grind =] theorem nineSegrityPairs_seven : nineSegrityPairs 7 = (1, 5) := rfl
/-- Evaluation of `nineSegrityPairs` at string `8` ($(q_1, q_2)$). -/
@[simp, grind =] theorem nineSegrityPairs_eight : nineSegrityPairs 8 = (3, 5) := rfl

/-- Every string pair in `nineSegrityPairs` joins endpoints on distinct rods with `e.1 < e.2`. -/
theorem nineSegrityPairs_distinctRod (k : Fin 9) :
    IsDistinctRodPair (n := 3) (nineSegrityPairs k) := by
  fin_cases k <;> simp [isDistinctRodPair_iff, nineSegrityPairs_def, Fin.ext_iff, val_rodOfVertex]

/-- The 9 unordered string pairs in `nineSegrityPairs` are pairwise distinct without repetition. -/
theorem nineSegrityPairs_sym2_injective :
    Function.Injective fun k : Fin 9 ↦ s((nineSegrityPairs k).1, (nineSegrityPairs k).2) := by
  intro k₁ k₂ h; fin_cases k₁ <;> fin_cases k₂ <;> simp [nineSegrityPairs_def] at h ⊢

/-! ### Part 2: Rod and lateral cable squared-length functions and sign discrepancy -/

/-- Squared rod length $2(1 - \cos\theta) + h^2$ on the unit cylinder. -/
noncomputable def rodSqLen (θ h : ℝ) : ℝ := 2 * (1 - Real.cos θ) + h ^ 2

/-- Definitional unfolding of `rodSqLen`. -/
theorem rodSqLen_def (θ h : ℝ) : rodSqLen θ h = 2 * (1 - Real.cos θ) + h ^ 2 := rfl

/-- Squared length $2(1 - \cos(\theta + 2\pi/3)) + h^2$ of the three 9-segrity lateral cables
$(p_0, q_1)$, $(p_1, q_2)$, and $(p_2, q_0)$ (green curves on the unrolled cylinder). -/
noncomputable def greenCableSqLen (θ h : ℝ) : ℝ := 2 * (1 - Real.cos (θ + 2 * Real.pi / 3)) + h ^ 2

/-- Definitional unfolding of `greenCableSqLen`. -/
theorem greenCableSqLen_def (θ h : ℝ) :
    greenCableSqLen θ h = 2 * (1 - Real.cos (θ + 2 * Real.pi / 3)) + h ^ 2 := rfl

/-- Squared length $2(1 - \cos(\theta - 2\pi/3)) + h^2$ of the opposite-chirality lateral pairs
$(p_1, q_0)$, $(p_2, q_1)$, and $(p_0, q_2)$ (blue curves on the unrolled cylinder). -/
noncomputable def blueCableSqLen (θ h : ℝ) : ℝ := 2 * (1 - Real.cos (θ - 2 * Real.pi / 3)) + h ^ 2

/-- Definitional unfolding of `blueCableSqLen`. -/
theorem blueCableSqLen_def (θ h : ℝ) :
    blueCableSqLen θ h = 2 * (1 - Real.cos (θ - 2 * Real.pi / 3)) + h ^ 2 := rfl

/-- Positive cylinder height $h(\theta, r) = \sqrt{r^2 - 2(1 - \cos\theta)}$ realizing rod length
$r \ge 2$ at twist angle $\theta$. -/
noncomputable def rodHeight (θ r : ℝ) : ℝ := Real.sqrt (r ^ 2 - 2 * (1 - Real.cos θ))

/-- Definitional unfolding of `rodHeight`. -/
theorem rodHeight_def (θ r : ℝ) : rodHeight θ r = Real.sqrt (r ^ 2 - 2 * (1 - Real.cos θ)) := rfl

/-- Coordinate expansion $(\cos\theta - 1)^2 + \sin^2\theta + h^2 = 2(1 - \cos\theta) + h^2$ of
$\|q_0 - p_0\|^2$. -/
theorem sqDist_top0_base0_coord (θ h : ℝ) :
    (Real.cos θ - 1) ^ 2 + Real.sin θ ^ 2 + h ^ 2 = rodSqLen θ h := by
  rw [rodSqLen_def]; linear_combination Real.sin_sq_add_cos_sq θ

/-- All three rods $(p_r, q_r)$ of `nineSegrityConfig θ h` have common squared Euclidean length
`rodSqLen θ h`. -/
theorem sqDist_rod_eq_rodSqLen (θ h : ℝ) (r : Fin 3) :
    ‖nineSegrityConfig θ h (rodEnd1 r) - nineSegrityConfig θ h (rodEnd0 r)‖ ^ 2 = rodSqLen θ h := by
  rw [nineSegrityConfig_rodEnd1, nineSegrityConfig_rodEnd0]
  rcases fin3_eq_zero_or_one_or_two r with rfl | rfl | rfl
  · rw [nineSegrityTop_zero, nineSegrityBase_zero, sub_vec3, norm_sq_vec3]
    simpa only [sub_zero] using sqDist_top0_base0_coord θ h
  · rw [nineSegrityTop_one, nineSegrityBase_one_eq_trig, sub_vec3, norm_sq_vec3, sub_zero,
      cos_sin_sub_sq, show θ + 2 * Real.pi / 3 - 2 * Real.pi / 3 = θ by ring, rodSqLen_def]
  · rw [nineSegrityTop_two, nineSegrityBase_two_eq_trig, sub_vec3, norm_sq_vec3, sub_zero,
      cos_sin_sub_sq, show θ - 2 * Real.pi / 3 - (-2 * Real.pi / 3) = θ by ring, rodSqLen_def]

/-- Squared `edgeModulus` of each rod `r` in `nineSegrityConfig θ h` equals `rodSqLen θ h`. -/
theorem edgeModulus_nineSegrity_rod_sq (θ h : ℝ) (r : Fin 3) :
    edgeModulus (nineSegrityConfig θ h) (rodEnd0 r) (rodEnd1 r) ^ 2 = rodSqLen θ h := by
  rw [edgeModulus_def, edgeVec_def, sqDist_rod_eq_rodSqLen]

/-- Universal horizontal bound $0 \le 2(1 - \cos\theta) \le 4$. -/
theorem two_mul_one_sub_cos_bounds (θ : ℝ) :
    0 ≤ 2 * (1 - Real.cos θ) ∧ 2 * (1 - Real.cos θ) ≤ 4 :=
  ⟨by linarith [Real.cos_le_one θ], by linarith [Real.neg_one_le_cos θ]⟩

/-- Whenever $r \ge 2$, `rodHeight θ r` satisfies `rodSqLen θ (rodHeight θ r) = r ^ 2` for every
twist angle $\theta$. -/
theorem rodSqLen_rodHeight (θ : ℝ) {r : ℝ} (hr : 2 ≤ r) :
    rodSqLen θ (rodHeight θ r) = r ^ 2 := by
  have hnonneg : 0 ≤ r ^ 2 - 2 * (1 - Real.cos θ) := by
    nlinarith [(two_mul_one_sub_cos_bounds θ).2]
  rw [rodSqLen_def, rodHeight_def, Real.sq_sqrt hnonneg]; ring

/-- Whenever $r > 2$, `rodHeight θ r` is strictly positive for every twist angle $\theta$. -/
theorem rodHeight_pos_of_two_lt (θ : ℝ) {r : ℝ} (hr : 2 < r) : 0 < rodHeight θ r := by
  rw [rodHeight_def]; exact Real.sqrt_pos.mpr (by nlinarith [(two_mul_one_sub_cos_bounds θ).2])

/-- For $r = 4$, `rodHeight θ 4` is strictly positive for all $\theta \in \mathbb{R}$. -/
theorem rodHeight_four_pos (θ : ℝ) : 0 < rodHeight θ 4 := rodHeight_pos_of_two_lt θ (by norm_num)

/-- For $r = 4$, `rodSqLen θ (rodHeight θ 4) = 4 ^ 2` for all $\theta \in \mathbb{R}$. -/
theorem rodSqLen_rodHeight_four (θ : ℝ) : rodSqLen θ (rodHeight θ 4) = 4 ^ 2 :=
  rodSqLen_rodHeight θ (by norm_num)

/-- Every rod of `nineSegrityConfig θ (rodHeight θ r)` ($r \ge 2$) has Euclidean length $r$. -/
theorem edgeModulus_nineSegrity_rod_rodHeight (θ : ℝ) {r : ℝ} (hr : 2 ≤ r) (j : Fin 3) :
    edgeModulus (nineSegrityConfig θ (rodHeight θ r)) (rodEnd0 j) (rodEnd1 j) = r := by
  have hsq : edgeModulus (nineSegrityConfig θ (rodHeight θ r)) (rodEnd0 j) (rodEnd1 j) ^ 2 =
      r ^ 2 := by rw [edgeModulus_nineSegrity_rod_sq, rodSqLen_rodHeight θ hr]
  rw [← Real.sqrt_sq (edgeModulus_nonneg _ _ _), hsq, Real.sqrt_sq (by linarith)]

/-- Specialization of the 4-unit rod length identity to the benchmark twist angles
$\theta = -100\pi/180$ ($-100^\circ$) and $\theta = 7\pi/6$ ($210^\circ$). -/
theorem edgeModulus_nineSegrity_benchmark_four (j : Fin 3) :
    edgeModulus (nineSegrityConfig (-100 * Real.pi / 180)
        (rodHeight (-100 * Real.pi / 180) 4)) (rodEnd0 j) (rodEnd1 j) = 4 ∧
      edgeModulus (nineSegrityConfig (7 * Real.pi / 6)
        (rodHeight (7 * Real.pi / 6) 4)) (rodEnd0 j) (rodEnd1 j) = 4 :=
  ⟨edgeModulus_nineSegrity_rod_rodHeight _ (by norm_num) j,
    edgeModulus_nineSegrity_rod_rodHeight _ (by norm_num) j⟩

/-- All three lateral cables $(p_0, q_1)$, $(p_1, q_2)$, and $(p_2, q_0)$ belonging to the
9-segrity have common squared length `greenCableSqLen θ h`. -/
theorem sqDist_nineSegrity_lateral_green (θ h : ℝ) :
    ‖nineSegrityTop θ h 1 - nineSegrityBase 0‖ ^ 2 = greenCableSqLen θ h ∧
      ‖nineSegrityTop θ h 2 - nineSegrityBase 1‖ ^ 2 = greenCableSqLen θ h ∧
      ‖nineSegrityTop θ h 0 - nineSegrityBase 2‖ ^ 2 = greenCableSqLen θ h := by
  refine ⟨?_, ?_, ?_⟩
  · rw [nineSegrityTop_one, nineSegrityBase_zero_eq_trig, sub_vec3, norm_sq_vec3, sub_zero,
      cos_sin_sub_sq, sub_zero, greenCableSqLen_def]
  · rw [nineSegrityTop_two, nineSegrityBase_one_eq_trig, sub_vec3, norm_sq_vec3, sub_zero,
      cos_sin_sub_sq,
      show θ - 2 * Real.pi / 3 - 2 * Real.pi / 3 = (θ + 2 * Real.pi / 3) - 2 * Real.pi by ring,
      Real.cos_sub_two_pi, greenCableSqLen_def]
  · rw [nineSegrityTop_zero, nineSegrityBase_two_eq_trig, sub_vec3, norm_sq_vec3, sub_zero,
      cos_sin_sub_sq, show θ - (-2 * Real.pi / 3) = θ + 2 * Real.pi / 3 by ring,
      greenCableSqLen_def]

/-- Coordinate expansion of $\|q_0 - p_2\|^2$ (the 9-segrity string joining $p_2$ and $q_0$),
yielding `greenCableSqLen θ h` with $+\sqrt{3}/2$ in the sine term. -/
theorem sqDist_top0_base2_coord_eq_greenCableSqLen (θ h : ℝ) :
    ‖nineSegrityTop θ h 0 - nineSegrityBase 2‖ ^ 2 =
      (Real.cos θ + 1 / 2) ^ 2 + (Real.sin θ + Real.sqrt 3 / 2) ^ 2 + h ^ 2 ∧
    (Real.cos θ + 1 / 2) ^ 2 + (Real.sin θ + Real.sqrt 3 / 2) ^ 2 + h ^ 2 =
      greenCableSqLen θ h := by
  have hcoord : ‖nineSegrityTop θ h 0 - nineSegrityBase 2‖ ^ 2 =
      (Real.cos θ + 1 / 2) ^ 2 + (Real.sin θ + Real.sqrt 3 / 2) ^ 2 + h ^ 2 := by
    rw [nineSegrityTop_zero, nineSegrityBase_two, sub_vec3, norm_sq_vec3]; ring
  exact ⟨hcoord, hcoord ▸ (sqDist_nineSegrity_lateral_green θ h).2.2⟩

/-- Squared `edgeModulus` of every string `k : Fin 9` in `nineSegrityPairs`: lateral cables
`2, 4, 5` have squared length `greenCableSqLen θ h`, while base (`0, 1, 3`) and top (`6, 7, 8`)
cables have squared length `3`. -/
theorem edgeModulus_nineSegrityPairs_sq (θ h : ℝ) (k : Fin 9) :
    edgeModulus (n := 3) (nineSegrityConfig θ h)
      (nineSegrityPairs k).1 (nineSegrityPairs k).2 ^ 2 =
      if k = 2 ∨ k = 4 ∨ k = 5 then greenCableSqLen θ h else 3 := by
  have hg := sqDist_nineSegrity_lateral_green θ h
  fin_cases k
  · simpa [edgeModulus_def, edgeVec_def] using sqDist_nineSegrityBase (i := 1) (j := 0) (by decide)
  · simpa [edgeModulus_def, edgeVec_def] using sqDist_nineSegrityBase (i := 2) (j := 0) (by decide)
  · simpa [edgeModulus_def, edgeVec_def] using hg.1
  · simpa [edgeModulus_def, edgeVec_def] using sqDist_nineSegrityBase (i := 2) (j := 1) (by decide)
  · simpa [edgeModulus_def, edgeVec_def] using hg.2.1
  · rw [edgeModulus_swap (n := 3)]; simpa [edgeModulus_def, edgeVec_def] using hg.2.2
  · simpa [edgeModulus_def, edgeVec_def] using
      sqDist_nineSegrityTop θ h (i := 1) (j := 0) (by decide)
  · simpa [edgeModulus_def, edgeVec_def] using
      sqDist_nineSegrityTop θ h (i := 2) (j := 0) (by decide)
  · simpa [edgeModulus_def, edgeVec_def] using
      sqDist_nineSegrityTop θ h (i := 2) (j := 1) (by decide)

/-- All three opposite-chirality lateral endpoint pairs $(p_1, q_0)$, $(p_2, q_1)$, and
$(p_0, q_2)$ have common squared length `blueCableSqLen θ h`. -/
theorem sqDist_nineSegrity_opposite_lateral_blue (θ h : ℝ) :
    ‖nineSegrityTop θ h 0 - nineSegrityBase 1‖ ^ 2 = blueCableSqLen θ h ∧
      ‖nineSegrityTop θ h 1 - nineSegrityBase 2‖ ^ 2 = blueCableSqLen θ h ∧
      ‖nineSegrityTop θ h 2 - nineSegrityBase 0‖ ^ 2 = blueCableSqLen θ h := by
  refine ⟨?_, ?_, ?_⟩
  · rw [nineSegrityTop_zero, nineSegrityBase_one_eq_trig, sub_vec3, norm_sq_vec3, sub_zero,
      cos_sin_sub_sq, blueCableSqLen_def]
  · rw [nineSegrityTop_one, nineSegrityBase_two_eq_trig, sub_vec3, norm_sq_vec3, sub_zero,
      cos_sin_sub_sq,
      show θ + 2 * Real.pi / 3 - (-2 * Real.pi / 3) = (θ - 2 * Real.pi / 3) + 2 * Real.pi by ring,
      Real.cos_add_two_pi, blueCableSqLen_def]
  · rw [nineSegrityTop_two, nineSegrityBase_zero_eq_trig, sub_vec3, norm_sq_vec3, sub_zero,
      cos_sin_sub_sq, sub_zero, blueCableSqLen_def]

/-- Coordinate form of the squared distance $\|q_0 - p_1\|^2$. -/
theorem sqDist_top0_base1_eq_coord (θ h : ℝ) :
    ‖nineSegrityTop θ h 0 - nineSegrityBase 1‖ ^ 2 =
      (Real.cos θ + 1 / 2) ^ 2 + (Real.sin θ - Real.sqrt 3 / 2) ^ 2 + h ^ 2 := by
  rw [nineSegrityTop_zero, nineSegrityBase_one, sub_vec3, norm_sq_vec3]; ring

/-- Exact trigonometric simplification of $(\cos\theta + 1/2)^2 + (\sin\theta - \sqrt{3}/2)^2 +
h^2$: it equals `blueCableSqLen θ h` ($2 - 2\cos(\theta - 2\pi/3) + h^2$) rather than
`greenCableSqLen θ h`. -/
theorem coord_top0_base1_eq_blueCableSqLen (θ h : ℝ) :
    (Real.cos θ + 1 / 2) ^ 2 + (Real.sin θ - Real.sqrt 3 / 2) ^ 2 + h ^ 2 = blueCableSqLen θ h := by
  rw [← sqDist_top0_base1_eq_coord]; exact (sqDist_nineSegrity_opposite_lateral_blue θ h).1

/-- Combined identity $\|q_0 - p_1\|^2 = \mathrm{blueCableSqLen}(\theta, h)$. -/
theorem sqDist_top0_base1_eq_blueCableSqLen (θ h : ℝ) :
    ‖nineSegrityTop θ h 0 - nineSegrityBase 1‖ ^ 2 = blueCableSqLen θ h :=
  (sqDist_nineSegrity_opposite_lateral_blue θ h).1

private lemma cos_seven_pi_div_six : Real.cos (7 * Real.pi / 6) = -Real.sqrt 3 / 2 := by
  rw [show 7 * Real.pi / 6 = Real.pi / 6 + Real.pi by ring, Real.cos_add_pi, Real.cos_pi_div_six]
  ring

private lemma sin_seven_pi_div_six : Real.sin (7 * Real.pi / 6) = -1 / 2 := by
  rw [show 7 * Real.pi / 6 = Real.pi / 6 + Real.pi by ring, Real.sin_add_pi, Real.sin_pi_div_six]
  ring

/-- Evaluation of `rodSqLen` at $\theta_P = 7\pi/6$ ($210^\circ$): $2 + \sqrt{3} + h^2$. -/
theorem rodSqLen_seven_pi_div_six (h : ℝ) :
    rodSqLen (7 * Real.pi / 6) h = 2 + Real.sqrt 3 + h ^ 2 := by
  rw [rodSqLen_def, cos_seven_pi_div_six]; ring

/-- Evaluation of `blueCableSqLen` at $\theta_P = 7\pi/6$: $2 + h^2$. -/
theorem blueCableSqLen_seven_pi_div_six (h : ℝ) :
    blueCableSqLen (7 * Real.pi / 6) h = 2 + h ^ 2 := by
  rw [blueCableSqLen_def, show 7 * Real.pi / 6 - 2 * Real.pi / 3 = Real.pi / 2 by ring,
    Real.cos_pi_div_two]; ring

/-- Evaluation of $\|q_0 - p_1\|^2$ at $\theta_P = 7\pi/6$: $2 + h^2$. -/
theorem sqDist_top0_base1_seven_pi_div_six (h : ℝ) :
    ‖nineSegrityTop (7 * Real.pi / 6) h 0 - nineSegrityBase 1‖ ^ 2 = 2 + h ^ 2 := by
  rw [sqDist_top0_base1_eq_blueCableSqLen, blueCableSqLen_seven_pi_div_six]

/-- Evaluation of `greenCableSqLen` at $\theta_P = 7\pi/6$: $2 - \sqrt{3} + h^2$. -/
theorem greenCableSqLen_seven_pi_div_six (h : ℝ) :
    greenCableSqLen (7 * Real.pi / 6) h = 2 - Real.sqrt 3 + h ^ 2 := by
  rw [greenCableSqLen_def,
    show 7 * Real.pi / 6 + 2 * Real.pi / 3 = 2 * Real.pi - Real.pi / 6 by ring,
    Real.cos_two_pi_sub, Real.cos_pi_div_six]; ring

/-- Concrete counterexample at $\theta = 7\pi/6$ ($210^\circ$) showing that $\|q_0 - p_1\|^2$ does
not equal `greenCableSqLen (7 * Real.pi / 6) h` for any height $h \in \mathbb{R}$. -/
theorem sqDist_top0_base1_seven_pi_div_six_ne_greenCableSqLen (h : ℝ) :
    ‖nineSegrityTop (7 * Real.pi / 6) h 0 - nineSegrityBase 1‖ ^ 2 ≠
      greenCableSqLen (7 * Real.pi / 6) h := by
  rw [sqDist_top0_base1_seven_pi_div_six, greenCableSqLen_seven_pi_div_six]
  linarith [show (0 : ℝ) < Real.sqrt 3 from Real.sqrt_pos.mpr (by norm_num)]

/-- Exact difference between the blue and green lateral cable squared-length functions:
`blueCableSqLen θ h - greenCableSqLen θ h = -2 * Real.sqrt 3 * Real.sin θ`. -/
theorem blueCableSqLen_sub_greenCableSqLen (θ h : ℝ) :
    blueCableSqLen θ h - greenCableSqLen θ h = -2 * Real.sqrt 3 * Real.sin θ := by
  rw [blueCableSqLen_def, greenCableSqLen_def, Real.cos_sub, Real.cos_add, cos_two_pi_div_three,
    sin_two_pi_div_three]; ring

/-- `blueCableSqLen θ h` and `greenCableSqLen θ h` coincide if and only if $\sin\theta = 0$. -/
theorem blueCableSqLen_eq_greenCableSqLen_iff (θ h : ℝ) :
    blueCableSqLen θ h = greenCableSqLen θ h ↔ Real.sin θ = 0 := by
  rw [← sub_eq_zero, blueCableSqLen_sub_greenCableSqLen, mul_eq_zero]
  have hne : -2 * Real.sqrt 3 ≠ 0 := by
    linarith [show (0 : ℝ) < Real.sqrt 3 from Real.sqrt_pos.mpr (by norm_num)]
  exact ⟨fun h ↦ h.resolve_left hne, fun h ↦ Or.inr h⟩

/-- $\|q_0 - p_1\|^2$ equals `greenCableSqLen θ h` if and only if $\sin\theta = 0$. -/
theorem sqDist_top0_base1_eq_greenCableSqLen_iff (θ h : ℝ) :
    ‖nineSegrityTop θ h 0 - nineSegrityBase 1‖ ^ 2 = greenCableSqLen θ h ↔ Real.sin θ = 0 := by
  rw [sqDist_top0_base1_eq_blueCableSqLen, blueCableSqLen_eq_greenCableSqLen_iff]

/-! ### Part 3: First-order partial derivatives, tangency classification, and linearization at $P$
-/

private lemma hasDerivAt_shifted_cos_sqLen (c θ h : ℝ) :
    HasDerivAt (fun t ↦ 2 * (1 - Real.cos (t + c)) + h ^ 2) (2 * Real.sin (θ + c)) θ := by
  have hshift : HasDerivAt (fun t ↦ t + c) (1 + 0) θ := (hasDerivAt_id θ).add (hasDerivAt_const θ c)
  have hd := (((hasDerivAt_const θ (1 : ℝ)).sub hshift.cos).const_mul 2).add
    (hasDerivAt_const θ (h ^ 2))
  have heq : 2 * (0 - (-Real.sin (θ + c) * (1 + 0))) + 0 = 2 * Real.sin (θ + c) := by ring
  rwa [heq] at hd

private lemma hasDerivAt_const_add_sq (a h : ℝ) : HasDerivAt (fun z ↦ a + z ^ 2) (2 * h) h := by
  have hd : HasDerivAt (fun z ↦ a + z ^ 2) (0 + ((2 : ℕ) : ℝ) * h ^ (2 - 1) * 1) h :=
    (hasDerivAt_const h a).add ((hasDerivAt_id h).pow 2)
  simpa only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one, zero_add] using hd

/-- Partial derivative of `rodSqLen` with respect to $\theta$: $2\sin\theta$. -/
theorem hasDerivAt_rodSqLen_theta (θ h : ℝ) :
    HasDerivAt (fun t ↦ rodSqLen t h) (2 * Real.sin θ) θ := by
  simpa only [rodSqLen_def, add_zero] using hasDerivAt_shifted_cos_sqLen 0 θ h

/-- Partial derivative of `rodSqLen` with respect to $h$: $2h$. -/
theorem hasDerivAt_rodSqLen_height (θ h : ℝ) : HasDerivAt (fun z ↦ rodSqLen θ z) (2 * h) h :=
  hasDerivAt_const_add_sq _ h

/-- Partial derivative of `greenCableSqLen` with respect to $\theta$: $2\sin(\theta + 2\pi/3)$. -/
theorem hasDerivAt_greenCableSqLen_theta (θ h : ℝ) :
    HasDerivAt (fun t ↦ greenCableSqLen t h) (2 * Real.sin (θ + 2 * Real.pi / 3)) θ :=
  hasDerivAt_shifted_cos_sqLen (2 * Real.pi / 3) θ h

/-- Partial derivative of `greenCableSqLen` with respect to $h$: $2h$. -/
theorem hasDerivAt_greenCableSqLen_height (θ h : ℝ) :
    HasDerivAt (fun z ↦ greenCableSqLen θ z) (2 * h) h :=
  hasDerivAt_const_add_sq _ h

/-- Partial derivative of `blueCableSqLen` with respect to $\theta$: $2\sin(\theta - 2\pi/3)$. -/
theorem hasDerivAt_blueCableSqLen_theta (θ h : ℝ) :
    HasDerivAt (fun t ↦ blueCableSqLen t h) (2 * Real.sin (θ - 2 * Real.pi / 3)) θ := by
  simpa only [blueCableSqLen_def, sub_eq_add_neg] using
    hasDerivAt_shifted_cos_sqLen (-(2 * Real.pi / 3)) θ h

/-- Partial derivative of `blueCableSqLen` with respect to $h$: $2h$. -/
theorem hasDerivAt_blueCableSqLen_height (θ h : ℝ) :
    HasDerivAt (fun z ↦ blueCableSqLen θ z) (2 * h) h :=
  hasDerivAt_const_add_sq _ h

private lemma green_sub_red_theta_deriv_factor (θ : ℝ) :
    2 * Real.sin (θ + 2 * Real.pi / 3) - 2 * Real.sin θ =
      -2 * Real.sqrt 3 * Real.sin (θ - Real.pi / 6) := by
  rw [Real.sin_add, Real.sin_sub, cos_two_pi_div_three, sin_two_pi_div_three,
    Real.cos_pi_div_six, Real.sin_pi_div_six]
  linear_combination (Real.sin θ) * sq_sqrt_three

private lemma blue_sub_red_theta_deriv_factor (θ : ℝ) :
    2 * Real.sin (θ - 2 * Real.pi / 3) - 2 * Real.sin θ =
      2 * Real.sqrt 3 * Real.sin (θ - 5 * Real.pi / 6) := by
  have hcos5 : Real.cos (5 * Real.pi / 6) = -Real.sqrt 3 / 2 := by
    rw [show 5 * Real.pi / 6 = Real.pi - Real.pi / 6 by ring, Real.cos_pi_sub, Real.cos_pi_div_six]
    ring
  have hsin5 : Real.sin (5 * Real.pi / 6) = 1 / 2 := by
    rw [show 5 * Real.pi / 6 = Real.pi - Real.pi / 6 by ring, Real.sin_pi_sub, Real.sin_pi_div_six]
  rw [Real.sin_sub, Real.sin_sub, cos_two_pi_div_three, sin_two_pi_div_three, hcos5, hsin5]
  linear_combination (Real.sin θ) * sq_sqrt_three

/-- Exact classification of green-red tangency angles in $[0, 2\pi)$:
$2\sin(\theta + 2\pi/3) = 2\sin\theta$ holds iff $\theta = \pi/6$ ($30^\circ$, point $Q$) or
$\theta = 7\pi/6$ ($210^\circ$, point $P$). -/
theorem green_red_theta_deriv_eq_iff_Ico {θ : ℝ} (hθ : θ ∈ Set.Ico 0 (2 * Real.pi)) :
    2 * Real.sin (θ + 2 * Real.pi / 3) = 2 * Real.sin θ ↔
      θ = Real.pi / 6 ∨ θ = 7 * Real.pi / 6 := by
  have hne : -2 * Real.sqrt 3 ≠ 0 := by
    linarith [show (0 : ℝ) < Real.sqrt 3 from Real.sqrt_pos.mpr (by norm_num)]
  rw [← sub_eq_zero, green_sub_red_theta_deriv_factor, mul_eq_zero]
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp (h.resolve_left hne)
    have hpi : 0 < Real.pi := Real.pi_pos
    have hlo : (-1 : ℤ) ≤ 6 * k := by
      exact_mod_cast (show (-1 : ℝ) ≤ 6 * (k : ℝ) by nlinarith [hθ.1, hk])
    have hhi : 6 * k < 11 := by
      exact_mod_cast (show 6 * (k : ℝ) < 11 by nlinarith [hθ.2, hk])
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · left; simp at hk; linarith
    · right; simp at hk; linarith
  · rintro (rfl | rfl) <;> right
    · simp
    · rw [show 7 * Real.pi / 6 - Real.pi / 6 = Real.pi by ring, Real.sin_pi]

/-- Exact classification of blue-red tangency angles in $[0, 2\pi)$:
$2\sin(\theta - 2\pi/3) = 2\sin\theta$ holds iff $\theta = 5\pi/6$ ($150^\circ$, point $S$) or
$\theta = 11\pi/6$ ($330^\circ$, point $R$). -/
theorem blue_red_theta_deriv_eq_iff_Ico {θ : ℝ} (hθ : θ ∈ Set.Ico 0 (2 * Real.pi)) :
    2 * Real.sin (θ - 2 * Real.pi / 3) = 2 * Real.sin θ ↔
      θ = 5 * Real.pi / 6 ∨ θ = 11 * Real.pi / 6 := by
  have hne : 2 * Real.sqrt 3 ≠ 0 := by positivity
  rw [← sub_eq_zero, blue_sub_red_theta_deriv_factor, mul_eq_zero]
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp (h.resolve_left hne)
    have hpi : 0 < Real.pi := Real.pi_pos
    have hlo : (-5 : ℤ) ≤ 6 * k := by
      exact_mod_cast (show (-5 : ℝ) ≤ 6 * (k : ℝ) by nlinarith [hθ.1, hk])
    have hhi : 6 * k < 7 := by
      exact_mod_cast (show 6 * (k : ℝ) < 7 by nlinarith [hθ.2, hk])
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · left; simp at hk; linarith
    · right; simp at hk; linarith
  · rintro (rfl | rfl) <;> right
    · simp
    · rw [show 11 * Real.pi / 6 - 5 * Real.pi / 6 = Real.pi by ring, Real.sin_pi]

/-- At $\theta_P = 7\pi/6$, the rod $\theta$-derivative $2\sin(7\pi/6)$ equals $-1$. -/
theorem two_mul_sin_seven_pi_div_six : 2 * Real.sin (7 * Real.pi / 6) = -1 := by
  rw [sin_seven_pi_div_six]; norm_num

/-- At $\theta_P = 7\pi/6$, the green cable $\theta$-derivative $2\sin(7\pi/6 + 2\pi/3)$ also
equals $-1$. -/
theorem two_mul_sin_seven_pi_div_six_add_two_pi_div_three :
    2 * Real.sin (7 * Real.pi / 6 + 2 * Real.pi / 3) = -1 := by
  rw [show 7 * Real.pi / 6 + 2 * Real.pi / 3 = 2 * Real.pi - Real.pi / 6 by ring,
    Real.sin_two_pi_sub, Real.sin_pi_div_six]; norm_num

/-- At $\theta_P = 7\pi/6$, both `rodSqLen` and `greenCableSqLen` have $\theta$-derivative equal
to $-1$. -/
theorem hasDerivAt_rod_and_green_theta_at_P (h : ℝ) :
    HasDerivAt (fun t ↦ rodSqLen t h) (-1) (7 * Real.pi / 6) ∧
      HasDerivAt (fun t ↦ greenCableSqLen t h) (-1) (7 * Real.pi / 6) :=
  ⟨two_mul_sin_seven_pi_div_six ▸ hasDerivAt_rodSqLen_theta (7 * Real.pi / 6) h,
    two_mul_sin_seven_pi_div_six_add_two_pi_div_three ▸
      hasDerivAt_greenCableSqLen_theta (7 * Real.pi / 6) h⟩

/-- Linearized degeneracy at $P$ ($\theta_P = 7\pi/6$): both the rod and green cable differentials
reduce to $-\delta\theta + 2 h\,\delta h$, so the linearized rod equality $-\delta\theta +
2 h\,\delta h = 0$ automatically implies the linearized green cable inequality
$-\delta\theta + 2 h\,\delta h \le 0$ along the 1D tangent line $\{(2 h t, t) \mid t \in
\mathbb{R}\}$. -/
theorem linearized_rod_green_at_P (h δθ δh : ℝ) :
    2 * Real.sin (7 * Real.pi / 6) * δθ + 2 * h * δh = -δθ + 2 * h * δh ∧
      2 * Real.sin (7 * Real.pi / 6 + 2 * Real.pi / 3) * δθ + 2 * h * δh = -δθ + 2 * h * δh ∧
      (-δθ + 2 * h * δh = 0 → -δθ + 2 * h * δh ≤ 0) ∧
      (-δθ + 2 * h * δh = 0 ↔ (δθ, δh) ∈ {(2 * h * t, t) | t : ℝ}) := by
  refine ⟨?_, ?_, fun heq ↦ le_of_eq heq, fun heq ↦ ⟨δh, Prod.ext (by linarith) rfl⟩, ?_⟩
  · rw [two_mul_sin_seven_pi_div_six]; ring
  · rw [two_mul_sin_seven_pi_div_six_add_two_pi_div_three]; ring
  · rintro ⟨t, ht⟩
    have h1 : 2 * h * t = δθ := congrArg Prod.fst ht
    have h2 : t = δh := congrArg Prod.snd ht
    rw [← h1, h2]; ring

/-- First-order directional behavior of the blue cable differential at $P$ ($\theta_P = 7\pi/6$)
along the rod-green tangent line $(\delta\theta, \delta h) = (2 h t, t)$: its linear variation is
$3\,\delta\theta$, blocking rightward motion ($\delta\theta > 0$) at first order while decreasing
for leftward motion ($\delta\theta < 0$). -/
theorem linearized_blue_at_P_along_tangent (h δθ δh : ℝ) (htan : -δθ + 2 * h * δh = 0) :
    2 * Real.sin (7 * Real.pi / 6 - 2 * Real.pi / 3) * δθ + 2 * h * δh = 3 * δθ ∧
      (0 < δθ → 0 < 2 * Real.sin (7 * Real.pi / 6 - 2 * Real.pi / 3) * δθ + 2 * h * δh) ∧
      (δθ < 0 → 2 * Real.sin (7 * Real.pi / 6 - 2 * Real.pi / 3) * δθ + 2 * h * δh < 0) := by
  have heval : 2 * Real.sin (7 * Real.pi / 6 - 2 * Real.pi / 3) * δθ + 2 * h * δh = 3 * δθ := by
    rw [show 7 * Real.pi / 6 - 2 * Real.pi / 3 = Real.pi / 2 by ring, Real.sin_pi_div_two]; linarith
  exact ⟨heval, fun hpos ↦ by linarith, fun hneg ↦ by linarith⟩

/-! ### Part 4: Second-order stability at $P$, collapse at $Q$, $\sqrt{\delta}$ amplification, and
4-sector monotonicity -/

/-- Exact trigonometric identity for the green-minus-red squared-length difference:
`greenCableSqLen θ h - rodSqLen θ h = 2 * Real.sqrt 3 * Real.sin (θ + Real.pi / 3)`. -/
theorem greenCableSqLen_sub_rodSqLen (θ h : ℝ) :
    greenCableSqLen θ h - rodSqLen θ h = 2 * Real.sqrt 3 * Real.sin (θ + Real.pi / 3) := by
  rw [greenCableSqLen_def, rodSqLen_def, Real.cos_add, Real.sin_add, cos_two_pi_div_three,
    sin_two_pi_div_three, Real.cos_pi_div_three, Real.sin_pi_div_three]
  linear_combination -(Real.cos θ) * sq_sqrt_three

/-- Exact trigonometric identity for the blue-minus-red squared-length difference:
`blueCableSqLen θ h - rodSqLen θ h = 2 * Real.sqrt 3 * Real.cos (θ + Real.pi / 6)`. -/
theorem blueCableSqLen_sub_rodSqLen (θ h : ℝ) :
    blueCableSqLen θ h - rodSqLen θ h = 2 * Real.sqrt 3 * Real.cos (θ + Real.pi / 6) := by
  rw [blueCableSqLen_def, rodSqLen_def, Real.cos_sub, Real.cos_add, cos_two_pi_div_three,
    sin_two_pi_div_three, Real.cos_pi_div_six, Real.sin_pi_div_six]
  linear_combination -(Real.cos θ) * sq_sqrt_three

/-- Exact nonlinear variation of `greenCableSqLen` along any constant-rod-length curve passing
through $P = (7\pi/6, h_P)$:
`greenCableSqLen θ h - greenCableSqLen (7 * Real.pi / 6) h_P =
2 * Real.sqrt 3 * (1 - Real.cos (θ - 7 * Real.pi / 6)) =
4 * Real.sqrt 3 * Real.sin ((θ - 7 * Real.pi / 6) / 2) ^ 2`. -/
theorem greenCableSqLen_sub_at_P_of_rodSqLen_eq {θ h h_P : ℝ}
    (hrod : rodSqLen θ h = rodSqLen (7 * Real.pi / 6) h_P) :
    greenCableSqLen θ h - greenCableSqLen (7 * Real.pi / 6) h_P =
        2 * Real.sqrt 3 * (1 - Real.cos (θ - 7 * Real.pi / 6)) ∧
      2 * Real.sqrt 3 * (1 - Real.cos (θ - 7 * Real.pi / 6)) =
        4 * Real.sqrt 3 * Real.sin ((θ - 7 * Real.pi / 6) / 2) ^ 2 := by
  have hdiff : greenCableSqLen θ h - greenCableSqLen (7 * Real.pi / 6) h_P =
      (greenCableSqLen θ h - rodSqLen θ h) -
        (greenCableSqLen (7 * Real.pi / 6) h_P - rodSqLen (7 * Real.pi / 6) h_P) := by linarith
  have hsinP : Real.sin (7 * Real.pi / 6 + Real.pi / 3) = -1 := by
    rw [show 7 * Real.pi / 6 + Real.pi / 3 = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi,
      Real.sin_pi_div_two]
  have hsinθ : Real.sin (θ + Real.pi / 3) = -Real.cos (θ - 7 * Real.pi / 6) := by
    rw [show θ + Real.pi / 3 = (θ - 7 * Real.pi / 6 + Real.pi / 2) + Real.pi by ring,
      Real.sin_add_pi, Real.sin_add_pi_div_two]
  refine ⟨?_, by rw [one_sub_cos_eq_two_mul_sin_half_sq]; ring⟩
  rw [hdiff, greenCableSqLen_sub_rodSqLen, greenCableSqLen_sub_rodSqLen, hsinθ, hsinP]; ring

/-- Global nonnegativity at $P$: along any constant-rod-length curve through $(7\pi/6, h_P)$,
`greenCableSqLen (7 * Real.pi / 6) h_P ≤ greenCableSqLen θ h`. -/
theorem greenCableSqLen_ge_at_P_of_rodSqLen_eq {θ h h_P : ℝ}
    (hrod : rodSqLen θ h = rodSqLen (7 * Real.pi / 6) h_P) :
    greenCableSqLen (7 * Real.pi / 6) h_P ≤ greenCableSqLen θ h := by
  obtain ⟨h1, h2⟩ := greenCableSqLen_sub_at_P_of_rodSqLen_eq hrod
  have hnn : 0 ≤ 4 * Real.sqrt 3 * Real.sin ((θ - 7 * Real.pi / 6) / 2) ^ 2 := by positivity
  linarith

private lemma four_sqrt3_sin_half_sq_pos {δθ : ℝ} (hne : 0 < |δθ|) (hlt : |δθ| < 2 * Real.pi) :
    0 < 4 * Real.sqrt 3 * Real.sin (δθ / 2) ^ 2 := by
  have habs := abs_lt.mp hlt
  have hsin_ne : Real.sin (δθ / 2) ≠ 0 := fun hs ↦ div_ne_zero (abs_pos.mp hne) two_ne_zero
    ((Real.sin_eq_zero_iff_of_lt_of_lt (by linarith) (by linarith)).mp hs)
  have hsq : 0 < Real.sin (δθ / 2) ^ 2 := sq_pos_of_ne_zero hsin_ne
  positivity

/-- Strict positivity at $P$: along any constant-rod-length curve through $(7\pi/6, h_P)$,
`greenCableSqLen (7 * Real.pi / 6) h_P < greenCableSqLen θ h` for every $\theta$ with
$0 < |\theta - 7\pi/6| < 2\pi$. -/
theorem greenCableSqLen_gt_at_P_of_rodSqLen_eq {θ h h_P : ℝ}
    (hrod : rodSqLen θ h = rodSqLen (7 * Real.pi / 6) h_P)
    (hne : 0 < |θ - 7 * Real.pi / 6|) (hlt : |θ - 7 * Real.pi / 6| < 2 * Real.pi) :
    greenCableSqLen (7 * Real.pi / 6) h_P < greenCableSqLen θ h := by
  obtain ⟨h1, h2⟩ := greenCableSqLen_sub_at_P_of_rodSqLen_eq hrod
  linarith [four_sqrt3_sin_half_sq_pos hne hlt]

/-- Strict second-order cylinder isolation at $P$: on $(-\pi + 7\pi/6, \pi + 7\pi/6)$, the
exact-tangency constraints `rodSqLen θ h = rodSqLen (7 * Real.pi / 6) h_P` and
`greenCableSqLen θ h ≤ greenCableSqLen (7 * Real.pi / 6) h_P` hold iff
$\theta = 7\pi/6$ and $h \in \{h_P, -h_P\}$ (hence uniquely $(7\pi/6, h_P)$ when $h, h_P \ge 0$). -/
theorem isolated_feasible_at_P (h_P : ℝ) {θ h : ℝ}
    (hθ : θ ∈ Set.Ioo (-Real.pi + 7 * Real.pi / 6) (Real.pi + 7 * Real.pi / 6)) :
    (rodSqLen θ h = rodSqLen (7 * Real.pi / 6) h_P ∧
        greenCableSqLen θ h ≤ greenCableSqLen (7 * Real.pi / 6) h_P) ↔
      θ = 7 * Real.pi / 6 ∧ (h = h_P ∨ h = -h_P) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨hrod, hgreen⟩
    have hθ_eq : θ = 7 * Real.pi / 6 := by
      by_contra hne
      have habs_lt : |θ - 7 * Real.pi / 6| < 2 * Real.pi :=
        abs_lt.mpr ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩
      linarith [greenCableSqLen_gt_at_P_of_rodSqLen_eq hrod
        (abs_pos.mpr (sub_ne_zero.mpr hne)) habs_lt]
    subst hθ_eq; rw [rodSqLen_def, rodSqLen_def] at hrod
    exact ⟨rfl, sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith)⟩
  · rintro ⟨rfl, rfl | rfl⟩
    · exact ⟨rfl, le_rfl⟩
    · exact ⟨by simp [rodSqLen_def], by simp [greenCableSqLen_def]⟩

/-- Geometric "green below red" inequality at $P$: for nonnegative heights $h_{\mathrm{red}},
h_{\mathrm{green}} \ge 0$ on the red and green level curves through $(7\pi/6, h_P)$, one has
$h_{\mathrm{green}} \le h_{\mathrm{red}}$, with strict inequality $h_{\mathrm{green}} <
h_{\mathrm{red}}$ whenever $0 < |\theta - 7\pi/6| < 2\pi$. -/
theorem green_curve_below_red_curve_at_P {θ h_P h_red h_green : ℝ}
    (hred_nn : 0 ≤ h_red) (hgreen_nn : 0 ≤ h_green)
    (hred : rodSqLen θ h_red = rodSqLen (7 * Real.pi / 6) h_P)
    (hgreen : greenCableSqLen θ h_green = greenCableSqLen (7 * Real.pi / 6) h_P) :
    h_green ≤ h_red ∧
      (0 < |θ - 7 * Real.pi / 6| → |θ - 7 * Real.pi / 6| < 2 * Real.pi → h_green < h_red) := by
  have hsq_diff : h_red ^ 2 - h_green ^ 2 =
      greenCableSqLen θ h_red - greenCableSqLen (7 * Real.pi / 6) h_P := by
    rw [← hgreen, greenCableSqLen_def, greenCableSqLen_def]; ring
  have hge := greenCableSqLen_ge_at_P_of_rodSqLen_eq hred
  refine ⟨by nlinarith, fun hpos hlt ↦ ?_⟩
  have hgt := greenCableSqLen_gt_at_P_of_rodSqLen_eq hred hpos hlt; nlinarith

private lemma hasDerivAt_two_sqrt3_cos_shifted (θ : ℝ) :
    HasDerivAt (fun t ↦ 2 * Real.sqrt 3 * Real.cos (t + Real.pi / 3))
      (-2 * Real.sqrt 3 * Real.sin (θ + Real.pi / 3)) θ := by
  have hshift : HasDerivAt (fun t ↦ t + Real.pi / 3) (1 + 0) θ :=
    (hasDerivAt_id θ).add (hasDerivAt_const θ (Real.pi / 3))
  have hd := hshift.cos.const_mul (2 * Real.sqrt 3)
  have heq : 2 * Real.sqrt 3 * (-Real.sin (θ + Real.pi / 3) * (1 + 0)) =
      -2 * Real.sqrt 3 * Real.sin (θ + Real.pi / 3) := by ring
  rwa [heq] at hd

/-- First and second derivatives of `θ ↦ greenCableSqLen θ (rodHeight θ r)` ($r \ge 2$) at
$\theta_P = 7\pi/6$: the first derivative vanishes and the second derivative is strictly positive
($2\sqrt{3} > 0$). -/
theorem hasDerivAt_greenCableSqLen_rodHeight_at_P {r : ℝ} (hr : 2 ≤ r) :
    HasDerivAt (fun θ ↦ greenCableSqLen θ (rodHeight θ r)) 0 (7 * Real.pi / 6) ∧
      HasDerivAt (fun θ ↦ 2 * Real.sqrt 3 * Real.cos (θ + Real.pi / 3))
        (2 * Real.sqrt 3) (7 * Real.pi / 6) ∧
      (∀ θ : ℝ, HasDerivAt (fun t ↦ greenCableSqLen t (rodHeight t r))
        (2 * Real.sqrt 3 * Real.cos (θ + Real.pi / 3)) θ) ∧
      0 < 2 * Real.sqrt 3 := by
  have hfun : (fun t ↦ greenCableSqLen t (rodHeight t r)) =
      fun t ↦ r ^ 2 + 2 * Real.sqrt 3 * Real.sin (t + Real.pi / 3) := by
    ext t; linarith [greenCableSqLen_sub_rodSqLen t (rodHeight t r), rodSqLen_rodHeight t hr]
  have hd1_all : ∀ θ : ℝ, HasDerivAt (fun t ↦ greenCableSqLen t (rodHeight t r))
      (2 * Real.sqrt 3 * Real.cos (θ + Real.pi / 3)) θ := fun θ ↦ by
    rw [hfun]
    have hshift : HasDerivAt (fun t ↦ t + Real.pi / 3) (1 + 0) θ :=
      (hasDerivAt_id θ).add (hasDerivAt_const θ (Real.pi / 3))
    have hd := (hasDerivAt_const θ (r ^ 2)).add (hshift.sin.const_mul (2 * Real.sqrt 3))
    have heq : 0 + 2 * Real.sqrt 3 * (Real.cos (θ + Real.pi / 3) * (1 + 0)) =
        2 * Real.sqrt 3 * Real.cos (θ + Real.pi / 3) := by ring
    rwa [heq] at hd
  have hcosP : Real.cos (7 * Real.pi / 6 + Real.pi / 3) = 0 := by
    rw [show 7 * Real.pi / 6 + Real.pi / 3 = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi,
      Real.cos_pi_div_two, neg_zero]
  have hsinP : Real.sin (7 * Real.pi / 6 + Real.pi / 3) = -1 := by
    rw [show 7 * Real.pi / 6 + Real.pi / 3 = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi,
      Real.sin_pi_div_two]
  have hd2 := hasDerivAt_two_sqrt3_cos_shifted (7 * Real.pi / 6)
  rw [hsinP, show -2 * Real.sqrt 3 * (-1) = 2 * Real.sqrt 3 by ring] at hd2
  exact ⟨by simpa [hcosP] using hd1_all (7 * Real.pi / 6), hd2, hd1_all, by positivity⟩

/-- Exact nonlinear variation of `greenCableSqLen` along any constant-rod-length curve passing
through $Q = (\pi/6, h_Q)$:
`greenCableSqLen θ h - greenCableSqLen (Real.pi / 6) h_Q =
2 * Real.sqrt 3 * (Real.cos (θ - Real.pi / 6) - 1) =
-4 * Real.sqrt 3 * Real.sin ((θ - Real.pi / 6) / 2) ^ 2`. -/
theorem greenCableSqLen_sub_at_Q_of_rodSqLen_eq {θ h h_Q : ℝ}
    (hrod : rodSqLen θ h = rodSqLen (Real.pi / 6) h_Q) :
    greenCableSqLen θ h - greenCableSqLen (Real.pi / 6) h_Q =
        2 * Real.sqrt 3 * (Real.cos (θ - Real.pi / 6) - 1) ∧
      2 * Real.sqrt 3 * (Real.cos (θ - Real.pi / 6) - 1) =
        -4 * Real.sqrt 3 * Real.sin ((θ - Real.pi / 6) / 2) ^ 2 := by
  have hdiff : greenCableSqLen θ h - greenCableSqLen (Real.pi / 6) h_Q =
      (greenCableSqLen θ h - rodSqLen θ h) -
        (greenCableSqLen (Real.pi / 6) h_Q - rodSqLen (Real.pi / 6) h_Q) := by linarith
  have hsinQ : Real.sin (Real.pi / 6 + Real.pi / 3) = 1 := by
    rw [show Real.pi / 6 + Real.pi / 3 = Real.pi / 2 by ring, Real.sin_pi_div_two]
  have hsinθ : Real.sin (θ + Real.pi / 3) = Real.cos (θ - Real.pi / 6) := by
    rw [show θ + Real.pi / 3 = (θ - Real.pi / 6) + Real.pi / 2 by ring, Real.sin_add_pi_div_two]
  refine ⟨?_, ?_⟩
  · rw [hdiff, greenCableSqLen_sub_rodSqLen, greenCableSqLen_sub_rodSqLen, hsinθ, hsinQ]; ring
  · linear_combination -(2 * Real.sqrt 3) * one_sub_cos_eq_two_mul_sin_half_sq (θ - Real.pi / 6)

/-- Quadratic collapse at $Q$ ($\theta_Q = \pi/6$): along any constant-rod-length curve through
$(\pi/6, h_Q)$, `greenCableSqLen θ h ≤ greenCableSqLen (Real.pi / 6) h_Q` holds for all $\theta$,
with strict inequality `<` whenever $0 < |\theta - \pi/6| < 2\pi$. -/
theorem greenCableSqLen_le_at_Q_of_rodSqLen_eq {θ h h_Q : ℝ}
    (hrod : rodSqLen θ h = rodSqLen (Real.pi / 6) h_Q) :
    greenCableSqLen θ h ≤ greenCableSqLen (Real.pi / 6) h_Q ∧
      (0 < |θ - Real.pi / 6| → |θ - Real.pi / 6| < 2 * Real.pi →
        greenCableSqLen θ h < greenCableSqLen (Real.pi / 6) h_Q) := by
  obtain ⟨h1, h2⟩ := greenCableSqLen_sub_at_Q_of_rodSqLen_eq hrod
  have hnn : 0 ≤ 4 * Real.sqrt 3 * Real.sin ((θ - Real.pi / 6) / 2) ^ 2 := by positivity
  exact ⟨by linarith, fun hne hlt ↦ by linarith [four_sqrt3_sin_half_sq_pos hne hlt]⟩

/-- Geometric "green above red" inequality at $Q$: for nonnegative heights $h_{\mathrm{red}},
h_{\mathrm{green}} \ge 0$ on the red and green level curves through $(\pi/6, h_Q)$, one has
$h_{\mathrm{red}} \le h_{\mathrm{green}}$ (with strict inequality for $0 < |\theta - \pi/6| <
2\pi$), and at $r \ge 2$ the second derivative of `θ ↦ greenCableSqLen θ (rodHeight θ r)` at
$\pi/6$ is $-2\sqrt{3} < 0$. -/
theorem green_curve_above_red_curve_and_second_deriv_at_Q {θ h_Q h_red h_green r : ℝ}
    (hred_nn : 0 ≤ h_red) (hgreen_nn : 0 ≤ h_green)
    (hred : rodSqLen θ h_red = rodSqLen (Real.pi / 6) h_Q)
    (hgreen : greenCableSqLen θ h_green = greenCableSqLen (Real.pi / 6) h_Q)
    (hr : 2 ≤ r) :
    h_red ≤ h_green ∧
      (0 < |θ - Real.pi / 6| → |θ - Real.pi / 6| < 2 * Real.pi → h_red < h_green) ∧
      HasDerivAt (fun t ↦ greenCableSqLen t (rodHeight t r)) 0 (Real.pi / 6) ∧
      HasDerivAt (fun t ↦ 2 * Real.sqrt 3 * Real.cos (t + Real.pi / 3))
        (-2 * Real.sqrt 3) (Real.pi / 6) ∧
      -2 * Real.sqrt 3 < 0 := by
  have hsq_diff : h_green ^ 2 - h_red ^ 2 =
      greenCableSqLen (Real.pi / 6) h_Q - greenCableSqLen θ h_red := by
    rw [← hgreen, greenCableSqLen_def, greenCableSqLen_def]; ring
  obtain ⟨hleQ, hltQ⟩ := greenCableSqLen_le_at_Q_of_rodSqLen_eq hred
  obtain ⟨-, -, hd1_all, hpos23⟩ := hasDerivAt_greenCableSqLen_rodHeight_at_P hr
  have hcosQ : Real.cos (Real.pi / 6 + Real.pi / 3) = 0 := by
    rw [show Real.pi / 6 + Real.pi / 3 = Real.pi / 2 by ring, Real.cos_pi_div_two]
  have hsinQ : Real.sin (Real.pi / 6 + Real.pi / 3) = 1 := by
    rw [show Real.pi / 6 + Real.pi / 3 = Real.pi / 2 by ring, Real.sin_pi_div_two]
  have hd2 := hasDerivAt_two_sqrt3_cos_shifted (Real.pi / 6)
  rw [hsinQ, mul_one] at hd2
  exact ⟨by nlinarith, fun hp hl ↦ by have := hltQ hp hl; nlinarith,
    by simpa [hcosQ] using hd1_all (Real.pi / 6), hd2, by linarith⟩

/-- Negative fabrication perturbation ($\delta < 0$, cable slightly too short): the constant-rod
and green-cable constraints near $P$ fail to meet anywhere on $\mathbb{R}^2$. -/
theorem not_exists_feasible_near_P_of_neg_perturbation (h_P : ℝ) {δ : ℝ} (hδ : δ < 0) :
    ¬ ∃ θ h : ℝ,
      rodSqLen θ h = rodSqLen (7 * Real.pi / 6) h_P ∧
        greenCableSqLen θ h ≤ greenCableSqLen (7 * Real.pi / 6) h_P + δ := by
  rintro ⟨θ, h, hrod, hgreen⟩; linarith [greenCableSqLen_ge_at_P_of_rodSqLen_eq hrod]

/-- Positive fabrication perturbation ($\delta > 0$, $r \ge 2$): every twist offset $\Delta\theta$
with $|\Delta\theta| \le \sqrt{\delta} / \sqrt{\sqrt{3}}$ yields a feasible cylinder configuration
$(7\pi/6 + \Delta\theta, \mathrm{rodHeight}(7\pi/6 + \Delta\theta, r))$ satisfying both the exact
rod-length equality $= r^2$ and the perturbed green cable inequality $\le c_P^2 + \delta$. -/
theorem feasible_swinging_interval_near_P {r δ Δθ : ℝ} (hr : 2 ≤ r) (hδ : 0 < δ)
    (hΔ : |Δθ| ≤ Real.sqrt δ / Real.sqrt (Real.sqrt 3)) :
    rodSqLen (7 * Real.pi / 6 + Δθ) (rodHeight (7 * Real.pi / 6 + Δθ) r) = r ^ 2 ∧
      greenCableSqLen (7 * Real.pi / 6 + Δθ) (rodHeight (7 * Real.pi / 6 + Δθ) r) ≤
        greenCableSqLen (7 * Real.pi / 6) (rodHeight (7 * Real.pi / 6) r) + δ := by
  have hrod1 := rodSqLen_rodHeight (7 * Real.pi / 6 + Δθ) hr
  have hrodP := rodSqLen_rodHeight (7 * Real.pi / 6) hr
  obtain ⟨heq1, heq2⟩ := greenCableSqLen_sub_at_P_of_rodSqLen_eq (hrod1.trans hrodP.symm)
  have heq := heq1.trans heq2
  rw [show 7 * Real.pi / 6 + Δθ - 7 * Real.pi / 6 = Δθ by ring] at heq
  have hsin_le : Real.sin (Δθ / 2) ^ 2 ≤ (Δθ / 2) ^ 2 := sq_le_sq.mpr (abs_sin_le_abs_self _)
  have hsqrt3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hΔ_sq : Δθ ^ 2 ≤ δ / Real.sqrt 3 := by
    have hsq := pow_le_pow_left₀ (abs_nonneg Δθ) hΔ 2
    rwa [sq_abs, div_pow, Real.sq_sqrt hδ.le, Real.sq_sqrt hsqrt3_pos.le] at hsq
  have hmul : 4 * Real.sqrt 3 * Real.sin (Δθ / 2) ^ 2 ≤ δ := calc
    4 * Real.sqrt 3 * Real.sin (Δθ / 2) ^ 2
        ≤ 4 * Real.sqrt 3 * (Δθ / 2) ^ 2 := mul_le_mul_of_nonneg_left hsin_le (by positivity)
    _ = Real.sqrt 3 * Δθ ^ 2 := by ring
    _ ≤ Real.sqrt 3 * (δ / Real.sqrt 3) := mul_le_mul_of_nonneg_left hΔ_sq hsqrt3_pos.le
    _ = δ := mul_div_cancel₀ δ hsqrt3_pos.ne'
  exact ⟨hrod1, by linarith⟩

/-- Amplification and exact double-crossing theorem near $P$: the guaranteed feasible swinging
interval $[7\pi/6 - \sqrt{\delta}/\sqrt{\sqrt{3}},\, 7\pi/6 + \sqrt{\delta}/\sqrt{\sqrt{3}}]$ has
width $(2 / \sqrt{\sqrt{3}})\sqrt{\delta} > 0$, satisfies $\delta < \sqrt{\delta}$ for all small
errors $0 < \delta < 1$, and whenever $0 < \delta \le 4\sqrt{3}$ the perturbed green and red curves
cross symmetrically at $7\pi/6 \pm \alpha$ for an exact crossing half-width
$\alpha \ge \sqrt{\delta}/\sqrt{\sqrt{3}}$. -/
theorem swinging_interval_width_and_sqrt_amplification {r δ : ℝ} (hr : 2 ≤ r) (hδ : 0 < δ) :
    ((7 * Real.pi / 6 + Real.sqrt δ / Real.sqrt (Real.sqrt 3)) -
        (7 * Real.pi / 6 - Real.sqrt δ / Real.sqrt (Real.sqrt 3)) =
      (2 / Real.sqrt (Real.sqrt 3)) * Real.sqrt δ) ∧
      0 < (2 / Real.sqrt (Real.sqrt 3)) * Real.sqrt δ ∧
      (δ < 1 → δ < Real.sqrt δ) ∧
      (δ ≤ 4 * Real.sqrt 3 →
        ∃ α : ℝ, Real.sqrt δ / Real.sqrt (Real.sqrt 3) ≤ α ∧ α ≤ Real.pi ∧
          greenCableSqLen (7 * Real.pi / 6 + α) (rodHeight (7 * Real.pi / 6 + α) r) =
            greenCableSqLen (7 * Real.pi / 6) (rodHeight (7 * Real.pi / 6) r) + δ ∧
          greenCableSqLen (7 * Real.pi / 6 - α) (rodHeight (7 * Real.pi / 6 - α) r) =
            greenCableSqLen (7 * Real.pi / 6) (rodHeight (7 * Real.pi / 6) r) + δ) := by
  have hsqrt3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_sqrt3_pos : 0 < Real.sqrt (Real.sqrt 3) := Real.sqrt_pos.mpr hsqrt3_pos
  have hsqrtδ_pos : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ
  refine ⟨by ring, by positivity, fun hlt1 ↦ ?_, fun hle4 ↦ ?_⟩
  · have hlt_sqrt : Real.sqrt δ < 1 := Real.sqrt_one ▸ Real.sqrt_lt_sqrt hδ.le hlt1
    calc δ = Real.sqrt δ * Real.sqrt δ := (Real.mul_self_sqrt hδ.le).symm
      _ < 1 * Real.sqrt δ := mul_lt_mul_of_pos_right hlt_sqrt hsqrtδ_pos
      _ = Real.sqrt δ := one_mul _
  · let s : ℝ := Real.sqrt (δ / (4 * Real.sqrt 3))
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (div_pos hδ (by positivity))
    have hs_le1 : s ≤ 1 :=
      Real.sqrt_one ▸ Real.sqrt_le_sqrt ((div_le_one (by positivity)).mpr hle4)
    let α : ℝ := 2 * Real.arcsin s
    have hα_nn : 0 ≤ Real.arcsin s := Real.arcsin_zero ▸ Real.arcsin_le_arcsin hs_pos.le
    have hα_le_pi : α ≤ Real.pi := by have := Real.arcsin_le_pi_div_two s; dsimp only [α]; linarith
    have hsin_half : Real.sin (α / 2) = s := by
      rw [show α / 2 = Real.arcsin s by dsimp only [α]; ring]
      exact Real.sin_arcsin (by linarith) hs_le1
    have hs_sq : 4 * Real.sqrt 3 * s ^ 2 = δ := by
      dsimp only [s]
      rw [Real.sq_sqrt (div_nonneg hδ.le (by positivity)), mul_div_cancel₀ _ (by positivity)]
    have hα_lower : Real.sqrt δ / Real.sqrt (Real.sqrt 3) ≤ α := by
      have hs_le_half : s ≤ α / 2 := hsin_half ▸ Real.sin_le (by dsimp only [α]; linarith)
      have h2s : 2 * s = Real.sqrt δ / Real.sqrt (Real.sqrt 3) := by
        dsimp only [s]; rw [Real.sqrt_div hδ.le,
          show (4 : ℝ) * Real.sqrt 3 = (2 * Real.sqrt (Real.sqrt 3)) ^ 2 by
            rw [mul_pow, Real.sq_sqrt hsqrt3_pos.le]; ring, Real.sqrt_sq (by positivity)]
        field_simp [hsqrt_sqrt3_pos.ne']
      linarith
    have hrodP := rodSqLen_rodHeight (7 * Real.pi / 6) hr
    have hcross_pos : greenCableSqLen (7 * Real.pi / 6 + α) (rodHeight (7 * Real.pi / 6 + α) r) =
        greenCableSqLen (7 * Real.pi / 6) (rodHeight (7 * Real.pi / 6) r) + δ := by
      obtain ⟨h1, h2⟩ := greenCableSqLen_sub_at_P_of_rodSqLen_eq
        ((rodSqLen_rodHeight (7 * Real.pi / 6 + α) hr).trans hrodP.symm)
      have h12 := h1.trans h2
      rw [show 7 * Real.pi / 6 + α - 7 * Real.pi / 6 = α by ring, hsin_half, hs_sq] at h12; linarith
    have hcross_neg : greenCableSqLen (7 * Real.pi / 6 - α) (rodHeight (7 * Real.pi / 6 - α) r) =
        greenCableSqLen (7 * Real.pi / 6) (rodHeight (7 * Real.pi / 6) r) + δ := by
      obtain ⟨h1, h2⟩ := greenCableSqLen_sub_at_P_of_rodSqLen_eq
        ((rodSqLen_rodHeight (7 * Real.pi / 6 - α) hr).trans hrodP.symm)
      have h12 := h1.trans h2
      rw [show (7 * Real.pi / 6 - α - 7 * Real.pi / 6) / 2 = -(α / 2) by ring, Real.sin_neg,
        neg_sq, hsin_half, hs_sq] at h12; linarith
    exact ⟨α, hα_lower, hα_le_pi, hcross_pos, hcross_neg⟩

private lemma green_lt_of_sin_lt {θ₁ h₁ θ₂ h₂ : ℝ} (hrod : rodSqLen θ₁ h₁ = rodSqLen θ₂ h₂)
    (hsin : Real.sin (θ₁ + Real.pi / 3) < Real.sin (θ₂ + Real.pi / 3)) :
    greenCableSqLen θ₁ h₁ < greenCableSqLen θ₂ h₂ := by
  have h1 := greenCableSqLen_sub_rodSqLen θ₁ h₁
  have h2 := greenCableSqLen_sub_rodSqLen θ₂ h₂
  have hpos : (0 : ℝ) < 2 * Real.sqrt 3 := by positivity
  nlinarith

private lemma blue_lt_of_cos_lt {θ₁ h₁ θ₂ h₂ : ℝ} (hrod : rodSqLen θ₁ h₁ = rodSqLen θ₂ h₂)
    (hcos : Real.cos (θ₁ + Real.pi / 6) < Real.cos (θ₂ + Real.pi / 6)) :
    blueCableSqLen θ₁ h₁ < blueCableSqLen θ₂ h₂ := by
  have h1 := blueCableSqLen_sub_rodSqLen θ₁ h₁
  have h2 := blueCableSqLen_sub_rodSqLen θ₂ h₂
  have hpos : (0 : ℝ) < 2 * Real.sqrt 3 := by positivity
  nlinarith

/-- Directional monotonicity on $[7\pi/6, 11\pi/6]$ ($P$ to $R$, $210^\circ$ to $330^\circ$):
along any constant-rod-length curve with $\theta_1 < \theta_2$, both green and blue cable squared
lengths strictly increase with $\theta$, so leftward motion ($\theta_2 \to \theta_1$) strictly
slackens both families of lateral cables. -/
theorem sector_P_to_R_strictMono {θ₁ h₁ θ₂ h₂ : ℝ}
    (hθ₁ : θ₁ ∈ Set.Icc (7 * Real.pi / 6) (11 * Real.pi / 6))
    (hθ₂ : θ₂ ∈ Set.Icc (7 * Real.pi / 6) (11 * Real.pi / 6))
    (hlt : θ₁ < θ₂) (hrod : rodSqLen θ₁ h₁ = rodSqLen θ₂ h₂) :
    greenCableSqLen θ₁ h₁ < greenCableSqLen θ₂ h₂ ∧
      blueCableSqLen θ₁ h₁ < blueCableSqLen θ₂ h₂ := by
  refine ⟨green_lt_of_sin_lt hrod ?_, blue_lt_of_cos_lt hrod ?_⟩
  · rw [show θ₁ + Real.pi / 3 = (θ₁ - 5 * Real.pi / 3) + 2 * Real.pi by ring,
      show θ₂ + Real.pi / 3 = (θ₂ - 5 * Real.pi / 3) + 2 * Real.pi by ring,
      Real.sin_add_two_pi, Real.sin_add_two_pi]
    exact Real.sin_lt_sin_of_lt_of_le_pi_div_two
      (by linarith [hθ₁.1, Real.pi_pos]) (by linarith [hθ₂.2, Real.pi_pos]) (by linarith)
  · rw [show θ₁ + Real.pi / 6 = 2 * Real.pi - (11 * Real.pi / 6 - θ₁) by ring,
      show θ₂ + Real.pi / 6 = 2 * Real.pi - (11 * Real.pi / 6 - θ₂) by ring,
      Real.cos_two_pi_sub, Real.cos_two_pi_sub]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi
      (by linarith [hθ₂.2]) (by linarith [hθ₁.1, Real.pi_pos]) (by linarith)

/-- Directional monotonicity on $[\pi/6, 5\pi/6]$ ($Q$ to $S$, $30^\circ$ to $150^\circ$): along
any constant-rod-length curve with $\theta_1 < \theta_2$, both green and blue cable squared lengths
strictly decrease with $\theta$, so rightward motion ($\theta_1 \to \theta_2$) strictly slackens
both families of lateral cables. -/
theorem sector_Q_to_S_strictAnti {θ₁ h₁ θ₂ h₂ : ℝ}
    (hθ₁ : θ₁ ∈ Set.Icc (Real.pi / 6) (5 * Real.pi / 6))
    (hθ₂ : θ₂ ∈ Set.Icc (Real.pi / 6) (5 * Real.pi / 6))
    (hlt : θ₁ < θ₂) (hrod : rodSqLen θ₁ h₁ = rodSqLen θ₂ h₂) :
    greenCableSqLen θ₂ h₂ < greenCableSqLen θ₁ h₁ ∧
      blueCableSqLen θ₂ h₂ < blueCableSqLen θ₁ h₁ := by
  refine ⟨green_lt_of_sin_lt hrod.symm ?_, blue_lt_of_cos_lt hrod.symm ?_⟩
  · rw [show θ₁ + Real.pi / 3 = Real.pi - (2 * Real.pi / 3 - θ₁) by ring,
      show θ₂ + Real.pi / 3 = Real.pi - (2 * Real.pi / 3 - θ₂) by ring,
      Real.sin_pi_sub, Real.sin_pi_sub]
    exact Real.sin_lt_sin_of_lt_of_le_pi_div_two
      (by linarith [hθ₂.2, Real.pi_pos]) (by linarith [hθ₁.1, Real.pi_pos]) (by linarith)
  · exact Real.cos_lt_cos_of_nonneg_of_le_pi
      (by linarith [hθ₁.1, Real.pi_pos]) (by linarith [hθ₂.2]) (by linarith)

/-- Opposed directional monotonicity on the target strip $[5\pi/6, 7\pi/6]$ ($S$ to $P$,
$150^\circ$ to $210^\circ$): along any constant-rod-length curve with $\theta_1 < \theta_2$,
`greenCableSqLen` strictly decreases while `blueCableSqLen` strictly increases, so green cables
block leftward motion ($\theta_2 \to \theta_1$) while blue cables block rightward motion
($\theta_1 \to \theta_2$). -/
theorem sector_S_to_P_opposed_monotonicity {θ₁ h₁ θ₂ h₂ : ℝ}
    (hθ₁ : θ₁ ∈ Set.Icc (5 * Real.pi / 6) (7 * Real.pi / 6))
    (hθ₂ : θ₂ ∈ Set.Icc (5 * Real.pi / 6) (7 * Real.pi / 6))
    (hlt : θ₁ < θ₂) (hrod : rodSqLen θ₁ h₁ = rodSqLen θ₂ h₂) :
    greenCableSqLen θ₂ h₂ < greenCableSqLen θ₁ h₁ ∧
      blueCableSqLen θ₁ h₁ < blueCableSqLen θ₂ h₂ := by
  refine ⟨green_lt_of_sin_lt hrod.symm ?_, blue_lt_of_cos_lt hrod ?_⟩
  · rw [show θ₁ + Real.pi / 3 = Real.pi - (2 * Real.pi / 3 - θ₁) by ring,
      show θ₂ + Real.pi / 3 = Real.pi - (2 * Real.pi / 3 - θ₂) by ring,
      Real.sin_pi_sub, Real.sin_pi_sub]
    exact Real.sin_lt_sin_of_lt_of_le_pi_div_two
      (by linarith [hθ₂.2, Real.pi_pos]) (by linarith [hθ₁.1, Real.pi_pos]) (by linarith)
  · rw [show θ₁ + Real.pi / 6 = 2 * Real.pi - (11 * Real.pi / 6 - θ₁) by ring,
      show θ₂ + Real.pi / 6 = 2 * Real.pi - (11 * Real.pi / 6 - θ₂) by ring,
      Real.cos_two_pi_sub, Real.cos_two_pi_sub]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi
      (by linarith [hθ₂.2, Real.pi_pos]) (by linarith [hθ₁.1]) (by linarith)

/-- Complementary fourth-sector monotonicity on $[11\pi/6, 13\pi/6]$ ($R$ to $Q + 2\pi$,
$330^\circ$ to $390^\circ$): along any constant-rod-length curve with $\theta_1 < \theta_2$,
`greenCableSqLen` strictly increases while `blueCableSqLen` strictly decreases. -/
theorem sector_R_to_Q_opposed_monotonicity {θ₁ h₁ θ₂ h₂ : ℝ}
    (hθ₁ : θ₁ ∈ Set.Icc (11 * Real.pi / 6) (13 * Real.pi / 6))
    (hθ₂ : θ₂ ∈ Set.Icc (11 * Real.pi / 6) (13 * Real.pi / 6))
    (hlt : θ₁ < θ₂) (hrod : rodSqLen θ₁ h₁ = rodSqLen θ₂ h₂) :
    greenCableSqLen θ₁ h₁ < greenCableSqLen θ₂ h₂ ∧
      blueCableSqLen θ₂ h₂ < blueCableSqLen θ₁ h₁ := by
  refine ⟨green_lt_of_sin_lt hrod ?_, blue_lt_of_cos_lt hrod.symm ?_⟩
  · rw [show θ₁ + Real.pi / 3 = (θ₁ - 5 * Real.pi / 3) + 2 * Real.pi by ring,
      show θ₂ + Real.pi / 3 = (θ₂ - 5 * Real.pi / 3) + 2 * Real.pi by ring,
      Real.sin_add_two_pi, Real.sin_add_two_pi]
    exact Real.sin_lt_sin_of_lt_of_le_pi_div_two
      (by linarith [hθ₁.1, Real.pi_pos]) (by linarith [hθ₂.2, Real.pi_pos]) (by linarith)
  · rw [show θ₁ + Real.pi / 6 = (θ₁ - 11 * Real.pi / 6) + 2 * Real.pi by ring,
      show θ₂ + Real.pi / 6 = (θ₂ - 11 * Real.pi / 6) + 2 * Real.pi by ring,
      Real.cos_add_two_pi, Real.cos_add_two_pi]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi
      (by linarith [hθ₁.1]) (by linarith [hθ₂.2, Real.pi_pos]) (by linarith)

end Papers.arxiv_2101_09616
