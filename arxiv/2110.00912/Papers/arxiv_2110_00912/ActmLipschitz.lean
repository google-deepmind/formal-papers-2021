module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian A. Nugroho, Suyash C. Vishnoi,
   Ahmad F. Taha, Christian G. Claudel, and Taposh Banerjee, "Where Should Traffic Sensors Be
   Placed on Highways?", arXiv:2110.00912 (v1), https://arxiv.org/abs/2110.00912. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2110_00912.ActmStateSpace
public import Papers.arxiv_2110_00912.ObserverError

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Analytical Lipschitz Constant of the ACTM Highway Nonlinearity

Formalization of the analytical Lipschitz continuity proof and closed-form Lipschitz constant
$\gamma_l$ for the stacked ACTM traffic-density nonlinearity $f(x, u)$ across all seven mainline
and ramp segment categories under standard Lean axioms, together with input-Lipschitz and joint
$(x, u)$ Lipschitz continuity bounds.

## Main declarations

- **Elementary absolute-value and two-coordinate Euclidean inequalities**:
  `abs_abs_sub_abs_le_abs_sub`, `abs_add_le_abs_add_abs`, `abs_sub_le_abs_add_abs`,
  `abs_add_abs_le_sqrt_two_mul_sqrt_sq`, `abs_sub_add_abs_sub_le_sqrt_two_mul_norm`.
- **Worked $f_{1,i}$ Lipschitz derivation on on-ramp mainline segments**:
  `abs_actmNonlinBlockNat_onRamp_zero_sub_le_coord`,
  `abs_actmNonlinBlockNat_onRamp_zero_sub_le`.
- **Seven-category block Lipschitz constants $\gamma_i$ and block bounds**:
  `actmBlockLipschitzConst`, `actmBlockLipschitzConst_def`,
  `actmBlockLipschitzConst_noRamp_zero`, `actmBlockLipschitzConst_noRamp_last`,
  `actmBlockLipschitzConst_noRamp_interior`, `actmBlockLipschitzConst_onRamp`,
  `actmBlockLipschitzConst_offRamp`, `actmBlockLipschitzConst_onRampCell`,
  `actmBlockLipschitzConst_offRampCell`, `actmBlockLipschitzConst_pos`,
  `actmBlockLipschitzConst_nonneg`, `sum_abs_actmNonlinBlock_sub_le`,
  `sum_sq_actmNonlinBlock_sub_le`.
- **Global ACTM Lipschitz constant $\gamma_l$, explicit 7-part formula, and joint bounds**:
  `actmLipschitzConst`, `actmLipschitzConst_def`, `actmLipschitzConst_pos`,
  `actmLipschitzConst_nonneg`, `actmLipschitzConst_eq_formula`,
  `norm_actmNonlinMap_sub_state_le`, `isUniformStateLipschitz_actmNonlinMap`,
  `isUniformStateLipschitzOn_actmNonlinMap`, `norm_actmNonlinMap_sub_input_le`,
  `norm_actmNonlinMap_sub_le`, `continuous_actmNonlinMap`, `continuous_actmNextState`.

## Source correspondence

In `arXiv:2110.00912v4`:
- Section `\ref{sec:observer_design}`, Proposition 2 (``,
  `\eqref{eq:Lipschitz_function_form}`):
  `actmLipschitzConst`, `actmLipschitzConst_eq_formula`,
  `isUniformStateLipschitz_actmNonlinMap`, `isUniformStateLipschitzOn_actmNonlinMap`.
- Appendix `\ref{apdx:calc_lipschitz_constant}`:
  - Elementary inequalities `\eqref{eq:ineq1}`–`\eqref{eq:ineq3}`:
    `abs_abs_sub_abs_le_abs_sub`, `abs_add_le_abs_add_abs`, `abs_sub_le_abs_add_abs`,
    `abs_add_abs_le_sqrt_two_mul_sqrt_sq`, `abs_sub_add_abs_sub_le_sqrt_two_mul_norm`.
  - Worked derivation for $f_{1,i}$ on $i \in \Omega_I$ (lines 1323–1362):
    `abs_actmNonlinBlockNat_onRamp_zero_sub_le_coord`,
    `abs_actmNonlinBlockNat_onRamp_zero_sub_le`.
  - Seven-category block constants $\gamma_i$ (lines 1372–1405) and
    `\eqref{eq:Lipschitz_constant}`:
    `actmBlockLipschitzConst`, `sum_abs_actmNonlinBlock_sub_le`,
    `sum_sq_actmNonlinBlock_sub_le`, `actmLipschitzConst_eq_formula`.

## Formalization Notes

In Section `\ref{sec:observer_design}`, Proposition 2 (``) states in
prose that "$f(\cdot)$ is Lipschitz continuous in $x$ and $u$ with the Lipschitz constant
$\gamma_l$", referring to uniform state-Lipschitz continuity over $(x, u) \in \mathcal{X} \times
\mathcal{U}$ in the sense of Definition 2 (`\eqref{eq:lipschitz}`,
$\|f(x, u) - f(\hat{x}, u)\|_2 \le \gamma_l \|x - \hat{x}\|_2$ for fixed $u$), as derived in
Appendix `\ref{apdx:calc_lipschitz_constant}`. In addition to establishing global and regional
uniform state-Lipschitz continuity with constant $\gamma_l$, this module also proves explicit
input-Lipschitz continuity (`norm_actmNonlinMap_sub_input_le`) and joint $(x, u)$ Lipschitz
continuity (`norm_actmNonlinMap_sub_le`).
-/

public section

namespace Papers.arxiv_2110_00912

open Matrix

/-! ### 1. Elementary Absolute-Value and Two-Coordinate Euclidean Inequalities -/

/-- Reverse triangle inequality $||a| - |b|| \le |a - b|$ on $\mathbb{R}$. -/
theorem abs_abs_sub_abs_le_abs_sub (a b : ℝ) : |(|a| - |b|)| ≤ |a - b| :=
  abs_abs_sub_abs_le a b

/-- Triangle inequality $|a + b| \le |a| + |b|$ on $\mathbb{R}$. -/
theorem abs_add_le_abs_add_abs (a b : ℝ) : |a + b| ≤ |a| + |b| :=
  abs_add_le a b

/-- Difference triangle inequality $|a - b| \le |a| + |b|$ on $\mathbb{R}$. -/
theorem abs_sub_le_abs_add_abs (a b : ℝ) : |a - b| ≤ |a| + |b| := by
  simpa only [sub_eq_add_neg, abs_neg] using abs_add_le a (-b)

/-- Two-dimensional $\ell_1$-to-$\ell_2$ Cauchy-Schwarz bound
$|a_1| + |a_2| \le \sqrt{2} \sqrt{a_1^2 + a_2^2}$. -/
theorem abs_add_abs_le_sqrt_two_mul_sqrt_sq (a₁ a₂ : ℝ) :
    |a₁| + |a₂| ≤ Real.sqrt 2 * Real.sqrt (a₁ ^ 2 + a₂ ^ 2) := by
  have hsq : (|a₁| + |a₂|) ^ 2 ≤ (Real.sqrt 2 * Real.sqrt (a₁ ^ 2 + a₂ ^ 2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity)]
    nlinarith [sq_abs a₁, sq_abs a₂, sq_nonneg (|a₁| - |a₂|)]
  exact (sq_le_sq₀ (by positivity) (by positivity)).mp hsq

private lemma abs_sub_le_norm {m : ℕ} (x xHat : ActmState m) (idx : ActmStateIdx m) :
    |x idx - xHat idx| ≤ ‖x - xHat‖ := by
  simpa only [Real.norm_eq_abs, WithLp.ofLp_sub, Pi.sub_apply] using
    PiLp.norm_apply_le (x - xHat) idx

/-- Two-coordinate Euclidean $\ell_1$-to-$\ell_2$ bound: for distinct state indices `i ≠ j`,
$|x_i - \hat{x}_i| + |x_j - \hat{x}_j| \le \sqrt{2} \|x - \hat{x}\|_2$. -/
theorem abs_sub_add_abs_sub_le_sqrt_two_mul_norm {m : ℕ} {i j : ActmStateIdx m} (hij : i ≠ j)
    (x xHat : ActmState m) :
    |x i - xHat i| + |x j - xHat j| ≤ Real.sqrt 2 * ‖x - xHat‖ := by
  classical
  have hpair : (x i - xHat i) ^ 2 + (x j - xHat j) ^ 2 ≤ ‖x - xHat‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    have heq : (x i - xHat i) ^ 2 + (x j - xHat j) ^ 2 =
        ∑ k ∈ ({i, j} : Finset (ActmStateIdx m)), ((x - xHat).ofLp k) ^ 2 := by
      rw [Finset.sum_pair hij]; rfl
    rw [heq]
    exact Finset.sum_le_univ_sum_of_nonneg fun k ↦ sq_nonneg ((x - xHat).ofLp k)
  calc
    |x i - xHat i| + |x j - xHat j|
      ≤ Real.sqrt 2 * Real.sqrt ((x i - xHat i) ^ 2 + (x j - xHat j) ^ 2) :=
        abs_add_abs_le_sqrt_two_mul_sqrt_sq _ _
    _ ≤ Real.sqrt 2 * Real.sqrt (‖x - xHat‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hpair) (Real.sqrt_nonneg 2)
    _ = Real.sqrt 2 * ‖x - xHat‖ := by rw [Real.sqrt_sq (norm_nonneg (x - xHat))]

/-! ### 2. Local Flow-Primitive Lipschitz Helpers and Worked $f_{1,i}$ Derivation -/

private lemma abs_min_sub_min_le_left (a b c : ℝ) : |min a c - min b c| ≤ |a - b| := by
  have heq : min a c - min b c = ((a - b) - (|a - c| - |b - c|)) / 2 := by
    rw [min_eq_half_add_sub_abs a c, min_eq_half_add_sub_abs b c]; ring
  rw [heq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h1 := abs_sub_le_abs_add_abs (a - b) (|a - c| - |b - c|)
  have h2 := abs_abs_sub_abs_le_abs_sub (a - c) (b - c)
  have hsub : (a - c) - (b - c) = a - b := by ring
  rw [hsub] at h2; linarith

private lemma abs_min_sub_min_le_add (a₁ b₁ a₂ b₂ : ℝ) :
    |min a₁ b₁ - min a₂ b₂| ≤ |a₁ - a₂| + |b₁ - b₂| := by
  have heq : min a₁ b₁ - min a₂ b₂ = ((a₁ - a₂) + (b₁ - b₂) - (|a₁ - b₁| - |a₂ - b₂|)) / 2 := by
    rw [min_eq_half_add_sub_abs a₁ b₁, min_eq_half_add_sub_abs a₂ b₂]; ring
  rw [heq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h1 := abs_sub_le_abs_add_abs ((a₁ - a₂) + (b₁ - b₂)) (|a₁ - b₁| - |a₂ - b₂|)
  have h2 := abs_add_le_abs_add_abs (a₁ - a₂) (b₁ - b₂)
  have h3 := abs_abs_sub_abs_le_abs_sub (a₁ - b₁) (a₂ - b₂)
  have hsub : (a₁ - b₁) - (a₂ - b₂) = (a₁ - a₂) - (b₁ - b₂) := by ring
  rw [hsub] at h3
  have h4 := abs_sub_le_abs_add_abs (a₁ - a₂) (b₁ - b₂)
  linarith

private lemma abs_mul_abs_sub_le {c dA dB : ℝ} (hc : 0 ≤ c) {A₁ B₁ A₂ B₂ : ℝ}
    (hA : |A₁ - A₂| ≤ dA) (hB : |B₁ - B₂| ≤ dB) :
    |c * |A₁ - B₁| - c * (|A₂ - B₂|)| ≤ c * (dA + dB) := by
  rw [← mul_sub, abs_mul, abs_of_nonneg hc]
  refine mul_le_mul_of_nonneg_left ?_ hc
  have h1 := abs_abs_sub_abs_le_abs_sub (A₁ - B₁) (A₂ - B₂)
  have hrw : (A₁ - B₁) - (A₂ - B₂) = (A₁ - A₂) - (B₁ - B₂) := by ring
  rw [hrw] at h1
  linarith [abs_sub_le_abs_add_abs (A₁ - A₂) (B₁ - B₂)]

private lemma abs_mainlineDemandNoRamp_sub_le {vf : ℝ} (hvf : 0 ≤ vf) (rhoc ρ₁ ρ₂ : ℝ) :
    |mainlineDemandNoRamp vf rhoc ρ₁ - mainlineDemandNoRamp vf rhoc ρ₂| ≤ vf * |ρ₁ - ρ₂| := by
  rw [mainlineDemandNoRamp_def, mainlineDemandNoRamp_def]
  calc
    |min (vf * ρ₁) (vf * rhoc) - min (vf * ρ₂) (vf * rhoc)|
      ≤ |vf * ρ₁ - vf * ρ₂| := abs_min_sub_min_le_left _ _ _
    _ = vf * |ρ₁ - ρ₂| := by rw [← mul_sub, abs_mul, abs_of_nonneg hvf]

private lemma abs_mainlineSupplyNoRamp_sub_le {wc : ℝ} (hwc : 0 ≤ wc) (vf rhom rhoc ρ₁ ρ₂ : ℝ) :
    |mainlineSupplyNoRamp wc vf rhom rhoc ρ₁ - mainlineSupplyNoRamp wc vf rhom rhoc ρ₂| ≤
      wc * |ρ₁ - ρ₂| := by
  rw [mainlineSupplyNoRamp_def, mainlineSupplyNoRamp_def]
  calc
    |min (wc * (rhom - ρ₁)) (vf * rhoc) - min (wc * (rhom - ρ₂)) (vf * rhoc)|
      ≤ |wc * (rhom - ρ₁) - wc * (rhom - ρ₂)| := abs_min_sub_min_le_left _ _ _
    _ = |(-wc) * (ρ₁ - ρ₂)| := by ring_nf
    _ = wc * |ρ₁ - ρ₂| := by rw [abs_mul, abs_neg, abs_of_nonneg hwc]

private lemma two_mul_abs_mainlineSupplyOnRamp_sub_le {vf wc ξ : ℝ}
    (hvf : 0 ≤ vf) (hwc : 0 < wc) (hξ0 : 0 ≤ ξ) (hξwc : ξ ≤ wc)
    (rhoc rhom ρ₁ ρ₂ ρHat₁ ρHat₂ : ℝ) :
    2 * |mainlineSupplyOnRamp vf wc rhoc rhom ξ ρ₁ ρHat₁ -
        mainlineSupplyOnRamp vf wc rhoc rhom ξ ρ₂ ρHat₂| ≤
      2 * (1 - ξ / (2 * wc)) * wc * |ρ₁ - ρ₂| + 2 * vf * |ρHat₁ - ρHat₂| + ξ * |ρ₁ - ρ₂| := by
  have hwc_ne : wc ≠ 0 := ne_of_gt hwc
  have hcoeff : 0 ≤ 1 - ξ / (2 * wc) := by
    have hdiv : ξ / (2 * wc) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    linarith
  set S₁ := min (wc * (rhom - ρ₁)) (vf * rhoc)
  set S₂ := min (wc * (rhom - ρ₂)) (vf * rhoc)
  have hSdiff : |S₁ - S₂| ≤ wc * |ρ₁ - ρ₂| :=
    abs_mainlineSupplyNoRamp_sub_le hwc.le vf rhom rhoc ρ₁ ρ₂
  have hexp : ∀ ρ ρHat S,
      S = min (wc * (rhom - ρ)) (vf * rhoc) →
      2 * mainlineSupplyOnRamp vf wc rhoc rhom ξ ρ ρHat =
        (1 - ξ / (2 * wc)) * (wc * (rhom - ρ) + vf * rhoc - |wc * (rhom - ρ) - vf * rhoc|) -
          vf * ρHat + |vf * ρHat - (ξ / wc) * S| := by
    intro ρ ρHat S hS
    rw [mainlineSupplyOnRamp_def, mainlineSupplyNoRamp_def,
      onRampMergeFlow_eq_min_supply hξ0 hwc, ← hS,
      min_eq_half_add_sub_abs (vf * ρHat) ((ξ / wc) * S)]
    have hlin : 2 * (S - (vf * ρHat + (ξ / wc) * S - |vf * ρHat - (ξ / wc) * S|) / 2) =
        (1 - ξ / (2 * wc)) * (2 * S) - vf * ρHat + |vf * ρHat - (ξ / wc) * S| := by
      field_simp [hwc_ne]; ring
    rw [hlin, hS, min_eq_half_add_sub_abs (wc * (rhom - ρ)) (vf * rhoc)]; ring
  have hdiff :
      2 * (mainlineSupplyOnRamp vf wc rhoc rhom ξ ρ₁ ρHat₁ -
          mainlineSupplyOnRamp vf wc rhoc rhom ξ ρ₂ ρHat₂) =
        -((1 - ξ / (2 * wc)) * (wc * (ρ₁ - ρ₂))) -
          (1 - ξ / (2 * wc)) *
            (|wc * (rhom - ρ₁) - vf * rhoc| - |wc * (rhom - ρ₂) - vf * rhoc|) -
          vf * (ρHat₁ - ρHat₂) +
          (|vf * ρHat₁ - (ξ / wc) * S₁| - |vf * ρHat₂ - (ξ / wc) * S₂|) := by
    linarith [hexp ρ₁ ρHat₁ S₁ rfl, hexp ρ₂ ρHat₂ S₂ rfl]
  have habs2 : 2 * |mainlineSupplyOnRamp vf wc rhoc rhom ξ ρ₁ ρHat₁ -
        mainlineSupplyOnRamp vf wc rhoc rhom ξ ρ₂ ρHat₂| =
      |2 * (mainlineSupplyOnRamp vf wc rhoc rhom ξ ρ₁ ρHat₁ -
        mainlineSupplyOnRamp vf wc rhoc rhom ξ ρ₂ ρHat₂)| := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [habs2, hdiff]
  have ht1 : |-((1 - ξ / (2 * wc)) * (wc * (ρ₁ - ρ₂)))| =
      (1 - ξ / (2 * wc)) * wc * |ρ₁ - ρ₂| := by
    rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg hcoeff, abs_of_nonneg hwc.le, mul_assoc]
  have ht2 : |(1 - ξ / (2 * wc)) *
        (|wc * (rhom - ρ₁) - vf * rhoc| - |wc * (rhom - ρ₂) - vf * rhoc|)| ≤
      (1 - ξ / (2 * wc)) * wc * |ρ₁ - ρ₂| := by
    rw [abs_mul, abs_of_nonneg hcoeff, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hcoeff
    have h := abs_abs_sub_abs_le_abs_sub (wc * (rhom - ρ₁) - vf * rhoc)
      (wc * (rhom - ρ₂) - vf * rhoc)
    have hrw : (wc * (rhom - ρ₁) - vf * rhoc) - (wc * (rhom - ρ₂) - vf * rhoc) =
        (-wc) * (ρ₁ - ρ₂) := by ring
    rw [hrw, abs_mul, abs_neg, abs_of_nonneg hwc.le] at h; exact h
  have ht3 : |vf * (ρHat₁ - ρHat₂)| = vf * |ρHat₁ - ρHat₂| := by rw [abs_mul, abs_of_nonneg hvf]
  have ht4 : |(|vf * ρHat₁ - (ξ / wc) * S₁|) - (|vf * ρHat₂ - (ξ / wc) * S₂|)| ≤
      vf * |ρHat₁ - ρHat₂| + ξ * |ρ₁ - ρ₂| := by
    have hξwc_nonneg : 0 ≤ ξ / wc := div_nonneg hξ0 hwc.le
    have h1 := abs_mul_abs_sub_le zero_le_one (dA := vf * |ρHat₁ - ρHat₂|)
      (dB := (ξ / wc) * (wc * |ρ₁ - ρ₂|))
      (A₁ := vf * ρHat₁) (A₂ := vf * ρHat₂) (B₁ := (ξ / wc) * S₁) (B₂ := (ξ / wc) * S₂)
      (by rw [← mul_sub, ht3])
      (by rw [← mul_sub, abs_mul, abs_of_nonneg hξwc_nonneg]
          exact mul_le_mul_of_nonneg_left hSdiff hξwc_nonneg)
    have hcancel : (ξ / wc) * (wc * |ρ₁ - ρ₂|) = ξ * |ρ₁ - ρ₂| := by field_simp [hwc_ne]
    simpa only [one_mul, hcancel] using h1
  linarith [abs_add_le_abs_add_abs
      (-((1 - ξ / (2 * wc)) * (wc * (ρ₁ - ρ₂))) -
        (1 - ξ / (2 * wc)) * (|wc * (rhom - ρ₁) - vf * rhoc| - |wc * (rhom - ρ₂) - vf * rhoc|) -
        vf * (ρHat₁ - ρHat₂))
      (|vf * ρHat₁ - (ξ / wc) * S₁| - |vf * ρHat₂ - (ξ / wc) * S₂|),
    abs_sub_le_abs_add_abs
      (-((1 - ξ / (2 * wc)) * (wc * (ρ₁ - ρ₂))) -
        (1 - ξ / (2 * wc)) * (|wc * (rhom - ρ₁) - vf * rhoc| - |wc * (rhom - ρ₂) - vf * rhoc|))
      (vf * (ρHat₁ - ρHat₂)),
    abs_sub_le_abs_add_abs (-((1 - ξ / (2 * wc)) * (wc * (ρ₁ - ρ₂))))
      ((1 - ξ / (2 * wc)) * (|wc * (rhom - ρ₁) - vf * rhoc| - |wc * (rhom - ρ₂) - vf * rhoc|))]

private lemma abs_mainlineSupplyOnRamp_sub_le {vf wc ξ : ℝ}
    (hvf : 0 ≤ vf) (hwc : 0 < wc) (hξ0 : 0 ≤ ξ) (hξwc : ξ ≤ wc)
    (rhoc rhom ρ₁ ρ₂ ρHat₁ ρHat₂ : ℝ) :
    |mainlineSupplyOnRamp vf wc rhoc rhom ξ ρ₁ ρHat₁ -
        mainlineSupplyOnRamp vf wc rhoc rhom ξ ρ₂ ρHat₂| ≤
      wc * |ρ₁ - ρ₂| + vf * |ρHat₁ - ρHat₂| := by
  have h2 := two_mul_abs_mainlineSupplyOnRamp_sub_le hvf hwc hξ0 hξwc rhoc rhom ρ₁ ρ₂ ρHat₁ ρHat₂
  have hsimp : 2 * (1 - ξ / (2 * wc)) * wc * |ρ₁ - ρ₂| + ξ * |ρ₁ - ρ₂| =
      2 * wc * |ρ₁ - ρ₂| := by field_simp [ne_of_gt hwc]; ring
  linarith

private lemma abs_mainlineDemandOffRamp_sub_le {vf wc rhoc rhom β : ℝ}
    (hvf : 0 ≤ vf) (hwc : 0 ≤ wc) (hpeak : 0 ≤ vf * rhoc) (hβ : β ∈ Set.Ioo 0 1)
    (ρ₁ ρ₂ ρCheck₁ ρCheck₂ : ℝ) :
    |mainlineDemandOffRamp vf wc rhoc rhom β ρ₁ ρCheck₁ -
        mainlineDemandOffRamp vf wc rhoc rhom β ρ₂ ρCheck₂| ≤
      (1 - β) * vf * |ρ₁ - ρ₂| + ((1 - β) / β) * wc * |ρCheck₁ - ρCheck₂| := by
  have h1β : 0 ≤ 1 - β := sub_nonneg.mpr (le_of_lt hβ.2)
  have hdiv : 0 ≤ (1 - β) / β := div_nonneg h1β (le_of_lt hβ.1)
  have heq : ∀ ρ ρCheck, mainlineDemandOffRamp vf wc rhoc rhom β ρ ρCheck =
      min ((1 - β) * mainlineDemandNoRamp vf rhoc ρ)
        (((1 - β) / β) * (wc * (rhom - ρCheck))) := by
    intro ρ ρCheck
    rw [mainlineDemandNoRamp_def, mainlineDemandOffRamp_eq_unclamped hβ hpeak, ← min_assoc,
      mul_min_of_nonneg _ _ h1β]
    simp only [mul_assoc]
  rw [heq, heq]
  have hmin := abs_min_sub_min_le_add ((1 - β) * mainlineDemandNoRamp vf rhoc ρ₁)
    (((1 - β) / β) * (wc * (rhom - ρCheck₁)))
    ((1 - β) * mainlineDemandNoRamp vf rhoc ρ₂)
    (((1 - β) / β) * (wc * (rhom - ρCheck₂)))
  have h1 : |(1 - β) * mainlineDemandNoRamp vf rhoc ρ₁ -
        (1 - β) * mainlineDemandNoRamp vf rhoc ρ₂| ≤ (1 - β) * vf * |ρ₁ - ρ₂| := by
    rw [← mul_sub, abs_mul, abs_of_nonneg h1β, mul_assoc]
    exact mul_le_mul_of_nonneg_left (abs_mainlineDemandNoRamp_sub_le hvf rhoc ρ₁ ρ₂) h1β
  have h2 : |((1 - β) / β) * (wc * (rhom - ρCheck₁)) -
        ((1 - β) / β) * (wc * (rhom - ρCheck₂))| = ((1 - β) / β) * wc * |ρCheck₁ - ρCheck₂| := by
    have hrw : ((1 - β) / β) * (wc * (rhom - ρCheck₁)) -
        ((1 - β) / β) * (wc * (rhom - ρCheck₂)) =
        -(((1 - β) / β * wc) * (ρCheck₁ - ρCheck₂)) := by ring
    rw [hrw, abs_neg, abs_mul, abs_of_nonneg (mul_nonneg hdiv hwc)]
  linarith

/-- Coordinate-difference bound on the first nonlinearity entry $f_{1,i}$ attached to an on-ramp
mainline segment `onRampMainlineIdx q` on a well-posed stretched highway `H`. -/
theorem abs_actmNonlinBlockNat_onRamp_zero_sub_le_coord {m : ℕ} {H : ActmHighway m}
    (hH : H.IsWellPosed) (q : Fin m) (x xHat : ActmState m) (u : ActmInput m) :
    |actmNonlinBlockNat H x u (Sum.inl (onRampMainlineIdx q)) 0 -
        actmNonlinBlockNat H xHat u (Sum.inl (onRampMainlineIdx q)) 0| ≤
      (1 / (2 * H.vf * H.wc * H.segLen)) *
        (2 * H.vf * |x (Sum.inl (noRampMainlineIdx q.castSucc)) -
            xHat (Sum.inl (noRampMainlineIdx q.castSucc))| +
          2 * (1 - H.xi q / (2 * H.wc)) * H.wc *
            |x (Sum.inl (onRampMainlineIdx q)) - xHat (Sum.inl (onRampMainlineIdx q))| +
          2 * H.vf * |x (Sum.inr (Sum.inl q)) - xHat (Sum.inr (Sum.inl q))| +
          H.xi q * |x (Sum.inl (onRampMainlineIdx q)) -
            xHat (Sum.inl (onRampMainlineIdx q))|) := by
  have hvf := hH.vf_pos
  have hwc := hH.wc_pos
  have hl := hH.segLen_pos
  have hscale : 0 ≤ 1 / (2 * H.vf * H.wc * H.segLen) := by positivity
  simp only [actmNonlinBlockNat_onRamp, actmSegDemand_noRamp, actmSegSupply_onRamp]
  have hdem := abs_mainlineDemandNoRamp_sub_le hvf.le H.rhoc
    (x (Sum.inl (noRampMainlineIdx q.castSucc))) (xHat (Sum.inl (noRampMainlineIdx q.castSucc)))
  have hsup := two_mul_abs_mainlineSupplyOnRamp_sub_le hvf.le hwc (hH.xi_nonneg q)
    (hH.xi_mem q).2 H.rhoc H.rhom
    (x (Sum.inl (onRampMainlineIdx q))) (xHat (Sum.inl (onRampMainlineIdx q)))
    (x (Sum.inr (Sum.inl q))) (xHat (Sum.inr (Sum.inl q)))
  have hraw := abs_mul_abs_sub_le (by positivity : 0 ≤ 1 / (H.vf * H.wc * H.segLen)) hdem
    (le_rfl : |mainlineSupplyOnRamp H.vf H.wc H.rhoc H.rhom (H.xi q)
          (x (Sum.inl (onRampMainlineIdx q))) (x (Sum.inr (Sum.inl q))) -
        mainlineSupplyOnRamp H.vf H.wc H.rhoc H.rhom (H.xi q)
          (xHat (Sum.inl (onRampMainlineIdx q))) (xHat (Sum.inr (Sum.inl q)))| ≤ _)
  have hmul := mul_le_mul_of_nonneg_left hsup hscale
  have hlin : (1 / (H.vf * H.wc * H.segLen)) *
      (H.vf * |x (Sum.inl (noRampMainlineIdx q.castSucc)) -
          xHat (Sum.inl (noRampMainlineIdx q.castSucc))| +
        |mainlineSupplyOnRamp H.vf H.wc H.rhoc H.rhom (H.xi q)
            (x (Sum.inl (onRampMainlineIdx q))) (x (Sum.inr (Sum.inl q))) -
          mainlineSupplyOnRamp H.vf H.wc H.rhoc H.rhom (H.xi q)
            (xHat (Sum.inl (onRampMainlineIdx q))) (xHat (Sum.inr (Sum.inl q)))|) =
      (1 / (2 * H.vf * H.wc * H.segLen)) *
        (2 * H.vf * |x (Sum.inl (noRampMainlineIdx q.castSucc)) -
          xHat (Sum.inl (noRampMainlineIdx q.castSucc))|) +
      (1 / (2 * H.vf * H.wc * H.segLen)) *
        (2 * |mainlineSupplyOnRamp H.vf H.wc H.rhoc H.rhom (H.xi q)
            (x (Sum.inl (onRampMainlineIdx q))) (x (Sum.inr (Sum.inl q))) -
          mainlineSupplyOnRamp H.vf H.wc H.rhoc H.rhom (H.xi q)
            (xHat (Sum.inl (onRampMainlineIdx q))) (xHat (Sum.inr (Sum.inl q)))|) := by ring
  linarith

/-- Euclidean state-Lipschitz bound on the first nonlinearity entry $f_{1,i}$ of an on-ramp
mainline segment `onRampMainlineIdx q`:
$|f_{1,i}(x, u) - f_{1,i}(\hat{x}, u)| \le \frac{1}{l}\left(\frac{\sqrt{2}}{w_c} +
\frac{1}{v_f}\right) \|x - \hat{x}\|_2$. -/
theorem abs_actmNonlinBlockNat_onRamp_zero_sub_le {m : ℕ} {H : ActmHighway m}
    (hH : H.IsWellPosed) (q : Fin m) (x xHat : ActmState m) (u : ActmInput m) :
    |actmNonlinBlockNat H x u (Sum.inl (onRampMainlineIdx q)) 0 -
        actmNonlinBlockNat H xHat u (Sum.inl (onRampMainlineIdx q)) 0| ≤
      (1 / H.segLen) * (Real.sqrt 2 / H.wc + 1 / H.vf) * ‖x - xHat‖ := by
  have hvf := hH.vf_pos
  have hwc := hH.wc_pos
  have hl := hH.segLen_pos
  have hcoord := abs_actmNonlinBlockNat_onRamp_zero_sub_le_coord hH q x xHat u
  have htwo := abs_sub_add_abs_sub_le_sqrt_two_mul_norm
    (i := Sum.inl (noRampMainlineIdx q.castSucc)) (j := Sum.inr (Sum.inl q)) (by simp) x xHat
  have hone := abs_sub_le_norm x xHat (Sum.inl (onRampMainlineIdx q))
  have hsimp :
      2 * H.vf * |x (Sum.inl (noRampMainlineIdx q.castSucc)) -
          xHat (Sum.inl (noRampMainlineIdx q.castSucc))| +
        2 * (1 - H.xi q / (2 * H.wc)) * H.wc *
          |x (Sum.inl (onRampMainlineIdx q)) - xHat (Sum.inl (onRampMainlineIdx q))| +
        2 * H.vf * |x (Sum.inr (Sum.inl q)) - xHat (Sum.inr (Sum.inl q))| +
        H.xi q * |x (Sum.inl (onRampMainlineIdx q)) -
          xHat (Sum.inl (onRampMainlineIdx q))| =
      2 * H.vf * (|x (Sum.inl (noRampMainlineIdx q.castSucc)) -
          xHat (Sum.inl (noRampMainlineIdx q.castSucc))| +
        |x (Sum.inr (Sum.inl q)) - xHat (Sum.inr (Sum.inl q))|) +
      2 * H.wc * |x (Sum.inl (onRampMainlineIdx q)) -
        xHat (Sum.inl (onRampMainlineIdx q))| := by
    field_simp [hH.wc_ne_zero]; ring
  rw [hsimp] at hcoord
  have hinner :
      2 * H.vf * (|x (Sum.inl (noRampMainlineIdx q.castSucc)) -
          xHat (Sum.inl (noRampMainlineIdx q.castSucc))| +
        |x (Sum.inr (Sum.inl q)) - xHat (Sum.inr (Sum.inl q))|) +
      2 * H.wc * |x (Sum.inl (onRampMainlineIdx q)) -
        xHat (Sum.inl (onRampMainlineIdx q))| ≤
      2 * H.vf * (Real.sqrt 2 * ‖x - xHat‖) + 2 * H.wc * ‖x - xHat‖ := by nlinarith
  have hstep := hcoord.trans (mul_le_mul_of_nonneg_left hinner (by positivity))
  have hrhs :
      (1 / (2 * H.vf * H.wc * H.segLen)) *
        (2 * H.vf * (Real.sqrt 2 * ‖x - xHat‖) + 2 * H.wc * ‖x - xHat‖) =
      (1 / H.segLen) * (Real.sqrt 2 / H.wc + 1 / H.vf) * ‖x - xHat‖ := by
    field_simp [hH.vf_ne_zero, hH.wc_ne_zero, hH.segLen_ne_zero]
  rwa [hrhs] at hstep

/-! ### 3. Seven-Category Block Lipschitz Constants $\gamma_i$ and Block Bounds -/

/-- Analytical block Lipschitz constant $\gamma_i$ bounding the $\ell_1$ (and hence $\ell_2$)
state sensitivity of the local nonlinearity subvector $f_i(x, u)$ across all seven ACTM mainline
and ramp segment categories. -/
noncomputable def actmBlockLipschitzConst {m : ℕ} (H : ActmHighway m)
    (idx : ActmStateIdx m) : ℝ :=
  match idx with
  | Sum.inl i =>
    if i.val = 0 then
      if hm : 0 < m then
        let q0 : Fin m := ⟨0, hm⟩
        (1 / H.segLen) * ((1 + Real.sqrt 2) / H.wc + 1 / H.vf + H.xi q0 / (H.vf * H.wc) + 4)
      else 0
    else if hiN : i.val = 3 * m then
      if hm : 0 < m then
        let qm1 : Fin m := ⟨m - 1, by omega⟩
        (1 / H.segLen) *
          (2 * H.barBeta qm1 / H.wc +
            (1 + 2 * (H.barBeta qm1 / H.beta qm1)) * (1 / H.vf) + 4)
      else 0
    else if h1 : i.val % 3 = 1 then
      let q : Fin m := ⟨i.val / 3, by omega⟩
      (1 / H.segLen) * ((2 + Real.sqrt 2) / H.wc + 2 / H.vf + H.xi q / (H.vf * H.wc) + 5)
    else if h2 : i.val % 3 = 2 then
      let q : Fin m := ⟨i.val / 3, by omega⟩
      (1 / H.segLen) *
        ((2 + H.barBeta q) / H.wc +
          (2 + H.barBeta q / H.beta q + 1 / H.beta q) * (1 / H.vf) + 4)
    else
      let qm1 : Fin m := ⟨i.val / 3 - 1, by omega⟩
      let q0 : Fin m := ⟨i.val / 3, by omega⟩
      (1 / H.segLen) *
        ((1 + Real.sqrt 2 + 2 * H.barBeta qm1) / H.wc +
          (1 + H.barBeta qm1 / H.beta qm1) * (2 / H.vf) +
          H.xi q0 / (H.vf * H.wc) + 4)
  | Sum.inr (Sum.inl q) =>
    (1 / H.segLen) * (1 / H.wc + H.xi q / (H.vf * H.wc) + 3)
  | Sum.inr (Sum.inr q) =>
    (1 / H.segLen) *
      ((1 + H.barBeta q) / H.wc +
        (1 + H.barBeta q / H.beta q + 1 / H.beta q) * (1 / H.vf) + 4)

/-- Definitional unfolding of `actmBlockLipschitzConst`. -/
theorem actmBlockLipschitzConst_def {m : ℕ} (H : ActmHighway m) (idx : ActmStateIdx m) :
    actmBlockLipschitzConst H idx =
      match idx with
      | Sum.inl i =>
        if i.val = 0 then
          if hm : 0 < m then
            let q0 : Fin m := ⟨0, hm⟩
            (1 / H.segLen) * ((1 + Real.sqrt 2) / H.wc + 1 / H.vf + H.xi q0 / (H.vf * H.wc) + 4)
          else 0
        else if hiN : i.val = 3 * m then
          if hm : 0 < m then
            let qm1 : Fin m := ⟨m - 1, by omega⟩
            (1 / H.segLen) *
              (2 * H.barBeta qm1 / H.wc +
                (1 + 2 * (H.barBeta qm1 / H.beta qm1)) * (1 / H.vf) + 4)
          else 0
        else if h1 : i.val % 3 = 1 then
          let q : Fin m := ⟨i.val / 3, by omega⟩
          (1 / H.segLen) * ((2 + Real.sqrt 2) / H.wc + 2 / H.vf + H.xi q / (H.vf * H.wc) + 5)
        else if h2 : i.val % 3 = 2 then
          let q : Fin m := ⟨i.val / 3, by omega⟩
          (1 / H.segLen) *
            ((2 + H.barBeta q) / H.wc +
              (2 + H.barBeta q / H.beta q + 1 / H.beta q) * (1 / H.vf) + 4)
        else
          let qm1 : Fin m := ⟨i.val / 3 - 1, by omega⟩
          let q0 : Fin m := ⟨i.val / 3, by omega⟩
          (1 / H.segLen) *
            ((1 + Real.sqrt 2 + 2 * H.barBeta qm1) / H.wc +
              (1 + H.barBeta qm1 / H.beta qm1) * (2 / H.vf) +
              H.xi q0 / (H.vf * H.wc) + 4)
      | Sum.inr (Sum.inl q) =>
        (1 / H.segLen) * (1 / H.wc + H.xi q / (H.vf * H.wc) + 3)
      | Sum.inr (Sum.inr q) =>
        (1 / H.segLen) *
          ((1 + H.barBeta q) / H.wc +
            (1 + H.barBeta q / H.beta q + 1 / H.beta q) * (1 / H.vf) + 4) := by rfl

/-- Evaluation of `actmBlockLipschitzConst` on the first mainline segment
`noRampMainlineIdx 0`. -/
theorem actmBlockLipschitzConst_noRamp_zero {m : ℕ} (H : ActmHighway m) (hm : 1 ≤ m) :
    actmBlockLipschitzConst H (Sum.inl (noRampMainlineIdx 0)) =
      (1 / H.segLen) *
        ((1 + Real.sqrt 2) / H.wc + 1 / H.vf + H.xi ⟨0, hm⟩ / (H.vf * H.wc) + 4) := by
  have hm0 : 0 < m := hm
  simp only [actmBlockLipschitzConst, val_noRampMainlineIdx, Fin.val_zero, Nat.mul_zero,
    ↓reduceIte, dite_eq_left_of_eq_true (eq_true hm0)]

/-- Evaluation of `actmBlockLipschitzConst` on the terminal mainline segment
`noRampMainlineIdx (Fin.last m)`. -/
theorem actmBlockLipschitzConst_noRamp_last {m : ℕ} (H : ActmHighway m) (hm : 1 ≤ m) :
    actmBlockLipschitzConst H (Sum.inl (noRampMainlineIdx (Fin.last m))) =
      let qm1 : Fin m := ⟨m - 1, by omega⟩
      (1 / H.segLen) *
        (2 * H.barBeta qm1 / H.wc +
          (1 + 2 * (H.barBeta qm1 / H.beta qm1)) * (1 / H.vf) + 4) := by
  have h0 : (noRampMainlineIdx (Fin.last m)).val ≠ 0 := by
    rw [val_noRampMainlineIdx, Fin.val_last]; omega
  have hN : (noRampMainlineIdx (Fin.last m)).val = 3 * m := by
    rw [val_noRampMainlineIdx, Fin.val_last]
  have hm0 : 0 < m := hm
  simp only [actmBlockLipschitzConst, h0, ↓reduceIte, dite_eq_left_of_eq_true (eq_true hN),
    dite_eq_left_of_eq_true (eq_true hm0)]

/-- Evaluation of `actmBlockLipschitzConst` on an interior ramp-free mainline segment
`noRampMainlineIdx q` (`0 < q.val < m`). -/
theorem actmBlockLipschitzConst_noRamp_interior {m : ℕ} (H : ActmHighway m)
    {q : Fin (m + 1)} (hq0 : 0 < q.val) (hqm : q.val < m) :
    actmBlockLipschitzConst H (Sum.inl (noRampMainlineIdx q)) =
      let qm1 : Fin m := ⟨q.val - 1, by omega⟩
      let q0 : Fin m := ⟨q.val, hqm⟩
      (1 / H.segLen) *
        ((1 + Real.sqrt 2 + 2 * H.barBeta qm1) / H.wc +
          (1 + H.barBeta qm1 / H.beta qm1) * (2 / H.vf) +
          H.xi q0 / (H.vf * H.wc) + 4) := by
  have h0 : (noRampMainlineIdx q).val ≠ 0 := by rw [val_noRampMainlineIdx]; omega
  have hN : (noRampMainlineIdx q).val ≠ 3 * m := by rw [val_noRampMainlineIdx]; omega
  have h1 : (noRampMainlineIdx q).val % 3 ≠ 1 := by rw [noRampMainlineIdx_mod_three]; decide
  have h2 : (noRampMainlineIdx q).val % 3 ≠ 2 := by rw [noRampMainlineIdx_mod_three]; decide
  have hdiv : (noRampMainlineIdx q).val / 3 = q.val := by rw [val_noRampMainlineIdx]; omega
  simp only [actmBlockLipschitzConst, h0, ↓reduceIte, dite_eq_right_of_eq_false (eq_false hN),
    dite_eq_right_of_eq_false (eq_false h1), dite_eq_right_of_eq_false (eq_false h2), hdiv]

/-- Evaluation of `actmBlockLipschitzConst` on an on-ramp mainline segment
`onRampMainlineIdx q`. -/
@[simp]
theorem actmBlockLipschitzConst_onRamp {m : ℕ} (H : ActmHighway m) (q : Fin m) :
    actmBlockLipschitzConst H (Sum.inl (onRampMainlineIdx q)) =
      (1 / H.segLen) * ((2 + Real.sqrt 2) / H.wc + 2 / H.vf + H.xi q / (H.vf * H.wc) + 5) := by
  have h0 : (onRampMainlineIdx q).val ≠ 0 := by rw [val_onRampMainlineIdx]; omega
  have hN : (onRampMainlineIdx q).val ≠ 3 * m := by rw [val_onRampMainlineIdx]; omega
  have h1 : (onRampMainlineIdx q).val % 3 = 1 := onRampMainlineIdx_mod_three q
  have hdiv : (onRampMainlineIdx q).val / 3 = q.val := by rw [val_onRampMainlineIdx]; omega
  simp only [actmBlockLipschitzConst, h0, ↓reduceIte, dite_eq_right_of_eq_false (eq_false hN),
    dite_eq_left_of_eq_true (eq_true h1), hdiv]

/-- Evaluation of `actmBlockLipschitzConst` on an off-ramp mainline segment
`offRampMainlineIdx q`. -/
@[simp]
theorem actmBlockLipschitzConst_offRamp {m : ℕ} (H : ActmHighway m) (q : Fin m) :
    actmBlockLipschitzConst H (Sum.inl (offRampMainlineIdx q)) =
      (1 / H.segLen) *
        ((2 + H.barBeta q) / H.wc +
          (2 + H.barBeta q / H.beta q + 1 / H.beta q) * (1 / H.vf) + 4) := by
  have h0 : (offRampMainlineIdx q).val ≠ 0 := by rw [val_offRampMainlineIdx]; omega
  have hN : (offRampMainlineIdx q).val ≠ 3 * m := by rw [val_offRampMainlineIdx]; omega
  have h1 : (offRampMainlineIdx q).val % 3 ≠ 1 := by rw [offRampMainlineIdx_mod_three]; decide
  have h2 : (offRampMainlineIdx q).val % 3 = 2 := offRampMainlineIdx_mod_three q
  have hdiv : (offRampMainlineIdx q).val / 3 = q.val := by rw [val_offRampMainlineIdx]; omega
  simp only [actmBlockLipschitzConst, h0, ↓reduceIte, dite_eq_right_of_eq_false (eq_false hN),
    dite_eq_right_of_eq_false (eq_false h1), dite_eq_left_of_eq_true (eq_true h2), hdiv]

/-- Evaluation of `actmBlockLipschitzConst` on an on-ramp cell `Sum.inr (Sum.inl q)`. -/
@[simp]
theorem actmBlockLipschitzConst_onRampCell {m : ℕ} (H : ActmHighway m) (q : Fin m) :
    actmBlockLipschitzConst H (Sum.inr (Sum.inl q)) =
      (1 / H.segLen) * (1 / H.wc + H.xi q / (H.vf * H.wc) + 3) := by rfl

/-- Evaluation of `actmBlockLipschitzConst` on an off-ramp cell `Sum.inr (Sum.inr q)`. -/
@[simp]
theorem actmBlockLipschitzConst_offRampCell {m : ℕ} (H : ActmHighway m) (q : Fin m) :
    actmBlockLipschitzConst H (Sum.inr (Sum.inr q)) =
      (1 / H.segLen) *
        ((1 + H.barBeta q) / H.wc +
          (1 + H.barBeta q / H.beta q + 1 / H.beta q) * (1 / H.vf) + 4) := by rfl

/-- Strict positivity of every block Lipschitz constant `actmBlockLipschitzConst H idx` on a
well-posed stretched highway `H`. -/
theorem actmBlockLipschitzConst_pos {m : ℕ} {H : ActmHighway m} (hH : H.IsWellPosed)
    (idx : ActmStateIdx m) :
    0 < actmBlockLipschitzConst H idx := by
  have hvf := hH.vf_pos
  have hwc := hH.wc_pos
  have hl := hH.segLen_pos
  rcases idx with i | (q | q)
  · rcases eq_noRamp_or_onRamp_or_offRamp i with ⟨q, rfl, _⟩ | ⟨q, rfl, _⟩ | ⟨q, rfl, _⟩
    · by_cases hq0 : q.val = 0
      · have hq : q = 0 := Fin.ext hq0
        rw [hq, actmBlockLipschitzConst_noRamp_zero H hH.hm]
        have hxi := hH.xi_nonneg ⟨0, hH.hm⟩; positivity
      · by_cases hqm : q.val = m
        · have hq : q = Fin.last m := Fin.ext hqm
          rw [hq, actmBlockLipschitzConst_noRamp_last H hH.hm]; dsimp only
          have hβ := hH.beta_pos ⟨m - 1, by omega⟩
          have hβBar := hH.barBeta_pos ⟨m - 1, by omega⟩; positivity
        · have hpos : 0 < q.val := Nat.pos_of_ne_zero hq0
          have hlt : q.val < m := by omega
          rw [actmBlockLipschitzConst_noRamp_interior H hpos hlt]; dsimp only
          have hβ := hH.beta_pos ⟨q.val - 1, by omega⟩
          have hβBar := hH.barBeta_pos ⟨q.val - 1, by omega⟩
          have hxi := hH.xi_nonneg ⟨q.val, hlt⟩; positivity
    · rw [actmBlockLipschitzConst_onRamp]; have hxi := hH.xi_nonneg q; positivity
    · rw [actmBlockLipschitzConst_offRamp]
      have hβ := hH.beta_pos q; have hβBar := hH.barBeta_pos q; positivity
  · rw [actmBlockLipschitzConst_onRampCell]; have hxi := hH.xi_nonneg q; positivity
  · rw [actmBlockLipschitzConst_offRampCell]
    have hβ := hH.beta_pos q; have hβBar := hH.barBeta_pos q; positivity

/-- Nonnegativity of `actmBlockLipschitzConst H idx` on a well-posed stretched highway `H`. -/
theorem actmBlockLipschitzConst_nonneg {m : ℕ} {H : ActmHighway m} (hH : H.IsWellPosed)
    (idx : ActmStateIdx m) :
    0 ≤ actmBlockLipschitzConst H idx :=
  (actmBlockLipschitzConst_pos hH idx).le

private lemma comp_vf_kink_le {m : ℕ} {H : ActmHighway m} (hH : H.IsWellPosed)
    (x xHat : ActmState m) (idx : ActmStateIdx m) :
    |(1 / (H.vf * H.segLen)) * |H.vf * x idx - H.vf * H.rhoc| -
        (1 / (H.vf * H.segLen)) * (|H.vf * xHat idx - H.vf * H.rhoc|)| ≤
      (1 / H.segLen) * ‖x - xHat‖ := by
  have hvf := hH.vf_pos; have hl := hH.segLen_pos
  have h := abs_mul_abs_sub_le (by positivity : 0 ≤ 1 / (H.vf * H.segLen))
    (dA := H.vf * ‖x - xHat‖) (dB := 0) (A₁ := H.vf * x idx) (A₂ := H.vf * xHat idx)
    (B₁ := H.vf * H.rhoc) (B₂ := H.vf * H.rhoc)
    (by rw [← mul_sub, abs_mul, abs_of_nonneg hvf.le]
        exact mul_le_mul_of_nonneg_left (abs_sub_le_norm x xHat idx) hvf.le)
    (by simp)
  have hrhs : (1 / (H.vf * H.segLen)) * (H.vf * ‖x - xHat‖ + 0) =
      (1 / H.segLen) * ‖x - xHat‖ := by field_simp [hH.vf_ne_zero, hH.segLen_ne_zero]; ring
  rwa [hrhs] at h

private lemma comp_wc_kink_le {m : ℕ} {H : ActmHighway m} (hH : H.IsWellPosed)
    (x xHat : ActmState m) (idx : ActmStateIdx m) :
    |(1 / (H.wc * H.segLen)) * |H.wc * (H.rhom - x idx) - H.vf * H.rhoc| -
        (1 / (H.wc * H.segLen)) * (|H.wc * (H.rhom - xHat idx) - H.vf * H.rhoc|)| ≤
      (1 / H.segLen) * ‖x - xHat‖ := by
  have hwc := hH.wc_pos; have hl := hH.segLen_pos
  have h := abs_mul_abs_sub_le (by positivity : 0 ≤ 1 / (H.wc * H.segLen))
    (dA := H.wc * ‖x - xHat‖) (dB := 0) (A₁ := H.wc * (H.rhom - x idx))
    (A₂ := H.wc * (H.rhom - xHat idx)) (B₁ := H.vf * H.rhoc) (B₂ := H.vf * H.rhoc)
    (by have hrw : H.wc * (H.rhom - x idx) - H.wc * (H.rhom - xHat idx) =
            (-H.wc) * (x idx - xHat idx) := by ring
        rw [hrw, abs_mul, abs_neg, abs_of_nonneg hwc.le]
        exact mul_le_mul_of_nonneg_left (abs_sub_le_norm x xHat idx) hwc.le)
    (by simp)
  have hrhs : (1 / (H.wc * H.segLen)) * (H.wc * ‖x - xHat‖ + 0) =
      (1 / H.segLen) * ‖x - xHat‖ := by field_simp [hH.wc_ne_zero, hH.segLen_ne_zero]; ring
  rwa [hrhs] at h

private lemma comp_supply_const_le {m : ℕ} {H : ActmHighway m} (hH : H.IsWellPosed)
    (x xHat : ActmState m) (idx : ActmStateIdx m) (c : ℝ) :
    |(1 / (H.wc * H.segLen)) * |mainlineSupplyNoRamp H.wc H.vf H.rhom H.rhoc (x idx) - c| -
        (1 / (H.wc * H.segLen)) *
          (|mainlineSupplyNoRamp H.wc H.vf H.rhom H.rhoc (xHat idx) - c|)| ≤
      (1 / H.segLen) * ‖x - xHat‖ := by
  have hwc := hH.wc_pos; have hl := hH.segLen_pos
  have h := abs_mul_abs_sub_le (by positivity : 0 ≤ 1 / (H.wc * H.segLen))
    ((abs_mainlineSupplyNoRamp_sub_le hwc.le H.vf H.rhom H.rhoc (x idx) (xHat idx)).trans
      (mul_le_mul_of_nonneg_left (abs_sub_le_norm x xHat idx) hwc.le))
    (by simp : |c - c| ≤ 0)
  have hrhs : (1 / (H.wc * H.segLen)) * (H.wc * ‖x - xHat‖ + 0) =
      (1 / H.segLen) * ‖x - xHat‖ := by field_simp [hH.wc_ne_zero, hH.segLen_ne_zero]; ring
  rwa [hrhs] at h

private lemma comp_demand_const_le {m : ℕ} {H : ActmHighway m} (hH : H.IsWellPosed)
    (x xHat : ActmState m) (idx : ActmStateIdx m) (c : ℝ) :
    |(1 / (H.vf * H.segLen)) * |mainlineDemandNoRamp H.vf H.rhoc (x idx) - c| -
        (1 / (H.vf * H.segLen)) * (|mainlineDemandNoRamp H.vf H.rhoc (xHat idx) - c|)| ≤
      (1 / H.segLen) * ‖x - xHat‖ := by
  have hvf := hH.vf_pos; have hl := hH.segLen_pos
  have h := abs_mul_abs_sub_le (by positivity : 0 ≤ 1 / (H.vf * H.segLen))
    ((abs_mainlineDemandNoRamp_sub_le hvf.le H.rhoc (x idx) (xHat idx)).trans
      (mul_le_mul_of_nonneg_left (abs_sub_le_norm x xHat idx) hvf.le))
    (by simp : |c - c| ≤ 0)
  have hrhs : (1 / (H.vf * H.segLen)) * (H.vf * ‖x - xHat‖ + 0) =
      (1 / H.segLen) * ‖x - xHat‖ := by field_simp [hH.vf_ne_zero, hH.segLen_ne_zero]; ring
  rwa [hrhs] at h

private lemma comp_noRampDem_noRampSup_le {m : ℕ} {H : ActmHighway m} (hH : H.IsWellPosed)
    (x xHat : ActmState m) (i₁ i₂ : ActmStateIdx m) :
    |(1 / (H.vf * H.wc * H.segLen)) *
          |mainlineDemandNoRamp H.vf H.rhoc (x i₁) -
            mainlineSupplyNoRamp H.wc H.vf H.rhom H.rhoc (x i₂)| -
        (1 / (H.vf * H.wc * H.segLen)) *
          (|mainlineDemandNoRamp H.vf H.rhoc (xHat i₁) -
            mainlineSupplyNoRamp H.wc H.vf H.rhom H.rhoc (xHat i₂)|)| ≤
      (1 / H.segLen) * (1 / H.wc + 1 / H.vf) * ‖x - xHat‖ := by
  have hvf := hH.vf_pos; have hwc := hH.wc_pos; have hl := hH.segLen_pos
  have h := abs_mul_abs_sub_le (by positivity : 0 ≤ 1 / (H.vf * H.wc * H.segLen))
    ((abs_mainlineDemandNoRamp_sub_le hvf.le H.rhoc (x i₁) (xHat i₁)).trans
      (mul_le_mul_of_nonneg_left (abs_sub_le_norm x xHat i₁) hvf.le))
    ((abs_mainlineSupplyNoRamp_sub_le hwc.le H.vf H.rhom H.rhoc (x i₂) (xHat i₂)).trans
      (mul_le_mul_of_nonneg_left (abs_sub_le_norm x xHat i₂) hwc.le))
  have hrhs : (1 / (H.vf * H.wc * H.segLen)) * (H.vf * ‖x - xHat‖ + H.wc * ‖x - xHat‖) =
      (1 / H.segLen) * (1 / H.wc + 1 / H.vf) * ‖x - xHat‖ := by
    field_simp [hH.vf_ne_zero, hH.wc_ne_zero, hH.segLen_ne_zero]
  rwa [hrhs] at h

private lemma comp_noRampDem_onRampSup_le {m : ℕ} {H : ActmHighway m} (hH : H.IsWellPosed)
    (x xHat : ActmState m) (q : Fin m) (i₁ : ActmStateIdx m)
    (hi₁ : i₁ ≠ Sum.inr (Sum.inl q)) :
    |(1 / (H.vf * H.wc * H.segLen)) *
          |mainlineDemandNoRamp H.vf H.rhoc (x i₁) -
            mainlineSupplyOnRamp H.vf H.wc H.rhoc H.rhom (H.xi q)
              (x (Sum.inl (onRampMainlineIdx q))) (x (Sum.inr (Sum.inl q)))| -
        (1 / (H.vf * H.wc * H.segLen)) *
          (|mainlineDemandNoRamp H.vf H.rhoc (xHat i₁) -
            mainlineSupplyOnRamp H.vf H.wc H.rhoc H.rhom (H.xi q)
              (xHat (Sum.inl (onRampMainlineIdx q))) (xHat (Sum.inr (Sum.inl q)))|)| ≤
      (1 / H.segLen) * (Real.sqrt 2 / H.wc + 1 / H.vf) * ‖x - xHat‖ := by
  have hvf := hH.vf_pos; have hwc := hH.wc_pos; have hl := hH.segLen_pos
  have h := abs_mul_abs_sub_le (by positivity : 0 ≤ 1 / (H.vf * H.wc * H.segLen))
    (abs_mainlineDemandNoRamp_sub_le hvf.le H.rhoc (x i₁) (xHat i₁))
    (abs_mainlineSupplyOnRamp_sub_le hvf.le hwc (hH.xi_nonneg q) (hH.xi_mem q).2 H.rhoc H.rhom
      (x (Sum.inl (onRampMainlineIdx q))) (xHat (Sum.inl (onRampMainlineIdx q)))
      (x (Sum.inr (Sum.inl q))) (xHat (Sum.inr (Sum.inl q))))
  have htwo := abs_sub_add_abs_sub_le_sqrt_two_mul_norm hi₁ x xHat
  have hone := abs_sub_le_norm x xHat (Sum.inl (onRampMainlineIdx q))
  have hstep := h.trans (mul_le_mul_of_nonneg_left
    (by nlinarith : H.vf * |x i₁ - xHat i₁| +
        (H.wc * |x (Sum.inl (onRampMainlineIdx q)) - xHat (Sum.inl (onRampMainlineIdx q))| +
          H.vf * |x (Sum.inr (Sum.inl q)) - xHat (Sum.inr (Sum.inl q))|) ≤
      H.vf * (Real.sqrt 2 * ‖x - xHat‖) + H.wc * ‖x - xHat‖)
    (by positivity))
  have hrhs : (1 / (H.vf * H.wc * H.segLen)) *
      (H.vf * (Real.sqrt 2 * ‖x - xHat‖) + H.wc * ‖x - xHat‖) =
      (1 / H.segLen) * (Real.sqrt 2 / H.wc + 1 / H.vf) * ‖x - xHat‖ := by
    field_simp [hH.vf_ne_zero, hH.wc_ne_zero, hH.segLen_ne_zero]
  rwa [hrhs] at hstep

private lemma comp_offRampDem_noRampSup_le {m : ℕ} {H : ActmHighway m} (hH : H.IsWellPosed)
    (x xHat : ActmState m) (q : Fin m) (i₂ : ActmStateIdx m) :
    |(1 / (H.vf * H.wc * H.segLen)) *
          |mainlineDemandOffRamp H.vf H.wc H.rhoc H.rhom (H.beta q)
              (x (Sum.inl (offRampMainlineIdx q))) (x (Sum.inr (Sum.inr q))) -
            mainlineSupplyNoRamp H.wc H.vf H.rhom H.rhoc (x i₂)| -
        (1 / (H.vf * H.wc * H.segLen)) *
          (|mainlineDemandOffRamp H.vf H.wc H.rhoc H.rhom (H.beta q)
              (xHat (Sum.inl (offRampMainlineIdx q))) (xHat (Sum.inr (Sum.inr q))) -
            mainlineSupplyNoRamp H.wc H.vf H.rhom H.rhoc (xHat i₂)|)| ≤
      (1 / H.segLen) *
        (H.barBeta q / H.wc + (1 + H.barBeta q / H.beta q) * (1 / H.vf)) * ‖x - xHat‖ := by
  have hvf := hH.vf_pos; have hwc := hH.wc_pos; have hl := hH.segLen_pos
  have hβ := hH.beta_pos q; have hβBar := hH.barBeta_pos q
  have hd := abs_mainlineDemandOffRamp_sub_le (rhom := H.rhom) hvf.le hwc.le hH.peak_pos.le
    (hH.beta_mem q)
    (x (Sum.inl (offRampMainlineIdx q))) (xHat (Sum.inl (offRampMainlineIdx q)))
    (x (Sum.inr (Sum.inr q))) (xHat (Sum.inr (Sum.inr q)))
  rw [← ActmHighway.barBeta_apply] at hd
  have hn1 := abs_sub_le_norm x xHat (Sum.inl (offRampMainlineIdx q))
  have hn2 := abs_sub_le_norm x xHat (Sum.inr (Sum.inr q))
  have hc1 : 0 ≤ H.barBeta q * H.vf := by positivity
  have hc2 : 0 ≤ H.barBeta q / H.beta q * H.wc := by positivity
  have h := abs_mul_abs_sub_le (by positivity : 0 ≤ 1 / (H.vf * H.wc * H.segLen))
    (hd.trans (by nlinarith : H.barBeta q * H.vf *
          |x (Sum.inl (offRampMainlineIdx q)) - xHat (Sum.inl (offRampMainlineIdx q))| +
        H.barBeta q / H.beta q * H.wc *
          |x (Sum.inr (Sum.inr q)) - xHat (Sum.inr (Sum.inr q))| ≤
      (H.barBeta q * H.vf + H.barBeta q / H.beta q * H.wc) * ‖x - xHat‖))
    ((abs_mainlineSupplyNoRamp_sub_le hwc.le H.vf H.rhom H.rhoc (x i₂) (xHat i₂)).trans
      (mul_le_mul_of_nonneg_left (abs_sub_le_norm x xHat i₂) hwc.le))
  have hrhs : (1 / (H.vf * H.wc * H.segLen)) *
      ((H.barBeta q * H.vf + H.barBeta q / H.beta q * H.wc) * ‖x - xHat‖ + H.wc * ‖x - xHat‖) =
      (1 / H.segLen) *
        (H.barBeta q / H.wc + (1 + H.barBeta q / H.beta q) * (1 / H.vf)) * ‖x - xHat‖ := by
    field_simp [hH.vf_ne_zero, hH.wc_ne_zero, hH.segLen_ne_zero, hH.beta_ne_zero q]; ring
  rwa [hrhs] at h

private lemma comp_merge_inner_le {m : ℕ} {H : ActmHighway m} (hH : H.IsWellPosed)
    (x xHat : ActmState m) (q : Fin m) (i : ActmStateIdx m) :
    |(1 / (H.vf * H.wc * H.segLen)) *
          |H.vf * x (Sum.inr (Sum.inl q)) -
            (H.xi q / H.wc) * min (H.wc * (H.rhom - x i)) (H.vf * H.rhoc)| -
        (1 / (H.vf * H.wc * H.segLen)) *
          (|H.vf * xHat (Sum.inr (Sum.inl q)) -
            (H.xi q / H.wc) * min (H.wc * (H.rhom - xHat i)) (H.vf * H.rhoc)|)| ≤
      (1 / H.segLen) * (1 / H.wc + H.xi q / (H.vf * H.wc)) * ‖x - xHat‖ := by
  have hvf := hH.vf_pos; have hwc := hH.wc_pos; have hl := hH.segLen_pos
  have hξwc : 0 ≤ H.xi q / H.wc := div_nonneg (hH.xi_nonneg q) hwc.le
  have h := abs_mul_abs_sub_le (by positivity : 0 ≤ 1 / (H.vf * H.wc * H.segLen))
    (dA := H.vf * ‖x - xHat‖) (dB := (H.xi q / H.wc) * (H.wc * ‖x - xHat‖))
    (A₁ := H.vf * x (Sum.inr (Sum.inl q))) (A₂ := H.vf * xHat (Sum.inr (Sum.inl q)))
    (B₁ := (H.xi q / H.wc) * min (H.wc * (H.rhom - x i)) (H.vf * H.rhoc))
    (B₂ := (H.xi q / H.wc) * min (H.wc * (H.rhom - xHat i)) (H.vf * H.rhoc))
    (by rw [← mul_sub, abs_mul, abs_of_nonneg hvf.le]
        exact mul_le_mul_of_nonneg_left (abs_sub_le_norm x xHat _) hvf.le)
    (by rw [← mul_sub, abs_mul, abs_of_nonneg hξwc, ← mainlineSupplyNoRamp_def,
          ← mainlineSupplyNoRamp_def]
        exact mul_le_mul_of_nonneg_left
          ((abs_mainlineSupplyNoRamp_sub_le hwc.le H.vf H.rhom H.rhoc _ _).trans
            (mul_le_mul_of_nonneg_left (abs_sub_le_norm x xHat i) hwc.le)) hξwc)
  have hrhs : (1 / (H.vf * H.wc * H.segLen)) *
      (H.vf * ‖x - xHat‖ + (H.xi q / H.wc) * (H.wc * ‖x - xHat‖)) =
      (1 / H.segLen) * (1 / H.wc + H.xi q / (H.vf * H.wc)) * ‖x - xHat‖ := by
    field_simp [hH.vf_ne_zero, hH.wc_ne_zero, hH.segLen_ne_zero]
  rwa [hrhs] at h

private lemma comp_diverge_inner_le {m : ℕ} {H : ActmHighway m} (hH : H.IsWellPosed)
    (x xHat : ActmState m) (q : Fin m) {s : ℝ} (hs0 : 0 ≤ s) :
    |(1 / (H.vf * H.wc * H.segLen)) *
          |s * min (H.vf * x (Sum.inl (offRampMainlineIdx q))) (H.vf * H.rhoc) -
            (s / H.beta q) * (H.wc * (H.rhom - x (Sum.inr (Sum.inr q))))| -
        (1 / (H.vf * H.wc * H.segLen)) *
          (|s * min (H.vf * xHat (Sum.inl (offRampMainlineIdx q))) (H.vf * H.rhoc) -
            (s / H.beta q) * (H.wc * (H.rhom - xHat (Sum.inr (Sum.inr q))))|)| ≤
      (1 / H.segLen) * (s / H.wc + (s / H.beta q) * (1 / H.vf)) * ‖x - xHat‖ := by
  have hvf := hH.vf_pos; have hwc := hH.wc_pos; have hl := hH.segLen_pos
  have hsβ : 0 ≤ s / H.beta q := div_nonneg hs0 (hH.beta_pos q).le
  have h := abs_mul_abs_sub_le (by positivity : 0 ≤ 1 / (H.vf * H.wc * H.segLen))
    (dA := s * (H.vf * ‖x - xHat‖)) (dB := (s / H.beta q * H.wc) * ‖x - xHat‖)
    (A₁ := s * min (H.vf * x (Sum.inl (offRampMainlineIdx q))) (H.vf * H.rhoc))
    (A₂ := s * min (H.vf * xHat (Sum.inl (offRampMainlineIdx q))) (H.vf * H.rhoc))
    (B₁ := (s / H.beta q) * (H.wc * (H.rhom - x (Sum.inr (Sum.inr q)))))
    (B₂ := (s / H.beta q) * (H.wc * (H.rhom - xHat (Sum.inr (Sum.inr q)))))
    (by rw [← mul_sub, abs_mul, abs_of_nonneg hs0, ← mainlineDemandNoRamp_def,
          ← mainlineDemandNoRamp_def]
        exact mul_le_mul_of_nonneg_left
          ((abs_mainlineDemandNoRamp_sub_le hvf.le H.rhoc _ _).trans
            (mul_le_mul_of_nonneg_left (abs_sub_le_norm x xHat _) hvf.le)) hs0)
    (by have hrw : (s / H.beta q) * (H.wc * (H.rhom - x (Sum.inr (Sum.inr q)))) -
            (s / H.beta q) * (H.wc * (H.rhom - xHat (Sum.inr (Sum.inr q)))) =
            -((s / H.beta q * H.wc) *
              (x (Sum.inr (Sum.inr q)) - xHat (Sum.inr (Sum.inr q)))) := by ring
        rw [hrw, abs_neg, abs_mul, abs_of_nonneg (mul_nonneg hsβ hwc.le)]
        exact mul_le_mul_of_nonneg_left (abs_sub_le_norm x xHat _) (mul_nonneg hsβ hwc.le))
  have hrhs : (1 / (H.vf * H.wc * H.segLen)) *
      (s * (H.vf * ‖x - xHat‖) + (s / H.beta q * H.wc) * ‖x - xHat‖) =
      (1 / H.segLen) * (s / H.wc + (s / H.beta q) * (1 / H.vf)) * ‖x - xHat‖ := by
    field_simp [hH.vf_ne_zero, hH.wc_ne_zero, hH.segLen_ne_zero, hH.beta_ne_zero q]
  rwa [hrhs] at h

private lemma sum_abs_blockNat_eq_range {m n : ℕ} (H : ActmHighway m) (x xHat : ActmState m)
    (u : ActmInput m) {idx : ActmStateIdx m} (h : actmNonlinBlockLen m idx = n) :
    (∑ r : Fin (actmNonlinBlockLen m idx),
        |actmNonlinBlockNat H x u idx r.val - actmNonlinBlockNat H xHat u idx r.val|) =
      ∑ k ∈ Finset.range n,
        |actmNonlinBlockNat H x u idx k - actmNonlinBlockNat H xHat u idx k| :=
  sum_fin_actmNonlinBlockLen h
    (fun k ↦ |actmNonlinBlockNat H x u idx k - actmNonlinBlockNat H xHat u idx k|)

/-- Block $\ell_1$ state-Lipschitz bound across all seven ACTM segment categories:
$\sum_{r} |f_i(x, u)_r - f_i(\hat{x}, u)_r| \le \gamma_i \|x - \hat{x}\|_2$. -/
theorem sum_abs_actmNonlinBlock_sub_le {m : ℕ} {H : ActmHighway m} (hH : H.IsWellPosed)
    (x xHat : ActmState m) (u : ActmInput m) (idx : ActmStateIdx m) :
    ∑ r : Fin (actmNonlinBlockLen m idx),
        |actmNonlinBlock H x u idx r - actmNonlinBlock H xHat u idx r| ≤
      actmBlockLipschitzConst H idx * ‖x - xHat‖ := by
  simp only [actmNonlinBlock_apply]
  rcases idx with i | (q | q)
  · rcases eq_noRamp_or_onRamp_or_offRamp i with ⟨q, rfl, _⟩ | ⟨q, rfl, _⟩ | ⟨q, rfl, _⟩
    · by_cases hq0 : q.val = 0
      · have hq : q = 0 := Fin.ext hq0; subst hq
        have hm := hH.hm
        let q0 : Fin m := ⟨0, hm⟩
        rw [sum_abs_blockNat_eq_range H x xHat u (actmNonlinBlockLen_noRamp_zero m),
          actmBlockLipschitzConst_noRamp_zero H hm]
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
          actmNonlinBlockNat_noRamp_zero H _ u hm, actmSegSupply_noRamp, actmSegDemand_noRamp,
          actmSegSupply_onRamp, sub_self, abs_zero, add_zero]
        have hk0 := comp_supply_const_le hH x xHat (Sum.inl (noRampMainlineIdx 0)) (u (Sum.inl 0))
        rw [abs_sub_comm _ (u (Sum.inl 0)), abs_sub_comm _ (u (Sum.inl 0))] at hk0
        have hk1 := comp_noRampDem_onRampSup_le hH x xHat q0
          (Sum.inl (noRampMainlineIdx 0)) (by simp)
        have hk2 := comp_wc_kink_le hH x xHat (Sum.inl (noRampMainlineIdx 0))
        have hk3 := comp_vf_kink_le hH x xHat (Sum.inl (noRampMainlineIdx 0))
        have hk4 := comp_wc_kink_le hH x xHat (Sum.inl (onRampMainlineIdx q0))
        have hk5 := comp_merge_inner_le hH x xHat q0 (Sum.inl (onRampMainlineIdx q0))
        dsimp only [q0] at hk1 hk4 hk5
        have hsum :
            (1 / H.segLen) * ‖x - xHat‖ +
              (1 / H.segLen) * (Real.sqrt 2 / H.wc + 1 / H.vf) * ‖x - xHat‖ +
              4 * ((1 / H.segLen) * ‖x - xHat‖) +
              (1 / H.segLen) * (1 / H.wc + H.xi ⟨0, hm⟩ / (H.vf * H.wc)) * ‖x - xHat‖ -
              (1 / H.segLen) * ‖x - xHat‖ =
            (1 / H.segLen) *
              ((1 + Real.sqrt 2) / H.wc + 1 / H.vf + H.xi ⟨0, hm⟩ / (H.vf * H.wc) + 4) *
              ‖x - xHat‖ := by ring
        linarith
      · by_cases hqm : q.val = m
        · have hq : q = Fin.last m := Fin.ext hqm; subst hq
          have hm := hH.hm
          let qm1 : Fin m := ⟨m - 1, by omega⟩
          rw [sum_abs_blockNat_eq_range H x xHat u (actmNonlinBlockLen_noRamp_last m),
            actmBlockLipschitzConst_noRamp_last H hm]
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
            actmNonlinBlockNat_noRamp_last H _ u hm, actmSegDemand_offRamp, actmSegSupply_noRamp,
            actmSegDemand_noRamp, sub_self, abs_zero, add_zero]
          have hk0 := comp_offRampDem_noRampSup_le hH x xHat qm1
            (Sum.inl (noRampMainlineIdx (Fin.last m)))
          have hk1 := comp_demand_const_le hH x xHat
            (Sum.inl (noRampMainlineIdx (Fin.last m))) (u (Sum.inl 1))
          have hk2 := comp_diverge_inner_le hH x xHat qm1 (hH.barBeta_pos qm1).le
          have hk3 := comp_wc_kink_le hH x xHat (Sum.inl (noRampMainlineIdx (Fin.last m)))
          have hk4 := comp_vf_kink_le hH x xHat (Sum.inl (noRampMainlineIdx (Fin.last m)))
          have hk5 := comp_vf_kink_le hH x xHat (Sum.inl (offRampMainlineIdx qm1))
          dsimp only [qm1] at hk0 hk2 hk5 ⊢
          have hsum :
              (1 / H.segLen) *
                (H.barBeta ⟨m - 1, by omega⟩ / H.wc +
                  (1 + H.barBeta ⟨m - 1, by omega⟩ / H.beta ⟨m - 1, by omega⟩) * (1 / H.vf)) *
                ‖x - xHat‖ +
              (1 / H.segLen) *
                (H.barBeta ⟨m - 1, by omega⟩ / H.wc +
                  (H.barBeta ⟨m - 1, by omega⟩ / H.beta ⟨m - 1, by omega⟩) * (1 / H.vf)) *
                ‖x - xHat‖ +
              4 * ((1 / H.segLen) * ‖x - xHat‖) =
              (1 / H.segLen) *
                (2 * H.barBeta ⟨m - 1, by omega⟩ / H.wc +
                  (1 + 2 * (H.barBeta ⟨m - 1, by omega⟩ / H.beta ⟨m - 1, by omega⟩)) *
                    (1 / H.vf) + 4) * ‖x - xHat‖ := by ring
          linarith
        · have hpos : 0 < q.val := Nat.pos_of_ne_zero hq0
          have hlt : q.val < m := by omega
          let qm1 : Fin m := ⟨q.val - 1, by omega⟩
          let q0 : Fin m := ⟨q.val, hlt⟩
          rw [sum_abs_blockNat_eq_range H x xHat u (actmNonlinBlockLen_noRamp_interior hpos hlt),
            actmBlockLipschitzConst_noRamp_interior H hpos hlt]
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
            actmNonlinBlockNat_noRamp_interior H _ u hpos hlt, actmSegDemand_offRamp,
            actmSegSupply_noRamp, actmSegDemand_noRamp, actmSegSupply_onRamp, sub_self, abs_zero,
            add_zero]
          have hk0 := comp_offRampDem_noRampSup_le hH x xHat qm1 (Sum.inl (noRampMainlineIdx q))
          have hk1 := comp_noRampDem_onRampSup_le hH x xHat q0
            (Sum.inl (noRampMainlineIdx q)) (by simp)
          have hk2 := comp_diverge_inner_le hH x xHat qm1 (hH.barBeta_pos qm1).le
          have hk3 := comp_wc_kink_le hH x xHat (Sum.inl (noRampMainlineIdx q))
          have hk4 := comp_vf_kink_le hH x xHat (Sum.inl (noRampMainlineIdx q))
          have hk5 := comp_wc_kink_le hH x xHat (Sum.inl (onRampMainlineIdx q0))
          have hk6 := comp_merge_inner_le hH x xHat q0 (Sum.inl (onRampMainlineIdx q0))
          have hk7 := comp_vf_kink_le hH x xHat (Sum.inl (offRampMainlineIdx qm1))
          dsimp only [qm1, q0] at hk0 hk1 hk2 hk5 hk6 hk7 ⊢
          have hsum :
              (1 / H.segLen) *
                (H.barBeta ⟨q.val - 1, by omega⟩ / H.wc +
                  (1 + H.barBeta ⟨q.val - 1, by omega⟩ / H.beta ⟨q.val - 1, by omega⟩) *
                    (1 / H.vf)) * ‖x - xHat‖ +
              (1 / H.segLen) * (Real.sqrt 2 / H.wc + 1 / H.vf) * ‖x - xHat‖ +
              (1 / H.segLen) *
                (H.barBeta ⟨q.val - 1, by omega⟩ / H.wc +
                  (H.barBeta ⟨q.val - 1, by omega⟩ / H.beta ⟨q.val - 1, by omega⟩) *
                    (1 / H.vf)) * ‖x - xHat‖ +
              4 * ((1 / H.segLen) * ‖x - xHat‖) +
              (1 / H.segLen) * (1 / H.wc + H.xi ⟨q.val, hlt⟩ / (H.vf * H.wc)) * ‖x - xHat‖ =
              (1 / H.segLen) *
                ((1 + Real.sqrt 2 + 2 * H.barBeta ⟨q.val - 1, by omega⟩) / H.wc +
                  (1 + H.barBeta ⟨q.val - 1, by omega⟩ / H.beta ⟨q.val - 1, by omega⟩) *
                    (2 / H.vf) + H.xi ⟨q.val, hlt⟩ / (H.vf * H.wc) + 4) * ‖x - xHat‖ := by ring
          linarith
    · rw [sum_abs_blockNat_eq_range H x xHat u (actmNonlinBlockLen_onRamp q),
        actmBlockLipschitzConst_onRamp]
      have hk0 := abs_actmNonlinBlockNat_onRamp_zero_sub_le hH q x xHat u
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
        actmNonlinBlockNat_onRamp, actmSegDemand_noRamp, actmSegSupply_onRamp,
        actmSegDemand_onRamp, actmSegSupply_offRamp, sub_self, abs_zero, add_zero] at hk0 ⊢
      have hk1 := comp_noRampDem_noRampSup_le hH x xHat
        (Sum.inl (onRampMainlineIdx q)) (Sum.inl (offRampMainlineIdx q))
      have hk2 := comp_vf_kink_le hH x xHat (Sum.inl (noRampMainlineIdx q.castSucc))
      have hk3 := comp_wc_kink_le hH x xHat (Sum.inl (onRampMainlineIdx q))
      have hk4 := comp_vf_kink_le hH x xHat (Sum.inl (onRampMainlineIdx q))
      have hk5 := comp_wc_kink_le hH x xHat (Sum.inl (offRampMainlineIdx q))
      have hk6 := comp_merge_inner_le hH x xHat q (Sum.inl (onRampMainlineIdx q))
      have hsum :
          (1 / H.segLen) * (Real.sqrt 2 / H.wc + 1 / H.vf) * ‖x - xHat‖ +
            (1 / H.segLen) * (1 / H.wc + 1 / H.vf) * ‖x - xHat‖ +
            5 * ((1 / H.segLen) * ‖x - xHat‖) +
            (1 / H.segLen) * (1 / H.wc + H.xi q / (H.vf * H.wc)) * ‖x - xHat‖ =
          (1 / H.segLen) *
            ((2 + Real.sqrt 2) / H.wc + 2 / H.vf + H.xi q / (H.vf * H.wc) + 5) * ‖x - xHat‖ := by
        ring
      linarith
    · rw [sum_abs_blockNat_eq_range H x xHat u (actmNonlinBlockLen_offRamp q),
        actmBlockLipschitzConst_offRamp]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
        actmNonlinBlockNat_offRamp, actmSegDemand_onRamp, actmSegSupply_offRamp,
        actmSegDemand_offRamp, actmSegSupply_noRamp, sub_self, abs_zero, add_zero]
      have hk0 := comp_noRampDem_noRampSup_le hH x xHat
        (Sum.inl (onRampMainlineIdx q)) (Sum.inl (offRampMainlineIdx q))
      have hk1 := comp_offRampDem_noRampSup_le hH x xHat q (Sum.inl (noRampMainlineIdx q.succ))
      have hk2 := comp_vf_kink_le hH x xHat (Sum.inl (onRampMainlineIdx q))
      have hk3 := comp_wc_kink_le hH x xHat (Sum.inl (offRampMainlineIdx q))
      have hk4 := comp_diverge_inner_le hH x xHat q zero_le_one
      simp only [one_mul] at hk4
      have hk5 := comp_wc_kink_le hH x xHat (Sum.inl (noRampMainlineIdx q.succ))
      have hk6 := comp_vf_kink_le hH x xHat (Sum.inl (offRampMainlineIdx q))
      have hsum :
          (1 / H.segLen) * (1 / H.wc + 1 / H.vf) * ‖x - xHat‖ +
            (1 / H.segLen) *
              (H.barBeta q / H.wc + (1 + H.barBeta q / H.beta q) * (1 / H.vf)) * ‖x - xHat‖ +
            (1 / H.segLen) * (1 / H.wc + (1 / H.beta q) * (1 / H.vf)) * ‖x - xHat‖ +
            4 * ((1 / H.segLen) * ‖x - xHat‖) =
          (1 / H.segLen) *
            ((2 + H.barBeta q) / H.wc +
              (2 + H.barBeta q / H.beta q + 1 / H.beta q) * (1 / H.vf) + 4) * ‖x - xHat‖ := by
        ring
      linarith
  · rw [sum_abs_blockNat_eq_range H x xHat u (actmNonlinBlockLen_onRampCell q),
      actmBlockLipschitzConst_onRampCell]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      actmNonlinBlockNat_onRampCell, sub_self, abs_zero, add_zero]
    have hk0 := comp_supply_const_le hH x xHat (Sum.inr (Sum.inl q)) (u (Sum.inr (Sum.inl q)))
    have hk1 := comp_merge_inner_le hH x xHat q (Sum.inl (onRampMainlineIdx q))
    have hk2 := comp_wc_kink_le hH x xHat (Sum.inr (Sum.inl q))
    have hk3 := comp_wc_kink_le hH x xHat (Sum.inl (onRampMainlineIdx q))
    linarith
  · rw [sum_abs_blockNat_eq_range H x xHat u (actmNonlinBlockLen_offRampCell q),
      actmBlockLipschitzConst_offRampCell]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      actmNonlinBlockNat_offRampCell, actmSegDemand_offRamp, actmSegSupply_noRamp, sub_self,
      abs_zero, add_zero]
    have hk0 := comp_offRampDem_noRampSup_le hH x xHat q (Sum.inl (noRampMainlineIdx q.succ))
    have hk1 := comp_demand_const_le hH x xHat (Sum.inr (Sum.inr q)) (u (Sum.inr (Sum.inr q)))
    have hk2 := comp_diverge_inner_le hH x xHat q zero_le_one
    simp only [one_mul] at hk2
    have hk3 := comp_wc_kink_le hH x xHat (Sum.inl (noRampMainlineIdx q.succ))
    have hk4 := comp_vf_kink_le hH x xHat (Sum.inr (Sum.inr q))
    have hk5 := comp_vf_kink_le hH x xHat (Sum.inl (offRampMainlineIdx q))
    have hsum :
        (1 / H.segLen) *
          (H.barBeta q / H.wc + (1 + H.barBeta q / H.beta q) * (1 / H.vf)) * ‖x - xHat‖ +
          (1 / H.segLen) * (1 / H.wc + (1 / H.beta q) * (1 / H.vf)) * ‖x - xHat‖ +
          4 * ((1 / H.segLen) * ‖x - xHat‖) =
        (1 / H.segLen) *
          ((1 + H.barBeta q) / H.wc +
            (1 + H.barBeta q / H.beta q + 1 / H.beta q) * (1 / H.vf) + 4) * ‖x - xHat‖ := by
      ring
    linarith

private lemma sum_sq_le_sq_sum_of_nonneg {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∑ i ∈ s, (f i) ^ 2) ≤ (∑ i ∈ s, f i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∑ i ∈ s, f i :=
      Finset.sum_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hih := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    nlinarith

/-- Squared Euclidean block Lipschitz bound across all seven ACTM segment categories:
$\sum_{r} (f_i(x, u)_r - f_i(\hat{x}, u)_r)^2 \le \gamma_i^2 \|x - \hat{x}\|_2^2$. -/
theorem sum_sq_actmNonlinBlock_sub_le {m : ℕ} {H : ActmHighway m} (hH : H.IsWellPosed)
    (x xHat : ActmState m) (u : ActmInput m) (idx : ActmStateIdx m) :
    ∑ r : Fin (actmNonlinBlockLen m idx),
        (actmNonlinBlock H x u idx r - actmNonlinBlock H xHat u idx r) ^ 2 ≤
      (actmBlockLipschitzConst H idx) ^ 2 * ‖x - xHat‖ ^ 2 := by
  have habs := sum_abs_actmNonlinBlock_sub_le hH x xHat u idx
  have hγ := actmBlockLipschitzConst_nonneg hH idx
  calc
    ∑ r : Fin (actmNonlinBlockLen m idx),
        (actmNonlinBlock H x u idx r - actmNonlinBlock H xHat u idx r) ^ 2
      = ∑ r : Fin (actmNonlinBlockLen m idx),
          |actmNonlinBlock H x u idx r - actmNonlinBlock H xHat u idx r| ^ 2 :=
        Finset.sum_congr rfl fun r _ ↦ (sq_abs _).symm
    _ ≤ (∑ r : Fin (actmNonlinBlockLen m idx),
          |actmNonlinBlock H x u idx r - actmNonlinBlock H xHat u idx r|) ^ 2 :=
        sum_sq_le_sq_sum_of_nonneg Finset.univ fun _ _ ↦ abs_nonneg _
    _ ≤ (actmBlockLipschitzConst H idx * ‖x - xHat‖) ^ 2 :=
        (sq_le_sq₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
          (mul_nonneg hγ (norm_nonneg (x - xHat)))).mpr habs
    _ = (actmBlockLipschitzConst H idx) ^ 2 * ‖x - xHat‖ ^ 2 := mul_pow _ _ 2

/-! ### 4. Global ACTM Lipschitz Constant $\gamma_l$, Explicit Formula, and Joint Continuity -/

/-- Analytical global Euclidean Lipschitz constant
$\gamma_l = \sqrt{\sum_{i=1}^n \gamma_i^2}$ of the stacked ACTM nonlinearity $f(x, u)$. -/
noncomputable def actmLipschitzConst {m : ℕ} (H : ActmHighway m) : ℝ :=
  Real.sqrt (∑ idx : ActmStateIdx m, (actmBlockLipschitzConst H idx) ^ 2)

/-- Definitional unfolding of `actmLipschitzConst`. -/
theorem actmLipschitzConst_def {m : ℕ} (H : ActmHighway m) :
    actmLipschitzConst H =
      Real.sqrt (∑ idx : ActmStateIdx m, (actmBlockLipschitzConst H idx) ^ 2) := by rfl

/-- Nonnegativity of `actmLipschitzConst H`. -/
theorem actmLipschitzConst_nonneg {m : ℕ} (H : ActmHighway m) :
    0 ≤ actmLipschitzConst H :=
  Real.sqrt_nonneg _

/-- Strict positivity of `actmLipschitzConst H` on any well-posed stretched highway `H`. -/
theorem actmLipschitzConst_pos {m : ℕ} {H : ActmHighway m} (hH : H.IsWellPosed) :
    0 < actmLipschitzConst H := by
  rw [actmLipschitzConst_def, Real.sqrt_pos]
  have hpos := sq_pos_of_pos (actmBlockLipschitzConst_pos hH (Sum.inl (noRampMainlineIdx 0)))
  have hle := Finset.single_le_sum (fun idx _ ↦ sq_nonneg (actmBlockLipschitzConst H idx))
    (Finset.mem_univ (Sum.inl (noRampMainlineIdx 0)))
  linarith

private lemma sum_mainlineIdx {m : ℕ} (g : ActmMainlineIdx m → ℝ) :
    (∑ i : ActmMainlineIdx m, g i) =
      (∑ q : Fin (m + 1), g (noRampMainlineIdx q)) +
        (∑ q : Fin m, g (onRampMainlineIdx q)) +
        (∑ q : Fin m, g (offRampMainlineIdx q)) := by
  let e : (Fin (m + 1) ⊕ Fin m ⊕ Fin m) ≃ ActmMainlineIdx m :=
    Equiv.ofBijective (fun s ↦ match s with
      | Sum.inl q => noRampMainlineIdx q
      | Sum.inr (Sum.inl q) => onRampMainlineIdx q
      | Sum.inr (Sum.inr q) => offRampMainlineIdx q) <| by
      rw [Fintype.bijective_iff_injective_and_card]
      refine ⟨?_, by simp only [Fintype.card_sum, Fintype.card_fin]; omega⟩
      rintro (q₁ | q₁ | q₁) (q₂ | q₂ | q₂) h
      · exact congrArg Sum.inl (noRampMainlineIdx_injective h)
      · exact absurd h (noRampMainlineIdx_ne_onRampMainlineIdx q₁ q₂)
      · exact absurd h (noRampMainlineIdx_ne_offRampMainlineIdx q₁ q₂)
      · exact absurd h (onRampMainlineIdx_ne_noRampMainlineIdx q₁ q₂)
      · exact congrArg (Sum.inr ∘ Sum.inl) (onRampMainlineIdx_injective h)
      · exact absurd h (onRampMainlineIdx_ne_offRampMainlineIdx q₁ q₂)
      · exact absurd h (offRampMainlineIdx_ne_noRampMainlineIdx q₁ q₂)
      · exact absurd h (offRampMainlineIdx_ne_onRampMainlineIdx q₁ q₂)
      · exact congrArg (Sum.inr ∘ Sum.inr) (offRampMainlineIdx_injective h)
  rw [← Equiv.sum_comp e]
  simp only [e, Equiv.ofBijective_apply, Fintype.sum_sum_type, add_assoc]

/-- Closed-form seven-part decomposition of `actmLipschitzConst H` on a well-posed stretched
highway `H` with factor `1 / H.segLen` factored out of `Real.sqrt`, summing the squared weights of
the first mainline segment, terminal mainline segment, interior ramp-free mainline segments,
on-ramp mainline segments, on-ramp cells, off-ramp mainline segments, and off-ramp cells. -/
theorem actmLipschitzConst_eq_formula {m : ℕ} {H : ActmHighway m} (hH : H.IsWellPosed) :
    actmLipschitzConst H =
      (1 / H.segLen) * Real.sqrt
        (((1 + Real.sqrt 2) / H.wc + 1 / H.vf + H.xi ⟨0, hH.hm⟩ / (H.vf * H.wc) + 4) ^ 2 +
          (2 * H.barBeta ⟨m - 1, by have := hH.hm; omega⟩ / H.wc +
            (1 + 2 * (H.barBeta ⟨m - 1, by have := hH.hm; omega⟩ /
                H.beta ⟨m - 1, by have := hH.hm; omega⟩)) * (1 / H.vf) + 4) ^ 2 +
          (∑ k : Fin (m - 1),
            ((1 + Real.sqrt 2 + 2 * H.barBeta ⟨k.val, by omega⟩) / H.wc +
              (1 + H.barBeta ⟨k.val, by omega⟩ / H.beta ⟨k.val, by omega⟩) * (2 / H.vf) +
              H.xi ⟨k.val + 1, by omega⟩ / (H.vf * H.wc) + 4) ^ 2) +
          (∑ q : Fin m,
            ((2 + Real.sqrt 2) / H.wc + 2 / H.vf + H.xi q / (H.vf * H.wc) + 5) ^ 2) +
          (∑ q : Fin m, (1 / H.wc + H.xi q / (H.vf * H.wc) + 3) ^ 2) +
          (∑ q : Fin m,
            ((2 + H.barBeta q) / H.wc +
              (2 + H.barBeta q / H.beta q + 1 / H.beta q) * (1 / H.vf) + 4) ^ 2) +
          (∑ q : Fin m,
            ((1 + H.barBeta q) / H.wc +
              (1 + H.barBeta q / H.beta q + 1 / H.beta q) * (1 / H.vf) + 4) ^ 2)) := by
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by have := hH.hm; omega⟩
  have hl_nonneg : 0 ≤ 1 / H.segLen := one_div_nonneg.mpr hH.segLen_pos.le
  rw [actmLipschitzConst_def, ← Real.sqrt_sq hl_nonneg, ← Real.sqrt_mul (sq_nonneg _)]
  congr 1
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, sum_mainlineIdx]
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ, Fin.castSucc_zero,
    actmBlockLipschitzConst_noRamp_zero H hH.hm, mul_pow,
    actmBlockLipschitzConst_noRamp_last H hH.hm, mul_pow]
  have hint :
      (∑ k : Fin r,
          (actmBlockLipschitzConst H (Sum.inl (noRampMainlineIdx k.succ.castSucc))) ^ 2) =
        (1 / H.segLen) ^ 2 * ∑ k : Fin (r + 1 - 1),
          ((1 + Real.sqrt 2 + 2 * H.barBeta ⟨k.val, by omega⟩) / H.wc +
            (1 + H.barBeta ⟨k.val, by omega⟩ / H.beta ⟨k.val, by omega⟩) * (2 / H.vf) +
            H.xi ⟨k.val + 1, by omega⟩ / (H.vf * H.wc) + 4) ^ 2 := by
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (finCongr rfl) _ _ fun k ↦ ?_
    have hpos : 0 < k.succ.castSucc.val := by simp
    have hlt : k.succ.castSucc.val < r + 1 := by simp
    rw [actmBlockLipschitzConst_noRamp_interior H hpos hlt]; dsimp only
    have hk1 : (⟨k.succ.castSucc.val - 1, by omega⟩ : Fin (r + 1)) =
        ⟨(finCongr rfl k).val, by omega⟩ := by ext; simp
    have hk2 : (⟨k.succ.castSucc.val, hlt⟩ : Fin (r + 1)) =
        ⟨(finCongr rfl k).val + 1, by omega⟩ := by ext; simp
    rw [hk1, hk2, mul_pow]
  have hon :
      (∑ q : Fin (r + 1), (actmBlockLipschitzConst H (Sum.inl (onRampMainlineIdx q))) ^ 2) =
        (1 / H.segLen) ^ 2 * ∑ q : Fin (r + 1),
          ((2 + Real.sqrt 2) / H.wc + 2 / H.vf + H.xi q / (H.vf * H.wc) + 5) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ ↦ by rw [actmBlockLipschitzConst_onRamp, mul_pow]
  have hoff :
      (∑ q : Fin (r + 1), (actmBlockLipschitzConst H (Sum.inl (offRampMainlineIdx q))) ^ 2) =
        (1 / H.segLen) ^ 2 * ∑ q : Fin (r + 1),
          ((2 + H.barBeta q) / H.wc +
            (2 + H.barBeta q / H.beta q + 1 / H.beta q) * (1 / H.vf) + 4) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ ↦ by rw [actmBlockLipschitzConst_offRamp, mul_pow]
  have hcellOn :
      (∑ q : Fin (r + 1), (actmBlockLipschitzConst H (Sum.inr (Sum.inl q))) ^ 2) =
        (1 / H.segLen) ^ 2 * ∑ q : Fin (r + 1),
          (1 / H.wc + H.xi q / (H.vf * H.wc) + 3) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ ↦ by rw [actmBlockLipschitzConst_onRampCell, mul_pow]
  have hcellOff :
      (∑ q : Fin (r + 1), (actmBlockLipschitzConst H (Sum.inr (Sum.inr q))) ^ 2) =
        (1 / H.segLen) ^ 2 * ∑ q : Fin (r + 1),
          ((1 + H.barBeta q) / H.wc +
            (1 + H.barBeta q / H.beta q + 1 / H.beta q) * (1 / H.vf) + 4) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ ↦ by rw [actmBlockLipschitzConst_offRampCell, mul_pow]
  rw [hint, hon, hoff, hcellOn, hcellOff]
  ring

/-- Pointwise Euclidean state-Lipschitz bound on the stacked ACTM nonlinearity
`actmNonlinMap H`. -/
theorem norm_actmNonlinMap_sub_state_le {m : ℕ} {H : ActmHighway m} (hH : H.IsWellPosed)
    (x xHat : ActmState m) (u : ActmInput m) :
    ‖actmNonlinMap H x u - actmNonlinMap H xHat u‖ ≤ actmLipschitzConst H * ‖x - xHat‖ := by
  have hsq :
      ‖actmNonlinMap H x u - actmNonlinMap H xHat u‖ ^ 2 ≤
        (actmLipschitzConst H * ‖x - xHat‖) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sigma]
    calc
      ∑ idx : ActmStateIdx m, ∑ r : Fin (actmNonlinBlockLen m idx),
          ((actmNonlinMap H x u - actmNonlinMap H xHat u).ofLp ⟨idx, r⟩) ^ 2
        ≤ ∑ idx : ActmStateIdx m, (actmBlockLipschitzConst H idx) ^ 2 * ‖x - xHat‖ ^ 2 := by
          refine Finset.sum_le_sum fun idx _ ↦ ?_
          simpa only [WithLp.ofLp_sub, Pi.sub_apply, actmNonlinMap_apply,
            actmNonlinBlock_apply] using sum_sq_actmNonlinBlock_sub_le hH x xHat u idx
      _ = (∑ idx : ActmStateIdx m, (actmBlockLipschitzConst H idx) ^ 2) * ‖x - xHat‖ ^ 2 := by
          rw [← Finset.sum_mul]
      _ = (actmLipschitzConst H * ‖x - xHat‖) ^ 2 := by
          rw [mul_pow, actmLipschitzConst_def,
            Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  exact (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (actmLipschitzConst_nonneg H) (norm_nonneg _))).mp hsq

/-- Global uniform state-Lipschitz continuity of the ACTM nonlinearity `actmNonlinMap H` with
constant `actmLipschitzConst H` across all states and inputs. -/
theorem isUniformStateLipschitz_actmNonlinMap {m : ℕ} {H : ActmHighway m} (hH : H.IsWellPosed) :
    IsUniformStateLipschitz (actmNonlinMap H) (actmLipschitzConst H) :=
  isUniformStateLipschitz_iff.mpr
    ⟨actmLipschitzConst_nonneg H, norm_actmNonlinMap_sub_state_le hH⟩

/-- Uniform state-Lipschitz continuity of the ACTM nonlinearity `actmNonlinMap H` on the physical
operating regions `actmStateRegion H` and `actmInputRegion H` with constant
`actmLipschitzConst H`. -/
theorem isUniformStateLipschitzOn_actmNonlinMap {m : ℕ} {H : ActmHighway m} (hH : H.IsWellPosed) :
    IsUniformStateLipschitzOn (actmNonlinMap H) (actmStateRegion H) (actmInputRegion H)
      (actmLipschitzConst H) :=
  (isUniformStateLipschitz_actmNonlinMap hH).isUniformStateLipschitzOn

private lemma sq_sub_input_block_le {c : ℝ} (hc : 0 ≤ c) (a b₁ b₂ K : ℝ) (hK : c ≤ K) :
    (c * |a - b₁| - c * |a - b₂|) ^ 2 ≤ K ^ 2 * (b₁ - b₂) ^ 2 := by
  have h1 : |c * |a - b₁| - c * (|a - b₂|)| ≤ K * |b₁ - b₂| := by
    calc
      |c * |a - b₁| - c * (|a - b₂|)|
        ≤ c * (0 + |b₁ - b₂|) :=
          abs_mul_abs_sub_le hc (by simp : |a - a| ≤ 0) (le_rfl : |b₁ - b₂| ≤ |b₁ - b₂|)
      _ = c * |b₁ - b₂| := by ring
      _ ≤ K * |b₁ - b₂| := mul_le_mul_of_nonneg_right hK (abs_nonneg _)
  have hsq := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (hc.trans hK) (abs_nonneg _))).mpr h1
  simpa only [sq_abs, mul_pow] using hsq

private lemma sum_sq_input_blockNat_eq_range {m n : ℕ} (H : ActmHighway m) (x : ActmState m)
    (u uHat : ActmInput m) {idx : ActmStateIdx m} (h : actmNonlinBlockLen m idx = n) :
    (∑ j : Fin (actmNonlinBlockLen m idx),
        (actmNonlinBlockNat H x u idx j.val - actmNonlinBlockNat H x uHat idx j.val) ^ 2) =
      ∑ k ∈ Finset.range n,
        (actmNonlinBlockNat H x u idx k - actmNonlinBlockNat H x uHat idx k) ^ 2 :=
  sum_fin_actmNonlinBlockLen h
    (fun k ↦ (actmNonlinBlockNat H x u idx k - actmNonlinBlockNat H x uHat idx k) ^ 2)

/-- Uniform Euclidean input-Lipschitz bound on the ACTM nonlinearity `actmNonlinMap H`:
since each boundary input coordinate enters at most a single nonlinearity coordinate with scale
`1 / (H.wc * H.segLen)` or `1 / (H.vf * H.segLen)`,
$\|f(x, u) - f(x, \hat{u})\|_2 \le \max\!\left(\frac{1}{w_c l}, \frac{1}{v_f l}\right)
\|u - \hat{u}\|_2$. -/
theorem norm_actmNonlinMap_sub_input_le {m : ℕ} {H : ActmHighway m} (hH : H.IsWellPosed)
    (x : ActmState m) (u uHat : ActmInput m) :
    ‖actmNonlinMap H x u - actmNonlinMap H x uHat‖ ≤
      max (1 / (H.wc * H.segLen)) (1 / (H.vf * H.segLen)) * ‖u - uHat‖ := by
  set Ku := max (1 / (H.wc * H.segLen)) (1 / (H.vf * H.segLen))
  have hvf := hH.vf_pos; have hwc := hH.wc_pos; have hl := hH.segLen_pos
  have hcw : 0 ≤ 1 / (H.wc * H.segLen) := by positivity
  have hcv : 0 ≤ 1 / (H.vf * H.segLen) := by positivity
  have hKu_nonneg : 0 ≤ Ku := hcw.trans (le_max_left _ _)
  have hm := hH.hm
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
  have hsq : ‖actmNonlinMap H x u - actmNonlinMap H x uHat‖ ^ 2 ≤ (Ku * ‖u - uHat‖) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sigma]
    let B : ActmStateIdx (r + 1) → ℝ := fun idx ↦
      ∑ j : Fin (actmNonlinBlockLen (r + 1) idx),
        (actmNonlinBlockNat H x u idx j.val - actmNonlinBlockNat H x uHat idx j.val) ^ 2
    change (∑ idx : ActmStateIdx (r + 1), B idx) ≤ (Ku * ‖u - uHat‖) ^ 2
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type,
      sum_mainlineIdx (fun i ↦ B (Sum.inl i)),
      Fin.sum_univ_castSucc, Fin.sum_univ_succ, Fin.castSucc_zero]
    have hon : ∀ q : Fin (r + 1), B (Sum.inl (onRampMainlineIdx q)) = 0 := fun q ↦ by
      dsimp only [B]
      rw [sum_sq_input_blockNat_eq_range H x u uHat (actmNonlinBlockLen_onRamp q)]
      simp [actmNonlinBlockNat_onRamp]
    have hoff : ∀ q : Fin (r + 1), B (Sum.inl (offRampMainlineIdx q)) = 0 := fun q ↦ by
      dsimp only [B]
      rw [sum_sq_input_blockNat_eq_range H x u uHat (actmNonlinBlockLen_offRamp q)]
      simp [actmNonlinBlockNat_offRamp]
    have hint : ∀ k : Fin r, B (Sum.inl (noRampMainlineIdx k.succ.castSucc)) = 0 := fun k ↦ by
      dsimp only [B]
      have hpos : 0 < k.succ.castSucc.val := by simp
      have hlt : k.succ.castSucc.val < r + 1 := by simp
      rw [sum_sq_input_blockNat_eq_range H x u uHat (actmNonlinBlockLen_noRamp_interior hpos hlt)]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero,
        actmNonlinBlockNat_noRamp_interior H _ _ hpos hlt, sub_self, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, add_zero]
    simp only [hon, hoff, hint, Finset.sum_const_zero, add_zero]
    have hb0 :
        B (Sum.inl (noRampMainlineIdx 0)) ≤ Ku ^ 2 * (u (Sum.inl 0) - uHat (Sum.inl 0)) ^ 2 := by
      dsimp only [B]
      rw [sum_sq_input_blockNat_eq_range H x u uHat (actmNonlinBlockLen_noRamp_zero (r + 1))]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
        actmNonlinBlockNat_noRamp_zero H x _ hm, sub_self, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, add_zero]
      simpa only [abs_sub_comm (u (Sum.inl 0)), abs_sub_comm (uHat (Sum.inl 0))] using
        sq_sub_input_block_le hcw (actmSegSupply H x (noRampMainlineIdx 0))
          (u (Sum.inl 0)) (uHat (Sum.inl 0)) Ku (le_max_left _ _)
    have hbN : B (Sum.inl (noRampMainlineIdx (Fin.last (r + 1)))) ≤
        Ku ^ 2 * (u (Sum.inl 1) - uHat (Sum.inl 1)) ^ 2 := by
      dsimp only [B]
      rw [sum_sq_input_blockNat_eq_range H x u uHat (actmNonlinBlockLen_noRamp_last (r + 1))]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
        actmNonlinBlockNat_noRamp_last H x _ hm, sub_self, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, add_zero]
      exact sq_sub_input_block_le hcv
        (actmSegDemand H x (noRampMainlineIdx (Fin.last (r + 1))))
        (u (Sum.inl 1)) (uHat (Sum.inl 1)) Ku (le_max_right _ _)
    have hcellOn : (∑ q : Fin (r + 1), B (Sum.inr (Sum.inl q))) ≤
        ∑ q : Fin (r + 1), Ku ^ 2 * (u (Sum.inr (Sum.inl q)) - uHat (Sum.inr (Sum.inl q))) ^ 2 :=
      Finset.sum_le_sum fun q _ ↦ by
        dsimp only [B]
        rw [sum_sq_input_blockNat_eq_range H x u uHat (actmNonlinBlockLen_onRampCell q)]
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
          actmNonlinBlockNat_onRampCell, sub_self, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, add_zero]
        exact sq_sub_input_block_le hcw
          (mainlineSupplyNoRamp H.wc H.vf H.rhom H.rhoc (x (Sum.inr (Sum.inl q))))
          (u (Sum.inr (Sum.inl q))) (uHat (Sum.inr (Sum.inl q))) Ku (le_max_left _ _)
    have hcellOff : (∑ q : Fin (r + 1), B (Sum.inr (Sum.inr q))) ≤
        ∑ q : Fin (r + 1), Ku ^ 2 * (u (Sum.inr (Sum.inr q)) - uHat (Sum.inr (Sum.inr q))) ^ 2 :=
      Finset.sum_le_sum fun q _ ↦ by
        dsimp only [B]
        rw [sum_sq_input_blockNat_eq_range H x u uHat (actmNonlinBlockLen_offRampCell q)]
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
          actmNonlinBlockNat_offRampCell, sub_self, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, add_zero]
        exact sq_sub_input_block_le hcv
          (mainlineDemandNoRamp H.vf H.rhoc (x (Sum.inr (Sum.inr q))))
          (u (Sum.inr (Sum.inr q))) (uHat (Sum.inr (Sum.inr q))) Ku (le_max_right _ _)
    have hunorm :
        (Ku * ‖u - uHat‖) ^ 2 =
          Ku ^ 2 * (u (Sum.inl 0) - uHat (Sum.inl 0)) ^ 2 +
            Ku ^ 2 * (u (Sum.inl 1) - uHat (Sum.inl 1)) ^ 2 +
            (∑ q : Fin (r + 1),
              Ku ^ 2 * (u (Sum.inr (Sum.inl q)) - uHat (Sum.inr (Sum.inl q))) ^ 2) +
            (∑ q : Fin (r + 1),
              Ku ^ 2 * (u (Sum.inr (Sum.inr q)) - uHat (Sum.inr (Sum.inr q))) ^ 2) := by
      rw [mul_pow, EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type, Fin.sum_univ_two,
        Fintype.sum_sum_type]
      simp only [WithLp.ofLp_sub, Pi.sub_apply, ← Finset.mul_sum]; ring
    linarith
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hKu_nonneg (norm_nonneg _))).mp hsq

/-- Joint state-and-input Euclidean Lipschitz bound on the stacked ACTM nonlinearity
`actmNonlinMap H`. -/
theorem norm_actmNonlinMap_sub_le {m : ℕ} {H : ActmHighway m} (hH : H.IsWellPosed)
    (x xHat : ActmState m) (u uHat : ActmInput m) :
    ‖actmNonlinMap H x u - actmNonlinMap H xHat uHat‖ ≤
      actmLipschitzConst H * ‖x - xHat‖ +
        max (1 / (H.wc * H.segLen)) (1 / (H.vf * H.segLen)) * ‖u - uHat‖ := by
  calc
    ‖actmNonlinMap H x u - actmNonlinMap H xHat uHat‖
      = ‖(actmNonlinMap H x u - actmNonlinMap H xHat u) +
          (actmNonlinMap H xHat u - actmNonlinMap H xHat uHat)‖ := by congr 1; abel
    _ ≤ ‖actmNonlinMap H x u - actmNonlinMap H xHat u‖ +
          ‖actmNonlinMap H xHat u - actmNonlinMap H xHat uHat‖ := norm_add_le _ _
    _ ≤ actmLipschitzConst H * ‖x - xHat‖ +
          max (1 / (H.wc * H.segLen)) (1 / (H.vf * H.segLen)) * ‖u - uHat‖ :=
        add_le_add (norm_actmNonlinMap_sub_state_le hH x xHat u)
          (norm_actmNonlinMap_sub_input_le hH xHat u uHat)

/-- Joint continuity of the stacked ACTM nonlinearity `(x, u) ↦ actmNonlinMap H x u`. -/
theorem continuous_actmNonlinMap {m : ℕ} {H : ActmHighway m} (hH : H.IsWellPosed) :
    Continuous (fun p : ActmState m × ActmInput m ↦ actmNonlinMap H p.1 p.2) := by
  set Ku := max (1 / (H.wc * H.segLen)) (1 / (H.vf * H.segLen))
  have hKu : 0 ≤ Ku :=
    (one_div_nonneg.mpr (mul_pos hH.wc_pos hH.segLen_pos).le).trans (le_max_left _ _)
  let K : NNReal := ⟨actmLipschitzConst H + Ku, add_nonneg (actmLipschitzConst_nonneg H) hKu⟩
  have hLip : LipschitzWith K (fun p : ActmState m × ActmInput m ↦ actmNonlinMap H p.1 p.2) := by
    refine lipschitzWith_iff_norm_sub_le.mpr fun p q ↦ ?_
    have hx : ‖p.1 - q.1‖ ≤ ‖p - q‖ := le_max_left _ _
    have hu : ‖p.2 - q.2‖ ≤ ‖p - q‖ := le_max_right _ _
    calc
      ‖actmNonlinMap H p.1 p.2 - actmNonlinMap H q.1 q.2‖
        ≤ actmLipschitzConst H * ‖p.1 - q.1‖ + Ku * ‖p.2 - q.2‖ :=
          norm_actmNonlinMap_sub_le hH p.1 q.1 p.2 q.2
      _ ≤ actmLipschitzConst H * ‖p - q‖ + Ku * ‖p - q‖ :=
          add_le_add (mul_le_mul_of_nonneg_left hx (actmLipschitzConst_nonneg H))
            (mul_le_mul_of_nonneg_left hu hKu)
      _ = (K : ℝ) * ‖p - q‖ := by
          change _ = (actmLipschitzConst H + Ku) * ‖p - q‖; ring
  exact hLip.continuous

/-- Joint continuity of the one-step ACTM state-evolution map `(x, u) ↦ actmNextState H x u`. -/
theorem continuous_actmNextState {m : ℕ} {H : ActmHighway m} (hH : H.IsWellPosed) :
    Continuous (fun p : ActmState m × ActmInput m ↦ actmNextState H p.1 p.2) := by
  have heq : (fun p : ActmState m × ActmInput m ↦ actmNextState H p.1 p.2) =
      fun p : ActmState m × ActmInput m ↦
        WithLp.toLp 2 (fun idx ↦
          (∑ j, actmLinearMatrix H idx j * p.1 j) +
            (∑ r, actmNonlinDistMatrix H idx r * actmNonlinMap H p.1 p.2 r) +
            (∑ k, actmInputMatrix H idx k * p.2 k)) := by
    ext p idx
    rw [actmNextState_eq_stateSpace hH p.1 p.2]
    simp [Matrix.mulVec, dotProduct]
  rw [heq]
  have hf := continuous_actmNonlinMap hH
  fun_prop

end Papers.arxiv_2110_00912
