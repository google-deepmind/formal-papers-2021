module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamed Sadeghi, Sebastian Banert, Pontus
   Giselsson, "Forward--Backward Splitting with Deviations for Monotone Inclusions",
   arXiv:2112.00776 (v2), https://arxiv.org/abs/2112.00776. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.MonotoneOperator.MaximalMonotone
public import PaperLib.Optimization.MonotoneOperator.PreconditionedProximalPoint
public import PaperLib.Optimization.MonotoneOperator.Perturbation
public import TauCeti.Topology.Algebra.Module.WeakSpace

import PaperLib.Optimization.MonotoneOperator.SumTheorem
import Mathlib.Analysis.InnerProductSpace.Convex
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact

/-!
# Metric Geometry, $M$-Cocoercivity, and Weighted Opial Convergence

This module formalizes the Hilbert-space preliminaries of Section 2 of
*Forward--Backward Splitting with Deviations for Monotone Inclusions* (`arXiv:2112.00776v2`)
directly on the canonical `PaperLib.Optimization.MonotoneOperator` carriers
`IsMetricOperator`, `metricNorm`, `IsMaximalMonotone`, `opAdd`, and `ofFun`.

## Main declarations

- `Papers.arxiv_2112_00776.isMetricOperator_of_isSymmetric_pos`: every bounded self-adjoint
  strongly positive operator satisfies `MonotoneOperator.IsMetricOperator`.
- `Papers.arxiv_2112_00776.metricInv`: the bounded inverse $M^{-1}$ of a bijective continuous
  linear operator $M$ on a complete real Hilbert space, together with
  `isMetricOperator_metricInv`, `young_inner_metric`, and `young_metricNorm_add_sq`.
- `Papers.arxiv_2112_00776.IsMetricLipschitz` and
  `Papers.arxiv_2112_00776.IsMetricCocoercive`: $M$-metric Lipschitz continuity and
  cocoercivity, maximal monotonicity of $C$ and $A + C$, and the reformulated cocoercivity
  inequality.
- `Papers.arxiv_2112_00776.existsUnique_tendsto_toWeakSpace_of_metricNorm_tendsto`:
  Opial's weak convergence principle in the $M$-induced Hilbert metric.

## Source correspondence

- `ms.tex` (`arXiv:2112.00776v2`), Section 2 (`sec:prelim`,
  lines 233–270) and Section 3 (`sec:alg`, line 293).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_00776

open Filter Topology Set
open scoped InnerProductSpace

section MetricOperators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Any bounded, self-adjoint, strongly positive linear operator on a real inner product space is a
metric operator in the sense of `MonotoneOperator.IsMetricOperator` with upper bound `‖M‖`. -/
theorem isMetricOperator_of_isSymmetric_pos {M : H →L[ℝ] H}
    (hsym : M.toLinearMap.IsSymmetric) {c : ℝ} (hc : 0 < c)
    (hpos : ∀ x : H, c * ‖x‖ ^ 2 ≤ ⟪x, M x⟫_ℝ) :
    MonotoneOperator.IsMetricOperator M c ‖M‖ := by
  refine ⟨hsym, hc, hpos, fun x ↦ ?_⟩
  calc
    ⟪x, M x⟫_ℝ ≤ ‖x‖ * ‖M x‖ := real_inner_le_norm x (M x)
    _ ≤ ‖x‖ * (‖M‖ * ‖x‖) :=
      mul_le_mul_of_nonneg_left (M.le_opNorm x) (norm_nonneg x)
    _ = ‖M‖ * ‖x‖ ^ 2 := by ring

/-- Four-point $M$-inner-product polarization identity used in the Lyapunov analysis:
$2\langle a - b, c - d\rangle_M = \|a - d\|_M^2 + \|b - c\|_M^2 - \|a - c\|_M^2 - \|b - d\|_M^2$. -/
theorem two_inner_metric_sub_sub {M : H →L[ℝ] H} {lMin lMax : ℝ}
    (hM : MonotoneOperator.IsMetricOperator M lMin lMax) (a b c d : H) :
    2 * ⟪a - b, M (c - d)⟫_ℝ =
      MonotoneOperator.metricNorm M (a - d) ^ 2 + MonotoneOperator.metricNorm M (b - c) ^ 2 -
      MonotoneOperator.metricNorm M (a - c) ^ 2 - MonotoneOperator.metricNorm M (b - d) ^ 2 := by
  rw [MonotoneOperator.metricNorm_sub_sq hM a d, MonotoneOperator.metricNorm_sub_sq hM b c,
    MonotoneOperator.metricNorm_sub_sq hM a c, MonotoneOperator.metricNorm_sub_sq hM b d,
    map_sub, inner_sub_left, inner_sub_right, inner_sub_right]
  linarith

variable [CompleteSpace H]

/-- The bounded linear inverse $M^{-1} : H \to_L H$ of a bijective continuous linear operator $M$
on a complete real Hilbert space (totalized to `0` when $M$ is not bijective). -/
noncomputable def metricInv (M : H →L[ℝ] H) : H →L[ℝ] H := by
  classical
  exact if h : Function.Bijective M then
    (ContinuousLinearEquiv.ofBijective M
      (LinearMap.ker_eq_bot.mpr h.1)
      (LinearMap.range_eq_top.mpr h.2)).symm.toContinuousLinearMap
  else 0

/-- Definitional unfolding of `metricInv`. -/
theorem metricInv_def (M : H →L[ℝ] H) :
    metricInv M =
      (by
        classical
        exact if h : Function.Bijective M then
          (ContinuousLinearEquiv.ofBijective M
            (LinearMap.ker_eq_bot.mpr h.1)
            (LinearMap.range_eq_top.mpr h.2)).symm.toContinuousLinearMap
        else 0) := by
  rfl

/-- For a metric operator $M$, `metricInv M` agrees with the inverse of
`hM.toContinuousLinearEquiv`. -/
theorem metricInv_eq_symm {M : H →L[ℝ] H} {lMin lMax : ℝ}
    (hM : MonotoneOperator.IsMetricOperator M lMin lMax) :
    metricInv M = hM.toContinuousLinearEquiv.symm.toContinuousLinearMap := by
  classical
  have hbij : Function.Bijective M := hM.bijective
  have hdef : metricInv M =
      (ContinuousLinearEquiv.ofBijective M
        (LinearMap.ker_eq_bot.mpr hbij.1)
        (LinearMap.range_eq_top.mpr hbij.2)).symm.toContinuousLinearMap := by
    simp only [metricInv_def, hbij, ↓reduceDIte]
  rw [hdef]
  ext y
  apply hbij.1
  change M ((ContinuousLinearEquiv.ofBijective M _ _).symm y) =
    M (hM.toContinuousLinearEquiv.symm y)
  have h1 : M ((ContinuousLinearEquiv.ofBijective M
      (LinearMap.ker_eq_bot.mpr hbij.1)
      (LinearMap.range_eq_top.mpr hbij.2)).symm y) = y :=
    (ContinuousLinearEquiv.ofBijective M
      (LinearMap.ker_eq_bot.mpr hbij.1)
      (LinearMap.range_eq_top.mpr hbij.2)).apply_symm_apply y
  have h2 : M (hM.toContinuousLinearEquiv.symm y) = y :=
    hM.toContinuousLinearEquiv.apply_symm_apply y
  exact h1.trans h2.symm

/-- Left inverse identity $M^{-1}(M x) = x$ for a metric operator $M$. -/
theorem metricInv_apply_self {M : H →L[ℝ] H} {lMin lMax : ℝ}
    (hM : MonotoneOperator.IsMetricOperator M lMin lMax) (x : H) :
    metricInv M (M x) = x := by
  rw [metricInv_eq_symm hM]
  exact hM.toContinuousLinearEquiv.symm_apply_apply x

/-- Right inverse identity $M(M^{-1} y) = y$ for a metric operator $M$. -/
theorem apply_metricInv {M : H →L[ℝ] H} {lMin lMax : ℝ}
    (hM : MonotoneOperator.IsMetricOperator M lMin lMax) (y : H) :
    M (metricInv M y) = y := by
  rw [metricInv_eq_symm hM]
  exact hM.toContinuousLinearEquiv.apply_symm_apply y

/-- The inverse of the identity metric operator is the identity. -/
@[simp]
theorem metricInv_id : metricInv (ContinuousLinearMap.id ℝ H) = ContinuousLinearMap.id ℝ H := by
  ext y
  have h := apply_metricInv (MonotoneOperator.isMetricOperator_id (H := H)) y
  simpa using h

/-- For a metric operator $M$ with bounds $(l_{\min}, l_{\max})$, its inverse $M^{-1}$ is a metric
operator with bounds $(( \max(l_{\max}, l_{\min}) )^{-1}, l_{\min}^{-1})$. -/
theorem isMetricOperator_metricInv {M : H →L[ℝ] H} {lMin lMax : ℝ}
    (hM : MonotoneOperator.IsMetricOperator M lMin lMax) :
    MonotoneOperator.IsMetricOperator (metricInv M) (1 / max lMax lMin) (1 / lMin) := by
  have hM' : MonotoneOperator.IsMetricOperator M lMin (max lMax lMin) :=
    ⟨hM.isSymmetric, hM.pos_lower, hM.lower_le, fun x ↦
      (hM.le_upper x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))⟩
  have hU_pos : 0 < max lMax lMin := lt_of_lt_of_le hM.pos_lower (le_max_right _ _)
  refine ⟨fun x y ↦ ?_, one_div_pos.mpr hU_pos, fun x ↦ ?_, fun x ↦ ?_⟩
  · calc
      ⟪metricInv M x, y⟫_ℝ = ⟪metricInv M x, M (metricInv M y)⟫_ℝ := by
        rw [apply_metricInv hM]
      _ = ⟪M (metricInv M x), metricInv M y⟫_ℝ := (hM.inner_symm _ _).symm
      _ = ⟪x, metricInv M y⟫_ℝ := by rw [apply_metricInv hM]
  · set y := metricInv M x
    have hMy : M y = x := apply_metricInv hM x
    have hnorm : ‖x‖ ≤ Real.sqrt (max lMax lMin) * MonotoneOperator.metricNorm M y := by
      rw [← hMy]
      exact MonotoneOperator.norm_apply_le_sqrt_upper_mul_metricNorm hM' y
    have hsq : ‖x‖ ^ 2 ≤ max lMax lMin * ⟪y, M y⟫_ℝ := by
      have h1 : ‖x‖ ^ 2 ≤ (Real.sqrt (max lMax lMin) * MonotoneOperator.metricNorm M y) ^ 2 :=
        sq_le_sq' (by nlinarith [norm_nonneg x, Real.sqrt_nonneg (max lMax lMin),
          MonotoneOperator.metricNorm_nonneg M y]) hnorm
      rw [mul_pow, Real.sq_sqrt hU_pos.le, MonotoneOperator.metricNorm_sq hM'] at h1
      exact h1
    have hinner : ⟪y, M y⟫_ℝ = ⟪x, metricInv M x⟫_ℝ := by
      rw [hMy, real_inner_comm]
    rw [hinner] at hsq
    rw [one_div_mul_eq_div, div_le_iff₀ hU_pos]
    linarith
  · set y := metricInv M x
    have hMy : M y = x := apply_metricInv hM x
    have h1 : lMin * ‖y‖ ^ 2 ≤ ⟪x, y⟫_ℝ := by
      have := hM.lower_le y
      rw [hMy, real_inner_comm] at this
      exact this
    have h2 : ⟪x, y⟫_ℝ ≤ ‖x‖ * ‖y‖ := real_inner_le_norm x y
    have h3 : lMin * ‖y‖ ≤ ‖x‖ := by
      by_cases hy : ‖y‖ = 0
      · rw [hy, mul_zero]; exact norm_nonneg x
      · have hy_pos : 0 < ‖y‖ := lt_of_le_of_ne (norm_nonneg y) (Ne.symm hy)
        nlinarith
    rw [one_div_mul_eq_div, le_div_iff₀ hM.pos_lower]
    have h4 : lMin * ⟪x, y⟫_ℝ ≤ ‖x‖ ^ 2 := by
      calc
        lMin * ⟪x, y⟫_ℝ ≤ lMin * (‖x‖ * ‖y‖) :=
          mul_le_mul_of_nonneg_left h2 hM.pos_lower.le
        _ = ‖x‖ * (lMin * ‖y‖) := by ring
        _ ≤ ‖x‖ * ‖x‖ := mul_le_mul_of_nonneg_left h3 (norm_nonneg x)
        _ = ‖x‖ ^ 2 := by ring
    simpa [y, mul_comm] using h4

/-- Applying $M$ is an isometry from $(H, \|\cdot\|_M)$ to $(H, \|\cdot\|_{M^{-1}})$. -/
theorem metricNorm_metricInv_apply {M : H →L[ℝ] H} {lMin lMax : ℝ}
    (hM : MonotoneOperator.IsMetricOperator M lMin lMax) (x : H) :
    MonotoneOperator.metricNorm (metricInv M) (M x) = MonotoneOperator.metricNorm M x := by
  rw [MonotoneOperator.metricNorm_def, MonotoneOperator.metricNorm_def,
    metricInv_apply_self hM, real_inner_comm]

/-- Applying $M^{-1}$ is an isometry from $(H, \|\cdot\|_{M^{-1}})$ to $(H, \|\cdot\|_M)$. -/
theorem metricNorm_apply_metricInv {M : H →L[ℝ] H} {lMin lMax : ℝ}
    (hM : MonotoneOperator.IsMetricOperator M lMin lMax) (y : H) :
    MonotoneOperator.metricNorm M (metricInv M y) =
      MonotoneOperator.metricNorm (metricInv M) y := by
  rw [← metricNorm_metricInv_apply hM (metricInv M y), apply_metricInv hM]

/-- Cauchy--Schwarz inequality pairing the $M$- and $M^{-1}$-induced norms:
$|\langle x, y \rangle| \le \|x\|_M \|y\|_{M^{-1}}$. -/
theorem abs_inner_le_metricNorm_mul_metricNorm_inv {M : H →L[ℝ] H} {lMin lMax : ℝ}
    (hM : MonotoneOperator.IsMetricOperator M lMin lMax) (x y : H) :
    |⟪x, y⟫_ℝ| ≤ MonotoneOperator.metricNorm M x * MonotoneOperator.metricNorm (metricInv M) y := by
  have heq : ⟪x, y⟫_ℝ = ⟪x, M (metricInv M y)⟫_ℝ := by rw [apply_metricInv hM]
  rw [heq, ← metricNorm_apply_metricInv hM y]
  exact MonotoneOperator.abs_inner_metric_le hM x (metricInv M y)

/-- Young's inequality in the dual $(M, M^{-1})$ metrics (Section 2):
$\langle x, y \rangle \le \frac{\omega}{2}\|x\|_M^2 + \frac{1}{2\omega}\|y\|_{M^{-1}}^2$. -/
theorem young_inner_metric {M : H →L[ℝ] H} {lMin lMax : ℝ}
    (hM : MonotoneOperator.IsMetricOperator M lMin lMax) {ω : ℝ} (hω : 0 < ω) (x y : H) :
    ⟪x, y⟫_ℝ ≤ (ω / 2) * MonotoneOperator.metricNorm M x ^ 2 +
      (1 / (2 * ω)) * MonotoneOperator.metricNorm (metricInv M) y ^ 2 := by
  have hcs : ⟪x, y⟫_ℝ ≤
      MonotoneOperator.metricNorm M x * MonotoneOperator.metricNorm (metricInv M) y :=
    (le_abs_self _).trans (abs_inner_le_metricNorm_mul_metricNorm_inv hM x y)
  have hsq : 0 ≤ (Real.sqrt ω * MonotoneOperator.metricNorm M x -
      MonotoneOperator.metricNorm (metricInv M) y / Real.sqrt ω) ^ 2 := sq_nonneg _
  have hsqrt : Real.sqrt ω ≠ 0 := (Real.sqrt_pos.mpr hω).ne'
  have hmul : (Real.sqrt ω * MonotoneOperator.metricNorm M x) *
      (MonotoneOperator.metricNorm (metricInv M) y / Real.sqrt ω) =
      MonotoneOperator.metricNorm M x * MonotoneOperator.metricNorm (metricInv M) y := by
    field_simp [hsqrt]
  have hsq1 : (Real.sqrt ω * MonotoneOperator.metricNorm M x) ^ 2 =
      ω * MonotoneOperator.metricNorm M x ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hω.le]
  have hsq2 : (MonotoneOperator.metricNorm (metricInv M) y / Real.sqrt ω) ^ 2 =
      MonotoneOperator.metricNorm (metricInv M) y ^ 2 / ω := by
    rw [div_pow, Real.sq_sqrt hω.le]
  have hexp : (Real.sqrt ω * MonotoneOperator.metricNorm M x -
      MonotoneOperator.metricNorm (metricInv M) y / Real.sqrt ω) ^ 2 =
      ω * MonotoneOperator.metricNorm M x ^ 2 -
      2 * (MonotoneOperator.metricNorm M x * MonotoneOperator.metricNorm (metricInv M) y) +
      MonotoneOperator.metricNorm (metricInv M) y ^ 2 / ω := by
    calc
      (Real.sqrt ω * MonotoneOperator.metricNorm M x -
          MonotoneOperator.metricNorm (metricInv M) y / Real.sqrt ω) ^ 2 =
        (Real.sqrt ω * MonotoneOperator.metricNorm M x) ^ 2 -
        2 * ((Real.sqrt ω * MonotoneOperator.metricNorm M x) *
          (MonotoneOperator.metricNorm (metricInv M) y / Real.sqrt ω)) +
        (MonotoneOperator.metricNorm (metricInv M) y / Real.sqrt ω) ^ 2 := by ring
      _ = _ := by rw [hsq1, hmul, hsq2]
  have hdiv : MonotoneOperator.metricNorm (metricInv M) y ^ 2 / ω =
      (1 / ω) * MonotoneOperator.metricNorm (metricInv M) y ^ 2 := by ring
  have hdiv2 : (1 / (2 * ω)) * MonotoneOperator.metricNorm (metricInv M) y ^ 2 =
      (MonotoneOperator.metricNorm (metricInv M) y ^ 2 / ω) / 2 := by ring
  linarith

/-- Young's squared-norm inequality in the $M$-metric (Section 2):
$\|x + y\|_M^2 \le (1 + \omega)\|x\|_M^2 + \frac{1 + \omega}{\omega}\|y\|_M^2$. -/
theorem young_metricNorm_add_sq {M : H →L[ℝ] H} {lMin lMax : ℝ}
    (hM : MonotoneOperator.IsMetricOperator M lMin lMax) {ω : ℝ} (hω : 0 < ω) (x y : H) :
    MonotoneOperator.metricNorm M (x + y) ^ 2 ≤
      (1 + ω) * MonotoneOperator.metricNorm M x ^ 2 +
      ((1 + ω) / ω) * MonotoneOperator.metricNorm M y ^ 2 := by
  have hy := young_inner_metric hM hω x (M y)
  rw [metricNorm_metricInv_apply hM] at hy
  have hpol := MonotoneOperator.metricNorm_add_sq hM x y
  have h1 : 2 * ((1 / (2 * ω)) * MonotoneOperator.metricNorm M y ^ 2) +
      MonotoneOperator.metricNorm M y ^ 2 =
      ((1 + ω) / ω) * MonotoneOperator.metricNorm M y ^ 2 := by
    field_simp [hω.ne']
  linarith

end MetricOperators

section MetricLipschitzAndCocoercive

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- An operator $T : H \to H$ is $L$-Lipschitz continuous with respect to $\|\cdot\|_M$ if
$\|T x - T y\|_{M^{-1}} \le L \|x - y\|_M$ for all $x, y \in H$. -/
def IsMetricLipschitz (M : H →L[ℝ] H) (L : ℝ) (T : H → H) : Prop :=
  ∀ x y : H, MonotoneOperator.metricNorm (metricInv M) (T x - T y) ≤
    L * MonotoneOperator.metricNorm M (x - y)

/-- Definitional unfolding of `IsMetricLipschitz`. -/
theorem isMetricLipschitz_def (M : H →L[ℝ] H) (L : ℝ) (T : H → H) :
    IsMetricLipschitz M L T =
      ∀ x y : H, MonotoneOperator.metricNorm (metricInv M) (T x - T y) ≤
        L * MonotoneOperator.metricNorm M (x - y) := by
  rfl

/-- Logical characterization of `IsMetricLipschitz`. -/
@[simp]
theorem isMetricLipschitz_iff {M : H →L[ℝ] H} {L : ℝ} {T : H → H} :
    IsMetricLipschitz M L T ↔
      ∀ x y : H, MonotoneOperator.metricNorm (metricInv M) (T x - T y) ≤
        L * MonotoneOperator.metricNorm M (x - y) := by
  rfl

/-- An operator $C : H \to H$ is $\alpha$-cocoercive with respect to $\|\cdot\|_M$ if
$\alpha \|C x - C y\|_{M^{-1}}^2 \le \langle C x - C y, x - y \rangle$ for all $x, y \in H$.
The paper's $\frac{1}{\beta}$-cocoercivity is `IsMetricCocoercive M (1 / β) C`. -/
def IsMetricCocoercive (M : H →L[ℝ] H) (α : ℝ) (C : H → H) : Prop :=
  ∀ x y : H, α * MonotoneOperator.metricNorm (metricInv M) (C x - C y) ^ 2 ≤ ⟪C x - C y, x - y⟫_ℝ

/-- Definitional unfolding of `IsMetricCocoercive`. -/
theorem isMetricCocoercive_def (M : H →L[ℝ] H) (α : ℝ) (C : H → H) :
    IsMetricCocoercive M α C =
      ∀ x y : H, α * MonotoneOperator.metricNorm (metricInv M) (C x - C y) ^ 2 ≤
        ⟪C x - C y, x - y⟫_ℝ := by
  rfl

/-- Logical characterization of `IsMetricCocoercive`. -/
@[simp]
theorem isMetricCocoercive_iff {M : H →L[ℝ] H} {α : ℝ} {C : H → H} :
    IsMetricCocoercive M α C ↔
      ∀ x y : H, α * MonotoneOperator.metricNorm (metricInv M) (C x - C y) ^ 2 ≤
        ⟪C x - C y, x - y⟫_ℝ := by
  rfl

/-- For the identity metric $M = \mathrm{Id}$, `IsMetricCocoercive` coincides with `IsCocoercive`.
-/
theorem isMetricCocoercive_id_iff {α : ℝ} {C : H → H} :
    IsMetricCocoercive (ContinuousLinearMap.id ℝ H) α C ↔ IsCocoercive α C := by
  simp only [isMetricCocoercive_iff, isCocoercive_iff, metricInv_id,
    MonotoneOperator.metricNorm_sq MonotoneOperator.isMetricOperator_id,
    ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq]

/-- By Cauchy--Schwarz, a $\frac{1}{\beta}$-cocoercive operator w.r.t. $\|\cdot\|_M$ is
$\beta$-Lipschitz continuous w.r.t. $\|\cdot\|_M$ (Section 2). -/
theorem IsMetricCocoercive.isMetricLipschitz {M : H →L[ℝ] H} {lMin lMax β : ℝ}
    (hM : MonotoneOperator.IsMetricOperator M lMin lMax) (hβ : 0 < β) {C : H → H}
    (hC : IsMetricCocoercive M (1 / β) C) :
    IsMetricLipschitz M β C := by
  intro x y
  set d := MonotoneOperator.metricNorm (metricInv M) (C x - C y)
  have hd_nn : 0 ≤ d := MonotoneOperator.metricNorm_nonneg _ _
  have hcoc := hC x y
  have hcs : ⟪C x - C y, x - y⟫_ℝ ≤ MonotoneOperator.metricNorm M (x - y) * d := by
    rw [real_inner_comm]
    exact (le_abs_self _).trans (abs_inner_le_metricNorm_mul_metricNorm_inv hM (x - y) (C x - C y))
  have hle : (1 / β) * d ^ 2 ≤ MonotoneOperator.metricNorm M (x - y) * d := hcoc.trans hcs
  by_cases hd0 : d = 0
  · rw [hd0]; exact mul_nonneg hβ.le (MonotoneOperator.metricNorm_nonneg _ _)
  · have hd_pos : 0 < d := lt_of_le_of_ne hd_nn (Ne.symm hd0)
    have h1 : (1 / β) * d ≤ MonotoneOperator.metricNorm M (x - y) := by
      nlinarith
    have h2 : d ≤ β * MonotoneOperator.metricNorm M (x - y) := by
      have := mul_le_mul_of_nonneg_left h1 hβ.le
      rwa [← mul_assoc, mul_one_div_cancel hβ.ne', one_mul] at this
    exact h2

/-- A $\frac{1}{\beta}$-cocoercive operator w.r.t. $\|\cdot\|_M$ is monotone. -/
theorem IsMetricCocoercive.isMonotoneOperator {M : H →L[ℝ] H} {α : ℝ} (hα : 0 ≤ α) {C : H → H}
    (hC : IsMetricCocoercive M α C) :
    IsMonotoneOperator C := by
  rw [isMonotoneOperator_iff]
  intro x y
  exact (mul_nonneg hα (sq_nonneg _)).trans (hC x y)

/-- A $\frac{1}{\beta}$-cocoercive operator w.r.t. $\|\cdot\|_M$ is continuous in the Hilbert norm.
-/
theorem IsMetricCocoercive.continuous {M : H →L[ℝ] H} {lMin lMax β : ℝ}
    (hM : MonotoneOperator.IsMetricOperator M lMin lMax) (hβ : 0 < β) {C : H → H}
    (hC : IsMetricCocoercive M (1 / β) C) :
    Continuous C := by
  have hlip := hC.isMetricLipschitz hM hβ
  have hMinv := isMetricOperator_metricInv hM
  have hU_pos : 0 < max lMax lMin := lt_of_lt_of_le hM.pos_lower (le_max_right _ _)
  have hM' : MonotoneOperator.IsMetricOperator M lMin (max lMax lMin) :=
    ⟨hM.isSymmetric, hM.pos_lower, hM.lower_le, fun x ↦
      (hM.le_upper x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))⟩
  have hK : ∀ x y : H, ‖C x - C y‖ ≤ (β * max lMax lMin) * ‖x - y‖ := by
    intro x y
    have hlow := MonotoneOperator.sqrt_lower_mul_norm_le_metricNorm hMinv (C x - C y)
    have hup := MonotoneOperator.metricNorm_le_sqrt_upper_mul_norm hM' (x - y)
    have hstep := (hlip x y).trans (mul_le_mul_of_nonneg_left hup hβ.le)
    have hsqrt_pos : 0 < Real.sqrt (max lMax lMin) := Real.sqrt_pos.mpr hU_pos
    have hsqrt_inv : Real.sqrt (1 / max lMax lMin) = (Real.sqrt (max lMax lMin))⁻¹ := by
      rw [one_div, Real.sqrt_inv]
    rw [hsqrt_inv] at hlow
    have hcomb : (Real.sqrt (max lMax lMin))⁻¹ * ‖C x - C y‖ ≤
        β * (Real.sqrt (max lMax lMin) * ‖x - y‖) := hlow.trans hstep
    have hmul := mul_le_mul_of_nonneg_left hcomb hsqrt_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ hsqrt_pos.ne', one_mul] at hmul
    calc
      ‖C x - C y‖ ≤ Real.sqrt (max lMax lMin) * (β * (Real.sqrt (max lMax lMin) * ‖x - y‖)) :=
        hmul
      _ = β * (Real.sqrt (max lMax lMin) * Real.sqrt (max lMax lMin)) * ‖x - y‖ := by ring
      _ = (β * max lMax lMin) * ‖x - y‖ := by rw [Real.mul_self_sqrt hU_pos.le]
  have hL : LipschitzWith (Real.toNNReal (β * max lMax lMin)) C := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (mul_nonneg hβ.le hU_pos.le)]
    exact hK x y
  exact hL.continuous

/-- A $\frac{1}{\beta}$-cocoercive operator w.r.t. $\|\cdot\|_M$ is maximally monotone. -/
theorem IsMetricCocoercive.isMaximalMonotone_ofFun {M : H →L[ℝ] H} {lMin lMax β : ℝ}
    (hM : MonotoneOperator.IsMetricOperator M lMin lMax) (hβ : 0 < β) {C : H → H}
    (hC : IsMetricCocoercive M (1 / β) C) :
    MonotoneOperator.IsMaximalMonotone (MonotoneOperator.ofFun C) :=
  MonotoneOperator.isMaximalMonotone_ofFun_of_continuous
    (hC.isMonotoneOperator (one_div_nonneg.mpr hβ.le))
    (hC.continuous hM hβ)

/-- If $A$ is maximally monotone and $C$ is $\frac{1}{\beta}$-cocoercive w.r.t. $\|\cdot\|_M$,
then $A + C$ is maximally monotone (Section 3). -/
theorem IsMetricCocoercive.isMaximalMonotone_opAdd {M : H →L[ℝ] H} {lMin lMax β : ℝ}
    (hM : MonotoneOperator.IsMetricOperator M lMin lMax) (hβ : 0 < β) {A : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A) {C : H → H}
    (hC : IsMetricCocoercive M (1 / β) C) :
    MonotoneOperator.IsMaximalMonotone (MonotoneOperator.opAdd A (MonotoneOperator.ofFun C)) :=
  hA.opAdd_of_effectiveDomain_eq_univ_right (hC.isMaximalMonotone_ofFun hM hβ)
    (MonotoneOperator.effectiveDomain_ofFun C)

/-- Reformulation of $\frac{1}{\beta}$-cocoercivity used in the proof of Lemma 1:
$\frac{2}{\beta}\|C x - C y - \frac{\beta}{2} M(x - y)\|_{M^{-1}} \le \|x - y\|_M$. -/
theorem IsMetricCocoercive.two_div_mul_metricNorm_inv_sub_half_le {M : H →L[ℝ] H} {lMin lMax β : ℝ}
    (hM : MonotoneOperator.IsMetricOperator M lMin lMax) (hβ : 0 < β) {C : H → H}
    (hC : IsMetricCocoercive M (1 / β) C) (x y : H) :
    (2 / β) * MonotoneOperator.metricNorm (metricInv M) (C x - C y - (β / 2) • M (x - y)) ≤
      MonotoneOperator.metricNorm M (x - y) := by
  have hMinv := isMetricOperator_metricInv hM
  have hcoc : MonotoneOperator.metricNorm (metricInv M) (C x - C y) ^ 2 ≤
      β * ⟪C x - C y, x - y⟫_ℝ := by
    have h := mul_le_mul_of_nonneg_left (hC x y) hβ.le
    rwa [← mul_assoc, mul_one_div_cancel hβ.ne', one_mul] at h
  have hsq : MonotoneOperator.metricNorm (metricInv M) (C x - C y - (β / 2) • M (x - y)) ^ 2 ≤
      (β / 2 * MonotoneOperator.metricNorm M (x - y)) ^ 2 := by
    rw [MonotoneOperator.metricNorm_sub_sq hMinv, MonotoneOperator.metricNorm_smul,
      abs_of_pos (half_pos hβ), metricNorm_metricInv_apply hM, map_smul, metricInv_apply_self hM,
      real_inner_smul_right]
    nlinarith
  have h1 : MonotoneOperator.metricNorm (metricInv M) (C x - C y - (β / 2) • M (x - y)) ≤
      (β / 2) * MonotoneOperator.metricNorm M (x - y) := by
    have hnn : 0 ≤ (β / 2) * MonotoneOperator.metricNorm M (x - y) :=
      mul_nonneg (half_pos hβ).le (MonotoneOperator.metricNorm_nonneg _ _)
    nlinarith [MonotoneOperator.metricNorm_nonneg (metricInv M)
      (C x - C y - (β / 2) • M (x - y))]
  have h2 := mul_le_mul_of_nonneg_left h1 (div_nonneg zero_le_two hβ.le)
  have hcancel : 2 / β * (β / 2 * MonotoneOperator.metricNorm M (x - y)) =
      MonotoneOperator.metricNorm M (x - y) := by
    field_simp [hβ.ne']
  rwa [hcancel] at h2

end MetricLipschitzAndCocoercive

section WeightedOpial

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Uniqueness of weak sequential cluster points in `S` when `metricNorm M (x n - z)` converges for
every `z ∈ S`. -/
theorem eq_of_tendsto_subseq_toWeakSpace_of_metricNorm_tendsto {M : H →L[ℝ] H} {lMin lMax : ℝ}
    (hM : MonotoneOperator.IsMetricOperator M lMin lMax) {S : Set H} {x : ℕ → H}
    (hconv : ∀ z ∈ S, ∃ L : ℝ, Tendsto (fun n ↦ MonotoneOperator.metricNorm M (x n - z)) atTop
      (𝓝 L))
    {φ ψ : ℕ → ℕ} (hφ : StrictMono φ) (hψ : StrictMono ψ) {z₁ z₂ : H}
    (hz₁ : z₁ ∈ S) (hz₂ : z₂ ∈ S)
    (hlim₁ : Tendsto (fun k ↦ toWeakSpace ℝ H (x (φ k))) atTop (𝓝 (toWeakSpace ℝ H z₁)))
    (hlim₂ : Tendsto (fun k ↦ toWeakSpace ℝ H (x (ψ k))) atTop (𝓝 (toWeakSpace ℝ H z₂))) :
    z₁ = z₂ := by
  obtain ⟨L₁, hL₁⟩ := hconv z₁ hz₁
  obtain ⟨L₂, hL₂⟩ := hconv z₂ hz₂
  have hdiff : Tendsto (fun n ↦ MonotoneOperator.metricNorm M (x n - z₁) ^ 2 -
      MonotoneOperator.metricNorm M (x n - z₂) ^ 2) atTop (𝓝 (L₁ ^ 2 - L₂ ^ 2)) :=
    (hL₁.pow 2).sub (hL₂.pow 2)
  have hid : ∀ w : H,
      MonotoneOperator.metricNorm M (w - z₁) ^ 2 - MonotoneOperator.metricNorm M (w - z₂) ^ 2 =
        MonotoneOperator.metricNorm M z₁ ^ 2 - MonotoneOperator.metricNorm M z₂ ^ 2 -
        2 * ⟪M (z₁ - z₂), w⟫_ℝ := fun w ↦ by
    rw [MonotoneOperator.metricNorm_sub_sq hM w z₁, MonotoneOperator.metricNorm_sub_sq hM w z₂,
      map_sub, inner_sub_left, real_inner_comm (M z₁) w, real_inner_comm (M z₂) w]
    linarith
  have hφ_diff : Tendsto (fun k ↦ MonotoneOperator.metricNorm M (x (φ k) - z₁) ^ 2 -
      MonotoneOperator.metricNorm M (x (φ k) - z₂) ^ 2) atTop (𝓝 (L₁ ^ 2 - L₂ ^ 2)) :=
    hdiff.comp hφ.tendsto_atTop
  have hψ_diff : Tendsto (fun k ↦ MonotoneOperator.metricNorm M (x (ψ k) - z₁) ^ 2 -
      MonotoneOperator.metricNorm M (x (ψ k) - z₂) ^ 2) atTop (𝓝 (L₁ ^ 2 - L₂ ^ 2)) :=
    hdiff.comp hψ.tendsto_atTop
  have hφ_in : Tendsto (fun k ↦ ⟪M (z₁ - z₂), x (φ k)⟫_ℝ) atTop (𝓝 ⟪M (z₁ - z₂), z₁⟫_ℝ) :=
    (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hlim₁) (innerSL ℝ (M (z₁ - z₂)))
  have hψ_in : Tendsto (fun k ↦ ⟪M (z₁ - z₂), x (ψ k)⟫_ℝ) atTop (𝓝 ⟪M (z₁ - z₂), z₂⟫_ℝ) :=
    (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hlim₂) (innerSL ℝ (M (z₁ - z₂)))
  have hφ_rhs : Tendsto (fun k ↦ MonotoneOperator.metricNorm M (x (φ k) - z₁) ^ 2 -
      MonotoneOperator.metricNorm M (x (φ k) - z₂) ^ 2) atTop
      (𝓝 (MonotoneOperator.metricNorm M z₁ ^ 2 - MonotoneOperator.metricNorm M z₂ ^ 2 -
        2 * ⟪M (z₁ - z₂), z₁⟫_ℝ)) :=
    (tendsto_const_nhds.sub (hφ_in.const_mul 2)).congr fun k ↦ (hid (x (φ k))).symm
  have hψ_rhs : Tendsto (fun k ↦ MonotoneOperator.metricNorm M (x (ψ k) - z₁) ^ 2 -
      MonotoneOperator.metricNorm M (x (ψ k) - z₂) ^ 2) atTop
      (𝓝 (MonotoneOperator.metricNorm M z₁ ^ 2 - MonotoneOperator.metricNorm M z₂ ^ 2 -
        2 * ⟪M (z₁ - z₂), z₂⟫_ℝ)) :=
    (tendsto_const_nhds.sub (hψ_in.const_mul 2)).congr fun k ↦ (hid (x (ψ k))).symm
  have heq₁ := tendsto_nhds_unique hφ_diff hφ_rhs
  have heq₂ := tendsto_nhds_unique hψ_diff hψ_rhs
  have hzero : ⟪z₁ - z₂, M (z₁ - z₂)⟫_ℝ = 0 := by
    rw [real_inner_comm, inner_sub_right]
    linarith
  have hm0 : MonotoneOperator.metricNorm M (z₁ - z₂) = 0 := by
    rw [MonotoneOperator.metricNorm_def, hzero, Real.sqrt_zero]
  exact sub_eq_zero.mp ((MonotoneOperator.metricNorm_eq_zero_iff hM).mp hm0)

/-- Weighted Opial weak convergence theorem (Bauschke--Combettes, Lemma 2.47) in the $M$-metric:
if $S \subseteq H$ is nonempty, $(\|x_n - z\|_M)_{n \in \mathbb{N}}$ converges for every $z \in S$,
and every weak sequential cluster point of $(x_n)$ lies in $S$, then $(x_n)$ converges weakly to a
unique point $x^\star \in S$. -/
theorem existsUnique_tendsto_toWeakSpace_of_metricNorm_tendsto [CompleteSpace H]
    {M : H →L[ℝ] H} {lMin lMax : ℝ} (hM : MonotoneOperator.IsMetricOperator M lMin lMax)
    {S : Set H} {x : ℕ → H} (hS : S.Nonempty)
    (hconv : ∀ z ∈ S, ∃ L : ℝ, Tendsto (fun n ↦ MonotoneOperator.metricNorm M (x n - z)) atTop
      (𝓝 L))
    (hcluster : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ z : H,
      Tendsto (fun k ↦ toWeakSpace ℝ H (x (φ k))) atTop (𝓝 (toWeakSpace ℝ H z)) → z ∈ S) :
    ∃! xStar : H, xStar ∈ S ∧
      Tendsto (fun n ↦ toWeakSpace ℝ H (x n)) atTop (𝓝 (toWeakSpace ℝ H xStar)) := by
  obtain ⟨z₀, hz₀⟩ := hS
  obtain ⟨L₀, hL₀⟩ := hconv z₀ hz₀
  have hbdd_M : ∃ C : ℝ, ∀ n : ℕ, MonotoneOperator.metricNorm M (x n - z₀) ≤ C := by
    obtain ⟨C, hC⟩ := hL₀.isBoundedUnder_le
    rw [eventually_map, eventually_atTop] at hC
    obtain ⟨N, hN⟩ := hC
    refine ⟨max C ((Finset.range (N + 1)).sup'
      ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩
      (fun n ↦ MonotoneOperator.metricNorm M (x n - z₀))), fun n ↦ ?_⟩
    by_cases hn : N ≤ n
    · exact (hN n hn).trans (le_max_left _ _)
    · exact (Finset.le_sup' (fun k ↦ MonotoneOperator.metricNorm M (x k - z₀))
        (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Nat.lt_of_not_ge hn)))).trans
        (le_max_right _ _)
  obtain ⟨C, hC⟩ := hbdd_M
  have hsqrt_pos : 0 < Real.sqrt lMin := Real.sqrt_pos.mpr hM.pos_lower
  have hbdd : Bornology.IsBounded (range x) := by
    rw [Metric.isBounded_iff_subset_closedBall z₀]
    refine ⟨C / Real.sqrt lMin, ?_⟩
    rintro _ ⟨n, rfl⟩
    rw [Metric.mem_closedBall, dist_eq_norm, le_div_iff₀' hsqrt_pos]
    exact (MonotoneOperator.sqrt_lower_mul_norm_le_metricNorm hM (x n - z₀)).trans (hC n)
  have hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ H) :=
    TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace
  have hcomp : IsCompact (closure (toWeakSpace ℝ H '' range x)) :=
    TauCeti.isCompact_closure_toWeakSpace_of_isBounded hrefl hbdd
  obtain ⟨xStar, φ₀, hφ₀, hlim₀⟩ :=
    TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hcomp fun n ↦ mem_range_self n
  have hxStar_mem : xStar ∈ S := hcluster φ₀ hφ₀ xStar hlim₀
  have hfull : Tendsto (fun n ↦ toWeakSpace ℝ H (x n)) atTop (𝓝 (toWeakSpace ℝ H xStar)) := by
    refine tendsto_of_subseq_tendsto fun ν hν ↦ ?_
    obtain ⟨σ, -, hνσ⟩ := strictMono_subseq_of_tendsto_atTop hν
    obtain ⟨z, τ, hτ, hlim_z⟩ :=
      TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hcomp
        (u := fun k ↦ x (ν (σ k))) fun k ↦ mem_range_self _
    have hψ : StrictMono (fun k ↦ ν (σ (τ k))) := hνσ.comp hτ
    have hz_mem : z ∈ S := hcluster (fun k ↦ ν (σ (τ k))) hψ z hlim_z
    have hz_eq : z = xStar :=
      eq_of_tendsto_subseq_toWeakSpace_of_metricNorm_tendsto hM hconv hψ hφ₀ hz_mem hxStar_mem
        hlim_z hlim₀
    exact ⟨fun k ↦ σ (τ k), hz_eq ▸ hlim_z⟩
  refine ⟨xStar, ⟨hxStar_mem, hfull⟩, ?_⟩
  rintro y ⟨-, hy_lim⟩
  exact (toWeakSpace ℝ H).injective (tendsto_nhds_unique hy_lim hfull)

end WeightedOpial

end Papers.arxiv_2112_00776
