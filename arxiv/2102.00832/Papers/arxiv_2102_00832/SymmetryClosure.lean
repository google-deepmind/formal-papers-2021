module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hermann Karcher, Ekkehard-H. Tjaden,
   "ccc-Autoevolutes", arXiv:2102.00832 (v2), https://arxiv.org/abs/2102.00832. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2102_00832.CanalSurface
public import Papers.arxiv_2102_00832.ModifiedFrenet

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Intrinsic ccc-Autoevolutes and Half-Period / Quarter-Symmetry Factorization

This module formalizes the intrinsic definition of `ccc`-autoevolutes, the planar-circle
negative benchmark, the unified half-period rigid motion, and the $180^\circ$ quarter-symmetry
factorization from Hermann Karcher and Ekkehard-H. Tjaden, *ccc-Autoevolutes*,
`arXiv:2102.00832v2`, under standard Lean axioms:

1. **Intrinsic `ccc`-autoevolutes and planar-circle benchmark**: `IsCccAutoevolute` characterizes
   $C^3$ regular closed space curves of constant positive Frenet curvature $\kappa > 0$ whose
   evolute locus coincides setwise with the curve itself, together with Euclidean rigid-motion
   invariance and `not_isCccAutoevolute_planarCircle` showing that a planar circle of radius
   $\kappa^{-1}$ has constant curvature $\kappa$ and period $2\pi / \kappa$ yet collapses its
   evolute to $\{0\}$.
2. **Unified half-period rigid motion**: `halfPeriodMap` packages the proper Euclidean rigid motion
   $g(x) = \rho(x) + b$ ($\det \rho = 1$) that simultaneously maps
   $c(t) \mapsto \tilde{c}(t + \pi)$, $\tilde{c}(t) \mapsto c(t + \pi)$, and
   $m(t) \mapsto m(t + \pi)$, with even iterates shifting both $c$ and $\tilde{c}$ by $2 m \pi$
   and odd iterates swapping $c$ and $\tilde{c}$ with shift $(2 m + 1) \pi$.
3. **Quarter-symmetry $180^\circ$ rotation and global dihedral factorization**: at $t = \pi$,
   `quarterAxis` defines the unit bisector $e_\pi = 2^{-1/2}(T(\pi) - B(\pi))$ and
   `quarterSymmetryRot` defines the $180^\circ$ rotation $W_\pi$ around $m(\pi) + \mathbb{R} e_\pi$,
   mapping $c(\pi + w) \mapsto \tilde{c}(\pi - w)$ and globally factoring $g = W_\pi \circ S_0$,
   $g = S_1 \circ W_\pi$, and $g^2 = S_1 \circ S_0$ on all of $\mathbb{R}^3$.

## Main declarations

- `Papers.«arxiv-2102.00832».IsCccAutoevolute`,
  `Papers.«arxiv-2102.00832».IsCccAutoevolute.rigidMotion`,
  `Papers.«arxiv-2102.00832».planarCircle`,
  `Papers.«arxiv-2102.00832».not_isCccAutoevolute_planarCircle`: intrinsic `ccc`-autoevolute
  predicate, Euclidean rigid-motion invariance, and planar circle non-autoevolute benchmark.
- `Papers.«arxiv-2102.00832».halfPeriodMap`,
  `Papers.«arxiv-2102.00832».halfPeriodMap_modifiedFrenetCurve`,
  `Papers.«arxiv-2102.00832».halfPeriodMap_curveEvolute_modifiedFrenetCurve`,
  `Papers.«arxiv-2102.00832».halfPeriodMap_midpointCurve_modifiedFrenetCurve`,
  `Papers.«arxiv-2102.00832».quarterAxis`,
  `Papers.«arxiv-2102.00832».quarterSymmetryRot`,
  `Papers.«arxiv-2102.00832».quarterSymmetryRot_comp_symmetryNormalRot_zero`,
  `Papers.«arxiv-2102.00832».symmetryNormalRot_one_comp_zero_eq_iterate_two`: unified half-period
  motion, quarter-symmetry $180^\circ$ rotation, and global dihedral factorizations on
  $\mathbb{R}^3$.

## Source correspondence

- `autoevolute3.tex`, lines 46–47: `IsCccAutoevolute`, `IsCccAutoevolute.rigidMotion`,
  `planarCircle`, `not_isCccAutoevolute_planarCircle`.
- `autoevolute3.tex`, lines 146–155: `curveEvolute_modifiedFrenetCurve`,
  `midpointCurve_modifiedFrenetCurve`, `halfPeriodMap`, `halfPeriodMap_modifiedFrenetCurve`,
  `halfPeriodMap_curveEvolute_modifiedFrenetCurve`,
  `halfPeriodMap_midpointCurve_modifiedFrenetCurve`,
  `iterate_even_halfPeriodMap_modifiedFrenetCurve`,
  `iterate_odd_halfPeriodMap_modifiedFrenetCurve`, `quarterAxis`, `quarterSymmetryRot`,
  `quarterSymmetryRot_modifiedFrenetCurve`, `quarterSymmetryRot_comp_symmetryNormalRot_zero`,
  `symmetryNormalRot_one_comp_zero_eq_iterate_two`.

## Formalization notes

None.
-/

@[expose] public section

open Filter Function InnerProductGeometry Set Topology
open scoped ContDiff EuclideanSpace Matrix RealInnerProductSpace

noncomputable section

namespace Papers.arxiv_2102_00832

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Section 1: Intrinsic `ccc`-Autoevolutes and Planar Circle Benchmark -/

/-- A **`ccc`-autoevolute** of curvature $\kappa$ is a $C^3$ regular closed space curve
$c : \mathbb{R} \to \mathbb{R}^3$ of constant positive Frenet curvature $\kappa > 0$ whose evolute
locus coincides setwise with the trace of $c$. -/
def IsCccAutoevolute (c : ℝ → EuclideanSpace ℝ (Fin 3)) (κ : ℝ) : Prop :=
  ContDiff ℝ 3 c ∧ 0 < κ ∧ (∀ t, deriv c t ≠ 0) ∧
    (∀ t, frenetCurvature c t = κ) ∧ (∃ T > 0, Function.Periodic c T) ∧
    Set.range (curveEvolute c) = Set.range c

/-- Definitional unfolding of `IsCccAutoevolute`. -/
lemma isCccAutoevolute_def (c : ℝ → EuclideanSpace ℝ (Fin 3)) (κ : ℝ) :
    IsCccAutoevolute c κ ↔
      ContDiff ℝ 3 c ∧ 0 < κ ∧ (∀ t, deriv c t ≠ 0) ∧
        (∀ t, frenetCurvature c t = κ) ∧ (∃ T > 0, Function.Periodic c T) ∧
        Set.range (curveEvolute c) = Set.range c :=
  Iff.rfl

/-- Characterization of `IsCccAutoevolute`. -/
@[simp, grind =]
lemma isCccAutoevolute_iff (c : ℝ → EuclideanSpace ℝ (Fin 3)) (κ : ℝ) :
    IsCccAutoevolute c κ ↔
      ContDiff ℝ 3 c ∧ 0 < κ ∧ (∀ t, deriv c t ≠ 0) ∧
        (∀ t, frenetCurvature c t = κ) ∧ (∃ T > 0, Function.Periodic c T) ∧
        Set.range (curveEvolute c) = Set.range c :=
  Iff.rfl

namespace IsCccAutoevolute

/-- A `ccc`-autoevolute is $C^3$ smooth on $\mathbb{R}$. -/
theorem contDiff {c : ℝ → ℝ³} {κ : ℝ} (hc : IsCccAutoevolute c κ) : ContDiff ℝ 3 c :=
  hc.1

/-- The constant Frenet curvature $\kappa$ of a `ccc`-autoevolute is strictly positive. -/
theorem curvature_pos {c : ℝ → ℝ³} {κ : ℝ} (hc : IsCccAutoevolute c κ) : 0 < κ :=
  hc.2.1

/-- A `ccc`-autoevolute is regular everywhere on $\mathbb{R}$. -/
theorem deriv_ne_zero {c : ℝ → ℝ³} {κ : ℝ} (hc : IsCccAutoevolute c κ) (t : ℝ) :
    deriv c t ≠ 0 :=
  hc.2.2.1 t

/-- A `ccc`-autoevolute has constant Frenet curvature $\kappa$ everywhere on $\mathbb{R}$. -/
theorem frenetCurvature_eq {c : ℝ → ℝ³} {κ : ℝ} (hc : IsCccAutoevolute c κ) (t : ℝ) :
    frenetCurvature c t = κ :=
  hc.2.2.2.1 t

/-- A `ccc`-autoevolute admits a strictly positive period $T > 0$. -/
theorem exists_periodic {c : ℝ → ℝ³} {κ : ℝ} (hc : IsCccAutoevolute c κ) :
    ∃ T > 0, Function.Periodic c T :=
  hc.2.2.2.2.1

/-- The evolute locus of a `ccc`-autoevolute coincides setwise with the trace of the curve. -/
theorem range_curveEvolute {c : ℝ → ℝ³} {κ : ℝ} (hc : IsCccAutoevolute c κ) :
    Set.range (curveEvolute c) = Set.range c :=
  hc.2.2.2.2.2

/-- Invariance of `IsCccAutoevolute` under Euclidean rigid motions $x \mapsto R(x) + v_0$. -/
theorem rigidMotion {c : ℝ → ℝ³} {κ : ℝ} (hc : IsCccAutoevolute c κ)
    (R : ℝ³ ≃ₗᵢ[ℝ] ℝ³) (v₀ : ℝ³) :
    IsCccAutoevolute (fun t ↦ R (c t) + v₀) κ := by
  have hc_diff : Differentiable ℝ c := hc.contDiff.differentiable (by norm_num)
  have hc2 : ∀ t, ContDiffAt ℝ 2 c t :=
    fun t ↦ hc.contDiff.contDiffAt.of_le (by norm_num)
  refine ⟨(R.contDiff.comp hc.contDiff).add contDiff_const, hc.curvature_pos, ?_, ?_, ?_, ?_⟩
  · intro t
    have hd : HasDerivAt (fun s ↦ R (c s) + v₀) (R (deriv c t)) t :=
      (R.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hc_diff t).hasDerivAt).add_const v₀
    rw [hd.deriv]
    exact (map_ne_zero_iff R R.injective).mpr (hc.deriv_ne_zero t)
  · intro t
    have hrm := frenetCurvature_rigidMotion R.toLinearIsometry v₀ (hc2 t)
    change frenetCurvature (fun s ↦ R (c s) + v₀) t = frenetCurvature c t at hrm
    rw [hrm, hc.frenetCurvature_eq t]
  · obtain ⟨T, hTpos, hTper⟩ := hc.exists_periodic
    exact ⟨T, hTpos, fun t ↦ by simp [hTper t]⟩
  · have hce : curveEvolute (fun s ↦ R (c s) + v₀) =
        fun s ↦ R (curveEvolute c s) + v₀ := by
      funext s
      exact curveEvolute_rigidMotion R.toLinearIsometry v₀ (hc2 s)
    rw [hce]
    change Set.range ((fun x ↦ R x + v₀) ∘ curveEvolute c) = Set.range ((fun x ↦ R x + v₀) ∘ c)
    rw [Set.range_comp, Set.range_comp, hc.range_curveEvolute]

end IsCccAutoevolute

/-- Unit-speed planar circle of curvature $\kappa$ (radius $\kappa^{-1}$) in the
$(e_0, e_1)$-plane centered at the origin:
$\gamma_\kappa(t) = \kappa^{-1}(\cos(\kappa t) e_0 + \sin(\kappa t) e_1)$. -/
def planarCircle (κ t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  κ⁻¹ • (Real.cos (κ * t) • stdFrame3 0 + Real.sin (κ * t) • stdFrame3 1)

/-- Definitional unfolding of `planarCircle`. -/
lemma planarCircle_def (κ t : ℝ) :
    planarCircle κ t =
      κ⁻¹ • (Real.cos (κ * t) • stdFrame3 0 + Real.sin (κ * t) • stdFrame3 1) :=
  rfl

/-- `planarCircle κ` is $C^\infty$ smooth for every $\kappa \in \mathbb{R}$. -/
theorem contDiff_planarCircle (κ : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (planarCircle κ) := by
  rw [funext (planarCircle_def κ)]
  have hlin : ContDiff ℝ n (fun t : ℝ ↦ κ * t) := contDiff_const.mul contDiff_id
  exact (((Real.contDiff_cos.comp hlin).smul contDiff_const).add
    ((Real.contDiff_sin.comp hlin).smul contDiff_const)).const_smul κ⁻¹

/-- For $\kappa > 0$, `planarCircle κ` is periodic with positive period $2\pi / \kappa$. -/
theorem periodic_planarCircle {κ : ℝ} (hκ : 0 < κ) :
    Function.Periodic (planarCircle κ) (2 * Real.pi / κ) := fun t ↦ by
  rw [planarCircle_def, planarCircle_def]
  have harg : κ * (t + 2 * Real.pi / κ) = κ * t + 2 * Real.pi := by
    field_simp [hκ.ne']
  rw [harg, Real.cos_add_two_pi, Real.sin_add_two_pi]

private lemma hasDerivAt_planarCircle {κ : ℝ} (hκ : κ ≠ 0) (t : ℝ) :
    HasDerivAt (planarCircle κ)
      (-Real.sin (κ * t) • stdFrame3 0 + Real.cos (κ * t) • stdFrame3 1) t := by
  rw [funext (planarCircle_def κ)]
  have hlin : HasDerivAt (fun u : ℝ ↦ κ * u) κ t := by
    simpa using (hasDerivAt_id t).const_mul κ
  have hcos : HasDerivAt (fun u ↦ Real.cos (κ * u) • stdFrame3 0)
      ((-Real.sin (κ * t) * κ) • stdFrame3 0) t :=
    ((Real.hasDerivAt_cos (κ * t)).scomp t hlin).congr_deriv (by ring) |>.smul_const (stdFrame3 0)
  have hsin : HasDerivAt (fun u ↦ Real.sin (κ * u) • stdFrame3 1)
      ((Real.cos (κ * t) * κ) • stdFrame3 1) t :=
    ((Real.hasDerivAt_sin (κ * t)).scomp t hlin).congr_deriv (by ring) |>.smul_const (stdFrame3 1)
  refine ((hcos.fun_add hsin).fun_const_smul κ⁻¹).congr_deriv ?_
  rw [smul_add, smul_smul, smul_smul]
  have h1 : κ⁻¹ * (-Real.sin (κ * t) * κ) = -Real.sin (κ * t) := by field_simp [hκ]
  have h2 : κ⁻¹ * (Real.cos (κ * t) * κ) = Real.cos (κ * t) := by field_simp [hκ]
  rw [h1, h2]

/-- For $\kappa \neq 0$, `planarCircle κ` has unit speed everywhere on $\mathbb{R}$. -/
theorem norm_deriv_planarCircle {κ : ℝ} (hκ : κ ≠ 0) (t : ℝ) :
    ‖deriv (planarCircle κ) t‖ = 1 := by
  have hf := isRightHandedFrame3_stdFrame3
  rw [(hasDerivAt_planarCircle hκ t).deriv]
  exact norm_sin_cos_combination hf.norm_t hf.norm_n hf.inner_t_n
    (-Real.sin (κ * t)) (Real.cos (κ * t)) (by linear_combination Real.sin_sq_add_cos_sq (κ * t))

private lemma deriv_deriv_planarCircle {κ : ℝ} (hκ : κ ≠ 0) (t : ℝ) :
    deriv (deriv (planarCircle κ)) t =
      -κ • (Real.cos (κ * t) • stdFrame3 0 + Real.sin (κ * t) • stdFrame3 1) := by
  have hd1 : deriv (planarCircle κ) =
      fun u ↦ -Real.sin (κ * u) • stdFrame3 0 + Real.cos (κ * u) • stdFrame3 1 :=
    funext fun u ↦ (hasDerivAt_planarCircle hκ u).deriv
  rw [hd1]
  have hlin : HasDerivAt (fun u : ℝ ↦ κ * u) κ t := by
    simpa using (hasDerivAt_id t).const_mul κ
  have h1 : HasDerivAt (fun u ↦ -Real.sin (κ * u) • stdFrame3 0)
      ((-κ * Real.cos (κ * t)) • stdFrame3 0) t := by
    have hs := ((Real.hasDerivAt_sin (κ * t)).scomp t hlin).neg.smul_const (stdFrame3 0)
    refine hs.congr_deriv ?_
    simp
  have h2 : HasDerivAt (fun u ↦ Real.cos (κ * u) • stdFrame3 1)
      ((-κ * Real.sin (κ * t)) • stdFrame3 1) t := by
    have hc := ((Real.hasDerivAt_cos (κ * t)).scomp t hlin).smul_const (stdFrame3 1)
    refine hc.congr_deriv ?_
    congr 1; ring
  refine (h1.fun_add h2).deriv.trans ?_
  rw [smul_add, smul_smul, smul_smul]

/-- For $\kappa > 0$, `planarCircle κ` has constant Frenet curvature $\kappa$ everywhere. -/
theorem frenetCurvature_planarCircle {κ : ℝ} (hκ : 0 < κ) (t : ℝ) :
    frenetCurvature (planarCircle κ) t = κ := by
  have hf := isRightHandedFrame3_stdFrame3
  rw [frenetCurvature_of_unitSpeed (contDiff_planarCircle κ).contDiffAt
      (Filter.Eventually.of_forall fun u ↦ norm_deriv_planarCircle hκ.ne' u),
    deriv_deriv_planarCircle hκ.ne' t, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hκ,
    norm_sin_cos_combination hf.norm_t hf.norm_n hf.inner_t_n
      (Real.cos (κ * t)) (Real.sin (κ * t))
      (by linear_combination Real.sin_sq_add_cos_sq (κ * t)),
    mul_one]

/-- For $\kappa > 0$, the evolute of `planarCircle κ` collapses identically to the origin $0$. -/
theorem curveEvolute_planarCircle {κ : ℝ} (hκ : 0 < κ) (t : ℝ) :
    curveEvolute (planarCircle κ) t = 0 := by
  have hf := isRightHandedFrame3_stdFrame3
  have hacc : curveNormalAccel (planarCircle κ) t =
      -κ • (Real.cos (κ * t) • stdFrame3 0 + Real.sin (κ * t) • stdFrame3 1) := by
    rw [curveNormalAccel_of_unitSpeed (contDiff_planarCircle κ).contDiffAt
        (Filter.Eventually.of_forall fun u ↦ norm_deriv_planarCircle hκ.ne' u),
      deriv_deriv_planarCircle hκ.ne' t]
  have hnacc : ‖curveNormalAccel (planarCircle κ) t‖ = κ := by
    rw [hacc, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hκ,
      norm_sin_cos_combination hf.norm_t hf.norm_n hf.inner_t_n
        (Real.cos (κ * t)) (Real.sin (κ * t))
        (by linear_combination Real.sin_sq_add_cos_sq (κ * t)),
      mul_one]
  have hN : principalNormal (planarCircle κ) t =
      -(Real.cos (κ * t) • stdFrame3 0 + Real.sin (κ * t) • stdFrame3 1) := by
    rw [principalNormal_def, hnacc, hacc, smul_smul, mul_neg, inv_mul_cancel₀ hκ.ne', neg_one_smul]
  rw [curveEvolute_of_frenetCurvature_eq (frenetCurvature_planarCircle hκ t),
    planarCircle_def, hN, smul_neg, add_neg_cancel]

/-- **Planar circle negative benchmark**: for $\kappa > 0$, `planarCircle κ` is $C^\infty$,
regular, closed of period $2\pi / \kappa$, and has constant curvature $\kappa$, yet its evolute
range is $\{0\}$ whereas its own range contains distinct nonzero points on the circle of radius
$\kappa^{-1}$, so `planarCircle κ` is not an `IsCccAutoevolute`. -/
theorem not_isCccAutoevolute_planarCircle {κ : ℝ} (hκ : 0 < κ) :
    ContDiff ℝ ∞ (planarCircle κ) ∧
      (∀ t, deriv (planarCircle κ) t ≠ 0) ∧
      (∀ t, frenetCurvature (planarCircle κ) t = κ) ∧
      Function.Periodic (planarCircle κ) (2 * Real.pi / κ) ∧
      Set.range (curveEvolute (planarCircle κ)) = {0} ∧
      planarCircle κ 0 ≠ planarCircle κ (Real.pi / κ) ∧
      ¬ IsCccAutoevolute (planarCircle κ) κ := by
  have hf := isRightHandedFrame3_stdFrame3
  have hreg : ∀ t, deriv (planarCircle κ) t ≠ 0 := fun t ↦ by
    rw [← norm_ne_zero_iff, norm_deriv_planarCircle hκ.ne' t]
    exact one_ne_zero
  have hrange_ev : Set.range (curveEvolute (planarCircle κ)) = {0} := by
    ext x
    simp [curveEvolute_planarCircle hκ, eq_comm]
  have hdist : planarCircle κ 0 ≠ planarCircle κ (Real.pi / κ) := by
    intro heq
    have h0 : planarCircle κ 0 = κ⁻¹ • stdFrame3 0 := by
      simp [planarCircle_def]
    have hpi : planarCircle κ (Real.pi / κ) = -(κ⁻¹ • stdFrame3 0) := by
      rw [planarCircle_def, mul_div_cancel₀ _ hκ.ne', Real.cos_pi, Real.sin_pi]
      simp [neg_smul]
    rw [h0, hpi] at heq
    have hnorm : ‖κ⁻¹ • stdFrame3 0 + κ⁻¹ • stdFrame3 0‖ = 0 := by
      rw [← sub_neg_eq_add, ← heq, sub_self, norm_zero]
    rw [← two_smul ℝ, norm_smul, Real.norm_eq_abs, abs_of_pos two_pos,
      norm_smul, hf.norm_t, mul_one, Real.norm_of_nonneg (inv_pos.mpr hκ).le] at hnorm
    have hne : 2 * κ⁻¹ ≠ 0 := mul_ne_zero two_ne_zero (inv_ne_zero hκ.ne')
    exact hne hnorm
  refine ⟨contDiff_planarCircle κ, hreg, frenetCurvature_planarCircle hκ,
    periodic_planarCircle hκ, hrange_ev, hdist, fun hccc ↦ ?_⟩
  have hmem : planarCircle κ 0 ∈ Set.range (curveEvolute (planarCircle κ)) := by
    rw [hccc.range_curveEvolute]
    exact ⟨0, rfl⟩
  rw [hrange_ev, Set.mem_singleton_iff] at hmem
  have hnorm0 : ‖planarCircle κ 0‖ = κ⁻¹ := by
    simp [planarCircle_def, norm_smul, hf.norm_t, abs_of_pos hκ]
  rw [hmem, norm_zero] at hnorm0
  exact (inv_pos.mpr hκ).ne hnorm0

/-! ### Section 2: Unified Half-Period Rigid Motion and Curve–Evolute–Midpoint Iteration -/

/-- For $\kappa > 0$ and strictly positive $C^1$ velocity $v$, the evolute of `modifiedFrenetCurve`
is $c(t) + \kappa^{-1} N(t)$ in the moving modified Frenet frame. -/
theorem curveEvolute_modifiedFrenetCurve {κ : ℝ} (hκ : 0 < κ) {v : ℝ → ℝ}
    (hv : ContDiff ℝ 1 v) (hpos : ∀ t, 0 < v t) (t₀ : ℝ) (c₀ : ℝ³) {X₀ : Fin 3 → ℝ³}
    (hX₀ : IsRightHandedFrame3 (X₀ 0) (X₀ 1) (X₀ 2)) (t : ℝ) :
    curveEvolute (modifiedFrenetCurve κ v t₀ c₀ X₀) t =
      modifiedFrenetCurve κ v t₀ c₀ X₀ t + κ⁻¹ • modifiedFrenetFrame κ v t₀ X₀ t 1 := by
  rw [curveEvolute_def, frenetCurvature_modifiedFrenetCurve hκ hv hpos t₀ c₀ hX₀ t,
    principalNormal_modifiedFrenetCurve hκ hv hpos t₀ c₀ hX₀ t]

/-- Principal-normal form of `curveEvolute_modifiedFrenetCurve`. -/
theorem curveEvolute_modifiedFrenetCurve_eq_add_principalNormal {κ : ℝ} (hκ : 0 < κ) {v : ℝ → ℝ}
    (hv : ContDiff ℝ 1 v) (hpos : ∀ t, 0 < v t) (t₀ : ℝ) (c₀ : ℝ³) {X₀ : Fin 3 → ℝ³}
    (hX₀ : IsRightHandedFrame3 (X₀ 0) (X₀ 1) (X₀ 2)) (t : ℝ) :
    curveEvolute (modifiedFrenetCurve κ v t₀ c₀ X₀) t =
      modifiedFrenetCurve κ v t₀ c₀ X₀ t +
        κ⁻¹ • principalNormal (modifiedFrenetCurve κ v t₀ c₀ X₀) t :=
  curveEvolute_of_frenetCurvature_eq (frenetCurvature_modifiedFrenetCurve hκ hv hpos t₀ c₀ hX₀ t)

/-- For $\kappa > 0$ and strictly positive $C^1$ velocity $v$, `midpointCurve` of
`modifiedFrenetCurve` equals $c(t) + (2\kappa)^{-1} N(t)$ in the moving modified Frenet frame. -/
theorem midpointCurve_modifiedFrenetCurve {κ : ℝ} (hκ : 0 < κ) {v : ℝ → ℝ}
    (hv : ContDiff ℝ 1 v) (hpos : ∀ t, 0 < v t) (t₀ : ℝ) (c₀ : ℝ³) {X₀ : Fin 3 → ℝ³}
    (hX₀ : IsRightHandedFrame3 (X₀ 0) (X₀ 1) (X₀ 2)) (t : ℝ) :
    midpointCurve (modifiedFrenetCurve κ v t₀ c₀ X₀) t =
      modifiedFrenetCurve κ v t₀ c₀ X₀ t + (2 * κ)⁻¹ • modifiedFrenetFrame κ v t₀ X₀ t 1 := by
  rw [midpointCurve_eq_add_smul_principalNormal
      (frenetCurvature_modifiedFrenetCurve hκ hv hpos t₀ c₀ hX₀ t),
    principalNormal_modifiedFrenetCurve hκ hv hpos t₀ c₀ hX₀ t]

/-- The unified proper Euclidean half-period rigid motion $g(x) = \rho(x) + b$ on $\mathbb{R}^3$
anchored at $t_1 = t_0$. -/
def halfPeriodMap (κ : ℝ) {v : ℝ → ℝ}
    (hv : Continuous v) (hne : ∀ t, v t ≠ 0) (t₀ : ℝ) (c₀ : ℝ³) {X₀ : Fin 3 → ℝ³}
    (hX₀ : IsRightHandedFrame3 (X₀ 0) (X₀ 1) (X₀ 2)) (x : ℝ³) : ℝ³ :=
  halfPeriodRot κ hv hne t₀ t₀ hX₀ x + halfPeriodTrans κ hv hne t₀ t₀ c₀ hX₀

/-- Definitional unfolding of `halfPeriodMap`. -/
lemma halfPeriodMap_def (κ : ℝ) {v : ℝ → ℝ}
    (hv : Continuous v) (hne : ∀ t, v t ≠ 0) (t₀ : ℝ) (c₀ : ℝ³) {X₀ : Fin 3 → ℝ³}
    (hX₀ : IsRightHandedFrame3 (X₀ 0) (X₀ 1) (X₀ 2)) (x : ℝ³) :
    halfPeriodMap κ hv hne t₀ c₀ hX₀ x =
      halfPeriodRot κ hv hne t₀ t₀ hX₀ x + halfPeriodTrans κ hv hne t₀ t₀ c₀ hX₀ :=
  rfl

/-- Translation equivariance of `halfPeriodMap` under vector additions. -/
theorem halfPeriodMap_add_vec (κ : ℝ) {v : ℝ → ℝ}
    (hv : Continuous v) (hne : ∀ t, v t ≠ 0) (t₀ : ℝ) (c₀ : ℝ³) {X₀ : Fin 3 → ℝ³}
    (hX₀ : IsRightHandedFrame3 (X₀ 0) (X₀ 1) (X₀ 2)) (x y : ℝ³) :
    halfPeriodMap κ hv hne t₀ c₀ hX₀ (x + y) =
      halfPeriodMap κ hv hne t₀ c₀ hX₀ x + halfPeriodRot κ hv hne t₀ t₀ hX₀ y := by
  rw [halfPeriodMap_def, halfPeriodMap_def, map_add]
  abel

/-- `halfPeriodMap` is injective on $\mathbb{R}^3$. -/
theorem halfPeriodMap_injective (κ : ℝ) {v : ℝ → ℝ}
    (hv : Continuous v) (hne : ∀ t, v t ≠ 0) (t₀ : ℝ) (c₀ : ℝ³) {X₀ : Fin 3 → ℝ³}
    (hX₀ : IsRightHandedFrame3 (X₀ 0) (X₀ 1) (X₀ 2)) :
    Function.Injective (halfPeriodMap κ hv hne t₀ c₀ hX₀) := fun x y hxy ↦ by
  rw [halfPeriodMap_def, halfPeriodMap_def, add_left_inj] at hxy
  exact (halfPeriodRot κ hv hne t₀ t₀ hX₀).injective hxy

/-- `halfPeriodMap` carries $c(t)$ onto the half-period shifted evolute $\tilde{c}(t + \pi)$. -/
theorem halfPeriodMap_modifiedFrenetCurve {κ : ℝ} (hκ : 0 < κ) {v : ℝ → ℝ}
    (hv : ContDiff ℝ 1 v) (hpos : ∀ t, 0 < v t) (hrecip : ∀ t, v (t + Real.pi) = (v t)⁻¹)
    (t₀ : ℝ) (c₀ : ℝ³) {X₀ : Fin 3 → ℝ³}
    (hX₀ : IsRightHandedFrame3 (X₀ 0) (X₀ 1) (X₀ 2)) (t : ℝ) :
    let c := modifiedFrenetCurve κ v t₀ c₀ X₀
    halfPeriodMap κ hv.continuous (fun s ↦ (hpos s).ne') t₀ c₀ hX₀ (c t) =
      curveEvolute c (t + Real.pi) := by
  intro c
  rw [halfPeriodMap_def, curveEvolute_modifiedFrenetCurve_eq_add_principalNormal hκ hv hpos t₀ c₀
    hX₀ (t + Real.pi)]
  exact (modifiedFrenetCurve_evolute_shift_pi_eq_rigidMotion hκ hv hpos hrecip t₀ t₀ c₀ hX₀ t).symm

/-- The **exact same** rigid motion `halfPeriodMap` carries the evolute $\tilde{c}(t)$ onto the
half-period shifted curve $c(t + \pi)$. -/
theorem halfPeriodMap_curveEvolute_modifiedFrenetCurve {κ : ℝ} (hκ : 0 < κ) {v : ℝ → ℝ}
    (hv : ContDiff ℝ 1 v) (hpos : ∀ t, 0 < v t) (hrecip : ∀ t, v (t + Real.pi) = (v t)⁻¹)
    (t₀ : ℝ) (c₀ : ℝ³) {X₀ : Fin 3 → ℝ³}
    (hX₀ : IsRightHandedFrame3 (X₀ 0) (X₀ 1) (X₀ 2)) (t : ℝ) :
    let c := modifiedFrenetCurve κ v t₀ c₀ X₀
    halfPeriodMap κ hv.continuous (fun s ↦ (hpos s).ne') t₀ c₀ hX₀ (curveEvolute c t) =
      c (t + Real.pi) := by
  intro c
  have hne : ∀ s, v s ≠ 0 := fun s ↦ (hpos s).ne'
  have hρN := (halfPeriodRot_modifiedFrenetFrame κ hv.continuous hne hrecip t₀ t₀ hX₀ t).2.1
  rw [curveEvolute_modifiedFrenetCurve hκ hv hpos t₀ c₀ hX₀ t,
    halfPeriodMap_add_vec, halfPeriodMap_modifiedFrenetCurve hκ hv hpos hrecip t₀ c₀ hX₀ t,
    curveEvolute_modifiedFrenetCurve hκ hv hpos t₀ c₀ hX₀ (t + Real.pi),
    map_smul, hρN, smul_neg, add_neg_cancel_right]

/-- `halfPeriodMap` carries `midpointCurve c t` onto `midpointCurve c (t + π)`. -/
theorem halfPeriodMap_midpointCurve_modifiedFrenetCurve {κ : ℝ} (hκ : 0 < κ) {v : ℝ → ℝ}
    (hv : ContDiff ℝ 1 v) (hpos : ∀ t, 0 < v t) (hrecip : ∀ t, v (t + Real.pi) = (v t)⁻¹)
    (t₀ : ℝ) (c₀ : ℝ³) {X₀ : Fin 3 → ℝ³}
    (hX₀ : IsRightHandedFrame3 (X₀ 0) (X₀ 1) (X₀ 2)) (t : ℝ) :
    let c := modifiedFrenetCurve κ v t₀ c₀ X₀
    halfPeriodMap κ hv.continuous (fun s ↦ (hpos s).ne') t₀ c₀ hX₀ (midpointCurve c t) =
      midpointCurve c (t + Real.pi) := by
  intro c
  rw [halfPeriodMap_def,
    midpointCurve_eq_add_smul_principalNormal
      (frenetCurvature_modifiedFrenetCurve hκ hv hpos t₀ c₀ hX₀ t),
    midpointCurve_eq_add_smul_principalNormal
      (frenetCurvature_modifiedFrenetCurve hκ hv hpos t₀ c₀ hX₀ (t + Real.pi))]
  exact (modifiedFrenetCurve_midpoint_shift_pi_eq_rigidMotion hκ hv hpos hrecip t₀ t₀ c₀ hX₀ t).symm

/-- Even iterates $g^{2 m}$ of `halfPeriodMap` shift $c(t)$ to $c(t + 2 m \pi)$. -/
theorem iterate_even_halfPeriodMap_modifiedFrenetCurve {κ : ℝ} (hκ : 0 < κ) {v : ℝ → ℝ}
    (hv : ContDiff ℝ 1 v) (hpos : ∀ t, 0 < v t) (hrecip : ∀ t, v (t + Real.pi) = (v t)⁻¹)
    (t₀ : ℝ) (c₀ : ℝ³) {X₀ : Fin 3 → ℝ³}
    (hX₀ : IsRightHandedFrame3 (X₀ 0) (X₀ 1) (X₀ 2)) (m : ℕ) (t : ℝ) :
    let c := modifiedFrenetCurve κ v t₀ c₀ X₀
    (halfPeriodMap κ hv.continuous (fun s ↦ (hpos s).ne') t₀ c₀ hX₀)^[2 * m] (c t) =
      c (t + 2 * (m : ℝ) * Real.pi) := by
  intro c
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [hstep, Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      halfPeriodMap_modifiedFrenetCurve hκ hv hpos hrecip t₀ c₀ hX₀,
      halfPeriodMap_curveEvolute_modifiedFrenetCurve hκ hv hpos hrecip t₀ c₀ hX₀]
    congr 1
    push_cast
    ring

/-- Even iterates $g^{2 m}$ of `halfPeriodMap` shift $\tilde{c}(t)$ to $\tilde{c}(t + 2 m \pi)$. -/
theorem iterate_even_halfPeriodMap_curveEvolute_modifiedFrenetCurve {κ : ℝ} (hκ : 0 < κ)
    {v : ℝ → ℝ} (hv : ContDiff ℝ 1 v) (hpos : ∀ t, 0 < v t)
    (hrecip : ∀ t, v (t + Real.pi) = (v t)⁻¹) (t₀ : ℝ) (c₀ : ℝ³) {X₀ : Fin 3 → ℝ³}
    (hX₀ : IsRightHandedFrame3 (X₀ 0) (X₀ 1) (X₀ 2)) (m : ℕ) (t : ℝ) :
    let c := modifiedFrenetCurve κ v t₀ c₀ X₀
    (halfPeriodMap κ hv.continuous (fun s ↦ (hpos s).ne') t₀ c₀ hX₀)^[2 * m] (curveEvolute c t) =
      curveEvolute c (t + 2 * (m : ℝ) * Real.pi) := by
  intro c
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [hstep, Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      halfPeriodMap_curveEvolute_modifiedFrenetCurve hκ hv hpos hrecip t₀ c₀ hX₀,
      halfPeriodMap_modifiedFrenetCurve hκ hv hpos hrecip t₀ c₀ hX₀]
    congr 1
    push_cast
    ring

/-- Odd iterates $g^{2 m + 1}$ of `halfPeriodMap` map $c(t)$ to $\tilde{c}(t + (2 m + 1) \pi)$. -/
theorem iterate_odd_halfPeriodMap_modifiedFrenetCurve {κ : ℝ} (hκ : 0 < κ) {v : ℝ → ℝ}
    (hv : ContDiff ℝ 1 v) (hpos : ∀ t, 0 < v t) (hrecip : ∀ t, v (t + Real.pi) = (v t)⁻¹)
    (t₀ : ℝ) (c₀ : ℝ³) {X₀ : Fin 3 → ℝ³}
    (hX₀ : IsRightHandedFrame3 (X₀ 0) (X₀ 1) (X₀ 2)) (m : ℕ) (t : ℝ) :
    let c := modifiedFrenetCurve κ v t₀ c₀ X₀
    (halfPeriodMap κ hv.continuous (fun s ↦ (hpos s).ne') t₀ c₀ hX₀)^[2 * m + 1] (c t) =
      curveEvolute c (t + (2 * (m : ℝ) + 1) * Real.pi) := by
  intro c
  rw [Function.iterate_succ_apply',
    iterate_even_halfPeriodMap_modifiedFrenetCurve hκ hv hpos hrecip t₀ c₀ hX₀ m t,
    halfPeriodMap_modifiedFrenetCurve hκ hv hpos hrecip t₀ c₀ hX₀]
  congr 1
  ring

/-- Odd iterates $g^{2 m + 1}$ of `halfPeriodMap` map $\tilde{c}(t)$ to $c(t + (2 m + 1) \pi)$. -/
theorem iterate_odd_halfPeriodMap_curveEvolute_modifiedFrenetCurve {κ : ℝ} (hκ : 0 < κ)
    {v : ℝ → ℝ} (hv : ContDiff ℝ 1 v) (hpos : ∀ t, 0 < v t)
    (hrecip : ∀ t, v (t + Real.pi) = (v t)⁻¹) (t₀ : ℝ) (c₀ : ℝ³) {X₀ : Fin 3 → ℝ³}
    (hX₀ : IsRightHandedFrame3 (X₀ 0) (X₀ 1) (X₀ 2)) (m : ℕ) (t : ℝ) :
    let c := modifiedFrenetCurve κ v t₀ c₀ X₀
    (halfPeriodMap κ hv.continuous (fun s ↦ (hpos s).ne') t₀ c₀ hX₀)^[2 * m + 1]
        (curveEvolute c t) =
      c (t + (2 * (m : ℝ) + 1) * Real.pi) := by
  intro c
  rw [Function.iterate_succ_apply',
    iterate_even_halfPeriodMap_curveEvolute_modifiedFrenetCurve hκ hv hpos hrecip t₀ c₀ hX₀ m t,
    halfPeriodMap_curveEvolute_modifiedFrenetCurve hκ hv hpos hrecip t₀ c₀ hX₀]
  congr 1
  ring

/-! ### Section 3: Quarter-Symmetry $180^\circ$ Rotation and Global Dihedral Factorization -/

private lemma eq_of_hasDerivAt_zero_sc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ∀ s : ℝ, HasDerivAt f 0 s) (t₁ t₂ : ℝ) : f t₁ = f t₂ :=
  is_const_of_deriv_eq_zero (fun s ↦ (hf s).differentiableAt) (fun s ↦ (hf s).deriv) t₁ t₂

/-- Reciprocity of an `IsAutoevoluteVelocity` profile about $t = \pi$:
$v(\pi + w) = v(\pi - w)^{-1}$. -/
theorem IsAutoevoluteVelocity.pi_add_eq_inv_pi_sub {v : ℝ → ℝ} (hv : IsAutoevoluteVelocity v)
    (w : ℝ) : v (Real.pi + w) = (v (Real.pi - w))⁻¹ := by
  have hsub : v (Real.pi - w) = v w := by
    have h1 : Real.pi - w = Real.pi / 2 + (Real.pi / 2 - w) := by ring
    have h2 : Real.pi / 2 - (Real.pi / 2 - w) = w := by ring
    rw [h1, ← hv.even_pi_div_two (Real.pi / 2 - w), h2]
  rw [hsub, add_comm, hv.add_pi w]

/-- The unit quarter-symmetry axis $e_\pi = 2^{-1/2}(T(\pi) - B(\pi))$ at $t = \pi$. -/
def quarterAxis (κ : ℝ) (v : ℝ → ℝ) (t₀ : ℝ) (X₀ : Fin 3 → ℝ³) : ℝ³ :=
  (√2)⁻¹ • (modifiedFrenetFrame κ v t₀ X₀ Real.pi 0 - modifiedFrenetFrame κ v t₀ X₀ Real.pi 2)

/-- Definitional unfolding of `quarterAxis`. -/
lemma quarterAxis_def (κ : ℝ) (v : ℝ → ℝ) (t₀ : ℝ) (X₀ : Fin 3 → ℝ³) :
    quarterAxis κ v t₀ X₀ =
      (√2)⁻¹ •
        (modifiedFrenetFrame κ v t₀ X₀ Real.pi 0 - modifiedFrenetFrame κ v t₀ X₀ Real.pi 2) :=
  rfl

/-- `quarterAxis` has unit Euclidean norm whenever `X₀` is a right-handed orthonormal frame. -/
theorem norm_quarterAxis (κ : ℝ) {v : ℝ → ℝ} (hv : Continuous v) (hne : ∀ t, v t ≠ 0)
    (t₀ : ℝ) {X₀ : Fin 3 → ℝ³} (hX₀ : IsRightHandedFrame3 (X₀ 0) (X₀ 1) (X₀ 2)) :
    ‖quarterAxis κ v t₀ X₀‖ = 1 := by
  have hf := isRightHandedFrame3_modifiedFrenetFrame κ hv hne t₀ hX₀ Real.pi
  rw [quarterAxis_def, sub_eq_add_neg, smul_add, smul_neg, ← neg_smul]
  refine norm_sin_cos_combination hf.norm_t hf.norm_b hf.inner_t_b (√2)⁻¹ (-(√2)⁻¹) ?_
  have hsq : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt two_pos.le
  field_simp
  linarith

/-- Proper rotation property ($\det = 1$) of $180^\circ$ rotation around `quarterAxis`. -/
theorem det_rotPiAround_quarterAxis (κ : ℝ) {v : ℝ → ℝ} (hv : Continuous v)
    (hne : ∀ t, v t ≠ 0) (t₀ : ℝ) {X₀ : Fin 3 → ℝ³}
    (hX₀ : IsRightHandedFrame3 (X₀ 0) (X₀ 1) (X₀ 2)) :
    (rotPiAround (quarterAxis κ v t₀ X₀)).toLinearMap.det = 1 := by
  refine det_rotPiAround ?_
  rw [← norm_ne_zero_iff, norm_quarterAxis κ hv hne t₀ hX₀]
  exact one_ne_zero

/-- The affine $180^\circ$ quarter-symmetry rotation $W_\pi$ around the line through
`midpointCurve c π` in direction `quarterAxis`. -/
def quarterSymmetryRot (κ : ℝ) (v : ℝ → ℝ) (t₀ : ℝ) (c₀ : ℝ³) (X₀ : Fin 3 → ℝ³)
    (x : ℝ³) : ℝ³ :=
  symmetryNormalRot (midpointCurve (modifiedFrenetCurve κ v t₀ c₀ X₀) Real.pi)
    (quarterAxis κ v t₀ X₀) x

/-- Definitional unfolding of `quarterSymmetryRot`. -/
lemma quarterSymmetryRot_def (κ : ℝ) (v : ℝ → ℝ) (t₀ : ℝ) (c₀ : ℝ³) (X₀ : Fin 3 → ℝ³)
    (x : ℝ³) :
    quarterSymmetryRot κ v t₀ c₀ X₀ x =
      symmetryNormalRot (midpointCurve (modifiedFrenetCurve κ v t₀ c₀ X₀) Real.pi)
        (quarterAxis κ v t₀ X₀) x :=
  rfl

/-- `quarterSymmetryRot` is an involution on $\mathbb{R}^3$. -/
@[simp, grind =]
theorem quarterSymmetryRot_involutive (κ : ℝ) (v : ℝ → ℝ) (t₀ : ℝ) (c₀ : ℝ³)
    (X₀ : Fin 3 → ℝ³) (x : ℝ³) :
    quarterSymmetryRot κ v t₀ c₀ X₀ (quarterSymmetryRot κ v t₀ c₀ X₀ x) = x :=
  symmetryNormalRot_involutive _ _ x

/-- Action of `rotPiAround (quarterAxis κ v t₀ X₀)` on the moving frame around $t = \pi$:
$R_\pi(T(\pi + w)) = -B(\pi - w)$, $R_\pi(N(\pi + w)) = -N(\pi - w)$, and
$R_\pi(B(\pi + w)) = -T(\pi - w)$. -/
theorem rotPiAround_quarterAxis_modifiedFrenetFrame (κ : ℝ) {v : ℝ → ℝ}
    (hv : IsAutoevoluteVelocity v) (t₀ : ℝ) {X₀ : Fin 3 → ℝ³}
    (hX₀ : IsRightHandedFrame3 (X₀ 0) (X₀ 1) (X₀ 2)) (w : ℝ) :
    let X := modifiedFrenetFrame κ v t₀ X₀
    let R := rotPiAround (quarterAxis κ v t₀ X₀)
    R (X (Real.pi + w) 0) = -X (Real.pi - w) 2 ∧
      R (X (Real.pi + w) 1) = -X (Real.pi - w) 1 ∧
      R (X (Real.pi + w) 2) = -X (Real.pi - w) 0 := by
  intro X R
  have hfπ := isRightHandedFrame3_modifiedFrenetFrame κ hv.continuous hv.ne_zero t₀ hX₀ Real.pi
  have he_norm : ‖quarterAxis κ v t₀ X₀‖ = 1 :=
    norm_quarterAxis κ hv.continuous hv.ne_zero t₀ hX₀
  let vQ : ℝ → ℝ := fun s ↦ v (Real.pi + s)
  have hvQ_cont : Continuous vQ := hv.continuous.comp (continuous_const.add continuous_id)
  have hvQ_ne : ∀ s, vQ s ≠ 0 := fun s ↦ hv.ne_zero (Real.pi + s)
  have hdiv_sub : ∀ s, κ / v (Real.pi - s) = κ * vQ s := fun s ↦ by
    dsimp [vQ]
    rw [hv.pi_add_eq_inv_pi_sub s, div_eq_mul_inv]
  have hmul_sub : ∀ s, κ * v (Real.pi - s) = κ / vQ s := fun s ↦ by
    dsimp [vQ]
    rw [hv.pi_add_eq_inv_pi_sub s, div_inv_eq_mul]
  let Y₁ : ℝ → Fin 3 → ℝ³ := fun s ↦
    ![R (X (Real.pi + s) 0), R (X (Real.pi + s) 1), R (X (Real.pi + s) 2)]
  let Y₂ : ℝ → Fin 3 → ℝ³ := fun s ↦
    ![-X (Real.pi - s) 2, -X (Real.pi - s) 1, -X (Real.pi - s) 0]
  have hY₁_0 : ∀ s, HasDerivAt (fun r ↦ Y₁ r 0) ((κ * vQ s) • Y₁ s 1) s := fun s ↦ by
    have hd := R.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_modifiedFrenetFrame_zero κ hv.continuous hv.ne_zero t₀ X₀
        (Real.pi + s)).comp_const_add Real.pi s)
    change HasDerivAt (fun r ↦ R (X (Real.pi + r) 0)) _ s at hd
    refine hd.congr_deriv ?_
    dsimp only [Y₁, vQ, X, R]
    simp [map_smul]
  have hY₁_1 : ∀ s, HasDerivAt (fun r ↦ Y₁ r 1) (-(κ * vQ s) • Y₁ s 0 + (κ / vQ s) • Y₁ s 2) s :=
    fun s ↦ by
      have hd := R.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s
        ((hasDerivAt_modifiedFrenetFrame_one κ hv.continuous hv.ne_zero t₀ X₀
          (Real.pi + s)).comp_const_add Real.pi s)
      change HasDerivAt (fun r ↦ R (X (Real.pi + r) 1)) _ s at hd
      refine hd.congr_deriv ?_
      dsimp only [Y₁, vQ, X, R]
      simp [map_add, map_neg, map_smul]
  have hY₁_2 : ∀ s, HasDerivAt (fun r ↦ Y₁ r 2) (-(κ / vQ s) • Y₁ s 1) s := fun s ↦ by
    have hd := R.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_modifiedFrenetFrame_two κ hv.continuous hv.ne_zero t₀ X₀
        (Real.pi + s)).comp_const_add Real.pi s)
    change HasDerivAt (fun r ↦ R (X (Real.pi + r) 2)) _ s at hd
    refine hd.congr_deriv ?_
    dsimp only [Y₁, vQ, X, R]
    simp [map_neg, map_smul]
  have hY₂_0 : ∀ s, HasDerivAt (fun r ↦ Y₂ r 0) ((κ * vQ s) • Y₂ s 1) s := fun s ↦ by
    refine (((hasDerivAt_modifiedFrenetFrame_two κ hv.continuous hv.ne_zero t₀ X₀
      (Real.pi - s)).comp_const_sub Real.pi s).neg).congr_deriv ?_
    dsimp only [Y₂, X]
    simp [hdiv_sub s, smul_neg]
  have hY₂_1 : ∀ s, HasDerivAt (fun r ↦ Y₂ r 1) (-(κ * vQ s) • Y₂ s 0 + (κ / vQ s) • Y₂ s 2) s :=
    fun s ↦ by
      refine (((hasDerivAt_modifiedFrenetFrame_one κ hv.continuous hv.ne_zero t₀ X₀
        (Real.pi - s)).comp_const_sub Real.pi s).neg).congr_deriv ?_
      dsimp only [Y₂, X]
      simp only [Matrix.cons_val_zero, Matrix.cons_val, hdiv_sub s, hmul_sub s,
        neg_add_rev, neg_smul, neg_neg, smul_neg]
      abel
  have hY₂_2 : ∀ s, HasDerivAt (fun r ↦ Y₂ r 2) (-(κ / vQ s) • Y₂ s 1) s := fun s ↦ by
    refine (((hasDerivAt_modifiedFrenetFrame_zero κ hv.continuous hv.ne_zero t₀ X₀
      (Real.pi - s)).comp_const_sub Real.pi s).neg).congr_deriv ?_
    dsimp only [Y₂, X]
    simp [hmul_sub s]
  have hsq2 : (√2 : ℝ)⁻¹ * (√2 : ℝ)⁻¹ = (2 : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt two_pos.le]
  have hinit : Y₁ 0 = Y₂ 0 := by
    ext i
    fin_cases i
    · change (R (X (Real.pi + 0) 0)).ofLp _ = (-X (Real.pi - 0) 2).ofLp _
      rw [add_zero, sub_zero]
      have hRT : R (X Real.pi 0) = -X Real.pi 2 := by
        dsimp [R, X]
        rw [rotPiAround_apply he_norm, quarterAxis_def, real_inner_smul_left, inner_sub_left,
          hfπ.inner_t_t, hfπ.inner_b_t, sub_zero, mul_one, smul_smul]
        have hc : 2 * (√2 : ℝ)⁻¹ * (√2 : ℝ)⁻¹ = 1 := by linear_combination 2 * hsq2
        rw [hc, one_smul]
        abel
      rw [hRT]
    · change (R (X (Real.pi + 0) 1)).ofLp _ = (-X (Real.pi - 0) 1).ofLp _
      rw [add_zero, sub_zero]
      have hRN : R (X Real.pi 1) = -X Real.pi 1 := by
        dsimp [R, X]
        refine rotPiAround_of_inner_eq_zero ?_
        rw [quarterAxis_def, real_inner_smul_left, inner_sub_left, hfπ.inner_t_n, hfπ.inner_b_n]
        ring
      rw [hRN]
    · change (R (X (Real.pi + 0) 2)).ofLp _ = (-X (Real.pi - 0) 0).ofLp _
      rw [add_zero, sub_zero]
      have hRB : R (X Real.pi 2) = -X Real.pi 0 := by
        dsimp [R, X]
        rw [rotPiAround_apply he_norm, quarterAxis_def, real_inner_smul_left, inner_sub_left,
          hfπ.inner_t_b, hfπ.inner_b_b, zero_sub, smul_smul]
        have hc : 2 * ((√2 : ℝ)⁻¹ * -1) * (√2 : ℝ)⁻¹ = -1 := by linear_combination -2 * hsq2
        rw [hc, neg_one_smul]
        abel
      rw [hRB]
  have heq : Y₁ w = Y₂ w := by
    rw [eq_modifiedFrenetFrame_of_hasDerivAt κ hvQ_cont hvQ_ne hY₁_0 hY₁_1 hY₁_2 0 w,
      eq_modifiedFrenetFrame_of_hasDerivAt κ hvQ_cont hvQ_ne hY₂_0 hY₂_1 hY₂_2 0 w, hinit]
  exact ⟨congrFun heq 0, congrFun heq 1, congrFun heq 2⟩

/-- The $180^\circ$ quarter-symmetry rotation $W_\pi$ maps $c(\pi + w)$ onto $\tilde{c}(\pi - w)$
for all $w \in \mathbb{R}$. -/
theorem quarterSymmetryRot_modifiedFrenetCurve {κ : ℝ} (hκ : 0 < κ) {v : ℝ → ℝ}
    (hv : IsAutoevoluteVelocity v) (t₀ : ℝ) (c₀ : ℝ³) {X₀ : Fin 3 → ℝ³}
    (hX₀ : IsRightHandedFrame3 (X₀ 0) (X₀ 1) (X₀ 2)) (w : ℝ) :
    let c := modifiedFrenetCurve κ v t₀ c₀ X₀
    quarterSymmetryRot κ v t₀ c₀ X₀ (c (Real.pi + w)) = curveEvolute c (Real.pi - w) := by
  intro c
  let X := modifiedFrenetFrame κ v t₀ X₀
  let R := rotPiAround (quarterAxis κ v t₀ X₀)
  let mπ := midpointCurve c Real.pi
  let diff : ℝ → ℝ³ := fun s ↦
    quarterSymmetryRot κ v t₀ c₀ X₀ (c (Real.pi + s)) - (c (Real.pi - s) + κ⁻¹ • X (Real.pi - s) 1)
  have hdiff : ∀ s, HasDerivAt diff 0 s := fun s ↦ by
    have hd1 : HasDerivAt (fun r ↦ mπ + R (c (Real.pi + r) - mπ))
        (R (v (Real.pi + s) • X (Real.pi + s) 0)) s :=
      (R.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s
        (((hasDerivAt_modifiedFrenetCurve κ hv.continuous hv.ne_zero t₀ c₀ X₀
          (Real.pi + s)).comp_const_add Real.pi s).sub_const mπ)).const_add mπ
    have hd2 : HasDerivAt (fun r ↦ c (Real.pi - r) + κ⁻¹ • X (Real.pi - r) 1)
        (-((v (Real.pi - s))⁻¹ • X (Real.pi - s) 2)) s :=
      (hasDerivAt_modifiedFrenetCurve_evolute hκ.ne' hv.continuous hv.ne_zero t₀ c₀ X₀
        (Real.pi - s)).comp_const_sub Real.pi s
    refine (hd1.sub hd2).congr_deriv ?_
    have hRT := (rotPiAround_quarterAxis_modifiedFrenetFrame κ hv t₀ hX₀ s).1
    dsimp only [X, R] at hRT ⊢
    rw [map_smul, hRT, hv.pi_add_eq_inv_pi_sub s, smul_neg, sub_neg_eq_add, neg_add_cancel]
  have h0 : diff 0 = 0 := by
    have hRN0 := (rotPiAround_quarterAxis_modifiedFrenetFrame κ hv t₀ hX₀ 0).2.1
    dsimp only [diff, quarterSymmetryRot_def, symmetryNormalRot_def, mπ, X, R] at hRN0 ⊢
    rw [add_zero, sub_zero] at hRN0 ⊢
    change midpointCurve c Real.pi + R (c Real.pi - midpointCurve c Real.pi) -
      (c Real.pi + κ⁻¹ • X Real.pi 1) = 0
    have hm_eq : midpointCurve c Real.pi = c Real.pi + (2 * κ)⁻¹ • X Real.pi 1 :=
      midpointCurve_modifiedFrenetCurve hκ hv.contDiff_one hv.pos t₀ c₀ hX₀ Real.pi
    rw [hm_eq]
    have hsub : c Real.pi - (c Real.pi + (2 * κ)⁻¹ • X Real.pi 1) = -((2 * κ)⁻¹ • X Real.pi 1) := by
      abel
    rw [hsub, map_neg, map_smul, hRN0, smul_neg, neg_neg, add_assoc, ← add_smul]
    have htwo : (2 * κ)⁻¹ + (2 * κ)⁻¹ = κ⁻¹ := by
      field_simp [hκ.ne']
      ring
    rw [htwo, sub_self]
  rw [curveEvolute_modifiedFrenetCurve hκ hv.contDiff_one hv.pos t₀ c₀ hX₀ (Real.pi - w)]
  exact sub_eq_zero.mp ((eq_of_hasDerivAt_zero_sc hdiff w 0).trans h0)

/-- **Linear dihedral factorization**: the linear rotation `halfPeriodRot` equals the composition
$R_\pi \circ R_0$ of $180^\circ$ rotations around $N(\pi / 2)$ and `quarterAxis`. -/
theorem rotPiAround_quarterAxis_comp_zero_eq_halfPeriodRot {κ : ℝ} (hκ : 0 < κ) {v : ℝ → ℝ}
    (hv : IsAutoevoluteVelocity v) (t₀ : ℝ) (c₀ : ℝ³) {X₀ : Fin 3 → ℝ³}
    (hX₀ : IsRightHandedFrame3 (X₀ 0) (X₀ 1) (X₀ 2)) (z : ℝ³) :
    let c := modifiedFrenetCurve κ v t₀ c₀ X₀
    rotPiAround (quarterAxis κ v t₀ X₀)
        (rotPiAround (principalNormal c (symmetryParam 0)) z) =
      halfPeriodRot κ hv.continuous hv.ne_zero t₀ t₀ hX₀ z := by
  intro c
  let X := modifiedFrenetFrame κ v t₀ X₀
  let ρ := halfPeriodRot κ hv.continuous hv.ne_zero t₀ t₀ hX₀
  let R₀ := rotPiAround (X (Real.pi / 2) 1)
  let Rπ := rotPiAround (quarterAxis κ v t₀ X₀)
  rw [symmetryParam_zero, principalNormal_modifiedFrenetCurve hκ hv.contDiff_one hv.pos t₀ c₀ hX₀
    (Real.pi / 2)]
  change Rπ (R₀ z) = ρ z
  have hf := isRightHandedFrame3_modifiedFrenetFrame κ hv.continuous hv.ne_zero t₀ hX₀ (Real.pi / 2)
  have hS0 := rotPiAround_modifiedFrenetFrame_at_symmetry κ hv.continuous hv.ne_zero
    hv.even_pi_div_two t₀ hX₀ 0
  have hQ := rotPiAround_quarterAxis_modifiedFrenetFrame κ hv t₀ hX₀ (-Real.pi / 2)
  have hρ := halfPeriodRot_modifiedFrenetFrame κ hv.continuous hv.ne_zero hv.add_pi t₀ t₀ hX₀
    (Real.pi / 2)
  dsimp only [X, R₀, Rπ, ρ] at hS0 hQ hρ
  rw [add_zero, sub_zero] at hS0
  have hp1 : Real.pi + -Real.pi / 2 = Real.pi / 2 := by ring
  have hp2 : Real.pi - -Real.pi / 2 = Real.pi / 2 + Real.pi := by ring
  rw [hp1, hp2] at hQ
  have hb0 : Rπ (R₀ (X (Real.pi / 2) 0)) = ρ (X (Real.pi / 2) 0) := by
    rw [hS0.1, map_neg, hQ.1, neg_neg, hρ.1]
  have hb1 : Rπ (R₀ (X (Real.pi / 2) 1)) = ρ (X (Real.pi / 2) 1) := by
    rw [hS0.2.1, hQ.2.1, hρ.2.1]
  have hb2 : Rπ (R₀ (X (Real.pi / 2) 2)) = ρ (X (Real.pi / 2) 2) := by
    rw [hS0.2.2, map_neg, hQ.2.2, neg_neg, hρ.2.2]
  have h1 : Rπ (R₀ z) = ⟪X (Real.pi / 2) 0, z⟫ • Rπ (R₀ (X (Real.pi / 2) 0)) +
      ⟪X (Real.pi / 2) 1, z⟫ • Rπ (R₀ (X (Real.pi / 2) 1)) +
      ⟪X (Real.pi / 2) 2, z⟫ • Rπ (R₀ (X (Real.pi / 2) 2)) := by
    have hz := hf.eq_inner_smul_add z
    change z = ⟪X (Real.pi / 2) 0, z⟫ • X (Real.pi / 2) 0 +
      ⟪X (Real.pi / 2) 1, z⟫ • X (Real.pi / 2) 1 +
      ⟪X (Real.pi / 2) 2, z⟫ • X (Real.pi / 2) 2 at hz
    conv_lhs => rw [hz]
    simp only [map_add, map_smul]
  have h2 : ρ z = ⟪X (Real.pi / 2) 0, z⟫ • ρ (X (Real.pi / 2) 0) +
      ⟪X (Real.pi / 2) 1, z⟫ • ρ (X (Real.pi / 2) 1) +
      ⟪X (Real.pi / 2) 2, z⟫ • ρ (X (Real.pi / 2) 2) := by
    have hz := hf.eq_inner_smul_add z
    change z = ⟪X (Real.pi / 2) 0, z⟫ • X (Real.pi / 2) 0 +
      ⟪X (Real.pi / 2) 1, z⟫ • X (Real.pi / 2) 1 +
      ⟪X (Real.pi / 2) 2, z⟫ • X (Real.pi / 2) 2 at hz
    conv_lhs => rw [hz]
    simp only [map_add, map_smul]
  rw [h1, h2, hb0, hb1, hb2]

/-- **Global factorization $W_\pi \circ S_0 = g$ on all of $\mathbb{R}^3$**: composing the
$180^\circ$ symmetry-normal rotation $S_0$ at $t_0^* = \pi / 2$ with `quarterSymmetryRot` at
$t = \pi$ yields `halfPeriodMap` everywhere on $\mathbb{R}^3$. -/
theorem quarterSymmetryRot_comp_symmetryNormalRot_zero {κ : ℝ} (hκ : 0 < κ) {v : ℝ → ℝ}
    (hv : IsAutoevoluteVelocity v) (t₀ : ℝ) (c₀ : ℝ³) {X₀ : Fin 3 → ℝ³}
    (hX₀ : IsRightHandedFrame3 (X₀ 0) (X₀ 1) (X₀ 2)) (x : ℝ³) :
    let c := modifiedFrenetCurve κ v t₀ c₀ X₀
    quarterSymmetryRot κ v t₀ c₀ X₀
        (symmetryNormalRot (c (symmetryParam 0)) (principalNormal c (symmetryParam 0)) x) =
      halfPeriodMap κ hv.continuous hv.ne_zero t₀ c₀ hX₀ x := by
  intro c
  let p₀ := c (symmetryParam 0)
  have hbase : quarterSymmetryRot κ v t₀ c₀ X₀ p₀ =
      halfPeriodMap κ hv.continuous hv.ne_zero t₀ c₀ hX₀ p₀ := by
    dsimp [p₀]
    rw [symmetryParam_zero, halfPeriodMap_modifiedFrenetCurve hκ hv.contDiff_one hv.pos hv.add_pi
      t₀ c₀ hX₀ (Real.pi / 2)]
    have hq := quarterSymmetryRot_modifiedFrenetCurve hκ hv t₀ c₀ hX₀ (-Real.pi / 2)
    dsimp only at hq
    have hp1 : Real.pi + -Real.pi / 2 = Real.pi / 2 := by ring
    have hp2 : Real.pi - -Real.pi / 2 = Real.pi / 2 + Real.pi := by ring
    rw [hp1, hp2] at hq
    exact hq
  have hlin := rotPiAround_quarterAxis_comp_zero_eq_halfPeriodRot hκ hv t₀ c₀ hX₀ (x - p₀)
  dsimp only at hlin
  have hW_add : ∀ y z : ℝ³, quarterSymmetryRot κ v t₀ c₀ X₀ (y + z) =
      quarterSymmetryRot κ v t₀ c₀ X₀ y + rotPiAround (quarterAxis κ v t₀ X₀) z := fun y z ↦ by
    simp only [quarterSymmetryRot_def, symmetryNormalRot_def]
    have hs : y + z - midpointCurve c Real.pi = (y - midpointCurve c Real.pi) + z := by abel
    rw [hs, map_add]
    abel
  calc
    quarterSymmetryRot κ v t₀ c₀ X₀ (symmetryNormalRot p₀ (principalNormal c (symmetryParam 0)) x)
      = quarterSymmetryRot κ v t₀ c₀ X₀
          (p₀ + rotPiAround (principalNormal c (symmetryParam 0)) (x - p₀)) := by
          rw [symmetryNormalRot_def]
    _ = quarterSymmetryRot κ v t₀ c₀ X₀ p₀ +
          rotPiAround (quarterAxis κ v t₀ X₀)
            (rotPiAround (principalNormal c (symmetryParam 0)) (x - p₀)) := hW_add _ _
    _ = halfPeriodMap κ hv.continuous hv.ne_zero t₀ c₀ hX₀ p₀ +
          halfPeriodRot κ hv.continuous hv.ne_zero t₀ t₀ hX₀ (x - p₀) := by rw [hbase, hlin]
    _ = halfPeriodMap κ hv.continuous hv.ne_zero t₀ c₀ hX₀ (p₀ + (x - p₀)) :=
          (halfPeriodMap_add_vec _ _ _ _ _ _ _ _).symm
    _ = halfPeriodMap κ hv.continuous hv.ne_zero t₀ c₀ hX₀ x := by rw [add_sub_cancel]

private lemma linearIsometryEquiv_conj_rotPiAround (ρ : ℝ³ ≃ₗᵢ[ℝ] ℝ³) {u : ℝ³} (hu : ‖u‖ = 1)
    (z : ℝ³) :
    ρ (rotPiAround u z) = rotPiAround (ρ u) (ρ z) := by
  have hρu : ‖ρ u‖ = 1 := by rw [ρ.norm_map, hu]
  rw [rotPiAround_apply hu, rotPiAround_apply hρu, map_sub, map_smul, ρ.inner_map_map]

/-- Negating the axis leaves `rotPiAround` unchanged. -/
theorem rotPiAround_neg (u : ℝ³) : rotPiAround (-u) = rotPiAround u := by
  ext x i
  rw [rotPiAround_def, rotPiAround_def]
  simp only [Submodule.reflection_apply, Submodule.starProjection_singleton, inner_neg_left,
    neg_div, neg_smul, smul_neg, neg_neg, norm_neg]

/-- Equivariance $g(S_n(x)) = S_{n + 1}(g(x))$ between `halfPeriodMap` and consecutive
$180^\circ$ symmetry-normal rotations. -/
theorem halfPeriodMap_symmetryNormalRot_eq {κ : ℝ} (hκ : 0 < κ) {v : ℝ → ℝ}
    (hv : IsAutoevoluteVelocity v) (t₀ : ℝ) (c₀ : ℝ³) {X₀ : Fin 3 → ℝ³}
    (hX₀ : IsRightHandedFrame3 (X₀ 0) (X₀ 1) (X₀ 2)) (n : ℤ) (x : ℝ³) :
    let c := modifiedFrenetCurve κ v t₀ c₀ X₀
    let g := halfPeriodMap κ hv.continuous hv.ne_zero t₀ c₀ hX₀
    g (symmetryNormalRot (c (symmetryParam n)) (principalNormal c (symmetryParam n)) x) =
      symmetryNormalRot (c (symmetryParam (n + 1))) (principalNormal c (symmetryParam (n + 1)))
        (g x) := by
  intro c g
  let tn := symmetryParam n
  let tn1 := symmetryParam (n + 1)
  have hSm : ∀ m : ℤ, ∀ y : ℝ³,
      symmetryNormalRot (c (symmetryParam m)) (principalNormal c (symmetryParam m)) y =
        symmetryNormalRot (midpointCurve c (symmetryParam m))
          (principalNormal c (symmetryParam m)) y := fun m y ↦ by
    rw [midpointCurve_eq_add_smul_principalNormal
      (frenetCurvature_modifiedFrenetCurve hκ hv.contDiff_one hv.pos t₀ c₀ hX₀ (symmetryParam m)),
      symmetryNormalRot_shift_axis]
  rw [hSm n x, hSm (n + 1) (g x), symmetryNormalRot_def, symmetryNormalRot_def]
  have hgm : g (midpointCurve c tn) = midpointCurve c tn1 := by
    change g (midpointCurve c (symmetryParam n)) = midpointCurve c (symmetryParam (n + 1))
    rw [symmetryParam_succ]
    exact halfPeriodMap_midpointCurve_modifiedFrenetCurve hκ hv.contDiff_one hv.pos hv.add_pi
      t₀ c₀ hX₀ (symmetryParam n)
  have hN_norm : ‖principalNormal c tn‖ = 1 := by
    rw [principalNormal_modifiedFrenetCurve hκ hv.contDiff_one hv.pos t₀ c₀ hX₀ tn]
    exact (isRightHandedFrame3_modifiedFrenetFrame κ hv.continuous hv.ne_zero t₀ hX₀ tn).norm_n
  have hρN : halfPeriodRot κ hv.continuous hv.ne_zero t₀ t₀ hX₀ (principalNormal c tn) =
      -principalNormal c tn1 := by
    change halfPeriodRot κ hv.continuous hv.ne_zero t₀ t₀ hX₀
        (principalNormal c (symmetryParam n)) =
      -principalNormal c (symmetryParam (n + 1))
    rw [symmetryParam_succ,
      principalNormal_modifiedFrenetCurve hκ hv.contDiff_one hv.pos t₀ c₀ hX₀ (symmetryParam n),
      principalNormal_modifiedFrenetCurve hκ hv.contDiff_one hv.pos t₀ c₀ hX₀
        (symmetryParam n + Real.pi)]
    exact (halfPeriodRot_modifiedFrenetFrame κ hv.continuous hv.ne_zero hv.add_pi t₀ t₀ hX₀
      (symmetryParam n)).2.1
  have hsub : halfPeriodRot κ hv.continuous hv.ne_zero t₀ t₀ hX₀ (x - midpointCurve c tn) =
      g x - midpointCurve c tn1 := by
    rw [← hgm]
    dsimp [g]
    rw [halfPeriodMap_def, halfPeriodMap_def, map_sub]
    abel
  change halfPeriodMap κ hv.continuous hv.ne_zero t₀ c₀ hX₀
      (midpointCurve c tn + rotPiAround (principalNormal c tn) (x - midpointCurve c tn)) =
    midpointCurve c tn1 + rotPiAround (principalNormal c tn1) (g x - midpointCurve c tn1)
  rw [halfPeriodMap_add_vec]
  change g (midpointCurve c tn) +
      halfPeriodRot κ hv.continuous hv.ne_zero t₀ t₀ hX₀
        (rotPiAround (principalNormal c tn) (x - midpointCurve c tn)) =
    midpointCurve c tn1 + rotPiAround (principalNormal c tn1) (g x - midpointCurve c tn1)
  rw [hgm, linearIsometryEquiv_conj_rotPiAround _ hN_norm, hρN, rotPiAround_neg, hsub]

/-- Companion global factorization $S_1 \circ W_\pi = g$ on all of $\mathbb{R}^3$. -/
theorem symmetryNormalRot_one_comp_quarterSymmetryRot {κ : ℝ} (hκ : 0 < κ) {v : ℝ → ℝ}
    (hv : IsAutoevoluteVelocity v) (t₀ : ℝ) (c₀ : ℝ³) {X₀ : Fin 3 → ℝ³}
    (hX₀ : IsRightHandedFrame3 (X₀ 0) (X₀ 1) (X₀ 2)) (x : ℝ³) :
    let c := modifiedFrenetCurve κ v t₀ c₀ X₀
    symmetryNormalRot (c (symmetryParam 1)) (principalNormal c (symmetryParam 1))
        (quarterSymmetryRot κ v t₀ c₀ X₀ x) =
      halfPeriodMap κ hv.continuous hv.ne_zero t₀ c₀ hX₀ x := by
  intro c
  let S₀ := symmetryNormalRot (c (symmetryParam 0)) (principalNormal c (symmetryParam 0))
  let S₁ := symmetryNormalRot (c (symmetryParam 1)) (principalNormal c (symmetryParam 1))
  let g := halfPeriodMap κ hv.continuous hv.ne_zero t₀ c₀ hX₀
  have hfact := quarterSymmetryRot_comp_symmetryNormalRot_zero hκ hv t₀ c₀ hX₀ (S₀ x)
  have hequiv := halfPeriodMap_symmetryNormalRot_eq hκ hv t₀ c₀ hX₀ 0 (S₀ x)
  dsimp only [S₀, g] at hfact hequiv
  rw [symmetryNormalRot_involutive] at hfact hequiv
  change S₁ (quarterSymmetryRot κ v t₀ c₀ X₀ x) = g x
  have hS1 : (0 : ℤ) + 1 = 1 := rfl
  rw [hS1] at hequiv
  change g x = S₁ (g (S₀ x)) at hequiv
  change quarterSymmetryRot κ v t₀ c₀ X₀ x = g (S₀ x) at hfact
  rw [← hfact] at hequiv
  exact hequiv.symm

/-- **Global full-period factorization $S_1 \circ S_0 = g^2$ on all of $\mathbb{R}^3$**: composing
the $180^\circ$ rotations around the neighbouring symmetry normals $L_0$ and $L_1$ equals the
square of `halfPeriodMap` everywhere on $\mathbb{R}^3$. -/
theorem symmetryNormalRot_one_comp_zero_eq_iterate_two {κ : ℝ} (hκ : 0 < κ) {v : ℝ → ℝ}
    (hv : IsAutoevoluteVelocity v) (t₀ : ℝ) (c₀ : ℝ³) {X₀ : Fin 3 → ℝ³}
    (hX₀ : IsRightHandedFrame3 (X₀ 0) (X₀ 1) (X₀ 2)) (x : ℝ³) :
    let c := modifiedFrenetCurve κ v t₀ c₀ X₀
    symmetryNormalRot (c (symmetryParam 1)) (principalNormal c (symmetryParam 1))
        (symmetryNormalRot (c (symmetryParam 0)) (principalNormal c (symmetryParam 0)) x) =
      (halfPeriodMap κ hv.continuous hv.ne_zero t₀ c₀ hX₀)^[2] x := by
  intro c
  let S₀ := symmetryNormalRot (c (symmetryParam 0)) (principalNormal c (symmetryParam 0))
  let S₁ := symmetryNormalRot (c (symmetryParam 1)) (principalNormal c (symmetryParam 1))
  let Wπ := quarterSymmetryRot κ v t₀ c₀ X₀
  let g := halfPeriodMap κ hv.continuous hv.ne_zero t₀ c₀ hX₀
  have h1 : Wπ (S₀ x) = g x := quarterSymmetryRot_comp_symmetryNormalRot_zero hκ hv t₀ c₀ hX₀ x
  have h2 : S₁ (Wπ (Wπ (S₀ x))) = g (Wπ (S₀ x)) :=
    symmetryNormalRot_one_comp_quarterSymmetryRot hκ hv t₀ c₀ hX₀ (Wπ (S₀ x))
  have hinv : Wπ (Wπ (S₀ x)) = S₀ x := quarterSymmetryRot_involutive _ _ _ _ _ _
  rw [hinv, h1] at h2
  change symmetryNormalRot (c (symmetryParam 1)) (principalNormal c (symmetryParam 1))
      (symmetryNormalRot (c (symmetryParam 0)) (principalNormal c (symmetryParam 0)) x) =
    g (g x)
  exact h2

end Papers.arxiv_2102_00832
