module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Danylo Malyuta, Yue Yu, Purnanand Elango, and Behçet Açıkmeşe, "Advances in Trajectory Optimization
for Space Vehicle Control", arXiv:2108.02335v2, https://arxiv.org/abs/2108.02335v2.
Original paper copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Algebra.Quaternion.AttitudeRotation
public import PaperLib.Optimization.BigM.IntervalIndicator
public import PaperLib.Optimization.Control.ClohessyWiltshire
public import PaperLib.Optimization.Control.LosslessConvexification

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Powered Descent Guidance, Rendezvous, and Small Body Landing (`arXiv:2108.02335`)

Formalization of Sections 3.1–3.3 of Malyuta, Yu, Elango, and Açıkmeşe, *Advances in Trajectory
Optimization for Space Vehicle Control* (`arXiv:2108.02335v2`): powered descent guidance (`3.1`),
rendezvous and proximity operations (`3.2`), and small body landing (`3.3`).

All declarations are placed inside `namespace Papers.arxiv_2108_02335`.

## Main declarations (`arXiv:2108.02335v2`, Sec. 3.1–3.3)

- **Sec. 3.1.1 (D'Souza E-Guidance and Apollo guidance)**: `Dynamics.zem`, `Dynamics.zev`,
  `Dynamics.eGuidanceAccel`, `Dynamics.eGuidanceOptAccel`, `Dynamics.eGuidanceOptVel`,
  `Dynamics.eGuidanceOptPos`, `Dynamics.eGuidanceOptPos_properties`,
  `Dynamics.eGuidance_orthogonality`, `Dynamics.dsouza_eGuidance_global_optimal`,
  `Dynamics.apgAccel`, `Dynamics.apgSlope`, `Dynamics.apgQuad`, `Dynamics.apgOptAccel`,
  `Dynamics.apgVel`, `Dynamics.apgPos`, `Dynamics.apgPos_properties`.
- **Sec. 3.1.2 (2007 powered descent log-mass convexification and glideslope SOC)**:
  `Dynamics.IsPdg2007Feasible`, `Dynamics.IsPdg2007ConvexFeasible`,
  `Dynamics.pdg2007_logMass_forward`, `Dynamics.pdg2007_logMass_backward`,
  `Dynamics.pdg2007_fuel_iff_neg_logMass`, `Dynamics.glideslope_iff_mem_secondOrderCone`,
  `Dynamics.glideslope_pi_div_four_iff_mem_secondOrderCone`, `Dynamics.pdg2007_vertical_witness`,
  `Dynamics.feedback_feedforward_perturbation_hasDerivAt`.
- **Sec. 3.2 (Rendezvous, Clohessy–Wiltshire ZOH, ellipsoidal keep-out, and MIB impulses)**:
  `Dynamics.IsRendezvousFeasible`, `Dynamics.isRendezvousFeasible_terminal_vel_eq`,
  `Dynamics.rendezvous_unrepaired_terminal_conflict`, `Dynamics.rendezvous_hover_witness`,
  `Dynamics.cw_rendezvous_zoh_dynamics`, `Dynamics.cw_rendezvous_multistep_zoh`,
  `Dynamics.halfspace_collision_avoidance`, `Dynamics.ellipsoidKeepOut`,
  `Dynamics.cauchy_schwarz_posSemidef`, `Dynamics.ellipsoid_supporting_halfspace_sound`,
  `Dynamics.ellipsoid_external_halfspace_sound`, `Dynamics.ellipsoid_keepOut_fin3_witness`,
  `Dynamics.isImpulseAdmissible`, `Dynamics.isImpulseMilp`, `Dynamics.isImpulseNlp`,
  `Dynamics.isImpulseAdmissible_iff_exists_milp`, `Dynamics.isImpulseAdmissible_iff_nlp`,
  `Dynamics.not_convex_isImpulseAdmissible`, `Dynamics.impulse_mib_witnesses`.
- **Sec. 3.3 (Small-body landing in the rotating frame)**: `Dynamics.IsSmallBodyFeasible`,
  `Dynamics.hasDerivAt_rotating_pos`, `Dynamics.hasDerivAt_rotating_vel`,
  `Dynamics.inertial_newtonian_iff_rotating_frame`, `Dynamics.axisAngleRotationCurve`,
  `Dynamics.axisAngleRotationCurve_mem_specialOrthogonalGroup`,
  `Dynamics.hasDerivAt_axisAngleRotationCurve`, `Dynamics.rotatingFrame_coriolis_witness`,
  `Dynamics.smallBody_landing_witness`.

## Formalization notes

In Section 3.2 (rendezvous terminal constraint), the source writes `ṙ(t_f) = r̂(t_f)` instead of
`ṙ(t_f) = r̂̇(t_f)`; `Dynamics.IsRendezvousFeasible` uses the amended terminal velocity condition
`HasDerivAt r (rHat' tf) tf` (see `Papers.arxiv_2108_02335.Errata` and `README.md`).
-/

public section

open MeasureTheory Set
open scoped Matrix

namespace Papers.arxiv_2108_02335

namespace Dynamics
open _root_.Dynamics

section Helpers

private lemma hasDerivAt_withLp_toLp {f : ℝ → Fin 3 → ℝ} {f' : Fin 3 → ℝ} {t : ℝ}
    (hf : HasDerivAt f f' t) : HasDerivAt (fun s ↦ WithLp.toLp 2 (f s)) (WithLp.toLp 2 f') t :=
  ((WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toLinearMap.toContinuousLinearMap
    ).hasFDerivAt.comp_hasDerivAt t hf

private lemma continuous_withLp_toLp {f : ℝ → Fin 3 → ℝ} (hf : Continuous f) :
    Continuous (fun s ↦ WithLp.toLp 2 (f s)) :=
  (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.continuous.comp hf

private lemma continuousOn_fin3_dotProduct {f g : ℝ → Fin 3 → ℝ} {s : Set ℝ}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) : ContinuousOn (fun t ↦ f t ⬝ᵥ g t) s := by
  have hc : ∀ i : Fin 3, ContinuousOn (fun t ↦ f t i * g t i) s := fun i ↦
    ((continuous_apply i).comp_continuousOn hf).mul ((continuous_apply i).comp_continuousOn hg)
  change ContinuousOn (fun t ↦ ∑ i : Fin 3, f t i * g t i) s; simp_rw [Fin.sum_univ_three]
  exact ((hc 0).add (hc 1)).add (hc 2)

private lemma fin3_dotProduct_hasDerivAt {f g : ℝ → Fin 3 → ℝ} {f' g' : Fin 3 → ℝ} {t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ f s ⬝ᵥ g s) (f' ⬝ᵥ g t + f t ⬝ᵥ g') t := by
  refine (HasDerivAt.fun_sum fun i _ ↦ (hasDerivAt_pi.mp hf i).mul
    (hasDerivAt_pi.mp hg i)).congr_deriv ?_
  simp only [dotProduct, Finset.sum_add_distrib]

private lemma fin3_smul_hasDerivAt {f : ℝ → ℝ} {f' : ℝ} {g : ℝ → Fin 3 → ℝ} {g' : Fin 3 → ℝ}
    {t : ℝ} (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ f s • g s) (f' • g t + f t • g') t := by
  rw [hasDerivAt_pi]; intro i; exact (hf.mul (hasDerivAt_pi.mp hg i)).congr_deriv (by simp)

private lemma norm_toLp_fin3_unit_axis_mul (c : ℝ) (x : Fin 3 → ℝ)
    (hx : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1) : ‖WithLp.toLp 2 (c • x)‖ = |c| := by
  have hx1 : ‖WithLp.toLp 2 x‖ = 1 := by
    rw [PiLp.norm_eq_of_L2]; simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    rw [hx, Real.sqrt_one]
  change ‖c • WithLp.toLp 2 x‖ = |c|; rw [norm_smul, Real.norm_eq_abs, hx1, mul_one]

private lemma hasDerivAt_poly4 (c0 c1 c2 c3 c4 : Fin 3 → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ c0 + s • c1 + ((1 / 2 : ℝ) * s ^ 2) • c2 +
        ((1 / 6 : ℝ) * s ^ 3) • c3 + ((1 / 12 : ℝ) * s ^ 4) • c4)
      (c1 + t • c2 + ((1 / 2 : ℝ) * t ^ 2) • c3 + ((1 / 3 : ℝ) * t ^ 3) • c4) t := by
  rw [hasDerivAt_pi]; intro i
  have hd := ((((hasDerivAt_const t (c0 i)).add ((hasDerivAt_id t).mul_const (c1 i))).add
    (((hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ)).mul_const (c2 i))).add
    (((hasDerivAt_pow 3 t).const_mul (1 / 6 : ℝ)).mul_const (c3 i))).add
    (((hasDerivAt_pow 4 t).const_mul (1 / 12 : ℝ)).mul_const (c4 i))
  exact hd.congr_deriv (by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring)

private lemma hasDerivAt_exp_neg_mul (c t : ℝ) :
    HasDerivAt (fun s ↦ Real.exp (-(c * s))) (-c * Real.exp (-(c * t))) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ -(c * s)) (-c) t :=
    ((hasDerivAt_id t).const_mul c).neg.congr_deriv (by simp)
  simpa [Function.comp_def, mul_comm] using (Real.hasDerivAt_exp (-(c * t))).comp t hlin

private lemma hasDerivAt_one_sub_div_sq {a : ℝ} (ha : a ≠ 0) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (1 - s / a) ^ 2) (-(2 / a) * (1 - t / a)) t := by
  have hsub : HasDerivAt (fun s : ℝ ↦ 1 - s / a) (-(1 / a)) t :=
    ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).div_const a)).congr_deriv (by ring)
  exact ((hsub.fun_mul hsub).congr_of_eventuallyEq (Filter.Eventually.of_forall
    fun s ↦ sq (1 - s / a))).congr_deriv (by field_simp [ha]; ring)

private lemma quarter_le_exp_neg_one : (1 / 4 : ℝ) ≤ Real.exp (-1) := by
  have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2 : ℝ) := by linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
  have hsq : (1 / 4 : ℝ) ≤ Real.exp (-1 / 2 : ℝ) * Real.exp (-1 / 2 : ℝ) := by nlinarith
  simpa [← Real.exp_add, show (-1 / 2 : ℝ) + (-1 / 2) = -1 by norm_num] using hsq

end Helpers

/-! ### Section 3.1: Powered Descent Guidance -/

section PoweredDescentGuidance

/-- Zero-effort-miss (`ZEM`) vector for constant gravity `g` and time-to-go `tgo`. -/
noncomputable def zem (r v g rf : Fin 3 → ℝ) (tgo : ℝ) : Fin 3 → ℝ :=
  rf - (r + tgo • v + ((1 / 2 : ℝ) * tgo ^ 2) • g)
lemma zem_def : zem = fun r v g rf tgo ↦ rf - (r + tgo • v + ((1 / 2 : ℝ) * tgo ^ 2) • g) := by rfl
@[simp, grind =] lemma zem_apply (r v g rf : Fin 3 → ℝ) (tgo : ℝ) :
    zem r v g rf tgo = rf - (r + tgo • v + ((1 / 2 : ℝ) * tgo ^ 2) • g) := by rfl

/-- Zero-effort-velocity (`ZEV`) vector for constant gravity `g` and time-to-go `tgo`. -/
noncomputable def zev (v g vf : Fin 3 → ℝ) (tgo : ℝ) : Fin 3 → ℝ := vf - (v + tgo • g)
lemma zev_def : zev = fun v g vf tgo ↦ vf - (v + tgo • g) := by rfl
@[simp, grind =] lemma zev_apply (v g vf : Fin 3 → ℝ) (tgo : ℝ) :
    zev v g vf tgo = vf - (v + tgo • g) := by rfl

/-- E-Guidance (`eq:e_guidance`) closed-form feedback acceleration law. -/
noncomputable def eGuidanceAccel (r v g rf vf : Fin 3 → ℝ) (tgo : ℝ) : Fin 3 → ℝ :=
  (6 * tgo⁻¹ ^ 2) • zem r v g rf tgo - (2 * tgo⁻¹) • zev v g vf tgo
lemma eGuidanceAccel_def : eGuidanceAccel =
    fun r v g rf vf tgo ↦ (6 * tgo⁻¹ ^ 2) • zem r v g rf tgo - (2 * tgo⁻¹) • zev v g vf tgo := by
  rfl
@[simp, grind =] lemma eGuidanceAccel_apply (r v g rf vf : Fin 3 → ℝ) (tgo : ℝ) :
    eGuidanceAccel r v g rf vf tgo =
      (6 * tgo⁻¹ ^ 2) • zem r v g rf tgo - (2 * tgo⁻¹) • zev v g vf tgo := by rfl

/-- Optimal open-loop affine acceleration control for `problem:dsouza` on `[0, tf]`. -/
noncomputable def eGuidanceOptAccel (g r0 v0 rf vf : Fin 3 → ℝ) (tf t : ℝ) : Fin 3 → ℝ :=
  eGuidanceAccel r0 v0 g rf vf tf +
    t • ((6 * tf⁻¹ ^ 2) • zev v0 g vf tf - (12 * tf⁻¹ ^ 3) • zem r0 v0 g rf tf)
lemma eGuidanceOptAccel_def : eGuidanceOptAccel = fun g r0 v0 rf vf tf t ↦
    eGuidanceAccel r0 v0 g rf vf tf +
      t • ((6 * tf⁻¹ ^ 2) • zev v0 g vf tf - (12 * tf⁻¹ ^ 3) • zem r0 v0 g rf tf) := by rfl
@[simp, grind =] lemma eGuidanceOptAccel_apply (g r0 v0 rf vf : Fin 3 → ℝ) (tf t : ℝ) :
    eGuidanceOptAccel g r0 v0 rf vf tf t = eGuidanceAccel r0 v0 g rf vf tf +
      t • ((6 * tf⁻¹ ^ 2) • zev v0 g vf tf - (12 * tf⁻¹ ^ 3) • zem r0 v0 g rf tf) := by rfl

/-- Optimal quadratic velocity trajectory associated with `Dynamics.eGuidanceOptAccel`. -/
noncomputable def eGuidanceOptVel (g r0 v0 rf vf : Fin 3 → ℝ) (tf t : ℝ) : Fin 3 → ℝ :=
  v0 + t • (g + eGuidanceAccel r0 v0 g rf vf tf) + ((1 / 2 : ℝ) * t ^ 2) •
    ((6 * tf⁻¹ ^ 2) • zev v0 g vf tf - (12 * tf⁻¹ ^ 3) • zem r0 v0 g rf tf)
lemma eGuidanceOptVel_def : eGuidanceOptVel = fun g r0 v0 rf vf tf t ↦
    v0 + t • (g + eGuidanceAccel r0 v0 g rf vf tf) + ((1 / 2 : ℝ) * t ^ 2) •
      ((6 * tf⁻¹ ^ 2) • zev v0 g vf tf - (12 * tf⁻¹ ^ 3) • zem r0 v0 g rf tf) := by rfl
@[simp, grind =] lemma eGuidanceOptVel_apply (g r0 v0 rf vf : Fin 3 → ℝ) (tf t : ℝ) :
    eGuidanceOptVel g r0 v0 rf vf tf t = v0 + t • (g + eGuidanceAccel r0 v0 g rf vf tf) +
      ((1 / 2 : ℝ) * t ^ 2) •
        ((6 * tf⁻¹ ^ 2) • zev v0 g vf tf - (12 * tf⁻¹ ^ 3) • zem r0 v0 g rf tf) := by rfl

/-- Optimal cubic Hermite position trajectory for `problem:dsouza` on `[0, tf]`. -/
noncomputable def eGuidanceOptPos (g r0 v0 rf vf : Fin 3 → ℝ) (tf t : ℝ) : Fin 3 → ℝ :=
  r0 + t • v0 + ((1 / 2 : ℝ) * t ^ 2) • (g + eGuidanceAccel r0 v0 g rf vf tf) +
    ((1 / 6 : ℝ) * t ^ 3) •
      ((6 * tf⁻¹ ^ 2) • zev v0 g vf tf - (12 * tf⁻¹ ^ 3) • zem r0 v0 g rf tf)
lemma eGuidanceOptPos_def : eGuidanceOptPos = fun g r0 v0 rf vf tf t ↦
    r0 + t • v0 + ((1 / 2 : ℝ) * t ^ 2) • (g + eGuidanceAccel r0 v0 g rf vf tf) +
      ((1 / 6 : ℝ) * t ^ 3) •
        ((6 * tf⁻¹ ^ 2) • zev v0 g vf tf - (12 * tf⁻¹ ^ 3) • zem r0 v0 g rf tf) := by rfl
@[simp, grind =] lemma eGuidanceOptPos_apply (g r0 v0 rf vf : Fin 3 → ℝ) (tf t : ℝ) :
    eGuidanceOptPos g r0 v0 rf vf tf t =
      r0 + t • v0 + ((1 / 2 : ℝ) * t ^ 2) • (g + eGuidanceAccel r0 v0 g rf vf tf) +
        ((1 / 6 : ℝ) * t ^ 3) •
          ((6 * tf⁻¹ ^ 2) • zev v0 g vf tf - (12 * tf⁻¹ ^ 3) • zem r0 v0 g rf tf) := by rfl

/-- Regularity, ODE satisfaction, boundary interpolation, and E-Guidance law (`eq:e_guidance`)
for `Dynamics.eGuidanceOptPos` on `[0, tf]`. -/
theorem eGuidanceOptPos_properties {g r0 v0 rf vf : Fin 3 → ℝ} {tf : ℝ} (htf : 0 < tf) :
    ContDiff ℝ 2 (eGuidanceOptPos g r0 v0 rf vf tf) ∧
      (∀ t : ℝ, HasDerivAt (eGuidanceOptPos g r0 v0 rf vf tf)
        (eGuidanceOptVel g r0 v0 rf vf tf t) t) ∧
      (∀ t : ℝ, HasDerivAt (eGuidanceOptVel g r0 v0 rf vf tf)
        (g + eGuidanceOptAccel g r0 v0 rf vf tf t) t) ∧
      eGuidanceOptPos g r0 v0 rf vf tf 0 = r0 ∧ eGuidanceOptVel g r0 v0 rf vf tf 0 = v0 ∧
      eGuidanceOptPos g r0 v0 rf vf tf tf = rf ∧ eGuidanceOptVel g r0 v0 rf vf tf tf = vf ∧
      ∀ t ∈ Ico 0 tf, eGuidanceOptAccel g r0 v0 rf vf tf t =
        eGuidanceAccel (eGuidanceOptPos g r0 v0 rf vf tf t)
          (eGuidanceOptVel g r0 v0 rf vf tf t) g rf vf (tf - t) := by
  let α := eGuidanceAccel r0 v0 g rf vf tf
  let β := (6 * tf⁻¹ ^ 2) • zev v0 g vf tf - (12 * tf⁻¹ ^ 3) • zem r0 v0 g rf tf
  refine ⟨contDiff_pi.mpr fun i ↦ by
      simp only [eGuidanceOptPos_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      fun_prop,
    fun t ↦ ((hasDerivAt_poly4 r0 v0 (g + α) β 0 t).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ by
        simp [eGuidanceOptPos_apply, α, β])).congr_deriv
      (by simp [eGuidanceOptVel_apply, α, β]),
    fun t ↦ ((hasDerivAt_poly4 v0 (g + α) β 0 0 t).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ by
        simp [eGuidanceOptVel_apply, α, β])).congr_deriv
      (by ext i; simp [eGuidanceOptAccel_apply, α, β]; ring),
    by ext i; simp, by ext i; simp, ?_, ?_, ?_⟩
  · ext i; simp only [eGuidanceOptPos_apply, eGuidanceAccel_apply, zem_apply, zev_apply,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; field_simp [htf.ne']; ring
  · ext i; simp only [eGuidanceOptVel_apply, eGuidanceAccel_apply, zem_apply, zev_apply,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; field_simp [htf.ne']; ring
  · intro t ht; have htgo : tf - t ≠ 0 := sub_ne_zero.mpr (ne_of_gt ht.2)
    ext i; simp only [eGuidanceOptAccel_apply, eGuidanceAccel_apply, zem_apply, zev_apply,
      eGuidanceOptPos_apply, eGuidanceOptVel_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul]; field_simp [htf.ne', htgo]; ring

/-- Variational orthogonality for `problem:dsouza`: `a - a*` is `L²`-orthogonal to `a*`. -/
theorem eGuidance_orthogonality {g r0 v0 rf vf : Fin 3 → ℝ} {tf : ℝ} (htf : 0 < tf)
    {r v a : ℝ → Fin 3 → ℝ} (hr_cont : ContinuousOn r (Icc 0 tf))
    (hv_cont : ContinuousOn v (Icc 0 tf)) (ha_cont : ContinuousOn a (Icc 0 tf))
    (hode : ∀ t ∈ Ioo 0 tf, HasDerivAt r (v t) t ∧ HasDerivAt v (g + a t) t)
    (hr0 : r 0 = r0) (hv0 : v 0 = v0) (hrf : r tf = rf) (hvf : v tf = vf) :
    ∫ t in (0 : ℝ)..tf,
      (a t - eGuidanceOptAccel g r0 v0 rf vf tf t) ⬝ᵥ
        eGuidanceOptAccel g r0 v0 rf vf tf t = 0 := by
  let aStar := eGuidanceOptAccel g r0 v0 rf vf tf
  let vStar := eGuidanceOptVel g r0 v0 rf vf tf; let rStar := eGuidanceOptPos g r0 v0 rf vf tf
  let β := (6 * tf⁻¹ ^ 2) • zev v0 g vf tf - (12 * tf⁻¹ ^ 3) • zem r0 v0 g rf tf
  let δr := fun t ↦ r t - rStar t; let δv := fun t ↦ v t - vStar t
  let φ := fun t ↦ δv t ⬝ᵥ aStar t - δr t ⬝ᵥ β
  have hprop := eGuidanceOptPos_properties (g := g) (r0 := r0) (v0 := v0) (rf := rf) (vf := vf) htf
  have haStar_deriv : ∀ t : ℝ, HasDerivAt aStar β t := fun t ↦
    ((hasDerivAt_poly4 (eGuidanceAccel r0 v0 g rf vf tf) β 0 0 0 t).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ by simp [aStar, β])).congr_deriv (by simp)
  have haStar_cont : Continuous aStar :=
    continuous_iff_continuousAt.mpr fun t ↦ (haStar_deriv t).continuousAt
  have hφ_cont : ContinuousOn φ (uIcc 0 tf) := by
    rw [uIcc_of_le htf.le]
    exact (continuousOn_fin3_dotProduct (hv_cont.sub (continuous_iff_continuousAt.mpr fun t ↦
      (hprop.2.2.1 t).continuousAt).continuousOn) haStar_cont.continuousOn).sub
      (continuousOn_fin3_dotProduct (hr_cont.sub (continuous_iff_continuousAt.mpr fun t ↦
        (hprop.2.1 t).continuousAt).continuousOn) continuousOn_const)
  have hφ_deriv : ∀ t ∈ Ioo (min 0 tf) (max 0 tf) \ (∅ : Finset ℝ),
      HasDerivAt φ ((a t - aStar t) ⬝ᵥ aStar t) t := fun t ht ↦ by
    have ht' : t ∈ Ioo 0 tf := by simpa [min_eq_left htf.le, max_eq_right htf.le] using ht.1
    have hδv_d : HasDerivAt δv (a t - aStar t) t :=
      ((hode t ht').2.sub (hprop.2.2.1 t)).congr_deriv
        (by dsimp only [aStar]; ext i; simp only [Pi.sub_apply, Pi.add_apply]; ring)
    refine ((fin3_dotProduct_hasDerivAt hδv_d (haStar_deriv t)).sub
      (fin3_dotProduct_hasDerivAt ((hode t ht').1.sub (hprop.2.1 t))
        (hasDerivAt_const t β))).congr_deriv ?_
    simp only [dotProduct_zero, add_zero]; rw [dotProduct_comm (δv t) β]; ring
  have hint : IntervalIntegrable (fun t ↦ (a t - aStar t) ⬝ᵥ aStar t) volume 0 tf :=
    (continuousOn_fin3_dotProduct (ha_cont.sub haStar_cont.continuousOn)
      haStar_cont.continuousOn).intervalIntegrable_of_Icc htf.le
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_off_finset hφ_cont hφ_deriv hint
  have hδr0 : δr 0 = 0 := by simp only [δr, rStar, hr0, hprop.2.2.2.1, sub_self]
  have hδv0 : δv 0 = 0 := by simp only [δv, vStar, hv0, hprop.2.2.2.2.1, sub_self]
  have hδrtf : δr tf = 0 := by simp only [δr, rStar, hrf, hprop.2.2.2.2.2.1, sub_self]
  have hδvtf : δv tf = 0 := by simp only [δv, vStar, hvf, hprop.2.2.2.2.2.2.1, sub_self]
  rw [hftc, show φ tf = 0 by simp [φ, hδvtf, hδrtf], show φ 0 = 0 by simp [φ, hδv0, hδr0],
    sub_zero]

/-- **Global optimality of E-Guidance for `problem:dsouza`**: `Dynamics.eGuidanceOptAccel`
globally minimizes `∫ t in 0..tf, a t ⬝ᵥ a t` among all matching trajectories on `[0, tf]`. -/
theorem dsouza_eGuidance_global_optimal {g r0 v0 rf vf : Fin 3 → ℝ} {tf : ℝ} (htf : 0 < tf)
    {r v a : ℝ → Fin 3 → ℝ} (hr_cont : ContinuousOn r (Icc 0 tf))
    (hv_cont : ContinuousOn v (Icc 0 tf)) (ha_cont : ContinuousOn a (Icc 0 tf))
    (hode : ∀ t ∈ Ioo 0 tf, HasDerivAt r (v t) t ∧ HasDerivAt v (g + a t) t)
    (hr0 : r 0 = r0) (hv0 : v 0 = v0) (hrf : r tf = rf) (hvf : v tf = vf) :
    (∫ t in (0 : ℝ)..tf,
      eGuidanceOptAccel g r0 v0 rf vf tf t ⬝ᵥ eGuidanceOptAccel g r0 v0 rf vf tf t) ≤
      ∫ t in (0 : ℝ)..tf, a t ⬝ᵥ a t := by
  let aStar := eGuidanceOptAccel g r0 v0 rf vf tf; let δa := fun t ↦ a t - aStar t
  have haStar_cont : Continuous aStar := continuous_pi fun i ↦ by
    simp only [aStar, eGuidanceOptAccel_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; fun_prop
  have hint_a : IntervalIntegrable (fun t ↦ a t ⬝ᵥ a t) volume 0 tf :=
    (continuousOn_fin3_dotProduct ha_cont ha_cont).intervalIntegrable_of_Icc htf.le
  have hint_aStar : IntervalIntegrable (fun t ↦ aStar t ⬝ᵥ aStar t) volume 0 tf :=
    (continuousOn_fin3_dotProduct haStar_cont.continuousOn
      haStar_cont.continuousOn).intervalIntegrable_of_Icc htf.le
  have hint_orth : IntervalIntegrable (fun t ↦ δa t ⬝ᵥ aStar t) volume 0 tf :=
    (continuousOn_fin3_dotProduct (ha_cont.sub haStar_cont.continuousOn)
      haStar_cont.continuousOn).intervalIntegrable_of_Icc htf.le
  have hdiff : ∀ t : ℝ,
      a t ⬝ᵥ a t - aStar t ⬝ᵥ aStar t = 2 * (δa t ⬝ᵥ aStar t) + δa t ⬝ᵥ δa t := fun t ↦ by
    have ha_eq : a t = aStar t + δa t := by simp [δa]
    rw [ha_eq, add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm (aStar t) (δa t)]
    ring
  have hint_δa : IntervalIntegrable (fun t ↦ δa t ⬝ᵥ δa t) volume 0 tf :=
    ((hint_a.sub hint_aStar).sub (hint_orth.const_mul 2)).congr fun t _ ↦ by rw [hdiff t]; ring
  have hnonneg : 0 ≤ ∫ t in (0 : ℝ)..tf, δa t ⬝ᵥ δa t :=
    intervalIntegral.integral_nonneg (μ := volume) htf.le fun t _ ↦
      Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (δa t i)
  have horth := eGuidance_orthogonality htf hr_cont hv_cont ha_cont hode hr0 hv0 hrf hvf
  have hsplit : (∫ t in (0 : ℝ)..tf, a t ⬝ᵥ a t - aStar t ⬝ᵥ aStar t) =
      2 * (∫ t in (0 : ℝ)..tf, δa t ⬝ᵥ aStar t) + ∫ t in (0 : ℝ)..tf, δa t ⬝ᵥ δa t := by
    simp_rw [hdiff]
    rw [intervalIntegral.integral_add (hint_orth.const_mul 2) hint_δa,
      intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_sub hint_a hint_aStar] at hsplit
  change ∫ t in (0 : ℝ)..tf, δa t ⬝ᵥ aStar t = 0 at horth; linarith

/-- Closed-form Apollo Guidance (`eq:4`) acceleration feedback law. -/
noncomputable def apgAccel (r v g rf vf af : Fin 3 → ℝ) (tgo : ℝ) : Fin 3 → ℝ :=
  (12 * tgo⁻¹ ^ 2) • zem r v g rf tgo - (6 * tgo⁻¹) • zev v g vf tgo + af
lemma apgAccel_def : apgAccel = fun r v g rf vf af tgo ↦
    (12 * tgo⁻¹ ^ 2) • zem r v g rf tgo - (6 * tgo⁻¹) • zev v g vf tgo + af := by rfl
@[simp, grind =] lemma apgAccel_apply (r v g rf vf af : Fin 3 → ℝ) (tgo : ℝ) :
    apgAccel r v g rf vf af tgo =
      (12 * tgo⁻¹ ^ 2) • zem r v g rf tgo - (6 * tgo⁻¹) • zev v g vf tgo + af := by rfl

/-- Linear polynomial coefficient for the Apollo Guidance (`eq:4`) acceleration profile. -/
noncomputable def apgSlope (g r0 v0 rf vf af : Fin 3 → ℝ) (tf : ℝ) : Fin 3 → ℝ :=
  -(48 * tf⁻¹ ^ 3) • zem r0 v0 g rf tf + (30 * tf⁻¹ ^ 2) • zev v0 g vf tf - (6 * tf⁻¹) • af
lemma apgSlope_def : apgSlope = fun g r0 v0 rf vf af tf ↦ -(48 * tf⁻¹ ^ 3) •
    zem r0 v0 g rf tf + (30 * tf⁻¹ ^ 2) • zev v0 g vf tf - (6 * tf⁻¹) • af := by rfl
@[simp, grind =] lemma apgSlope_apply (g r0 v0 rf vf af : Fin 3 → ℝ) (tf : ℝ) :
    apgSlope g r0 v0 rf vf af tf = -(48 * tf⁻¹ ^ 3) • zem r0 v0 g rf tf +
      (30 * tf⁻¹ ^ 2) • zev v0 g vf tf - (6 * tf⁻¹) • af := by rfl

/-- Quadratic coefficient for the Apollo Guidance (`eq:4`) acceleration polynomial. -/
noncomputable def apgQuad (g r0 v0 rf vf af : Fin 3 → ℝ) (tf : ℝ) : Fin 3 → ℝ :=
  (36 * tf⁻¹ ^ 4) • zem r0 v0 g rf tf - (24 * tf⁻¹ ^ 3) • zev v0 g vf tf + (6 * tf⁻¹ ^ 2) • af
lemma apgQuad_def : apgQuad = fun g r0 v0 rf vf af tf ↦ (36 * tf⁻¹ ^ 4) •
    zem r0 v0 g rf tf - (24 * tf⁻¹ ^ 3) • zev v0 g vf tf + (6 * tf⁻¹ ^ 2) • af := by rfl
@[simp, grind =] lemma apgQuad_apply (g r0 v0 rf vf af : Fin 3 → ℝ) (tf : ℝ) :
    apgQuad g r0 v0 rf vf af tf = (36 * tf⁻¹ ^ 4) • zem r0 v0 g rf tf -
      (24 * tf⁻¹ ^ 3) • zev v0 g vf tf + (6 * tf⁻¹ ^ 2) • af := by rfl

/-- Quadratic open-loop Apollo Guidance acceleration profile matching `apgAccel` on `[0, tf)`. -/
noncomputable def apgOptAccel (g r0 v0 rf vf af : Fin 3 → ℝ) (tf t : ℝ) : Fin 3 → ℝ :=
  apgAccel r0 v0 g rf vf af tf + t • apgSlope g r0 v0 rf vf af tf +
    (t ^ 2) • apgQuad g r0 v0 rf vf af tf
lemma apgOptAccel_def : apgOptAccel = fun g r0 v0 rf vf af tf t ↦ apgAccel r0 v0 g rf vf af tf +
    t • apgSlope g r0 v0 rf vf af tf + (t ^ 2) • apgQuad g r0 v0 rf vf af tf := by rfl
@[simp, grind =] lemma apgOptAccel_apply (g r0 v0 rf vf af : Fin 3 → ℝ) (tf t : ℝ) :
    apgOptAccel g r0 v0 rf vf af tf t = apgAccel r0 v0 g rf vf af tf +
      t • apgSlope g r0 v0 rf vf af tf + (t ^ 2) • apgQuad g r0 v0 rf vf af tf := by rfl

/-- Cubic velocity profile for Apollo Guidance (`eq:4`). -/
noncomputable def apgVel (g r0 v0 rf vf af : Fin 3 → ℝ) (tf t : ℝ) : Fin 3 → ℝ :=
  v0 + t • (g + apgAccel r0 v0 g rf vf af tf) +
    ((1 / 2 : ℝ) * t ^ 2) • apgSlope g r0 v0 rf vf af tf +
    ((1 / 3 : ℝ) * t ^ 3) • apgQuad g r0 v0 rf vf af tf
lemma apgVel_def : apgVel = fun g r0 v0 rf vf af tf t ↦
    v0 + t • (g + apgAccel r0 v0 g rf vf af tf) +
      ((1 / 2 : ℝ) * t ^ 2) • apgSlope g r0 v0 rf vf af tf +
      ((1 / 3 : ℝ) * t ^ 3) • apgQuad g r0 v0 rf vf af tf := by rfl
@[simp, grind =] lemma apgVel_apply (g r0 v0 rf vf af : Fin 3 → ℝ) (tf t : ℝ) :
    apgVel g r0 v0 rf vf af tf t = v0 + t • (g + apgAccel r0 v0 g rf vf af tf) +
      ((1 / 2 : ℝ) * t ^ 2) • apgSlope g r0 v0 rf vf af tf +
      ((1 / 3 : ℝ) * t ^ 3) • apgQuad g r0 v0 rf vf af tf := by rfl

/-- Quartic position trajectory for Apollo Guidance (`eq:4`) matching `(r0, v0)` at `0` and
`(rf, vf, g + af)` at `tf`. -/
noncomputable def apgPos (g r0 v0 rf vf af : Fin 3 → ℝ) (tf t : ℝ) : Fin 3 → ℝ :=
  r0 + t • v0 + ((1 / 2 : ℝ) * t ^ 2) • (g + apgAccel r0 v0 g rf vf af tf) +
    ((1 / 6 : ℝ) * t ^ 3) • apgSlope g r0 v0 rf vf af tf +
    ((1 / 12 : ℝ) * t ^ 4) • apgQuad g r0 v0 rf vf af tf
lemma apgPos_def : apgPos = fun g r0 v0 rf vf af tf t ↦ r0 + t • v0 +
    ((1 / 2 : ℝ) * t ^ 2) • (g + apgAccel r0 v0 g rf vf af tf) +
    ((1 / 6 : ℝ) * t ^ 3) • apgSlope g r0 v0 rf vf af tf +
    ((1 / 12 : ℝ) * t ^ 4) • apgQuad g r0 v0 rf vf af tf := by rfl
@[simp, grind =] lemma apgPos_apply (g r0 v0 rf vf af : Fin 3 → ℝ) (tf t : ℝ) :
    apgPos g r0 v0 rf vf af tf t = r0 + t • v0 +
      ((1 / 2 : ℝ) * t ^ 2) • (g + apgAccel r0 v0 g rf vf af tf) +
      ((1 / 6 : ℝ) * t ^ 3) • apgSlope g r0 v0 rf vf af tf +
      ((1 / 12 : ℝ) * t ^ 4) • apgQuad g r0 v0 rf vf af tf := by rfl

/-- Exact boundary interpolation, terminal acceleration `g + af`, and pointwise closed-form
Apollo Guidance feedback identity (`eq:4`) for `Dynamics.apgPos` on `[0, tf)`. -/
theorem apgPos_properties {g r0 v0 rf vf af : Fin 3 → ℝ} {tf : ℝ} (htf : 0 < tf) :
    (∀ t : ℝ, HasDerivAt (apgPos g r0 v0 rf vf af tf) (apgVel g r0 v0 rf vf af tf t) t) ∧
      (∀ t : ℝ, HasDerivAt (apgVel g r0 v0 rf vf af tf)
        (g + apgOptAccel g r0 v0 rf vf af tf t) t) ∧
      apgPos g r0 v0 rf vf af tf 0 = r0 ∧ apgVel g r0 v0 rf vf af tf 0 = v0 ∧
      apgPos g r0 v0 rf vf af tf tf = rf ∧ apgVel g r0 v0 rf vf af tf tf = vf ∧
      apgOptAccel g r0 v0 rf vf af tf tf = af ∧
      ∀ t ∈ Ico 0 tf, apgOptAccel g r0 v0 rf vf af tf t =
        apgAccel (apgPos g r0 v0 rf vf af tf t) (apgVel g r0 v0 rf vf af tf t) g rf vf af
          (tf - t) := by
  let c0 := apgAccel r0 v0 g rf vf af tf
  let c1 := apgSlope g r0 v0 rf vf af tf; let c2 := apgQuad g r0 v0 rf vf af tf
  refine ⟨fun t ↦ ((hasDerivAt_poly4 r0 v0 (g + c0) c1 c2 t).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ by simp [apgPos_apply, c0, c1, c2])).congr_deriv
      (by simp [apgVel_apply, c0, c1, c2]),
    fun t ↦ ((hasDerivAt_poly4 v0 (g + c0) c1 (2 • c2) 0 t).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ by
        ext i; simp [apgVel_apply, c0, c1, c2]; ring)).congr_deriv
      (by ext i; simp [apgOptAccel_apply, c0, c1, c2]; ring),
    by ext i; simp, by ext i; simp, ?_, ?_, ?_, ?_⟩
  · ext i; simp only [apgPos_apply, apgAccel_apply, apgSlope_apply, apgQuad_apply, zem_apply,
      zev_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; field_simp [htf.ne']; ring
  · ext i; simp only [apgVel_apply, apgAccel_apply, apgSlope_apply, apgQuad_apply, zem_apply,
      zev_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; field_simp [htf.ne']; ring
  · ext i; simp only [apgOptAccel_apply, apgAccel_apply, apgSlope_apply, apgQuad_apply, zem_apply,
      zev_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; field_simp [htf.ne']; ring
  · intro t ht; have htgo : tf - t ≠ 0 := sub_ne_zero.mpr (ne_of_gt ht.2)
    ext i; simp only [apgOptAccel_apply, apgAccel_apply, apgSlope_apply, apgQuad_apply, zem_apply,
      zev_apply, apgPos_apply, apgVel_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [htf.ne', htgo]; ring

/-- Feasibility predicate for the 3-DoF Powered Descent Guidance problem (`problem:pdg2007`). -/
def IsPdg2007Feasible (g : EuclideanSpace ℝ (Fin 3)) (α ρMin ρMax γGs m₀ : ℝ)
    (r₀ v₀ : EuclideanSpace ℝ (Fin 3)) (tf : ℝ) (r v T : ℝ → EuclideanSpace ℝ (Fin 3))
    (m : ℝ → ℝ) : Prop :=
  0 ≤ tf ∧ ContinuousOn r (Icc 0 tf) ∧ ContinuousOn v (Icc 0 tf) ∧ ContinuousOn m (Icc 0 tf) ∧
    IntervalIntegrable T volume 0 tf ∧ (∃ F : Finset ℝ, ∀ t ∈ Ioo 0 tf \ (F : Set ℝ),
      HasDerivAt r (v t) t ∧ HasDerivAt v (g + (m t)⁻¹ • T t) t ∧ HasDerivAt m (-(α * ‖T t‖)) t) ∧
    (∀ t ∈ Icc 0 tf, 0 < m t) ∧
    (∀ t ∈ Icc 0 tf, T t ∈ thrustAnnulus (EuclideanSpace ℝ (Fin 3)) ρMin ρMax) ∧
    (∀ t ∈ Icc 0 tf, ‖r t‖ * Real.cos γGs ≤ inner ℝ (r t) (WithLp.toLp 2 ![0, 0, 1])) ∧
    m 0 = m₀ ∧ r 0 = r₀ ∧ v 0 = v₀ ∧ r tf = 0 ∧ v tf = 0
lemma isPdg2007Feasible_def : IsPdg2007Feasible = fun g α ρMin ρMax γGs m₀ r₀ v₀ tf r v T m ↦
    0 ≤ tf ∧ ContinuousOn r (Icc 0 tf) ∧ ContinuousOn v (Icc 0 tf) ∧ ContinuousOn m (Icc 0 tf) ∧
    IntervalIntegrable T volume 0 tf ∧ (∃ F : Finset ℝ, ∀ t ∈ Ioo 0 tf \ (F : Set ℝ),
      HasDerivAt r (v t) t ∧ HasDerivAt v (g + (m t)⁻¹ • T t) t ∧ HasDerivAt m (-(α * ‖T t‖)) t) ∧
    (∀ t ∈ Icc 0 tf, 0 < m t) ∧
    (∀ t ∈ Icc 0 tf, T t ∈ thrustAnnulus (EuclideanSpace ℝ (Fin 3)) ρMin ρMax) ∧
    (∀ t ∈ Icc 0 tf, ‖r t‖ * Real.cos γGs ≤ inner ℝ (r t) (WithLp.toLp 2 ![0, 0, 1])) ∧
    m 0 = m₀ ∧ r 0 = r₀ ∧ v 0 = v₀ ∧ r tf = 0 ∧ v tf = 0 := by rfl
@[simp, grind =] lemma isPdg2007Feasible_iff {g : EuclideanSpace ℝ (Fin 3)}
    {α ρMin ρMax γGs m₀ tf : ℝ} {r₀ v₀ : EuclideanSpace ℝ (Fin 3)}
    {r v T : ℝ → EuclideanSpace ℝ (Fin 3)} {m : ℝ → ℝ} :
    IsPdg2007Feasible g α ρMin ρMax γGs m₀ r₀ v₀ tf r v T m ↔ 0 ≤ tf ∧
      ContinuousOn r (Icc 0 tf) ∧ ContinuousOn v (Icc 0 tf) ∧ ContinuousOn m (Icc 0 tf) ∧
      IntervalIntegrable T volume 0 tf ∧ (∃ F : Finset ℝ, ∀ t ∈ Ioo 0 tf \ (F : Set ℝ),
        HasDerivAt r (v t) t ∧ HasDerivAt v (g + (m t)⁻¹ • T t) t ∧
        HasDerivAt m (-(α * ‖T t‖)) t) ∧ (∀ t ∈ Icc 0 tf, 0 < m t) ∧
      (∀ t ∈ Icc 0 tf, T t ∈ thrustAnnulus (EuclideanSpace ℝ (Fin 3)) ρMin ρMax) ∧
      (∀ t ∈ Icc 0 tf, ‖r t‖ * Real.cos γGs ≤ inner ℝ (r t) (WithLp.toLp 2 ![0, 0, 1])) ∧
      m 0 = m₀ ∧ r 0 = r₀ ∧ v 0 = v₀ ∧ r tf = 0 ∧ v tf = 0 := Iff.rfl

/-- Convexified log-mass lifted feasibility predicate for `problem:pdg2007`. -/
def IsPdg2007ConvexFeasible (g : EuclideanSpace ℝ (Fin 3)) (α ρMin ρMax γGs m₀ : ℝ)
    (r₀ v₀ : EuclideanSpace ℝ (Fin 3)) (tf : ℝ) (r v u : ℝ → EuclideanSpace ℝ (Fin 3))
    (z σU : ℝ → ℝ) : Prop :=
  0 ≤ tf ∧ ContinuousOn r (Icc 0 tf) ∧ ContinuousOn v (Icc 0 tf) ∧ ContinuousOn z (Icc 0 tf) ∧
    IntervalIntegrable u volume 0 tf ∧ IntervalIntegrable σU volume 0 tf ∧
    (∃ F : Finset ℝ, ∀ t ∈ Ioo 0 tf \ (F : Set ℝ),
      HasDerivAt r (v t) t ∧ HasDerivAt v (g + u t) t ∧ HasDerivAt z (-(α * σU t)) t) ∧
    (∀ t ∈ Icc 0 tf, (u t, σU t) ∈ liftedThrustCone (EuclideanSpace ℝ (Fin 3))
      (ρMin * Real.exp (-z t)) (ρMax * Real.exp (-z t))) ∧
    (∀ t ∈ Icc 0 tf, ‖r t‖ * Real.cos γGs ≤ inner ℝ (r t) (WithLp.toLp 2 ![0, 0, 1])) ∧
    z 0 = Real.log m₀ ∧ r 0 = r₀ ∧ v 0 = v₀ ∧ r tf = 0 ∧ v tf = 0
lemma isPdg2007ConvexFeasible_def : IsPdg2007ConvexFeasible =
    fun g α ρMin ρMax γGs m₀ r₀ v₀ tf r v u z σU ↦ 0 ≤ tf ∧ ContinuousOn r (Icc 0 tf) ∧
      ContinuousOn v (Icc 0 tf) ∧ ContinuousOn z (Icc 0 tf) ∧ IntervalIntegrable u volume 0 tf ∧
      IntervalIntegrable σU volume 0 tf ∧ (∃ F : Finset ℝ, ∀ t ∈ Ioo 0 tf \ (F : Set ℝ),
        HasDerivAt r (v t) t ∧ HasDerivAt v (g + u t) t ∧ HasDerivAt z (-(α * σU t)) t) ∧
      (∀ t ∈ Icc 0 tf, (u t, σU t) ∈ liftedThrustCone (EuclideanSpace ℝ (Fin 3))
        (ρMin * Real.exp (-z t)) (ρMax * Real.exp (-z t))) ∧
      (∀ t ∈ Icc 0 tf, ‖r t‖ * Real.cos γGs ≤ inner ℝ (r t) (WithLp.toLp 2 ![0, 0, 1])) ∧
      z 0 = Real.log m₀ ∧ r 0 = r₀ ∧ v 0 = v₀ ∧ r tf = 0 ∧ v tf = 0 := by rfl
@[simp, grind =] lemma isPdg2007ConvexFeasible_iff {g : EuclideanSpace ℝ (Fin 3)}
    {α ρMin ρMax γGs m₀ tf : ℝ} {r₀ v₀ : EuclideanSpace ℝ (Fin 3)}
    {r v u : ℝ → EuclideanSpace ℝ (Fin 3)} {z σU : ℝ → ℝ} :
    IsPdg2007ConvexFeasible g α ρMin ρMax γGs m₀ r₀ v₀ tf r v u z σU ↔ 0 ≤ tf ∧
      ContinuousOn r (Icc 0 tf) ∧ ContinuousOn v (Icc 0 tf) ∧ ContinuousOn z (Icc 0 tf) ∧
      IntervalIntegrable u volume 0 tf ∧ IntervalIntegrable σU volume 0 tf ∧
      (∃ F : Finset ℝ, ∀ t ∈ Ioo 0 tf \ (F : Set ℝ),
        HasDerivAt r (v t) t ∧ HasDerivAt v (g + u t) t ∧ HasDerivAt z (-(α * σU t)) t) ∧
      (∀ t ∈ Icc 0 tf, (u t, σU t) ∈ liftedThrustCone (EuclideanSpace ℝ (Fin 3))
        (ρMin * Real.exp (-z t)) (ρMax * Real.exp (-z t))) ∧
      (∀ t ∈ Icc 0 tf, ‖r t‖ * Real.cos γGs ≤ inner ℝ (r t) (WithLp.toLp 2 ![0, 0, 1])) ∧
      z 0 = Real.log m₀ ∧ r 0 = r₀ ∧ v 0 = v₀ ∧ r tf = 0 ∧ v tf = 0 := Iff.rfl

/-- Forward log-mass lossless change of variables for `problem:pdg2007`. -/
theorem pdg2007_logMass_forward {g : EuclideanSpace ℝ (Fin 3)} {α ρMin ρMax γGs m₀ tf : ℝ}
    {r₀ v₀ : EuclideanSpace ℝ (Fin 3)} {r v T : ℝ → EuclideanSpace ℝ (Fin 3)} {m : ℝ → ℝ}
    (h : IsPdg2007Feasible g α ρMin ρMax γGs m₀ r₀ v₀ tf r v T m) :
    let z := fun t ↦ Real.log (m t); let u := fun t ↦ (m t)⁻¹ • T t
    let σU := fun t ↦ (m t)⁻¹ * ‖T t‖
    IsPdg2007ConvexFeasible g α ρMin ρMax γGs m₀ r₀ v₀ tf r v u z σU ∧
      (∀ t ∈ Icc 0 tf, ‖u t‖ = σU t) ∧
      (∀ t ∈ Icc 0 tf, m t = m₀ * Real.exp (z t - Real.log m₀) ∧
        m t = m₀ * Real.exp (-(α * ∫ s in (0 : ℝ)..t, σU s))) ∧
      m 0 - m tf = α * ∫ t in (0 : ℝ)..tf, ‖T t‖ := by
  intro z u σU
  rcases isPdg2007Feasible_iff.mp h with
    ⟨htf, hr_cont, hv_cont, hm_cont, hT_int, ⟨F, hode⟩, hm_pos, hT_ann, hgs, hm0, hr0, hv0,
      hrtf, hvtf⟩
  have hm0_pos : 0 < m₀ := hm0 ▸ hm_pos 0 ⟨le_rfl, htf⟩
  have hinv_cont : ContinuousOn (fun t ↦ (m t)⁻¹) (uIcc 0 tf) :=
    (uIcc_of_le htf).symm ▸ hm_cont.inv₀ fun t ht ↦ (hm_pos t ht).ne'
  have hz_cont : ContinuousOn z (Icc 0 tf) :=
    ContinuousOn.log hm_cont fun t ht ↦ (hm_pos t ht).ne'
  have hσ_int : IntervalIntegrable σU volume 0 tf := hT_int.norm.continuousOn_mul hinv_cont
  have hz_ode : ∀ t ∈ Ioo 0 tf \ (F : Set ℝ), HasDerivAt z (-(α * σU t)) t := fun t ht ↦
    ((hode t ht).2.2.log (hm_pos t (Ioo_subset_Icc_self ht.1)).ne').congr_deriv
      (by simp only [σU]; ring)
  have hcone : ∀ t ∈ Icc 0 tf, (u t, σU t) ∈ liftedThrustCone (EuclideanSpace ℝ (Fin 3))
      (ρMin * Real.exp (-z t)) (ρMax * Real.exp (-z t)) := fun t ht ↦ by
    have hmt := hm_pos t ht; have hbounds := mem_thrustAnnulus_iff.mp (hT_ann t ht)
    rw [mem_liftedThrustCone_iff, Real.exp_neg, Real.exp_log hmt]
    refine ⟨(by simp [u, σU, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hmt.le)] : ‖u t‖ ≤ _),
      ?_, ?_⟩
    · rw [mul_comm]; exact mul_le_mul_of_nonneg_left hbounds.1 (inv_nonneg.mpr hmt.le)
    · rw [mul_comm ρMax]; exact mul_le_mul_of_nonneg_left hbounds.2 (inv_nonneg.mpr hmt.le)
  have hconv : IsPdg2007ConvexFeasible g α ρMin ρMax γGs m₀ r₀ v₀ tf r v u z σU :=
    isPdg2007ConvexFeasible_iff.mpr ⟨htf, hr_cont, hv_cont, hz_cont,
      hT_int.continuousOn_smul hinv_cont, hσ_int,
      ⟨F, fun t ht ↦ ⟨(hode t ht).1, (hode t ht).2.1, hz_ode t ht⟩⟩,
      hcone, hgs, by simp [z, hm0], hr0, hv0, hrtf, hvtf⟩
  have hmass : ∀ t ∈ Icc 0 tf, m t = m₀ * Real.exp (z t - Real.log m₀) ∧
      m t = m₀ * Real.exp (-(α * ∫ s in (0 : ℝ)..t, σU s)) := fun t ht ↦ by
    have hsub : Icc 0 t ⊆ Icc 0 tf := Icc_subset_Icc_right ht.2
    have hftc_z : (∫ s in (0 : ℝ)..t, -(α * σU s)) = z t - z 0 := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt_off_finset (F := F)
        ((uIcc_of_le ht.1).symm ▸ hz_cont.mono hsub) (fun s hs ↦ ?_)
        ((hσ_int.mono_set (by rw [uIcc_of_le ht.1, uIcc_of_le htf]; exact hsub)).const_mul α |>.neg)
      rw [min_eq_left ht.1, max_eq_right ht.1] at hs
      exact hz_ode s ⟨⟨hs.1.1, hs.1.2.trans_le ht.2⟩, hs.2⟩
    have hz_eq : z t - Real.log m₀ = -(α * ∫ s in (0 : ℝ)..t, σU s) := by
      rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul] at hftc_z
      linarith [show z 0 = Real.log m₀ by simp [z, hm0]]
    have hm1 : m t = m₀ * Real.exp (z t - Real.log m₀) := by
      rw [Real.exp_sub, Real.exp_log (hm_pos t ht), Real.exp_log hm0_pos]; field_simp [hm0_pos.ne']
    exact ⟨hm1, hz_eq ▸ hm1⟩
  have hftc_m : (∫ t in (0 : ℝ)..tf, -(α * ‖T t‖)) = m tf - m 0 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_off_finset (F := F)
      ((uIcc_of_le htf).symm ▸ hm_cont) (fun t ht ↦ ?_) ((hT_int.norm.const_mul α).neg)
    rw [min_eq_left htf, max_eq_right htf] at ht; exact (hode t ht).2.2
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul] at hftc_m
  exact ⟨hconv, fun t ht ↦ by
    simp [u, σU, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hm_pos t ht).le)], hmass,
    by linarith⟩

/-- Backward reconstruction for `problem:pdg2007` from saturated log-mass coordinates. -/
theorem pdg2007_logMass_backward {g : EuclideanSpace ℝ (Fin 3)} {α ρMin ρMax γGs m₀ tf : ℝ}
    (hm0 : 0 < m₀) {r₀ v₀ : EuclideanSpace ℝ (Fin 3)}
    {r v u : ℝ → EuclideanSpace ℝ (Fin 3)} {z σU : ℝ → ℝ}
    (h : IsPdg2007ConvexFeasible g α ρMin ρMax γGs m₀ r₀ v₀ tf r v u z σU)
    (hsat : ∀ t ∈ Icc 0 tf, ‖u t‖ = σU t) :
    let m := fun t ↦ Real.exp (z t); let T := fun t ↦ Real.exp (z t) • u t
    IsPdg2007Feasible g α ρMin ρMax γGs m₀ r₀ v₀ tf r v T m ∧
      m tf = m₀ * Real.exp (z tf - Real.log m₀) := by
  intro m T
  rcases isPdg2007ConvexFeasible_iff.mp h with
    ⟨htf, hr_cont, hv_cont, hz_cont, hu_int, _, ⟨F, hode⟩, hcone, hgs, hz0, hr0, hv0,
      hrtf, hvtf⟩
  have hm_cont : ContinuousOn m (Icc 0 tf) := Real.continuous_exp.comp_continuousOn hz_cont
  have hT_ann : ∀ t ∈ Icc 0 tf, T t ∈ thrustAnnulus (EuclideanSpace ℝ (Fin 3)) ρMin ρMax := by
    intro t ht; have hc := mem_liftedThrustCone_iff.mp (hcone t ht)
    have hexp_pos := Real.exp_pos (z t)
    have hnorm : ‖T t‖ = Real.exp (z t) * σU t := by
      simp [T, norm_smul, Real.norm_of_nonneg hexp_pos.le, hsat t ht]
    rw [mem_thrustAnnulus_iff, hnorm]; refine ⟨?_, ?_⟩
    · have h1 := mul_le_mul_of_nonneg_left hc.2.1 hexp_pos.le
      rw [← mul_assoc, mul_comm (Real.exp (z t)) ρMin, mul_assoc, Real.exp_neg,
        mul_inv_cancel₀ hexp_pos.ne', mul_one] at h1; exact h1
    · have h2 := mul_le_mul_of_nonneg_left hc.2.2 hexp_pos.le
      rw [← mul_assoc, mul_comm (Real.exp (z t)) ρMax, mul_assoc, Real.exp_neg,
        mul_inv_cancel₀ hexp_pos.ne', mul_one] at h2; exact h2
  have hode' : ∀ t ∈ Ioo 0 tf \ (F : Set ℝ), HasDerivAt r (v t) t ∧
      HasDerivAt v (g + (m t)⁻¹ • T t) t ∧ HasDerivAt m (-(α * ‖T t‖)) t := fun t ht ↦ by
    refine ⟨(hode t ht).1, (hode t ht).2.1.congr_deriv (by
      simp [m, T, smul_smul, (Real.exp_pos (z t)).ne']), (hode t ht).2.2.exp.congr_deriv ?_⟩
    have hnorm : ‖T t‖ = Real.exp (z t) * σU t := by
      simp [T, norm_smul, Real.norm_of_nonneg (Real.exp_pos (z t)).le,
        hsat t (Ioo_subset_Icc_self ht.1)]
    rw [hnorm]; ring
  have hmtf_eq : m tf = m₀ * Real.exp (z tf - Real.log m₀) := by
    rw [Real.exp_sub, Real.exp_log hm0]; simp only [m]; field_simp [hm0.ne']
  exact ⟨isPdg2007Feasible_iff.mpr ⟨htf, hr_cont, hv_cont, hm_cont,
    hu_int.continuousOn_smul ((uIcc_of_le htf).symm ▸ hm_cont), ⟨F, hode'⟩,
    fun t _ ↦ Real.exp_pos (z t), hT_ann, hgs, by simp [m, hz0, Real.exp_log hm0],
    hr0, hv0, hrtf, hvtf⟩, hmtf_eq⟩

/-- Equivalence of objective orderings in `problem:pdg2007` when `0 < α`. -/
theorem pdg2007_fuel_iff_neg_logMass {g : EuclideanSpace ℝ (Fin 3)}
    {α ρMin ρMax γGs m₀ tf : ℝ} (hα : 0 < α) {r₀ v₀ : EuclideanSpace ℝ (Fin 3)}
    {r₁ v₁ T₁ r₂ v₂ T₂ : ℝ → EuclideanSpace ℝ (Fin 3)} {m₁ m₂ : ℝ → ℝ}
    (h1 : IsPdg2007Feasible g α ρMin ρMax γGs m₀ r₀ v₀ tf r₁ v₁ T₁ m₁)
    (h2 : IsPdg2007Feasible g α ρMin ρMax γGs m₀ r₀ v₀ tf r₂ v₂ T₂ m₂) :
    ((∫ t in (0 : ℝ)..tf, ‖T₁ t‖) ≤ (∫ t in (0 : ℝ)..tf, ‖T₂ t‖) ↔ m₂ tf ≤ m₁ tf) ∧
      (m₂ tf ≤ m₁ tf ↔ Real.log (m₂ tf) ≤ Real.log (m₁ tf)) ∧
      (Real.log (m₂ tf) ≤ Real.log (m₁ tf) ↔
        (∫ t in (0 : ℝ)..tf, (m₁ t)⁻¹ * ‖T₁ t‖) ≤
          (∫ t in (0 : ℝ)..tf, (m₂ t)⁻¹ * ‖T₂ t‖)) := by
  have hf1 := pdg2007_logMass_forward h1; have hf2 := pdg2007_logMass_forward h2
  have h1_rc := isPdg2007Feasible_iff.mp h1; have h2_rc := isPdg2007Feasible_iff.mp h2
  have htf := h1_rc.1
  have hm0_pos : 0 < m₀ := h1_rc.2.2.2.2.2.2.2.2.2.1 ▸ h1_rc.2.2.2.2.2.2.1 0 ⟨le_rfl, htf⟩
  have hm1_tf := h1_rc.2.2.2.2.2.2.1 tf ⟨htf, le_rfl⟩
  have hm2_tf := h2_rc.2.2.2.2.2.2.1 tf ⟨htf, le_rfl⟩
  have hfuel1 : m₀ - m₁ tf = α * ∫ t in (0 : ℝ)..tf, ‖T₁ t‖ :=
    h1_rc.2.2.2.2.2.2.2.2.2.1 ▸ hf1.2.2.2
  have hfuel2 : m₀ - m₂ tf = α * ∫ t in (0 : ℝ)..tf, ‖T₂ t‖ :=
    h2_rc.2.2.2.2.2.2.2.2.2.1 ▸ hf2.2.2.2
  have hm1_exp := (hf1.2.2.1 tf ⟨htf, le_rfl⟩).2
  have hm2_exp := (hf2.2.2.1 tf ⟨htf, le_rfl⟩).2
  refine ⟨⟨fun hle ↦ by linarith [mul_le_mul_of_nonneg_left hle hα.le],
      fun hle ↦ le_of_mul_le_mul_left (by linarith) hα⟩,
    (Real.log_le_log_iff hm2_tf hm1_tf).symm, ?_⟩
  rw [Real.log_le_log_iff hm2_tf hm1_tf, hm1_exp, hm2_exp, mul_le_mul_iff_right₀ hm0_pos,
    Real.exp_le_exp]
  exact ⟨fun hle ↦ le_of_mul_le_mul_left (by linarith) hα,
    fun hle ↦ by linarith [mul_le_mul_of_nonneg_left hle hα.le]⟩

/-- Second-order cone bridge for the PDG glideslope constraint (`eq:pdg2007_e`). -/
theorem glideslope_iff_mem_secondOrderCone {γGs : ℝ} (hγ₀ : 0 < γGs) (hγ : γGs < Real.pi / 2)
    (r : EuclideanSpace ℝ (Fin 3)) :
    WithLp.toLp 2 (r 2 * Real.tan γGs, WithLp.toLp 2 ![r 0, r 1]) ∈
        ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2)) ↔
      ‖r‖ * Real.cos γGs ≤ inner ℝ r (WithLp.toLp 2 ![0, 0, 1]) := by
  have hcos : 0 < Real.cos γGs := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hγ⟩
  have hsin : 0 < Real.sin γGs := Real.sin_pos_of_pos_of_lt_pi hγ₀ (by linarith [Real.pi_pos])
  have htan : 0 < Real.tan γGs := by rw [Real.tan_eq_sin_div_cos]; exact div_pos hsin hcos
  have hinner : inner ℝ r (WithLp.toLp 2 ![0, 0, (1 : ℝ)]) = r 2 := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  have hnorm_xy : ‖(WithLp.toLp 2 ![r 0, r 1] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 =
      r 0 ^ 2 + r 1 ^ 2 := by rw [PiLp.norm_sq_eq_of_L2]; simp [Fin.sum_univ_two]
  have hnorm_r : ‖r‖ ^ 2 = r 0 ^ 2 + r 1 ^ 2 + r 2 ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]; simp [Fin.sum_univ_three]
  have htrig := Real.cos_sq_add_sin_sq γGs
  rw [ProperCone.mem_secondOrderCone_iff, WithLp.toLp_snd, WithLp.toLp_fst, hinner]
  constructor
  · intro hsoc; have hr2 := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hsoc) htan
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hsoc 2
    rw [hnorm_xy, Real.tan_eq_sin_div_cos, mul_pow, div_pow, ← mul_div_assoc,
      le_div_iff₀ (sq_pos_of_pos hcos)] at hsq
    have hnorm_sq : (‖r‖ * Real.cos γGs) ^ 2 ≤ r 2 ^ 2 := by
      rw [mul_pow, hnorm_r]; linear_combination hsq + r 2 ^ 2 * htrig
    exact (sq_le_sq₀ (mul_nonneg (norm_nonneg r) hcos.le) hr2).mp hnorm_sq
  · intro hgs; have hr2 := (mul_nonneg (norm_nonneg r) hcos.le).trans hgs
    have hnorm_sq := pow_le_pow_left₀ (mul_nonneg (norm_nonneg r) hcos.le) hgs 2
    rw [mul_pow, hnorm_r] at hnorm_sq
    have hmul : (r 0 ^ 2 + r 1 ^ 2) * Real.cos γGs ^ 2 ≤ r 2 ^ 2 * Real.sin γGs ^ 2 := by
      linear_combination hnorm_sq - r 2 ^ 2 * htrig
    have hsq : ‖(WithLp.toLp 2 ![r 0, r 1] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 ≤
        (r 2 * Real.tan γGs) ^ 2 := by
      rw [hnorm_xy, Real.tan_eq_sin_div_cos, mul_pow, div_pow, ← mul_div_assoc,
        le_div_iff₀ (sq_pos_of_pos hcos)]
      exact hmul
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hr2 htan.le)).mp hsq

/-- Specialization of `Dynamics.glideslope_iff_mem_secondOrderCone` to `γGs = π / 4`. -/
theorem glideslope_pi_div_four_iff_mem_secondOrderCone (r : EuclideanSpace ℝ (Fin 3)) :
    WithLp.toLp 2 (r 2, WithLp.toLp 2 ![r 0, r 1]) ∈
        ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2)) ↔
      ‖r‖ * Real.cos (Real.pi / 4) ≤ inner ℝ r (WithLp.toLp 2 ![0, 0, 1]) := by
  simpa [Real.tan_pi_div_four] using glideslope_iff_mem_secondOrderCone
    (γGs := Real.pi / 4) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) r

/-- Concrete 1D vertical non-vacuity and infeasibility witnesses for `Dynamics.IsPdg2007Feasible`
(`problem:pdg2007`) starting at `r₀ = ![0, 0, 1]`, `v₀ = ![0, 0, -1]` over `[0, 2]`. -/
theorem pdg2007_vertical_witness :
    let g := WithLp.toLp 2 ![0, 0, (-1 : ℝ)]; let r₀ := WithLp.toLp 2 ![0, 0, (1 : ℝ)]
    let v₀ := WithLp.toLp 2 ![0, 0, (-1 : ℝ)]
    let r : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ WithLp.toLp 2 ![0, 0, (1 - t / 2) ^ 2]
    let v : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ WithLp.toLp 2 ![0, 0, t / 2 - 1]
    let m : ℝ → ℝ := fun t ↦ 4 * Real.exp (-t / 2)
    let T : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ WithLp.toLp 2 ![0, 0, 6 * Real.exp (-t / 2)]
    IsPdg2007Feasible g (1 / 3) 1 6 (Real.pi / 4) 4 r₀ v₀ 2 r v T m ∧
      ¬ IsPdg2007Feasible g (1 / 3) 1 6 (Real.pi / 4) 4 r₀ v₀ 2 r v (fun _ ↦ 0) m := by
  intro g r₀ v₀ r v m T
  have hnorm_T : ∀ t : ℝ, ‖T t‖ = 6 * Real.exp (-t / 2) := fun t ↦ by
    simpa [T, abs_of_pos (by positivity : 0 < 6 * Real.exp (-t / 2))] using
      norm_toLp_fin3_unit_axis_mul (6 * Real.exp (-t / 2)) ![0, 0, 1] (by norm_num)
  have hode : ∀ t : ℝ, HasDerivAt r (v t) t ∧ HasDerivAt v (g + (m t)⁻¹ • T t) t ∧
      HasDerivAt m (-(1 / 3 * ‖T t‖)) t := fun t ↦ by
    refine ⟨hasDerivAt_withLp_toLp ?_, ?_, ?_⟩
    · rw [hasDerivAt_pi]; intro i; match i with
      | 0 => exact hasDerivAt_const t (0 : ℝ)
      | 1 => exact hasDerivAt_const t (0 : ℝ)
      | 2 => exact (hasDerivAt_one_sub_div_sq (by norm_num) t).congr_deriv (by simp)
    · have hacc : g + (m t)⁻¹ • T t = WithLp.toLp 2 ![0, 0, (1 / 2 : ℝ)] := by
        ext i; match i with
        | 0 => simp [g, m, T]
        | 1 => simp [g, m, T]
        | 2 => simp [g, m, T]; field_simp [(Real.exp_pos (-t / 2)).ne']; norm_num
      rw [hacc]; refine hasDerivAt_withLp_toLp (hasDerivAt_pi.mpr fun i ↦ ?_); match i with
      | 0 => exact hasDerivAt_const t (0 : ℝ)
      | 1 => exact hasDerivAt_const t (0 : ℝ)
      | 2 => exact ((hasDerivAt_id t).div_const 2).sub_const 1
    · refine (((hasDerivAt_exp_neg_mul (1 / 2) t).const_mul 4).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s ↦ by
          dsimp only [m]; rw [show (-s / 2 : ℝ) = -(1 / 2 * s) by ring])).congr_deriv ?_
      rw [hnorm_T t, show -(1 / 2 * t) = -t / 2 by ring]; ring
  have hT_ann : ∀ t ∈ Icc (0 : ℝ) 2,
      T t ∈ thrustAnnulus (EuclideanSpace ℝ (Fin 3)) 1 6 := fun t ht ↦ by
    rw [mem_thrustAnnulus_iff, hnorm_T t]
    have h1 := Real.exp_le_exp.mpr (by linarith [ht.2] : (-1 : ℝ) ≤ -t / 2)
    have h2 := Real.exp_le_one_iff.mpr (by linarith [ht.1] : -t / 2 ≤ 0)
    exact ⟨by linarith [quarter_le_exp_neg_one], by linarith⟩
  have hgs : ∀ t ∈ Icc (0 : ℝ) 2,
      ‖r t‖ * Real.cos (Real.pi / 4) ≤ inner ℝ (r t) (WithLp.toLp 2 ![0, 0, 1]) := fun t _ ↦ by
    have hr_eq : r t = WithLp.toLp 2 (((1 - t / 2) ^ 2) • ![0, 0, 1]) := by
      ext i; match i with | 0 => simp [r] | 1 => simp [r] | 2 => simp [r]
    have hnr : ‖r t‖ = (1 - t / 2) ^ 2 := by
      rw [hr_eq, norm_toLp_fin3_unit_axis_mul _ _ (by norm_num), abs_of_nonneg (sq_nonneg _)]
    have hinn : inner ℝ (r t) (WithLp.toLp 2 ![0, 0, (1 : ℝ)]) = (1 - t / 2) ^ 2 := by
      simp [r, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    rw [hnr, hinn]; exact mul_le_of_le_one_right (sq_nonneg _) (Real.cos_le_one _)
  refine ⟨isPdg2007Feasible_iff.mpr ⟨by norm_num,
    (continuous_withLp_toLp (continuous_pi fun i ↦ by fin_cases i <;> fun_prop)).continuousOn,
    (continuous_withLp_toLp (continuous_pi fun i ↦ by fin_cases i <;> fun_prop)).continuousOn,
    by change ContinuousOn (fun t ↦ 4 * Real.exp (-t / 2)) (Icc 0 2); fun_prop,
    (continuous_withLp_toLp (continuous_pi fun i ↦ by fin_cases i <;> fun_prop)).intervalIntegrable
      0 2, ⟨∅, fun t _ ↦ hode t⟩, fun t _ ↦ by positivity, hT_ann, hgs, by simp [m],
    by ext i; fin_cases i <;> simp [r, r₀], by ext i; fin_cases i <;> simp [v, v₀],
    by ext i; fin_cases i <;> simp [r], by ext i; fin_cases i <;> simp [v]⟩, fun hbad ↦ ?_⟩
  have h0 := (isPdg2007Feasible_iff.mp hbad).2.2.2.2.2.2.2.1 0 ⟨le_rfl, by norm_num⟩
  rw [mem_thrustAnnulus_iff, norm_zero] at h0; linarith

/-- Feedback-feedforward closed-loop perturbation dynamics (`eq:2`). -/
theorem feedback_feedforward_perturbation_hasDerivAt {n m : Type*} [Fintype n] [Fintype m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {K : Matrix m n ℝ}
    {x xbar : ℝ → n → ℝ} {u ubar : ℝ → m → ℝ} {t : ℝ}
    (hx : HasDerivAt x (A *ᵥ x t + B *ᵥ u t) t)
    (hxbar : HasDerivAt xbar (A *ᵥ xbar t + B *ᵥ ubar t) t)
    (hu : u t = ubar t + K *ᵥ (x t - xbar t)) :
    HasDerivAt (fun s ↦ x s - xbar s) ((A + B * K) *ᵥ (x t - xbar t)) t := by
  refine (hx.sub hxbar).congr_deriv ?_
  rw [hu, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.add_mulVec, Matrix.mulVec_sub,
    Matrix.mulVec_sub]
  abel

end PoweredDescentGuidance

/-! ### Section 3.2: Rendezvous and Proximity Operations -/

section RendezvousAndProximity

/-- Feasibility predicate for Rendezvous and Proximity Operations (`problem:rendezvous`) with
repaired terminal velocity condition `HasDerivAt r (rHat' tf) tf` (`eq:rendezvous_h`). -/
def IsRendezvousFeasible (μ α ρ γ tf m₀ : ℝ) (r₀ v₀ : EuclideanSpace ℝ (Fin 3))
    (rHat rHat' n : ℝ → EuclideanSpace ℝ (Fin 3)) (B : ℝ → Set (EuclideanSpace ℝ (Fin 3)))
    (r v T : ℝ → EuclideanSpace ℝ (Fin 3)) (m : ℝ → ℝ) : Prop :=
  0 ≤ tf ∧ ContinuousOn r (Icc 0 tf) ∧ ContinuousOn v (Icc 0 tf) ∧ ContinuousOn m (Icc 0 tf) ∧
    IntervalIntegrable T volume 0 tf ∧ (∀ t ∈ Icc 0 tf, r t ≠ 0) ∧ (∀ t ∈ Icc 0 tf, 0 < m t) ∧
    (∀ t ∈ Icc 0 tf, HasDerivAt r (v t) t) ∧
    (∃ F : Finset ℝ, ∀ t ∈ Ioo 0 tf \ (F : Set ℝ),
      HasDerivAt v (-(μ * (‖r t‖ ^ 3)⁻¹) • r t + (m t)⁻¹ • T t) t ∧
      HasDerivAt m (-(α * ‖T t‖)) t) ∧
    (∀ t ∈ Icc 0 tf, ‖T t‖ ≤ ρ) ∧ (∀ t ∈ Icc 0 tf, r t ∉ B t) ∧
    (∀ t ∈ Icc 0 tf, ‖r t - rHat t‖ * Real.cos γ ≤ inner ℝ (r t - rHat t) (n t)) ∧
    m 0 = m₀ ∧ r 0 = r₀ ∧ v 0 = v₀ ∧ r tf = rHat tf ∧ HasDerivAt r (rHat' tf) tf
lemma isRendezvousFeasible_def : IsRendezvousFeasible =
    fun μ α ρ γ tf m₀ r₀ v₀ rHat rHat' n B r v T m ↦ 0 ≤ tf ∧ ContinuousOn r (Icc 0 tf) ∧
      ContinuousOn v (Icc 0 tf) ∧ ContinuousOn m (Icc 0 tf) ∧
      IntervalIntegrable T volume 0 tf ∧ (∀ t ∈ Icc 0 tf, r t ≠ 0) ∧
      (∀ t ∈ Icc 0 tf, 0 < m t) ∧ (∀ t ∈ Icc 0 tf, HasDerivAt r (v t) t) ∧
      (∃ F : Finset ℝ, ∀ t ∈ Ioo 0 tf \ (F : Set ℝ),
        HasDerivAt v (-(μ * (‖r t‖ ^ 3)⁻¹) • r t + (m t)⁻¹ • T t) t ∧
        HasDerivAt m (-(α * ‖T t‖)) t) ∧
      (∀ t ∈ Icc 0 tf, ‖T t‖ ≤ ρ) ∧ (∀ t ∈ Icc 0 tf, r t ∉ B t) ∧
      (∀ t ∈ Icc 0 tf, ‖r t - rHat t‖ * Real.cos γ ≤ inner ℝ (r t - rHat t) (n t)) ∧
      m 0 = m₀ ∧ r 0 = r₀ ∧ v 0 = v₀ ∧ r tf = rHat tf ∧ HasDerivAt r (rHat' tf) tf := by rfl
@[simp, grind =] lemma isRendezvousFeasible_iff {μ α ρ γ tf m₀ : ℝ}
    {r₀ v₀ : EuclideanSpace ℝ (Fin 3)} {rHat rHat' n : ℝ → EuclideanSpace ℝ (Fin 3)}
    {B : ℝ → Set (EuclideanSpace ℝ (Fin 3))} {r v T : ℝ → EuclideanSpace ℝ (Fin 3)} {m : ℝ → ℝ} :
    IsRendezvousFeasible μ α ρ γ tf m₀ r₀ v₀ rHat rHat' n B r v T m ↔
      0 ≤ tf ∧ ContinuousOn r (Icc 0 tf) ∧ ContinuousOn v (Icc 0 tf) ∧
      ContinuousOn m (Icc 0 tf) ∧ IntervalIntegrable T volume 0 tf ∧
      (∀ t ∈ Icc 0 tf, r t ≠ 0) ∧ (∀ t ∈ Icc 0 tf, 0 < m t) ∧
      (∀ t ∈ Icc 0 tf, HasDerivAt r (v t) t) ∧
      (∃ F : Finset ℝ, ∀ t ∈ Ioo 0 tf \ (F : Set ℝ),
        HasDerivAt v (-(μ * (‖r t‖ ^ 3)⁻¹) • r t + (m t)⁻¹ • T t) t ∧
        HasDerivAt m (-(α * ‖T t‖)) t) ∧
      (∀ t ∈ Icc 0 tf, ‖T t‖ ≤ ρ) ∧ (∀ t ∈ Icc 0 tf, r t ∉ B t) ∧
      (∀ t ∈ Icc 0 tf, ‖r t - rHat t‖ * Real.cos γ ≤ inner ℝ (r t - rHat t) (n t)) ∧
      m 0 = m₀ ∧ r 0 = r₀ ∧ v 0 = v₀ ∧ r tf = rHat tf ∧ HasDerivAt r (rHat' tf) tf := Iff.rfl

/-- Every feasible trajectory of `Dynamics.IsRendezvousFeasible` satisfies `v tf = rHat' tf`. -/
theorem isRendezvousFeasible_terminal_vel_eq {μ α ρ γ tf m₀ : ℝ}
    {r₀ v₀ : EuclideanSpace ℝ (Fin 3)} {rHat rHat' n : ℝ → EuclideanSpace ℝ (Fin 3)}
    {B : ℝ → Set (EuclideanSpace ℝ (Fin 3))} {r v T : ℝ → EuclideanSpace ℝ (Fin 3)}
    {m : ℝ → ℝ} (h : IsRendezvousFeasible μ α ρ γ tf m₀ r₀ v₀ rHat rHat' n B r v T m) :
    v tf = rHat' tf := by
  rcases isRendezvousFeasible_iff.mp h with
    ⟨htf, _, _, _, _, _, _, hr_deriv, _, _, _, _, _, _, _, _, hr_term⟩
  exact (hr_deriv tf ⟨htf, le_rfl⟩).unique hr_term

/-- Obstruction witness explaining the `eq:rendezvous_h` erratum repair. -/
theorem rendezvous_unrepaired_terminal_conflict {tf : ℝ}
    {rHat rHat' : ℝ → EuclideanSpace ℝ (Fin 3)} (hne : rHat tf ≠ rHat' tf)
    {r v : ℝ → EuclideanSpace ℝ (Fin 3)} (hv : HasDerivAt r (v tf) tf)
    (hrep : HasDerivAt r (rHat' tf) tf) :
    v tf ≠ rHat tf := fun hbad ↦ hne (hbad.symm.trans (hv.unique hrep))

/-- Concrete non-vacuous hover-rendezvous witness for `Dynamics.IsRendezvousFeasible`. -/
theorem rendezvous_hover_witness :
    let rHat : ℝ → EuclideanSpace ℝ (Fin 3) := fun _ ↦ WithLp.toLp 2 ![1, 0, 0]
    let rHat' : ℝ → EuclideanSpace ℝ (Fin 3) := fun _ ↦ 0
    let n : ℝ → EuclideanSpace ℝ (Fin 3) := fun _ ↦ WithLp.toLp 2 ![1, 0, 0]
    let B : ℝ → Set (EuclideanSpace ℝ (Fin 3)) := fun _ ↦ Metric.closedBall 0 (1 / 2)
    let m : ℝ → ℝ := fun t ↦ 2 * Real.exp (-t)
    let T : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ WithLp.toLp 2 ![2 * Real.exp (-t), 0, 0]
    IsRendezvousFeasible 1 1 2 (Real.pi / 4) 1 2 (WithLp.toLp 2 ![1, 0, 0]) 0 rHat rHat' n B
      rHat rHat' T m ∧ rHat 1 ≠ rHat' 1 := by
  intro rHat rHat' n B m T
  have hnorm_e1 : ‖(WithLp.toLp 2 ![1, 0, 0] : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
    simpa using norm_toLp_fin3_unit_axis_mul 1 ![1, 0, 0] (by norm_num)
  have hnorm_T : ∀ t : ℝ, ‖T t‖ = 2 * Real.exp (-t) := fun t ↦ by
    simpa [T, abs_of_pos (by positivity : 0 < 2 * Real.exp (-t))] using
      norm_toLp_fin3_unit_axis_mul (2 * Real.exp (-t)) ![1, 0, 0] (by norm_num)
  refine ⟨isRendezvousFeasible_iff.mpr ⟨zero_le_one, continuousOn_const, continuousOn_const,
    by change ContinuousOn (fun t ↦ 2 * Real.exp (-t)) (Icc 0 1); fun_prop,
    (continuous_withLp_toLp (continuous_pi fun i ↦ by fin_cases i <;> fun_prop)).intervalIntegrable
      0 1,
    fun t _ h0 ↦ by
      have h1 := congr_arg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) h0; simp [rHat] at h1,
    fun t _ ↦ by positivity, fun t _ ↦ hasDerivAt_const t (WithLp.toLp 2 ![1, 0, 0]),
    ⟨∅, fun t _ ↦ ⟨?_, ?_⟩⟩, fun t ht ↦ ?_, fun t _ hmem ↦ ?_, fun t _ ↦ by simp [rHat],
    by simp [m], rfl, rfl, rfl, hasDerivAt_const 1 (WithLp.toLp 2 ![1, 0, 0])⟩, fun h0 ↦ ?_⟩
  · refine (hasDerivAt_const t (0 : EuclideanSpace ℝ (Fin 3))).congr_deriv ?_
    ext i; match i with
    | 0 => simp [rHat, hnorm_e1, m, T]; field_simp [(Real.exp_pos (-t)).ne']; ring
    | 1 => simp [rHat, m, T]
    | 2 => simp [rHat, m, T]
  · refine (((hasDerivAt_exp_neg_mul 1 t).const_mul 2).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ by dsimp only [m]; rw [one_mul])).congr_deriv ?_
    rw [hnorm_T t, one_mul]; ring
  · rw [hnorm_T t]; linarith [Real.exp_le_one_iff.mpr (by linarith [ht.1] : -t ≤ 0)]
  · rw [Metric.mem_closedBall, dist_zero_right, hnorm_e1] at hmem; norm_num at hmem
  · have h1 := congr_arg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) h0; simp [rHat, rHat'] at h1

/-- **Clohessy–Wiltshire relative motion link (`problem:rendezvous`)**: ZOH trajectory
equivalence and full column rank `3` of `cwControlMat γ mS Δt` for `0 < γ * Δt < 2 * π`. -/
theorem cw_rendezvous_zoh_dynamics {γ mS Δt : ℝ} (hγ : γ ≠ 0) (hm : mS ≠ 0)
    (hw₀ : 0 < γ * Δt) (hw : γ * Δt < 2 * Real.pi) (t₀ : ℝ) (x₀ : Fin 6 → ℝ) (u : Fin 3 → ℝ) :
    let x := fun s ↦ cwSTM γ (s - t₀) *ᵥ x₀ + cwControlMat γ mS (s - t₀) *ᵥ u
    x t₀ = x₀ ∧ (∀ t : ℝ, HasDerivAt x (cwGenerator γ *ᵥ x t + cwThrustInputMat mS *ᵥ u) t) ∧
      x (t₀ + Δt) = cwSTM γ Δt *ᵥ x₀ + cwControlMat γ mS Δt *ᵥ u ∧
      (∀ y : ℝ → Fin 6 → ℝ, y t₀ = x₀ → (∀ s ∈ uIcc t₀ (t₀ + Δt),
        HasDerivAt y (cwGenerator γ *ᵥ y s + cwThrustInputMat mS *ᵥ u) s) →
        y (t₀ + Δt) = x (t₀ + Δt)) ∧
      (cwControlMat γ mS Δt).rank = 3 ∧ Function.Injective (cwControlMat γ mS Δt).mulVec := by
  intro x
  refine ⟨by simp [x, cwSTM_zero, cwControlMat_zero],
    fun t ↦ hasDerivAt_cwSampledTrajectory hγ mS t₀ x₀ u t, by simp [x],
    fun y hy0 hyode ↦ by rw [cw_sampled_data_trajectory hγ hyode, hy0]; simp [x],
    rank_cwControlMat hm hw₀ hw, cwControlMat_mulVec_injective hm hw₀ hw⟩

/-- Multi-step ZOH propagation in the circular LVLH frame (`problem:rendezvous`). -/
theorem cw_rendezvous_multistep_zoh {γ mS Δt : ℝ} (hγ : γ ≠ 0) (t₀ : ℝ)
    (x : ℝ → Fin 6 → ℝ) (uSeq : ℕ → Fin 3 → ℝ)
    (hsteps : ∀ k : ℕ, ∀ s ∈ uIcc (t₀ + k * Δt) (t₀ + (k + 1) * Δt),
      HasDerivAt x (cwGenerator γ *ᵥ x s + cwThrustInputMat mS *ᵥ uSeq k) s) :
    ∀ k : ℕ, x (t₀ + k * Δt) =
      Matrix.controlTrajectory (cwSTM γ Δt) (cwControlMat γ mS Δt) (x t₀) uSeq k := by
  intro k; induction k with
  | zero => rw [Nat.cast_zero, zero_mul, add_zero, Matrix.controlTrajectory_zero]
  | succ k ih =>
    have hstep : t₀ + (k : ℝ) * Δt + Δt = t₀ + ((k + 1 : ℕ) : ℝ) * Δt := by push_cast; ring
    have hstep' : t₀ + (k : ℝ) * Δt + Δt = t₀ + ((k : ℝ) + 1) * Δt := by ring
    have hode_k : ∀ s ∈ uIcc (t₀ + (k : ℝ) * Δt) ((t₀ + (k : ℝ) * Δt) + Δt),
        HasDerivAt x (cwGenerator γ *ᵥ x s + cwThrustInputMat mS *ᵥ uSeq k) s := fun s hs ↦
      hsteps k s (hstep' ▸ hs)
    rw [← hstep, cw_sampled_data_trajectory hγ hode_k, ih, Matrix.controlTrajectory_succ]

/-- Halfspace keep-out soundness (`eq:inclusion`): if `r ∈ H` and `H ∩ B = ∅`, then `r ∉ B`. -/
theorem halfspace_collision_avoidance {E : Type*} {r : E} {H B : Set E}
    (hr : r ∈ H) (hdisj : H ∩ B = ∅) : r ∉ B :=
  disjoint_left.mp (disjoint_iff_inter_eq_empty.mpr hdisj) hr

/-- Ellipsoidal keep-out zone `{x | (x - c) ⬝ᵥ (P *ᵥ (x - c)) ≤ 1}`. -/
def ellipsoidKeepOut {n : Type*} [Fintype n] (P : Matrix n n ℝ) (c : n → ℝ) : Set (n → ℝ) :=
  {x | (x - c) ⬝ᵥ (P *ᵥ (x - c)) ≤ 1}
lemma ellipsoidKeepOut_def {n : Type*} [Fintype n] (P : Matrix n n ℝ) (c : n → ℝ) :
    ellipsoidKeepOut P c = {x | (x - c) ⬝ᵥ (P *ᵥ (x - c)) ≤ 1} := by rfl
@[simp, grind =] lemma mem_ellipsoidKeepOut_iff {n : Type*} [Fintype n] {P : Matrix n n ℝ}
    {c x : n → ℝ} : x ∈ ellipsoidKeepOut P c ↔ (x - c) ⬝ᵥ (P *ᵥ (x - c)) ≤ 1 := Iff.rfl

/-- Cauchy–Schwarz inequality for a real positive semidefinite matrix `P`. -/
theorem cauchy_schwarz_posSemidef {n : Type*} [Fintype n] {P : Matrix n n ℝ}
    (hP : P.PosSemidef) (u w : n → ℝ) :
    (u ⬝ᵥ (P *ᵥ w)) ^ 2 ≤ (u ⬝ᵥ (P *ᵥ u)) * (w ⬝ᵥ (P *ᵥ w)) := by
  have hPsymm := Matrix.isHermitian_iff_isSymm.mp hP.isHermitian
  have hsymm : u ⬝ᵥ (P *ᵥ w) = w ⬝ᵥ (P *ᵥ u) := by
    rw [Matrix.dotProduct_mulVec, ← hPsymm.eq, Matrix.vecMul_transpose, dotProduct_comm, hPsymm.eq]
  let a := w ⬝ᵥ (P *ᵥ w); let b := u ⬝ᵥ (P *ᵥ w); let d := u ⬝ᵥ (P *ᵥ u)
  have ha0 : 0 ≤ a := by simpa [a, star_trivial] using hP.dotProduct_mulVec_nonneg w
  have hd0 : 0 ≤ d := by simpa [d, star_trivial] using hP.dotProduct_mulVec_nonneg u
  have hquad : ∀ t : ℝ, 0 ≤ d - 2 * t * b + t ^ 2 * a := fun t ↦ by
    have hnn : 0 ≤ (u - t • w) ⬝ᵥ (P *ᵥ (u - t • w)) := by
      simpa [star_trivial] using hP.dotProduct_mulVec_nonneg (u - t • w)
    simp_rw [Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
      dotProduct_smul, smul_eq_mul] at hnn
    dsimp only [a, b, d]; rw [hsymm] at hnn ⊢
    linarith [hnn, show t * (t * (w ⬝ᵥ (P *ᵥ w))) = t ^ 2 * (w ⬝ᵥ (P *ᵥ w)) by ring]
  rcases eq_or_lt_of_le ha0 with ha_eq | ha_pos
  · have hb0 : b = 0 := by
      by_contra hne; have hneg := hquad ((d + 1) / (2 * b))
      have hcalc : d - 2 * ((d + 1) / (2 * b)) * b + ((d + 1) / (2 * b)) ^ 2 * a = -1 := by
        rw [← ha_eq]; field_simp [hne]; ring
      linarith
    change b ^ 2 ≤ d * a; rw [hb0, zero_pow two_ne_zero]; exact mul_nonneg hd0 ha0
  · have hvec := hquad (b / a)
    have hcalc : d - 2 * (b / a) * b + (b / a) ^ 2 * a = (d * a - b ^ 2) / a := by
      field_simp [ha_pos.ne']; ring
    rw [hcalc, div_nonneg_iff] at hvec; rcases hvec with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith

/-- **Supporting tangent hyperplane theorem for ellipsoidal keep-out zones (`eq:inclusion`)**. -/
theorem ellipsoid_supporting_halfspace_sound {n : Type*} [Fintype n] {P : Matrix n n ℝ}
    (hP : P.PosSemidef) {c x₀ : n → ℝ} (hx₀ : (x₀ - c) ⬝ᵥ (P *ᵥ (x₀ - c)) = 1) :
    let H : Set (n → ℝ) := {x | 1 < (x - c) ⬝ᵥ (P *ᵥ (x₀ - c))}
    (∀ x ∈ ellipsoidKeepOut P c, (x - c) ⬝ᵥ (P *ᵥ (x₀ - c)) ≤ 1) ∧
      (P.PosDef → ∀ x ∈ ellipsoidKeepOut P c, (x - c) ⬝ᵥ (P *ᵥ (x₀ - c)) = 1 ↔ x = x₀) ∧
      H ∩ ellipsoidKeepOut P c = ∅ ∧ ∀ r ∈ H, r ∉ ellipsoidKeepOut P c := by
  intro H
  have hle : ∀ x ∈ ellipsoidKeepOut P c, (x - c) ⬝ᵥ (P *ᵥ (x₀ - c)) ≤ 1 := fun x hx ↦ by
    have hcs := cauchy_schwarz_posSemidef hP (x - c) (x₀ - c); rw [hx₀, mul_one] at hcs
    exact (abs_le_of_sq_le_sq' (hcs.trans (by simpa using mem_ellipsoidKeepOut_iff.mp hx))
      zero_le_one).2
  have heq_iff : P.PosDef → ∀ x ∈ ellipsoidKeepOut P c,
      (x - c) ⬝ᵥ (P *ᵥ (x₀ - c)) = 1 ↔ x = x₀ := fun hPdef x hx ↦ by
    refine ⟨fun heq ↦ ?_, fun hxx ↦ by rw [hxx, hx₀]⟩
    have hPsymm := Matrix.isHermitian_iff_isSymm.mp hP.isHermitian
    have hsymm : (x - c) ⬝ᵥ (P *ᵥ (x₀ - c)) = (x₀ - c) ⬝ᵥ (P *ᵥ (x - c)) := by
      rw [Matrix.dotProduct_mulVec, ← hPsymm.eq, Matrix.vecMul_transpose, dotProduct_comm,
        hPsymm.eq]
    have hdiff_le : (x - x₀) ⬝ᵥ (P *ᵥ (x - x₀)) ≤ 0 := by
      rw [show x - x₀ = (x - c) - (x₀ - c) by abel, Matrix.mulVec_sub, sub_dotProduct,
        dotProduct_sub, dotProduct_sub, ← hsymm, heq, hx₀]
      linarith [mem_ellipsoidKeepOut_iff.mp hx]
    by_contra hne
    have hpos : 0 < (x - x₀) ⬝ᵥ (P *ᵥ (x - x₀)) := by
      simpa [star_trivial] using hPdef.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
    linarith
  have hdisj : H ∩ ellipsoidKeepOut P c = ∅ := by
    ext x; simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
    intro hxH hxB; have := hle x hxB; change 1 < (x - c) ⬝ᵥ (P *ᵥ (x₀ - c)) at hxH; linarith
  exact ⟨hle, heq_iff, hdisj, fun r hr ↦ halfspace_collision_avoidance hr hdisj⟩

/-- **External-point tangent hyperplane soundness (`eq:inclusion`)**. -/
theorem ellipsoid_external_halfspace_sound {n : Type*} [Fintype n] {P : Matrix n n ℝ}
    (hP : P.PosSemidef) {c x₀ : n → ℝ} (hq₀ : 1 < (x₀ - c) ⬝ᵥ (P *ᵥ (x₀ - c))) :
    let q₀ : ℝ := (x₀ - c) ⬝ᵥ (P *ᵥ (x₀ - c))
    let H : Set (n → ℝ) := {x | Real.sqrt q₀ < (x - c) ⬝ᵥ (P *ᵥ (x₀ - c))}
    let Hc : Set (n → ℝ) := {x | q₀ ≤ (x - c) ⬝ᵥ (P *ᵥ (x₀ - c))}
    x₀ ∈ H ∧ x₀ ∈ Hc ∧ H ∩ ellipsoidKeepOut P c = ∅ ∧ Hc ∩ ellipsoidKeepOut P c = ∅ := by
  intro q₀ H Hc
  have hsqrt_lt : Real.sqrt q₀ < q₀ := by rw [Real.sqrt_lt' (by linarith)]; nlinarith
  have hbound : ∀ x ∈ ellipsoidKeepOut P c, (x - c) ⬝ᵥ (P *ᵥ (x₀ - c)) ≤ Real.sqrt q₀ := by
    intro x hx; have hcs := cauchy_schwarz_posSemidef hP (x - c) (x₀ - c)
    have hx' := mem_ellipsoidKeepOut_iff.mp hx
    have hsq : ((x - c) ⬝ᵥ (P *ᵥ (x₀ - c))) ^ 2 ≤ Real.sqrt q₀ ^ 2 := by
      rw [Real.sq_sqrt (by linarith)]; nlinarith
    exact (abs_le_of_sq_le_sq' hsq (Real.sqrt_nonneg q₀)).2
  have hdisj : H ∩ ellipsoidKeepOut P c = ∅ := by
    ext x; simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
    intro hxH hxB; have := hbound x hxB
    change Real.sqrt q₀ < (x - c) ⬝ᵥ (P *ᵥ (x₀ - c)) at hxH; linarith
  have hdisj_c : Hc ∩ ellipsoidKeepOut P c = ∅ := by
    ext x; simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
    intro hxH hxB; have := hbound x hxB
    change q₀ ≤ (x - c) ⬝ᵥ (P *ᵥ (x₀ - c)) at hxH; linarith
  exact ⟨hsqrt_lt, show q₀ ≤ q₀ from le_rfl, hdisj, hdisj_c⟩

/-- Concrete 3D ellipsoidal keep-out witness in `Fin 3 → ℝ`. -/
theorem ellipsoid_keepOut_fin3_witness :
    let P : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 4, 9]
    let B := ellipsoidKeepOut P 0
    let x₀ : Fin 3 → ℝ := ![1, 0, 0]; let r : Fin 3 → ℝ := ![2, 0, 0]
    P.PosDef ∧ x₀ ∈ B ∧ (x₀ - 0) ⬝ᵥ (P *ᵥ (x₀ - 0)) = 1 ∧
      1 < (r - 0) ⬝ᵥ (P *ᵥ (x₀ - 0)) ∧ r ∉ B := by
  intro P B x₀ r
  have hP : P.PosDef := Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hx₀_q : (x₀ - 0) ⬝ᵥ (P *ᵥ (x₀ - 0)) = 1 := by
    simp [P, x₀, dotProduct, Fin.sum_univ_three, Matrix.mulVec_diagonal]
  have hsup := ellipsoid_supporting_halfspace_sound hP.posSemidef hx₀_q
  have hr_mem : r ∈ ({x | 1 < (x - 0) ⬝ᵥ (P *ᵥ (x₀ - 0))} : Set (Fin 3 → ℝ)) := by
    change 1 < (r - 0) ⬝ᵥ (P *ᵥ (x₀ - 0))
    simp [P, x₀, r, dotProduct, Fin.sum_univ_three, Matrix.mulVec_diagonal]
  exact ⟨hP, mem_ellipsoidKeepOut_iff.mpr hx₀_q.le, hx₀_q, hr_mem, hsup.2.2.2 r hr_mem⟩

/-- Impulsive minimum impulse-bit (`MIB`) admissibility predicate (`eq:impulse`). -/
def isImpulseAdmissible (Δv dvMin dvMax : ℝ) : Prop := Δv = 0 ∨ (dvMin ≤ Δv ∧ Δv ≤ dvMax)
lemma isImpulseAdmissible_def :
    isImpulseAdmissible = fun Δv dvMin dvMax ↦ Δv = 0 ∨ (dvMin ≤ Δv ∧ Δv ≤ dvMax) := by rfl
@[simp, grind =] lemma isImpulseAdmissible_iff {Δv dvMin dvMax : ℝ} :
    isImpulseAdmissible Δv dvMin dvMax ↔ Δv = 0 ∨ (dvMin ≤ Δv ∧ Δv ≤ dvMax) := Iff.rfl

/-- Big-$M$ `MILP` encoding of `Dynamics.isImpulseAdmissible`. -/
def isImpulseMilp (Δv dvMin dvMax ζ : ℝ) : Prop :=
  Optimization.IsBinary ζ ∧ Δv ≤ ζ * dvMax ∧ ζ * dvMin ≤ Δv
lemma isImpulseMilp_def : isImpulseMilp =
    fun Δv dvMin dvMax ζ ↦ Optimization.IsBinary ζ ∧ Δv ≤ ζ * dvMax ∧ ζ * dvMin ≤ Δv := by rfl
@[simp, grind =] lemma isImpulseMilp_iff {Δv dvMin dvMax ζ : ℝ} :
    isImpulseMilp Δv dvMin dvMax ζ ↔
      Optimization.IsBinary ζ ∧ Δv ≤ ζ * dvMax ∧ ζ * dvMin ≤ Δv := Iff.rfl

/-- Continuous polynomial (`NLP`) encoding of `Dynamics.isImpulseAdmissible`. -/
def isImpulseNlp (Δv dvMin dvMax : ℝ) : Prop := 0 ≤ Δv * (Δv - dvMin) ∧ 0 ≤ Δv ∧ Δv ≤ dvMax
lemma isImpulseNlp_def :
    isImpulseNlp = fun Δv dvMin dvMax ↦ 0 ≤ Δv * (Δv - dvMin) ∧ 0 ≤ Δv ∧ Δv ≤ dvMax := by rfl
@[simp, grind =] lemma isImpulseNlp_iff {Δv dvMin dvMax : ℝ} :
    isImpulseNlp Δv dvMin dvMax ↔ 0 ≤ Δv * (Δv - dvMin) ∧ 0 ≤ Δv ∧ Δv ≤ dvMax := Iff.rfl

/-- Exact equivalence between `Dynamics.isImpulseAdmissible` and its Big-$M$ `MILP` encoding. -/
theorem isImpulseAdmissible_iff_exists_milp (Δv dvMin dvMax : ℝ) :
    (isImpulseAdmissible Δv dvMin dvMax ↔ ∃ ζ : ℝ, isImpulseMilp Δv dvMin dvMax ζ) ∧
      (0 < dvMin → isImpulseAdmissible Δv dvMin dvMax →
        ∃! ζ : ℝ, isImpulseMilp Δv dvMin dvMax ζ) := by
  have heq : isImpulseAdmissible Δv dvMin dvMax ↔ ∃ ζ : ℝ, isImpulseMilp Δv dvMin dvMax ζ := by
    rw [isImpulseAdmissible_iff]; refine ⟨?_, fun ⟨ζ, hζ, hhi, hlo⟩ ↦ ?_⟩
    · rintro (rfl | ⟨_, _⟩)
      · exact ⟨0, Optimization.isBinary_zero, by norm_num, by norm_num⟩
      · exact ⟨1, Optimization.isBinary_one, by linarith, by linarith⟩
    · rcases Optimization.isBinary_iff ζ |>.mp hζ with rfl | rfl
      · left; linarith
      · right; exact ⟨by linarith, by linarith⟩
  refine ⟨heq, fun hpos hadm ↦ ?_⟩
  rcases isImpulseAdmissible_iff.mp hadm with rfl | ⟨_, _⟩
  · refine ⟨0, ⟨Optimization.isBinary_zero, by norm_num, by norm_num⟩, fun ζ hζ ↦ ?_⟩
    rcases Optimization.isBinary_iff ζ |>.mp hζ.1 with rfl | rfl <;> [rfl; linarith [hζ.2.2]]
  · refine ⟨1, ⟨Optimization.isBinary_one, by linarith, by linarith⟩, fun ζ hζ ↦ ?_⟩
    rcases Optimization.isBinary_iff ζ |>.mp hζ.1 with rfl | rfl <;> [linarith [hζ.2.1]; rfl]

/-- Exact equivalence between `Dynamics.isImpulseAdmissible` and `Dynamics.isImpulseNlp`. -/
theorem isImpulseAdmissible_iff_nlp {Δv dvMin dvMax : ℝ} (h0 : 0 ≤ dvMin) (hmax : 0 ≤ dvMax) :
    isImpulseAdmissible Δv dvMin dvMax ↔ isImpulseNlp Δv dvMin dvMax := by
  rw [isImpulseAdmissible_iff, isImpulseNlp_iff]
  refine ⟨?_, fun ⟨hprod, hnonneg, hle⟩ ↦ ?_⟩
  · rintro (rfl | ⟨h1, h2⟩)
    · exact ⟨by norm_num, le_rfl, hmax⟩
    · exact ⟨mul_nonneg (h0.trans h1) (sub_nonneg.mpr h1), h0.trans h1, h2⟩
  · rcases eq_or_lt_of_le hnonneg with rfl | hpos
    · exact Or.inl rfl
    · exact Or.inr ⟨by linarith [nonneg_of_mul_nonneg_right hprod hpos], hle⟩

/-- Nonconvexity of the impulsive MIB feasible set whenever `0 < dvMin ≤ dvMax`. -/
theorem not_convex_isImpulseAdmissible {dvMin dvMax : ℝ} (h0 : 0 < dvMin)
    (hminmax : dvMin ≤ dvMax) :
    ¬ Convex ℝ {Δv : ℝ | isImpulseAdmissible Δv dvMin dvMax} := by
  intro hconv
  have hmem := hconv (Or.inl rfl : (0 : ℝ) ∈ {Δv : ℝ | isImpulseAdmissible Δv dvMin dvMax})
    (Or.inr ⟨le_rfl, hminmax⟩ : dvMin ∈ {Δv : ℝ | isImpulseAdmissible Δv dvMin dvMax})
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [mem_ofPred_eq, smul_eq_mul, isImpulseAdmissible_iff] at hmem
  rcases hmem with hzero | ⟨hlo, _⟩ <;> linarith

/-- Concrete positive and negative witnesses for impulsive MIB constraints (`dvMin = 1`,
`dvMax = 3`). -/
theorem impulse_mib_witnesses :
    (isImpulseAdmissible 0 1 3 ∧ isImpulseMilp 0 1 3 0 ∧ isImpulseNlp 0 1 3) ∧
      (isImpulseAdmissible 2 1 3 ∧ isImpulseMilp 2 1 3 1 ∧ isImpulseNlp 2 1 3) ∧
      (¬ isImpulseAdmissible (1 / 2) 1 3 ∧ ¬ isImpulseNlp (1 / 2) 1 3 ∧
        ∀ ζ, ¬ isImpulseMilp (1 / 2) 1 3 ζ) := by
  simp only [isImpulseAdmissible_iff, isImpulseMilp_iff, isImpulseNlp_iff,
    Optimization.isBinary_iff]
  refine ⟨⟨Or.inl trivial, ⟨Or.inl trivial, by norm_num⟩, by norm_num, by norm_num⟩,
    ⟨Or.inr ⟨by norm_num, by norm_num⟩, ⟨Or.inr trivial, by norm_num, by norm_num⟩,
      by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, fun ζ h ↦ ?_⟩⟩
  rcases h.1 with rfl | rfl <;> linarith [h.2.1, h.2.2]

end RendezvousAndProximity

/-! ### Section 3.3: Small Body Landing -/

section SmallBodyLanding

/-- Feasibility predicate for Small Body Landing (`problem:smallbody`) in the rotating frame. -/
def IsSmallBodyFeasible (ω : EuclideanSpace ℝ (Fin 3))
    (g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (α ρMin ρMax γGs m₀ : ℝ) (r₀ v₀ rf n : EuclideanSpace ℝ (Fin 3))
    (tf : ℝ) (r v T : ℝ → EuclideanSpace ℝ (Fin 3)) (m : ℝ → ℝ) : Prop :=
  0 ≤ tf ∧ ContinuousOn r (Icc 0 tf) ∧ ContinuousOn v (Icc 0 tf) ∧ ContinuousOn m (Icc 0 tf) ∧
    IntervalIntegrable T volume 0 tf ∧ (∀ t ∈ Icc 0 tf, 0 < m t) ∧
    (∀ t ∈ Icc 0 tf, HasDerivAt r (v t) t) ∧
    (∃ F : Finset ℝ, ∀ t ∈ Ioo 0 tf \ (F : Set ℝ),
      HasDerivAt v (WithLp.toLp 2 (-(2 • (ω.ofLp ⨯₃ (v t).ofLp)) -
        (ω.ofLp ⨯₃ (ω.ofLp ⨯₃ (r t).ofLp))) + (m t)⁻¹ • T t + g (r t)) t ∧
      HasDerivAt m (-(α * ‖T t‖)) t) ∧
    (∀ t ∈ Icc 0 tf, T t ∈ thrustAnnulus (EuclideanSpace ℝ (Fin 3)) ρMin ρMax) ∧
    (∀ t ∈ Icc 0 tf, ‖r t - rf‖ * Real.cos γGs ≤ inner ℝ (r t - rf) n) ∧
    m 0 = m₀ ∧ r 0 = r₀ ∧ v 0 = v₀ ∧ r tf = rf ∧ v tf = 0
lemma isSmallBodyFeasible_def : IsSmallBodyFeasible =
    fun ω g α ρMin ρMax γGs m₀ r₀ v₀ rf n tf r v T m ↦ 0 ≤ tf ∧ ContinuousOn r (Icc 0 tf) ∧
      ContinuousOn v (Icc 0 tf) ∧ ContinuousOn m (Icc 0 tf) ∧ IntervalIntegrable T volume 0 tf ∧
      (∀ t ∈ Icc 0 tf, 0 < m t) ∧ (∀ t ∈ Icc 0 tf, HasDerivAt r (v t) t) ∧
      (∃ F : Finset ℝ, ∀ t ∈ Ioo 0 tf \ (F : Set ℝ),
        HasDerivAt v (WithLp.toLp 2 (-(2 • (ω.ofLp ⨯₃ (v t).ofLp)) -
          (ω.ofLp ⨯₃ (ω.ofLp ⨯₃ (r t).ofLp))) + (m t)⁻¹ • T t + g (r t)) t ∧
        HasDerivAt m (-(α * ‖T t‖)) t) ∧
      (∀ t ∈ Icc 0 tf, T t ∈ thrustAnnulus (EuclideanSpace ℝ (Fin 3)) ρMin ρMax) ∧
      (∀ t ∈ Icc 0 tf, ‖r t - rf‖ * Real.cos γGs ≤ inner ℝ (r t - rf) n) ∧
      m 0 = m₀ ∧ r 0 = r₀ ∧ v 0 = v₀ ∧ r tf = rf ∧ v tf = 0 := by rfl
@[simp, grind =] lemma isSmallBodyFeasible_iff {ω : EuclideanSpace ℝ (Fin 3)}
    {g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {α ρMin ρMax γGs m₀ tf : ℝ} {r₀ v₀ rf n : EuclideanSpace ℝ (Fin 3)}
    {r v T : ℝ → EuclideanSpace ℝ (Fin 3)} {m : ℝ → ℝ} :
    IsSmallBodyFeasible ω g α ρMin ρMax γGs m₀ r₀ v₀ rf n tf r v T m ↔ 0 ≤ tf ∧
      ContinuousOn r (Icc 0 tf) ∧ ContinuousOn v (Icc 0 tf) ∧ ContinuousOn m (Icc 0 tf) ∧
      IntervalIntegrable T volume 0 tf ∧ (∀ t ∈ Icc 0 tf, 0 < m t) ∧
      (∀ t ∈ Icc 0 tf, HasDerivAt r (v t) t) ∧
      (∃ F : Finset ℝ, ∀ t ∈ Ioo 0 tf \ (F : Set ℝ),
        HasDerivAt v (WithLp.toLp 2 (-(2 • (ω.ofLp ⨯₃ (v t).ofLp)) -
          (ω.ofLp ⨯₃ (ω.ofLp ⨯₃ (r t).ofLp))) + (m t)⁻¹ • T t + g (r t)) t ∧
        HasDerivAt m (-(α * ‖T t‖)) t) ∧
      (∀ t ∈ Icc 0 tf, T t ∈ thrustAnnulus (EuclideanSpace ℝ (Fin 3)) ρMin ρMax) ∧
      (∀ t ∈ Icc 0 tf, ‖r t - rf‖ * Real.cos γGs ≤ inner ℝ (r t - rf) n) ∧
      m 0 = m₀ ∧ r 0 = r₀ ∧ v 0 = v₀ ∧ r tf = rf ∧ v tf = 0 := Iff.rfl

/-- Rotating-frame transport velocity formula: `rI'(t) = R(t) *ᵥ (vB(t) + ω ⨯₃ rB(t))`. -/
theorem hasDerivAt_rotating_pos {R : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {ω : Fin 3 → ℝ}
    {rB vB : ℝ → Fin 3 → ℝ} {t : ℝ}
    (hR : HasDerivAt R (R t * TauCeti.crossProductMatrix ℝ ω) t)
    (hrB : HasDerivAt rB (vB t) t) :
    HasDerivAt (fun s ↦ R s *ᵥ rB s) (R t *ᵥ (vB t + ω ⨯₃ rB t)) t := by
  rw [hasDerivAt_pi]; intro i
  have hterm : ∀ j : Fin 3, HasDerivAt (fun s ↦ R s i j * rB s j)
      ((R t * TauCeti.crossProductMatrix ℝ ω) i j * rB t j + R t i j * vB t j) t :=
    fun j ↦ (hasDerivAt_pi.mp (hasDerivAt_pi.mp hR i) j).mul (hasDerivAt_pi.mp hrB j)
  change HasDerivAt (fun s ↦ ∑ j : Fin 3, R s i j * rB s j)
    ((R t *ᵥ (vB t + ω ⨯₃ rB t)) i) t
  refine (HasDerivAt.fun_sum fun j _ ↦ hterm j).congr_deriv ?_
  have hrhs : (R t *ᵥ (vB t + ω ⨯₃ rB t)) i =
      ((R t * TauCeti.crossProductMatrix ℝ ω) *ᵥ rB t) i + (R t *ᵥ vB t) i := by
    rw [Matrix.mulVec_add, add_comm, ← TauCeti.crossProductMatrix_mulVec (R := ℝ) ω (rB t),
      ← Matrix.mulVec_mulVec, Pi.add_apply]
  rw [hrhs]; simp only [Matrix.mulVec, dotProduct, Finset.sum_add_distrib]

/-- Rotating-frame transport acceleration formula (Coriolis + centrifugal terms). -/
theorem hasDerivAt_rotating_vel {R : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {ω : Fin 3 → ℝ}
    {rB vB aB : ℝ → Fin 3 → ℝ} {t : ℝ}
    (hR : HasDerivAt R (R t * TauCeti.crossProductMatrix ℝ ω) t)
    (hrB : HasDerivAt rB (vB t) t) (hvB : HasDerivAt vB (aB t) t) :
    HasDerivAt (fun s ↦ R s *ᵥ (vB s + ω ⨯₃ rB s))
      (R t *ᵥ (aB t + 2 • (ω ⨯₃ vB t) + ω ⨯₃ (ω ⨯₃ rB t))) t := by
  have hcross : HasDerivAt (fun s ↦ ω ⨯₃ rB s) (ω ⨯₃ vB t) t := by
    have hmat := (TauCeti.crossProductMatrix ℝ ω
      ).mulVecLin.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hrB
    simpa [Function.comp_def, TauCeti.crossProductMatrix_mulVec] using hmat
  have hw := hasDerivAt_rotating_pos (rB := fun s ↦ vB s + ω ⨯₃ rB s)
    (vB := fun s ↦ aB s + ω ⨯₃ vB s) hR (hvB.add hcross)
  have hcross_add : ω ⨯₃ (vB t + ω ⨯₃ rB t) = ω ⨯₃ vB t + ω ⨯₃ (ω ⨯₃ rB t) := by
    rw [← TauCeti.crossProductMatrix_mulVec (R := ℝ) ω (vB t + ω ⨯₃ rB t), Matrix.mulVec_add,
      TauCeti.crossProductMatrix_mulVec, TauCeti.crossProductMatrix_mulVec]
  refine hw.congr_deriv ?_; rw [hcross_add]; congr 1; ext i; simp [Pi.add_apply]; ring

/-- Equivalence between inertial Newtonian translational dynamics and rotating-frame dynamics
(`problem:smallbody`) when `R t ∈ SO(3)` and `R'(t) = R(t) * crossProductMatrix ℝ ω`. -/
theorem inertial_newtonian_iff_rotating_frame {R : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {ω : Fin 3 → ℝ}
    {rB vB aB TB gB : ℝ → Fin 3 → ℝ} {m : ℝ → ℝ} {t : ℝ}
    (hR_SO3 : R t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hR : HasDerivAt R (R t * TauCeti.crossProductMatrix ℝ ω) t)
    (hrB : HasDerivAt rB (vB t) t) (hvB : HasDerivAt vB (aB t) t) :
    HasDerivAt (fun s ↦ R s *ᵥ (vB s + ω ⨯₃ rB s)) (R t *ᵥ ((m t)⁻¹ • TB t + gB t)) t ↔
      aB t = -(2 • (ω ⨯₃ vB t)) - ω ⨯₃ (ω ⨯₃ rB t) + (m t)⁻¹ • TB t + gB t := by
  have hvI := hasDerivAt_rotating_vel hR hrB hvB
  have hRtR : (R t)ᵀ * R t = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp
    (Matrix.mem_specialOrthogonalGroup_iff.mp hR_SO3).1
  have hinj : Function.Injective (R t).mulVec := fun u v huv ↦ by
    simpa [Matrix.mulVec_mulVec, hRtR] using congr_arg (R t)ᵀ.mulVec huv
  refine ⟨fun hnewt ↦ ?_, fun hrot ↦ ?_⟩
  · have hvec := hinj (hvI.unique hnewt)
    ext i; have hi := congr_fun hvec i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
    linarith
  · refine hvI.congr_deriv ?_; congr 1; rw [hrot]; ext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Body-to-inertial `SO(3)` rotation curve `Quaternion.rotMatrix (Quaternion.axisAngle (Ω * t) u)`.
-/
noncomputable def axisAngleRotationCurve (Ω : ℝ) (u : Fin 3 → ℝ) (t : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ := Quaternion.rotMatrix (Quaternion.axisAngle (Ω * t) u)
lemma axisAngleRotationCurve_def : axisAngleRotationCurve =
    fun Ω u t ↦ Quaternion.rotMatrix (Quaternion.axisAngle (Ω * t) u) := by rfl
@[simp, grind =] lemma axisAngleRotationCurve_apply (Ω : ℝ) (u : Fin 3 → ℝ) (t : ℝ) :
    axisAngleRotationCurve Ω u t = Quaternion.rotMatrix (Quaternion.axisAngle (Ω * t) u) := by rfl

/-- For a unit axis `u` (`u ⬝ᵥ u = 1`), `Dynamics.axisAngleRotationCurve Ω u t` lies in `SO(3)`.
-/
theorem axisAngleRotationCurve_mem_specialOrthogonalGroup {u : Fin 3 → ℝ} (hu : u ⬝ᵥ u = 1)
    (Ω t : ℝ) : axisAngleRotationCurve Ω u t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  Quaternion.rotMatrix_mem_specialOrthogonalGroup (Quaternion.normSq_axisAngle hu (Ω * t))

/-- Attitude kinematic ODE for `Dynamics.axisAngleRotationCurve`. -/
theorem hasDerivAt_axisAngleRotationCurve {u : Fin 3 → ℝ} (hu : u ⬝ᵥ u = 1) (Ω t : ℝ) :
    HasDerivAt (axisAngleRotationCurve Ω u)
      (axisAngleRotationCurve Ω u t * TauCeti.crossProductMatrix ℝ (Ω • u)) t := by
  let q := fun s ↦ Quaternion.finFourLinearEquiv.symm (Quaternion.axisAngle (Ω * s) u)
  have hθ : HasDerivAt (fun s : ℝ ↦ Ω * s / 2) (Ω / 2) t :=
    (((hasDerivAt_id t).const_mul Ω).div_const 2).congr_deriv (by ring)
  have hu' : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by
    simpa [dotProduct, Fin.sum_univ_three, sq] using hu
  have hq : HasDerivAt q ((1 / 2 : ℝ) •
      (Quaternion.kinematicMatrix (Quaternion.finFourLinearEquiv (q t)) *ᵥ (Ω • u))) t := by
    rw [hasDerivAt_pi]; intro i; match i with
    | 0 =>
      refine (((Real.hasDerivAt_cos (Ω * t / 2)).comp t hθ).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s ↦ by simp [q])).congr_deriv ?_
      simp only [q, LinearEquiv.apply_symm_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec,
        dotProduct, Fin.sum_univ_three, Quaternion.kinematicMatrix_zero_zero,
        Quaternion.kinematicMatrix_zero_one, Quaternion.kinematicMatrix_zero_two,
        Quaternion.axisAngle_imI, Quaternion.axisAngle_imJ, Quaternion.axisAngle_imK]
      linear_combination (1 / 2 : ℝ) * Real.sin (Ω * t / 2) * Ω * hu'
    | 1 =>
      refine ((((Real.hasDerivAt_sin (Ω * t / 2)).comp t hθ).const_mul (u 0)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s ↦ by simp [q])).congr_deriv ?_
      simp [q, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
    | 2 =>
      refine ((((Real.hasDerivAt_sin (Ω * t / 2)).comp t hθ).const_mul (u 1)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s ↦ by simp [q])).congr_deriv ?_
      simp [q, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
    | 3 =>
      refine ((((Real.hasDerivAt_sin (Ω * t / 2)).comp t hθ).const_mul (u 2)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s ↦ by simp [q])).congr_deriv ?_
      simp [q, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
  have hrot := Quaternion.hasDerivAt_rotMatrix_of_kinematics hq
  simp only [q, LinearEquiv.apply_symm_apply] at hrot
  simpa only [← axisAngleRotationCurve_apply] using hrot

/-- Concrete nonzero-angular-velocity Coriolis + centrifugal witness (`ω = ![0, 0, 1]`). -/
theorem rotatingFrame_coriolis_witness :
    let ω : Fin 3 → ℝ := ![0, 0, 1]; let R := axisAngleRotationCurve 1 ω
    let rB : ℝ → Fin 3 → ℝ := fun t ↦ ![Real.cos t, -Real.sin t, 0]
    let vB : ℝ → Fin 3 → ℝ := fun t ↦ ![-Real.sin t, -Real.cos t, 0]
    let aB : ℝ → Fin 3 → ℝ := fun t ↦ ![-Real.cos t, Real.sin t, 0]
    (∀ t : ℝ, R t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) ∧
      (∀ t : ℝ, R t *ᵥ rB t = ![1, 0, 0]) ∧
      (∀ t : ℝ, HasDerivAt rB (vB t) t ∧ HasDerivAt vB (aB t) t) ∧
      (∀ t : ℝ, aB t = -(2 • (ω ⨯₃ vB t)) - ω ⨯₃ (ω ⨯₃ rB t)) ∧
      (2 • (ω ⨯₃ vB 0) ≠ 0 ∧ ω ⨯₃ (ω ⨯₃ rB 0) ≠ 0) := by
  intro ω R rB vB aB
  have hu : ω ⬝ᵥ ω = 1 := by simp [ω, dotProduct, Fin.sum_univ_three]
  have hR_so3 := fun t ↦ axisAngleRotationCurve_mem_specialOrthogonalGroup hu 1 t
  have hR_deriv : ∀ t : ℝ, HasDerivAt R (R t * TauCeti.crossProductMatrix ℝ ω) t := fun t ↦ by
    simpa [R, one_smul] using hasDerivAt_axisAngleRotationCurve hu 1 t
  have hrB_eq : ∀ t : ℝ, R t *ᵥ rB t = ![1, 0, 0] := fun t ↦ by
    dsimp only [R, rB]; rw [axisAngleRotationCurve_apply]
    rw [one_mul, Quaternion.rotMatrix_axisAngle_mulVec hu t ![Real.cos t, -Real.sin t, 0]]
    ext i; match i with
    | 0 => simp [ω, dotProduct, Fin.sum_univ_three, cross_apply]
           linear_combination Real.cos_sq_add_sin_sq t
    | 1 => simp [ω, dotProduct, Fin.sum_univ_three, cross_apply]; ring
    | 2 => simp [ω, dotProduct, Fin.sum_univ_three, cross_apply]
  have hderiv : ∀ t : ℝ, HasDerivAt rB (vB t) t ∧ HasDerivAt vB (aB t) t := fun t ↦ by
    refine ⟨hasDerivAt_pi.mpr fun i ↦ ?_, hasDerivAt_pi.mpr fun i ↦ ?_⟩
    · match i with
      | 0 => exact Real.hasDerivAt_cos t
      | 1 => exact (Real.hasDerivAt_sin t).neg
      | 2 => exact hasDerivAt_const t (0 : ℝ)
    · match i with
      | 0 => exact (Real.hasDerivAt_sin t).neg
      | 1 => exact (Real.hasDerivAt_cos t).neg.congr_deriv (by simp [aB])
      | 2 => exact hasDerivAt_const t (0 : ℝ)
  have hrot_eq : ∀ t : ℝ, aB t = -(2 • (ω ⨯₃ vB t)) - ω ⨯₃ (ω ⨯₃ rB t) := fun t ↦ by
    have hvI : HasDerivAt (fun s ↦ R s *ᵥ (vB s + ω ⨯₃ rB s)) 0 t := by
      have hpos : ∀ s : ℝ, R s *ᵥ (vB s + ω ⨯₃ rB s) = 0 := fun s ↦
        (hasDerivAt_rotating_pos (hR_deriv s) (hderiv s).1).unique
          ((hasDerivAt_const s (![1, 0, 0] : Fin 3 → ℝ)).congr_of_eventuallyEq
            (Filter.Eventually.of_forall hrB_eq))
      exact (hasDerivAt_const t (0 : Fin 3 → ℝ)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall hpos)
    simpa [R] using (inertial_newtonian_iff_rotating_frame (R := R) (TB := fun _ ↦ 0)
      (gB := fun _ ↦ 0) (m := fun _ ↦ 1) (hR_SO3 := hR_so3 t) (hR := hR_deriv t)
      (hrB := (hderiv t).1) (hvB := (hderiv t).2)).mp (by simpa [Matrix.mulVec_zero] using hvI)
  refine ⟨hR_so3, hrB_eq, hderiv, hrot_eq,
    fun h0 ↦ by have h := congr_fun h0 0; simp [ω, vB, cross_apply] at h,
    fun h0 ↦ by have h := congr_fun h0 0; simp [ω, rB, cross_apply] at h⟩

private noncomputable def sbPosB (t : ℝ) : Fin 3 → ℝ :=
  (1 - t) ^ 2 • ![Real.cos t, -Real.sin t, 0]
private noncomputable def sbVelB (t : ℝ) : Fin 3 → ℝ :=
  (-2 * (1 - t)) • ![Real.cos t, -Real.sin t, 0] +
    (1 - t) ^ 2 • ![-Real.sin t, -Real.cos t, 0]
private noncomputable def sbAccB (t : ℝ) : Fin 3 → ℝ :=
  2 • ![Real.cos t, -Real.sin t, 0] + (-4 * (1 - t)) • ![-Real.sin t, -Real.cos t, 0] +
    (1 - t) ^ 2 • ![-Real.cos t, Real.sin t, 0]

private lemma sb_derivatives (t : ℝ) :
    HasDerivAt sbPosB (sbVelB t) t ∧ HasDerivAt sbVelB (sbAccB t) t := by
  have hu : HasDerivAt (fun τ ↦ (![Real.cos τ, -Real.sin τ, 0] : Fin 3 → ℝ))
      ![-Real.sin t, -Real.cos t, 0] t := by
    rw [hasDerivAt_pi]; intro i; match i with
    | 0 => exact Real.hasDerivAt_cos t
    | 1 => exact (Real.hasDerivAt_sin t).neg
    | 2 => exact hasDerivAt_const t (0 : ℝ)
  have hv : HasDerivAt (fun τ ↦ (![-Real.sin τ, -Real.cos τ, 0] : Fin 3 → ℝ))
      ![-Real.cos t, Real.sin t, 0] t := by
    rw [hasDerivAt_pi]; intro i; match i with
    | 0 => exact (Real.hasDerivAt_sin t).neg
    | 1 => exact (Real.hasDerivAt_cos t).neg.congr_deriv (by simp)
    | 2 => exact hasDerivAt_const t (0 : ℝ)
  have hc : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ 2) (-2 * (1 - t)) t := by
    simpa using (hasDerivAt_one_sub_div_sq (a := 1) one_ne_zero t).congr_deriv (by ring)
  have hcp : HasDerivAt (fun s : ℝ ↦ -2 * (1 - s)) 2 t :=
    (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).const_mul (-2)).congr_deriv (by ring)
  refine ⟨fin3_smul_hasDerivAt hc hu, ((fin3_smul_hasDerivAt hcp hu).add
    (fin3_smul_hasDerivAt hc hv)).congr_deriv ?_⟩
  ext i; simp only [sbAccB, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

private lemma sb_continuous : Continuous sbPosB ∧ Continuous sbVelB ∧
    Continuous (fun t : ℝ ↦ (8 * Real.exp (-t)) • ![Real.cos t, -Real.sin t, 0]) := by
  refine ⟨continuous_pi fun i ↦ ?_, continuous_pi fun i ↦ ?_, continuous_pi fun i ↦ ?_⟩
  · fin_cases i <;> simp only [sbPosB, Pi.smul_apply, smul_eq_mul] <;> fun_prop
  · fin_cases i <;> simp only [sbVelB, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> fun_prop
  · fin_cases i <;> simp only [Pi.smul_apply, smul_eq_mul] <;> fun_prop

private lemma sb_hrot_ode (t : ℝ) :
    let ω : Fin 3 → ℝ := ![0, 0, 1]
    sbAccB t = -(2 • (ω ⨯₃ sbVelB t)) - ω ⨯₃ (ω ⨯₃ sbPosB t) +
      (4 * Real.exp (-t))⁻¹ • ((8 * Real.exp (-t)) • ![Real.cos t, -Real.sin t, 0]) := by
  intro ω; have hexp := (Real.exp_pos (-t)).ne'
  ext i; match i with
  | 0 => simp [ω, sbPosB, sbVelB, sbAccB, cross_apply]; field_simp [hexp]; ring
  | 1 => simp [ω, sbPosB, sbVelB, sbAccB, cross_apply]; field_simp [hexp]; ring
  | 2 => simp [ω, sbPosB, sbVelB, sbAccB, cross_apply]

/-- Concrete nonzero-angular-velocity (`ω = ![0, 0, 1]`) soft-landing witness for
`Dynamics.IsSmallBodyFeasible` (`problem:smallbody`) over `[0, 1]`. -/
theorem smallBody_landing_witness :
    let ω := WithLp.toLp 2 ![0, 0, (1 : ℝ)]; let n := WithLp.toLp 2 ![1, 0, (0 : ℝ)]
    let r : ℝ → EuclideanSpace ℝ (Fin 3) :=
      fun t ↦ WithLp.toLp 2 ((1 - t) ^ 2 • ![Real.cos t, -Real.sin t, 0])
    let v : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ WithLp.toLp 2
      ((-2 * (1 - t)) • ![Real.cos t, -Real.sin t, 0] +
        (1 - t) ^ 2 • ![-Real.sin t, -Real.cos t, 0])
    let m : ℝ → ℝ := fun t ↦ 4 * Real.exp (-t)
    let T : ℝ → EuclideanSpace ℝ (Fin 3) :=
      fun t ↦ WithLp.toLp 2 ((8 * Real.exp (-t)) • ![Real.cos t, -Real.sin t, 0])
    IsSmallBodyFeasible ω (fun _ ↦ 0) (1 / 2) 2 8 (Real.pi / 3) 4 (r 0) (v 0) 0 n 1 r v T m := by
  intro ω n r v m T
  have hcs1 : ∀ t : ℝ, Real.cos t ^ 2 + (-Real.sin t) ^ 2 + (0 : ℝ) ^ 2 = 1 := fun t ↦ by
    have := Real.cos_sq_add_sin_sq t; linarith
  have hnorm_T : ∀ t : ℝ, ‖T t‖ = 8 * Real.exp (-t) := fun t ↦ by
    simpa [T, abs_of_pos (by positivity : 0 < 8 * Real.exp (-t))] using
      norm_toLp_fin3_unit_axis_mul (8 * Real.exp (-t)) ![Real.cos t, -Real.sin t, 0] (hcs1 t)
  have hm_d : ∀ t : ℝ, HasDerivAt m (-(1 / 2 * ‖T t‖)) t := fun t ↦ by
    refine (((hasDerivAt_exp_neg_mul 1 t).const_mul 4).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ by dsimp only [m]; rw [one_mul])).congr_deriv ?_
    rw [hnorm_T t, one_mul]; ring
  have hT_ann : ∀ t ∈ Icc (0 : ℝ) 1,
      T t ∈ thrustAnnulus (EuclideanSpace ℝ (Fin 3)) 2 8 := fun t ht ↦ by
    rw [mem_thrustAnnulus_iff, hnorm_T t]
    have h1 := Real.exp_le_exp.mpr (by linarith [ht.2] : (-1 : ℝ) ≤ -t)
    have h2 := Real.exp_le_one_iff.mpr (by linarith [ht.1] : -t ≤ 0)
    exact ⟨by linarith [quarter_le_exp_neg_one], by linarith⟩
  have hgs : ∀ t ∈ Icc (0 : ℝ) 1, ‖r t - 0‖ * Real.cos (Real.pi / 3) ≤ inner ℝ (r t - 0) n :=
    fun t ht ↦ by
      have hnr : ‖r t - 0‖ = (1 - t) ^ 2 := by
        have h1 := norm_toLp_fin3_unit_axis_mul ((1 - t) ^ 2) ![Real.cos t, -Real.sin t, 0]
          (hcs1 t)
        rw [abs_of_nonneg (sq_nonneg (1 - t))] at h1; simpa only [r, sub_zero] using h1
      have hinn : inner ℝ (r t - 0) n = (1 - t) ^ 2 * Real.cos t := by
        simp [r, n, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
      have hcos_ge : Real.cos (Real.pi / 3) ≤ Real.cos t :=
        Real.cos_le_cos_of_nonneg_of_le_pi ht.1 (by linarith [Real.pi_pos])
          (by linarith [ht.2, Real.pi_gt_three])
      rw [hnr, hinn]; exact mul_le_mul_of_nonneg_left hcos_ge (sq_nonneg (1 - t))
  exact isSmallBodyFeasible_iff.mpr ⟨zero_le_one,
    (continuous_withLp_toLp sb_continuous.1).continuousOn,
    (continuous_withLp_toLp sb_continuous.2.1).continuousOn,
    by change ContinuousOn (fun t ↦ 4 * Real.exp (-t)) (Icc 0 1); fun_prop,
    (continuous_withLp_toLp sb_continuous.2.2).intervalIntegrable 0 1,
    fun t _ ↦ by positivity, fun t _ ↦ hasDerivAt_withLp_toLp (sb_derivatives t).1,
    ⟨∅, fun t _ ↦ ⟨(hasDerivAt_withLp_toLp (sb_derivatives t).2).congr_deriv (by
      have heq := congrArg (WithLp.toLp 2) (sb_hrot_ode t)
      change WithLp.toLp 2 (sbAccB t) = _
      rw [heq]; ext i
      dsimp only [ω, r, v, m, T, sbPosB, sbVelB]
      simp only [PiLp.add_apply, PiLp.smul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        add_zero]), hm_d t⟩⟩,
    hT_ann, hgs, by simp [m], rfl, rfl,
    by ext i; match i with | 0 => simp [r] | 1 => simp [r] | 2 => simp [r],
    by ext i; match i with | 0 => simp [v] | 1 => simp [v] | 2 => simp [v]⟩

end SmallBodyLanding

end Dynamics

end Papers.arxiv_2108_02335
