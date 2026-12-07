module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongjian Wang, Jack Xin, Zhiwen Zhang,
   "Convergence analysis of a Lagrangian numerical scheme in computing effective diffusivity of
   3D time-dependent flows", arXiv:2106.00953 (v1), https://arxiv.org/abs/2106.00953. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_00953.EffectiveDiffusivityLp

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Discrete Summation by Parts (lines 638–656) and Theorem 4.7 (`thm:boundness`)

This module formalizes the discrete martingale / summation-by-parts decomposition and the
uniform-in-`(N, n)` linear second-moment growth theorem from Section 4.4
(`sec:EstimateEffectiveDiffusivity`) of `TDFlows-JSCV6.tex`
(`arXiv:2106.00953v1`):

1. **One-step cell identity (line 638) & variance recurrence**:
   `integral_schemePath2D_mul_discreteCell2D_step` and `integral_sq_schemePath2D_succ`.
2. **Exact summation-by-parts identity (lines 651–656)**: `integral_sq_schemePath2D_eq`
   for both components `c = 0` and `c = 1`.
3. **Uniform corrector sup bound & Theorem 4.7 (`thm:boundness`, Eq. (52), line 623)**:
   `uniform_discreteCell_bound`, `theorem_4_3_comp`, `theorem_4_3_euclid`, and `theorem_4_3`.

## Main declarations

* `Papers.«arxiv-2106.00953».integral_schemePath2D_mul_discreteCell2D_step`
* `Papers.«arxiv-2106.00953».integral_sq_schemePath2D_succ`,
  `Papers.«arxiv-2106.00953».integral_sq_schemePath2D_eq`
* `Papers.«arxiv-2106.00953».uniform_discreteCell_bound`
* `Papers.«arxiv-2106.00953».theorem_4_3_comp`,
  `Papers.«arxiv-2106.00953».theorem_4_3_euclid`,
  `Papers.«arxiv-2106.00953».theorem_4_3`

## Source correspondence

* Compiled source `TDFlows-JSCV6.tex` (`arXiv:2106.00953v1`),
  Section 4.4 (`sec:EstimateEffectiveDiffusivity`), Theorem 4.7 (`thm:boundness`, Eq. (52),
  lines 620–667).

## Formalization notes

* Theorem 4.7 (Eq. (52), line 623) omits the condition $n \ge 1$ (since $n = 0$ divides by zero).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Function
open scoped ENNReal NNReal Real Topology

namespace Papers.arxiv_2106_00953

section DiscreteMomentsAndTheorem4_3

private abbrev probP2D : Measure (ℕ → Fin 2 → ℝ) :=
  Measure.infinitePi (fun _ : ℕ ↦ stdGaussian2D)

/-- **Eqn. `(638)`**: one-step identity along `schemePath2D` for
`discreteCell2D v σ N (driftAtStep v (1 / N) c)`. -/
theorem integral_schemePath2D_mul_discreteCell2D_step (v : VelocityField 2) {σ : ℝ} (hσ : σ ≠ 0)
    {N : ℕ} (hN : 0 < N) (x₀ : Fin 2 → ℝ) (c : Fin 2) (k : ℕ) :
    let dt : ℝ := 1 / (N : ℝ)
    let g := driftAtStep v dt c
    let w := discreteCell2D v σ N g
    dt * (∫ ξ, schemePath2D v σ dt ξ x₀ k c *
        g (spaceTimeLift (((k : ℝ) + 1 / 2) * dt) (schemePath2D v σ dt ξ x₀ k))
        ∂(Measure.infinitePi (fun _ : ℕ ↦ stdGaussian2D))) =
      ∫ ξ, schemePath2D v σ dt ξ x₀ k c *
        (w (spaceTimeLift ((k : ℝ) * dt) (schemePath2D v σ dt ξ x₀ k)) -
          w (spaceTimeLift (((k + 1 : ℕ) : ℝ) * dt) (schemePath2D v σ dt ξ x₀ (k + 1))))
        ∂(Measure.infinitePi (fun _ : ℕ ↦ stdGaussian2D)) := by
  intro dt g w
  change dt * (∫ ξ, schemePath2D v σ dt ξ x₀ k c *
      g (spaceTimeLift (((k : ℝ) + 1 / 2) * dt) (schemePath2D v σ dt ξ x₀ k)) ∂probP2D) =
    ∫ ξ, schemePath2D v σ dt ξ x₀ k c *
      (w (spaceTimeLift ((k : ℝ) * dt) (schemePath2D v σ dt ξ x₀ k)) -
        w (spaceTimeLift (((k + 1 : ℕ) : ℝ) * dt) (schemePath2D v σ dt ξ x₀ (k + 1)))) ∂probP2D
  have hg_sm : IsSmoothSpaceTime 2 g := driftAtStep_smooth v dt c
  have hg_mean : IsMeanZeroSpace 2 g := driftAtStep_meanZero v dt c
  have hcell := discreteCell2D_lemma v hσ hN hg_sm hg_mean
  have hw_sm : IsSmoothSpaceTime 2 w := hcell.1
  obtain ⟨Mw, _, hMw⟩ := hw_sm.exists_abs_le
  have hw_eq := hcell.2.2.1
  let τk : ℝ := (k : ℝ) * dt
  let Φ : (Fin 2 → ℝ) × (Fin 2 → ℝ) → ℝ := fun q ↦
    q.1 c * w (spaceTimeLift (((k + 1 : ℕ) : ℝ) * dt) (liftStep2D v σ dt τk q.2 q.1))
  have hΦ_meas : Measurable Φ :=
    (measurable_pi_apply c |>.comp measurable_fst).mul
      (hw_sm.measurable.comp (measurable_spaceTimeLift.comp
        (measurable_const.prodMk (measurable_liftStep2D_prod v σ dt τk))))
  have hΦ_bd : ∀ x ζ : Fin 2 → ℝ, |Φ (x, ζ)| ≤ Mw * (1 + ‖x‖) * (1 + ‖ζ‖) ^ 0 := fun x ζ ↦ by
    rw [pow_zero, mul_one, abs_mul, mul_comm Mw]
    have hx : |x c| ≤ 1 + ‖x‖ := by
      have := norm_le_pi_norm x c; rw [Real.norm_eq_abs] at this; linarith
    exact mul_le_mul hx (hMw _) (abs_nonneg _) (by positivity)
  have hcond := (integrable_schemePath2DFrom_comp_noise v σ dt 0 x₀ k hΦ_meas hΦ_bd).2
  have hinner : ∀ x : Fin 2 → ℝ,
      (∫ ζ : Fin 2 → ℝ, Φ (x, ζ) ∂stdGaussian2D) =
        x c * flowOp2D v σ dt w (spaceTimeLift τk x) := fun x ↦ by
    dsimp only [Φ]
    rw [integral_const_mul]
    congr 1
    rw [flowOp2D_eq_integral_stepKernel2D v σ dt hw_sm.measurable.stronglyMeasurable hMw,
      spaceTimeLift_apply, stepKernel2D_apply]
    have hFm : Measurable (fun ζ : Fin 2 → ℝ ↦
        torusStepDet2D v dt (τk : UnitAddCircle) (fun i ↦ (x i : UnitAddCircle)) +
          fun i ↦ ((σ * Real.sqrt dt * ζ i : ℝ) : UnitAddCircle)) :=
      measurable_const.add (measurable_pi_iff.mpr fun i ↦ AddCircle.measurable_mk'.comp
        (measurable_const.mul (measurable_pi_apply i)))
    have hgm : AEStronglyMeasurable
        (fun y : UnitAddTorus (Fin 2) ↦ w ((τk : UnitAddCircle) + (dt : UnitAddCircle), y))
        (stdGaussian2D.map fun ζ ↦ torusStepDet2D v dt (τk : UnitAddCircle)
          (fun i ↦ (x i : UnitAddCircle)) +
          fun i ↦ ((σ * Real.sqrt dt * ζ i : ℝ) : UnitAddCircle)) :=
      (hw_sm.continuous.comp
        (continuous_const.prodMk continuous_id)).measurable.aestronglyMeasurable
    rw [integral_map hFm.aemeasurable hgm]
    refine integral_congr_ae (Eventually.of_forall fun ζ ↦ ?_)
    have hτ : (((k + 1 : ℕ) : ℝ) * dt : UnitAddCircle) =
        (τk : UnitAddCircle) + (dt : UnitAddCircle) := by
      dsimp only [τk]; push_cast; rw [add_mul, one_mul, QuotientAddGroup.mk_add]
    have hdet := torusStepDet2D_coe v dt τk x
    simp only [spaceTimeLift_apply, hτ]
    refine congrArg w (Prod.ext rfl (funext fun i ↦ ?_))
    dsimp only [Pi.add_apply]
    rw [liftStep2D_apply, QuotientAddGroup.mk_add, congrFun hdet i]
  simp_rw [hinner] at hcond
  have hnext_eq : (fun ξ : ℕ → Fin 2 → ℝ ↦
      Φ (schemePath2DFrom v σ dt 0 ξ x₀ k, ξ k)) =
      fun ξ ↦ schemePath2D v σ dt ξ x₀ k c *
        w (spaceTimeLift (((k + 1 : ℕ) : ℝ) * dt) (schemePath2D v σ dt ξ x₀ (k + 1))) := by
    ext ξ
    dsimp only [Φ]
    rw [← schemePath2D_def v σ dt ξ x₀, schemePath2D_succ]
  rw [hnext_eq] at hcond
  simp_rw [← schemePath2D_def v σ dt _ x₀] at hcond
  have hflow : ∀ ξ : ℕ → Fin 2 → ℝ,
      flowOp2D v σ dt w (spaceTimeLift τk (schemePath2D v σ dt ξ x₀ k)) =
        w (spaceTimeLift τk (schemePath2D v σ dt ξ x₀ k)) -
          dt * g (spaceTimeLift (((k : ℝ) + 1 / 2) * dt) (schemePath2D v σ dt ξ x₀ k)) :=
    fun ξ ↦ by
      have heq := hw_eq (spaceTimeLift τk (schemePath2D v σ dt ξ x₀ k))
      have hτ : (spaceTimeLift τk (schemePath2D v σ dt ξ x₀ k)).1 +
          ((1 / (2 * (N : ℝ)) : ℝ) : UnitAddCircle) =
          (spaceTimeLift (((k : ℝ) + 1 / 2) * dt) (schemePath2D v σ dt ξ x₀ k)).1 := by
        simp only [spaceTimeLift_apply, ← QuotientAddGroup.mk_add, τk, dt]; congr 1; ring
      have hsp : (spaceTimeLift τk (schemePath2D v σ dt ξ x₀ k)).2 =
          (spaceTimeLift (((k : ℝ) + 1 / 2) * dt) (schemePath2D v σ dt ξ x₀ k)).2 := by
        simp [spaceTimeLift_apply]
      have harg : g ((spaceTimeLift τk (schemePath2D v σ dt ξ x₀ k)).1 +
            ((1 / (2 * (N : ℝ)) : ℝ) : UnitAddCircle),
            (spaceTimeLift τk (schemePath2D v σ dt ξ x₀ k)).2) =
          g (spaceTimeLift (((k : ℝ) + 1 / 2) * dt) (schemePath2D v σ dt ξ x₀ k)) := by
        congr 1; exact Prod.ext hτ hsp
      change w _ = flowOp2D v σ dt w _ + dt * g _ at heq
      rw [harg] at heq; linarith
  have hi_wk_m : Measurable (fun ξ : ℕ → Fin 2 → ℝ ↦
      w (spaceTimeLift τk (schemePath2DFrom v σ dt 0 ξ x₀ k))) :=
    hw_sm.continuous.measurable.comp (measurable_spaceTimeLift.comp
      (measurable_const.prodMk (measurable_schemePath2DFrom v σ dt 0 x₀ k)))
  have hi_wk : Integrable (fun ξ : ℕ → Fin 2 → ℝ ↦
      schemePath2D v σ dt ξ x₀ k c *
        w (spaceTimeLift τk (schemePath2D v σ dt ξ x₀ k))) probP2D := by
    simp_rw [schemePath2D_def]
    exact integrable_schemePath2DFrom_mul_bounded v σ dt 0 x₀ k c hi_wk_m.aestronglyMeasurable
      fun _ ↦ hMw _
  obtain ⟨Mg, _, hMg⟩ := hg_sm.exists_abs_le
  have hi_gk_m : Measurable (fun ξ : ℕ → Fin 2 → ℝ ↦
      dt * g (spaceTimeLift (((k : ℝ) + 1 / 2) * dt) (schemePath2DFrom v σ dt 0 ξ x₀ k))) :=
    measurable_const.mul (hg_sm.measurable.comp (measurable_spaceTimeLift.comp
      (measurable_const.prodMk (measurable_schemePath2DFrom v σ dt 0 x₀ k))))
  have hi_gk : Integrable (fun ξ : ℕ → Fin 2 → ℝ ↦
      schemePath2D v σ dt ξ x₀ k c *
        (dt * g (spaceTimeLift (((k : ℝ) + 1 / 2) * dt)
          (schemePath2D v σ dt ξ x₀ k)))) probP2D := by
    simp_rw [schemePath2D_def]
    exact integrable_schemePath2DFrom_mul_bounded v σ dt 0 x₀ k c hi_gk_m.aestronglyMeasurable
      fun ξ ↦ by
        rw [abs_mul, abs_of_nonneg (by dsimp only [dt]; positivity)]
        exact mul_le_mul_of_nonneg_left (hMg _) (by dsimp only [dt]; positivity)
  have hi_wk1_m : Measurable (fun ξ : ℕ → Fin 2 → ℝ ↦
      w (spaceTimeLift (((k + 1 : ℕ) : ℝ) * dt) (schemePath2DFrom v σ dt 0 ξ x₀ (k + 1)))) :=
    hw_sm.continuous.measurable.comp (measurable_spaceTimeLift.comp
      (measurable_const.prodMk (measurable_schemePath2DFrom v σ dt 0 x₀ (k + 1))))
  have hi_wk1 : Integrable (fun ξ : ℕ → Fin 2 → ℝ ↦
      schemePath2D v σ dt ξ x₀ k c *
        w (spaceTimeLift (((k + 1 : ℕ) : ℝ) * dt) (schemePath2D v σ dt ξ x₀ (k + 1))))
      probP2D := by
    simp_rw [schemePath2D_def]
    exact integrable_schemePath2DFrom_mul_bounded v σ dt 0 x₀ k c hi_wk1_m.aestronglyMeasurable
      fun _ ↦ hMw _
  have hmul_flow : (fun ξ : ℕ → Fin 2 → ℝ ↦
      schemePath2D v σ dt ξ x₀ k c * flowOp2D v σ dt w
        (spaceTimeLift τk (schemePath2D v σ dt ξ x₀ k))) =
      fun ξ ↦ schemePath2D v σ dt ξ x₀ k c *
        w (spaceTimeLift τk (schemePath2D v σ dt ξ x₀ k)) -
      schemePath2D v σ dt ξ x₀ k c *
        (dt * g (spaceTimeLift (((k : ℝ) + 1 / 2) * dt)
          (schemePath2D v σ dt ξ x₀ k))) := funext fun ξ ↦ by
    rw [hflow ξ]; ring
  have hmul_sub : (fun ξ : ℕ → Fin 2 → ℝ ↦
      schemePath2D v σ dt ξ x₀ k c *
        (w (spaceTimeLift τk (schemePath2D v σ dt ξ x₀ k)) -
          w (spaceTimeLift (((k + 1 : ℕ) : ℝ) * dt)
            (schemePath2D v σ dt ξ x₀ (k + 1))))) =
      fun ξ ↦ schemePath2D v σ dt ξ x₀ k c *
        w (spaceTimeLift τk (schemePath2D v σ dt ξ x₀ k)) -
      schemePath2D v σ dt ξ x₀ k c *
        w (spaceTimeLift (((k + 1 : ℕ) : ℝ) * dt)
          (schemePath2D v σ dt ξ x₀ (k + 1))) := funext fun _ ↦ by ring
  rw [hmul_flow, integral_sub hi_wk hi_gk] at hcond
  change (∫ ξ, schemePath2D v σ dt ξ x₀ k c * w (spaceTimeLift (((k + 1 : ℕ) : ℝ) * dt)
      (schemePath2D v σ dt ξ x₀ (k + 1))) ∂probP2D) = _ at hcond
  rw [hmul_sub, integral_sub hi_wk hi_wk1]
  have hcongr : (∫ ξ : ℕ → Fin 2 → ℝ, schemePath2D v σ dt ξ x₀ k c *
      (dt * g (spaceTimeLift (((k : ℝ) + 1 / 2) * dt)
        (schemePath2D v σ dt ξ x₀ k))) ∂probP2D) =
      dt * ∫ ξ, schemePath2D v σ dt ξ x₀ k c *
        g (spaceTimeLift (((k : ℝ) + 1 / 2) * dt) (schemePath2D v σ dt ξ x₀ k)) ∂probP2D := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
  linarith [hcond, hcongr]

/-- One-step second-moment recurrence `(629)` along `schemePath2D`. -/
theorem integral_sq_schemePath2D_succ (v : VelocityField 2) (σ : ℝ) {N : ℕ} (hN : 0 < N)
    (x₀ : Fin 2 → ℝ) (c : Fin 2) (k : ℕ) :
    let dt : ℝ := 1 / (N : ℝ)
    let g := driftAtStep v dt c
    ∫ ξ, (schemePath2D v σ dt ξ x₀ (k + 1) c) ^ 2
        ∂(Measure.infinitePi (fun _ : ℕ ↦ stdGaussian2D)) =
      (∫ ξ, (schemePath2D v σ dt ξ x₀ k c) ^ 2
          ∂(Measure.infinitePi (fun _ : ℕ ↦ stdGaussian2D))) +
        dt * (σ ^ 2 + 2 * ∫ ξ, schemePath2D v σ dt ξ x₀ k c *
          g (spaceTimeLift (((k : ℝ) + 1 / 2) * dt) (schemePath2D v σ dt ξ x₀ k))
          ∂(Measure.infinitePi (fun _ : ℕ ↦ stdGaussian2D))) +
        dt ^ 2 * ∫ ξ, (g (spaceTimeLift (((k : ℝ) + 1 / 2) * dt)
          (schemePath2D v σ dt ξ x₀ k))) ^ 2
          ∂(Measure.infinitePi (fun _ : ℕ ↦ stdGaussian2D)) := by
  intro dt g
  change ∫ ξ, (schemePath2D v σ dt ξ x₀ (k + 1) c) ^ 2 ∂probP2D =
    (∫ ξ, (schemePath2D v σ dt ξ x₀ k c) ^ 2 ∂probP2D) +
      dt * (σ ^ 2 + 2 * ∫ ξ, schemePath2D v σ dt ξ x₀ k c *
        g (spaceTimeLift (((k : ℝ) + 1 / 2) * dt) (schemePath2D v σ dt ξ x₀ k)) ∂probP2D) +
      dt ^ 2 * ∫ ξ, (g (spaceTimeLift (((k : ℝ) + 1 / 2) * dt)
        (schemePath2D v σ dt ξ x₀ k))) ^ 2 ∂probP2D
  have hdt_nn : 0 ≤ dt := by dsimp only [dt]; positivity
  have hg_sm := driftAtStep_smooth v dt c
  obtain ⟨Mg, hMg_nn, hMg⟩ := hg_sm.exists_abs_le
  let τm : ℝ := ((k : ℝ) + 1 / 2) * dt
  let ΦDZ : (Fin 2 → ℝ) × (Fin 2 → ℝ) → ℝ := fun q ↦
    (q.1 c + dt * g (spaceTimeLift τm q.1)) * (σ * Real.sqrt dt * q.2 c)
  have hΦ_meas : Measurable ΦDZ :=
    ((measurable_pi_apply c |>.comp measurable_fst).add
      (measurable_const.mul ((measurable_driftAtStep_on_x v dt τm c).comp measurable_fst))).mul
      (measurable_const.mul ((measurable_pi_apply c).comp measurable_snd))
  have hΦ_bd : ∀ x ζ : Fin 2 → ℝ,
      |ΦDZ (x, ζ)| ≤ (1 + dt * Mg) * (|σ| * Real.sqrt dt) * (1 + ‖x‖) * (1 + ‖ζ‖) ^ 1 :=
    fun x ζ ↦ by
      rw [pow_one, abs_mul]
      have hx : |x c| ≤ 1 + ‖x‖ := by
        have := norm_le_pi_norm x c; rw [Real.norm_eq_abs] at this; linarith
      have h1 : |x c + dt * g (spaceTimeLift τm x)| ≤ (1 + dt * Mg) * (1 + ‖x‖) := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_of_nonneg hdt_nn]
        have h2 := mul_le_mul_of_nonneg_left (hMg (spaceTimeLift τm x)) hdt_nn
        have h3 : dt * Mg ≤ dt * Mg * (1 + ‖x‖) :=
          le_mul_of_one_le_right (mul_nonneg hdt_nn hMg_nn) (by linarith [norm_nonneg x])
        linarith
      have hζ : |ζ c| ≤ 1 + ‖ζ‖ := by
        have := norm_le_pi_norm ζ c; rw [Real.norm_eq_abs] at this; linarith
      have h2 : |σ * Real.sqrt dt * ζ c| ≤ (|σ| * Real.sqrt dt) * (1 + ‖ζ‖) := by
        rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg dt)]
        exact mul_le_mul_of_nonneg_left hζ (by positivity)
      calc |(x, ζ).1 c + dt * g (spaceTimeLift τm (x, ζ).1)| * |σ * Real.sqrt dt * (x, ζ).2 c|
          ≤ ((1 + dt * Mg) * (1 + ‖x‖)) * ((|σ| * Real.sqrt dt) * (1 + ‖ζ‖)) :=
              mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
        _ = (1 + dt * Mg) * (|σ| * Real.sqrt dt) * (1 + ‖x‖) * (1 + ‖ζ‖) := by ring
  obtain ⟨hi_DZ, hcond⟩ := integrable_schemePath2DFrom_comp_noise v σ dt 0 x₀ k hΦ_meas hΦ_bd
  simp_rw [← schemePath2D_def v σ dt _ x₀] at hi_DZ hcond
  have hDZ_zero : (∫ ξ, ΦDZ (schemePath2D v σ dt ξ x₀ k, ξ k) ∂probP2D) = 0 := by
    rw [hcond]
    have hinner : ∀ x : Fin 2 → ℝ, (∫ ζ : Fin 2 → ℝ, ΦDZ (x, ζ) ∂stdGaussian2D) = 0 := fun x ↦ by
      dsimp only [ΦDZ]
      simp_rw [mul_assoc, integral_const_mul, integral_stdGaussian2D_eval_eq_zero c, mul_zero]
    simp_rw [hinner, integral_zero]
  have hZ2_eq : (∫ ξ : ℕ → Fin 2 → ℝ, (σ * Real.sqrt dt * ξ k c) ^ 2 ∂probP2D) = dt * σ ^ 2 := by
    have heq : (fun ξ : ℕ → Fin 2 → ℝ ↦ (σ * Real.sqrt dt * ξ k c) ^ 2) =
        fun ξ ↦ (σ ^ 2 * dt) * (ξ k c) ^ 2 := funext fun ξ ↦ by
      rw [mul_pow, mul_pow, Real.sq_sqrt hdt_nn]
    rw [heq, integral_const_mul]
    have hmap : probP2D.map (fun ξ : ℕ → Fin 2 → ℝ ↦ ξ k) = stdGaussian2D :=
      Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ stdGaussian2D) k
    have h2 : (∫ ξ : ℕ → Fin 2 → ℝ, (ξ k c) ^ 2 ∂probP2D) =
        ∫ ζ : Fin 2 → ℝ, ζ c * ζ c ∂stdGaussian2D := by
      have hm : Measurable (fun ξ : ℕ → Fin 2 → ℝ ↦ ξ k) := measurable_pi_apply k
      have hg : AEStronglyMeasurable (fun ζ : Fin 2 → ℝ ↦ ζ c * ζ c)
          (probP2D.map fun ξ ↦ ξ k) :=
        ((measurable_pi_apply c).mul (measurable_pi_apply c)).aestronglyMeasurable
      have hmp := (integral_map hm.aemeasurable hg).symm
      rw [hmap] at hmp
      simpa only [sq] using hmp
    rw [h2, integral_stdGaussian2D_eval_mul_eval]
    simp only [↓reduceIte, mul_one]
    ring
  let Xk : (ℕ → Fin 2 → ℝ) → ℝ := fun ξ ↦ schemePath2D v σ dt ξ x₀ k c
  let Gk : (ℕ → Fin 2 → ℝ) → ℝ := fun ξ ↦
    g (spaceTimeLift τm (schemePath2D v σ dt ξ x₀ k))
  have hi_X2 : Integrable (fun ξ ↦ (Xk ξ) ^ 2) probP2D := by
    dsimp only [Xk]; simp_rw [schemePath2D_def]
    exact integrable_sq_schemePath2DFrom v σ dt 0 x₀ k c
  have hi_XG_m : Measurable (fun ξ : ℕ → Fin 2 → ℝ ↦
      g (spaceTimeLift τm (schemePath2DFrom v σ dt 0 ξ x₀ k))) :=
    hg_sm.measurable.comp (measurable_spaceTimeLift.comp (measurable_const.prodMk
      (measurable_schemePath2DFrom v σ dt 0 x₀ k)))
  have hi_XG : Integrable (fun ξ ↦ Xk ξ * Gk ξ) probP2D := by
    dsimp only [Xk, Gk]; simp_rw [schemePath2D_def]
    exact integrable_schemePath2DFrom_mul_bounded v σ dt 0 x₀ k c hi_XG_m.aestronglyMeasurable
      fun _ ↦ hMg _
  have hi_G2 : Integrable (fun ξ ↦ (Gk ξ) ^ 2) probP2D := by
    dsimp only [Gk]; simp_rw [schemePath2D_def]
    exact Integrable.of_bound (hi_XG_m.pow_const 2).aestronglyMeasurable (Mg ^ 2)
      (Eventually.of_forall fun ξ ↦ by
        rw [Real.norm_eq_abs, abs_sq, ← sq_abs (g _)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hMg _) 2)
  have hi_Z2 : Integrable (fun ξ : ℕ → Fin 2 → ℝ ↦ (σ * Real.sqrt dt * ξ k c) ^ 2) probP2D :=
    ((memLp_eval_coord k c 2).const_mul (σ * Real.sqrt dt)).integrable_sq
  have hi_X2_XG : Integrable (fun ξ ↦ (Xk ξ) ^ 2 + 2 * dt * (Xk ξ * Gk ξ)) probP2D :=
    hi_X2.add (hi_XG.const_mul (2 * dt))
  have hi_D2 : Integrable (fun ξ ↦ (Xk ξ + dt * Gk ξ) ^ 2) probP2D := by
    have heq : (fun ξ ↦ (Xk ξ + dt * Gk ξ) ^ 2) =
        fun ξ ↦ (Xk ξ) ^ 2 + 2 * dt * (Xk ξ * Gk ξ) + dt ^ 2 * (Gk ξ) ^ 2 := funext fun _ ↦ by
      ring
    rw [heq]
    exact hi_X2_XG.add (hi_G2.const_mul (dt ^ 2))
  have hD2_eq : (∫ ξ, (Xk ξ + dt * Gk ξ) ^ 2 ∂probP2D) =
      (∫ ξ, (Xk ξ) ^ 2 ∂probP2D) + 2 * dt * (∫ ξ, Xk ξ * Gk ξ ∂probP2D) +
        dt ^ 2 * (∫ ξ, (Gk ξ) ^ 2 ∂probP2D) := by
    have heq : (fun ξ ↦ (Xk ξ + dt * Gk ξ) ^ 2) =
        fun ξ ↦ (Xk ξ) ^ 2 + 2 * dt * (Xk ξ * Gk ξ) + dt ^ 2 * (Gk ξ) ^ 2 := funext fun _ ↦ by
      ring
    rw [heq, integral_add hi_X2_XG (hi_G2.const_mul (dt ^ 2)),
      integral_add hi_X2 (hi_XG.const_mul (2 * dt)), integral_const_mul, integral_const_mul]
  have hstep_sq : (fun ξ : ℕ → Fin 2 → ℝ ↦ (schemePath2D v σ dt ξ x₀ (k + 1) c) ^ 2) =
      fun ξ ↦ (Xk ξ + dt * Gk ξ) ^ 2 + 2 * ΦDZ (schemePath2D v σ dt ξ x₀ k, ξ k) +
        (σ * Real.sqrt dt * ξ k c) ^ 2 := funext fun ξ ↦ by
    have hs := schemePath2D_step_sub_eq v σ dt ξ x₀ k c
    have hs' :
        schemePath2D v σ dt ξ x₀ (k + 1) c = (Xk ξ + dt * Gk ξ) + σ * Real.sqrt dt * ξ k c := by
      dsimp only [Xk, Gk, τm]; linarith
    dsimp only [ΦDZ, Xk, Gk]
    rw [hs']
    ring
  have hi_D2_DZ : Integrable (fun ξ ↦
      (Xk ξ + dt * Gk ξ) ^ 2 + 2 * ΦDZ (schemePath2D v σ dt ξ x₀ k, ξ k)) probP2D :=
    hi_D2.add (hi_DZ.const_mul 2)
  rw [hstep_sq, integral_add hi_D2_DZ hi_Z2, integral_add hi_D2 (hi_DZ.const_mul 2),
    integral_const_mul, hDZ_zero, mul_zero, add_zero, hD2_eq, hZ2_eq]
  ring

/-- **Eqns. `(651)`–`(656)`**: exact discrete summation-by-parts decomposition of
$\mathbb{E}[(X^n_c)^2]$ along `schemePath2D`. -/
theorem integral_sq_schemePath2D_eq (v : VelocityField 2) {σ : ℝ} (hσ : σ ≠ 0) {N : ℕ} (hN : 0 < N)
    (x₀ : Fin 2 → ℝ) (c : Fin 2) (n : ℕ) :
    let dt : ℝ := 1 / (N : ℝ)
    let g := driftAtStep v dt c
    let w := discreteCell2D v σ N g
    ∫ ξ, (schemePath2D v σ dt ξ x₀ n c) ^ 2 ∂(Measure.infinitePi (fun _ : ℕ ↦ stdGaussian2D)) =
      (x₀ c) ^ 2 + (n : ℝ) * dt * σ ^ 2 +
        dt ^ 2 * ∑ k ∈ Finset.range n,
          (∫ ξ, (g (spaceTimeLift (((k : ℝ) + 1 / 2) * dt)
            (schemePath2D v σ dt ξ x₀ k))) ^ 2
            ∂(Measure.infinitePi (fun _ : ℕ ↦ stdGaussian2D))) +
        2 * (w (spaceTimeLift 0 x₀) * x₀ c -
          ∫ ξ, w (spaceTimeLift ((n : ℝ) * dt) (schemePath2D v σ dt ξ x₀ n)) *
            schemePath2D v σ dt ξ x₀ n c
            ∂(Measure.infinitePi (fun _ : ℕ ↦ stdGaussian2D))) +
        2 * ∑ k ∈ Finset.range n,
          ∫ ξ, w (spaceTimeLift (((k + 1 : ℕ) : ℝ) * dt) (schemePath2D v σ dt ξ x₀ (k + 1))) *
            (schemePath2D v σ dt ξ x₀ (k + 1) c - schemePath2D v σ dt ξ x₀ k c)
            ∂(Measure.infinitePi (fun _ : ℕ ↦ stdGaussian2D)) := by
  intro dt g w
  change ∫ ξ, (schemePath2D v σ dt ξ x₀ n c) ^ 2 ∂probP2D =
    (x₀ c) ^ 2 + (n : ℝ) * dt * σ ^ 2 +
      dt ^ 2 * ∑ k ∈ Finset.range n,
        (∫ ξ, (g (spaceTimeLift (((k : ℝ) + 1 / 2) * dt)
          (schemePath2D v σ dt ξ x₀ k))) ^ 2 ∂probP2D) +
      2 * (w (spaceTimeLift 0 x₀) * x₀ c -
        ∫ ξ, w (spaceTimeLift ((n : ℝ) * dt) (schemePath2D v σ dt ξ x₀ n)) *
          schemePath2D v σ dt ξ x₀ n c ∂probP2D) +
      2 * ∑ k ∈ Finset.range n,
        ∫ ξ, w (spaceTimeLift (((k + 1 : ℕ) : ℝ) * dt) (schemePath2D v σ dt ξ x₀ (k + 1))) *
          (schemePath2D v σ dt ξ x₀ (k + 1) c - schemePath2D v σ dt ξ x₀ k c) ∂probP2D
  have hg_sm := driftAtStep_smooth v dt c
  have hg_mean := driftAtStep_meanZero v dt c
  have hw_sm := (discreteCell2D_lemma v hσ hN hg_sm hg_mean).1
  obtain ⟨Mw, _, hMw⟩ := hw_sm.exists_abs_le
  have hw_int : ∀ m : ℕ, Integrable (fun ξ ↦
      w (spaceTimeLift ((m : ℝ) * dt) (schemePath2D v σ dt ξ x₀ m)) *
        schemePath2D v σ dt ξ x₀ m c) probP2D := fun m ↦ by
    have heq : (fun ξ ↦ w (spaceTimeLift ((m : ℝ) * dt) (schemePath2D v σ dt ξ x₀ m)) *
        schemePath2D v σ dt ξ x₀ m c) =
        fun ξ ↦ schemePath2DFrom v σ dt 0 ξ x₀ m c *
          w (spaceTimeLift ((m : ℝ) * dt) (schemePath2DFrom v σ dt 0 ξ x₀ m)) := funext fun _ ↦ by
      rw [schemePath2D_def, mul_comm]
    have hm : Measurable (fun ξ : ℕ → Fin 2 → ℝ ↦
        w (spaceTimeLift ((m : ℝ) * dt) (schemePath2DFrom v σ dt 0 ξ x₀ m))) :=
      hw_sm.continuous.measurable.comp (measurable_spaceTimeLift.comp (measurable_const.prodMk
        (measurable_schemePath2DFrom v σ dt 0 x₀ m)))
    rw [heq]
    exact integrable_schemePath2DFrom_mul_bounded v σ dt 0 x₀ m c hm.aestronglyMeasurable
      fun _ ↦ hMw _
  have hwk1_int : ∀ k : ℕ, Integrable (fun ξ ↦
      w (spaceTimeLift (((k + 1 : ℕ) : ℝ) * dt) (schemePath2D v σ dt ξ x₀ (k + 1))) *
        schemePath2D v σ dt ξ x₀ k c) probP2D := fun k ↦ by
    have heq : (fun ξ ↦ w (spaceTimeLift (((k + 1 : ℕ) : ℝ) * dt)
        (schemePath2D v σ dt ξ x₀ (k + 1))) * schemePath2D v σ dt ξ x₀ k c) =
        fun ξ ↦ schemePath2DFrom v σ dt 0 ξ x₀ k c *
          w (spaceTimeLift (((k + 1 : ℕ) : ℝ) * dt)
            (schemePath2DFrom v σ dt 0 ξ x₀ (k + 1))) := funext fun _ ↦ by
      simp_rw [schemePath2D_def, mul_comm]
    have hm : Measurable (fun ξ : ℕ → Fin 2 → ℝ ↦
        w (spaceTimeLift (((k + 1 : ℕ) : ℝ) * dt)
          (schemePath2DFrom v σ dt 0 ξ x₀ (k + 1)))) :=
      hw_sm.continuous.measurable.comp (measurable_spaceTimeLift.comp (measurable_const.prodMk
        (measurable_schemePath2DFrom v σ dt 0 x₀ (k + 1))))
    rw [heq]
    exact integrable_schemePath2DFrom_mul_bounded v σ dt 0 x₀ k c hm.aestronglyMeasurable
      fun _ ↦ hMw _
  have hstep_sum : ∀ m : ℕ,
      (∫ ξ, (schemePath2D v σ dt ξ x₀ m c) ^ 2 ∂probP2D) =
        (x₀ c) ^ 2 + (m : ℝ) * dt * σ ^ 2 +
          dt ^ 2 * ∑ k ∈ Finset.range m, (∫ ξ, (g (spaceTimeLift (((k : ℝ) + 1 / 2) * dt)
            (schemePath2D v σ dt ξ x₀ k))) ^ 2 ∂probP2D) +
          2 * ∑ k ∈ Finset.range m, (dt * ∫ ξ, schemePath2D v σ dt ξ x₀ k c *
            g (spaceTimeLift (((k : ℝ) + 1 / 2) * dt)
              (schemePath2D v σ dt ξ x₀ k)) ∂probP2D) := fun m ↦ by
    induction m with
    | zero => simp [schemePath2D_zero]
    | succ m ih =>
      rw [integral_sq_schemePath2D_succ v σ hN x₀ c m, ih, Finset.sum_range_succ,
        Finset.sum_range_succ]
      push_cast
      ring
  have hsbp : ∀ k : ℕ,
      dt * (∫ ξ, schemePath2D v σ dt ξ x₀ k c *
          g (spaceTimeLift (((k : ℝ) + 1 / 2) * dt) (schemePath2D v σ dt ξ x₀ k)) ∂probP2D) =
        (∫ ξ, w (spaceTimeLift ((k : ℝ) * dt) (schemePath2D v σ dt ξ x₀ k)) *
            schemePath2D v σ dt ξ x₀ k c ∂probP2D -
          ∫ ξ, w (spaceTimeLift (((k + 1 : ℕ) : ℝ) * dt) (schemePath2D v σ dt ξ x₀ (k + 1))) *
            schemePath2D v σ dt ξ x₀ (k + 1) c ∂probP2D) +
        ∫ ξ, w (spaceTimeLift (((k + 1 : ℕ) : ℝ) * dt) (schemePath2D v σ dt ξ x₀ (k + 1))) *
            (schemePath2D v σ dt ξ x₀ (k + 1) c - schemePath2D v σ dt ξ x₀ k c) ∂probP2D :=
    fun k ↦ by
      rw [integral_schemePath2D_mul_discreteCell2D_step v hσ hN x₀ c k]
      have hl : (fun ξ ↦ schemePath2D v σ dt ξ x₀ k c *
          (w (spaceTimeLift ((k : ℝ) * dt) (schemePath2D v σ dt ξ x₀ k)) -
            w (spaceTimeLift (((k + 1 : ℕ) : ℝ) * dt) (schemePath2D v σ dt ξ x₀ (k + 1))))) =
          fun ξ ↦ w (spaceTimeLift ((k : ℝ) * dt) (schemePath2D v σ dt ξ x₀ k)) *
            schemePath2D v σ dt ξ x₀ k c -
          w (spaceTimeLift (((k + 1 : ℕ) : ℝ) * dt) (schemePath2D v σ dt ξ x₀ (k + 1))) *
            schemePath2D v σ dt ξ x₀ k c := funext fun _ ↦ by ring
      have hr : (fun ξ ↦ w (spaceTimeLift (((k + 1 : ℕ) : ℝ) * dt)
            (schemePath2D v σ dt ξ x₀ (k + 1))) *
            (schemePath2D v σ dt ξ x₀ (k + 1) c - schemePath2D v σ dt ξ x₀ k c)) =
          fun ξ ↦ w (spaceTimeLift (((k + 1 : ℕ) : ℝ) * dt)
            (schemePath2D v σ dt ξ x₀ (k + 1))) * schemePath2D v σ dt ξ x₀ (k + 1) c -
          w (spaceTimeLift (((k + 1 : ℕ) : ℝ) * dt)
            (schemePath2D v σ dt ξ x₀ (k + 1))) * schemePath2D v σ dt ξ x₀ k c :=
        funext fun _ ↦ by ring
      rw [hl, hr, integral_sub (hw_int k) (hwk1_int k), integral_sub (hw_int (k + 1)) (hwk1_int k)]
      ring
  have htel : ∑ k ∈ Finset.range n,
      (∫ ξ, w (spaceTimeLift ((k : ℝ) * dt) (schemePath2D v σ dt ξ x₀ k)) *
          schemePath2D v σ dt ξ x₀ k c ∂probP2D -
        ∫ ξ, w (spaceTimeLift (((k + 1 : ℕ) : ℝ) * dt) (schemePath2D v σ dt ξ x₀ (k + 1))) *
          schemePath2D v σ dt ξ x₀ (k + 1) c ∂probP2D) =
      w (spaceTimeLift 0 x₀) * x₀ c -
        ∫ ξ, w (spaceTimeLift ((n : ℝ) * dt) (schemePath2D v σ dt ξ x₀ n)) *
          schemePath2D v σ dt ξ x₀ n c ∂probP2D := by
    have h0 : ∫ ξ, w (spaceTimeLift (((0 : ℕ) : ℝ) * dt) (schemePath2D v σ dt ξ x₀ 0)) *
        schemePath2D v σ dt ξ x₀ 0 c ∂probP2D = w (spaceTimeLift 0 x₀) * x₀ c := by
      simp [schemePath2D_zero]
    rw [Finset.sum_range_sub' (fun k ↦
      ∫ ξ, w (spaceTimeLift ((k : ℝ) * dt) (schemePath2D v σ dt ξ x₀ k)) *
        schemePath2D v σ dt ξ x₀ k c ∂probP2D), h0]
  rw [hstep_sum n]
  simp_rw [hsbp, Finset.sum_add_distrib, htel]
  ring

/-- Uniform-in-`(N, p)` sup-norm bound on `discreteCell2D v σ N (driftAtStep v (1 / N) c)`. -/
theorem uniform_discreteCell_bound (v : VelocityField 2) {σ : ℝ} (hσ : σ ≠ 0) (c : Fin 2) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {N : ℕ}, 0 < N → ∀ p : SpaceTimeTorus 2,
      |discreteCell2D v σ N (driftAtStep v (1 / (N : ℝ)) c) p| ≤ B := by
  rcases (by fin_cases c <;> simp : c = 0 ∨ c = 1) with rfl | rfl
  · obtain ⟨B, hB_nn, hB_bd⟩ := discreteCell2D_uniform_norm_iteratedFDeriv_le v hσ 0 0
    refine ⟨B, hB_nn, fun {N} hN p ↦ ?_⟩
    obtain ⟨τ₀, hτ₀⟩ := QuotientAddGroup.mk_surjective p.1
    choose y₀ hy₀ using fun j : Fin 2 ↦ QuotientAddGroup.mk_surjective (p.2 j)
    have hp : spaceTimeLift τ₀ y₀ = p := by
      rw [spaceTimeLift_apply]; exact Prod.ext hτ₀ (funext hy₀)
    have h0 := hB_bd hN (τ₀, y₀)
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, liftFun2_apply, hp] at h0
    simpa only [driftAtStep_zero] using h0
  · obtain ⟨B, hB_nn, hB_bd⟩ := discreteCell2D_shiftedVel2_uniform_norm_iteratedFDeriv_le v hσ 0
    refine ⟨B, hB_nn, fun {N} hN p ↦ ?_⟩
    obtain ⟨τ₀, hτ₀⟩ := QuotientAddGroup.mk_surjective p.1
    choose y₀ hy₀ using fun j : Fin 2 ↦ QuotientAddGroup.mk_surjective (p.2 j)
    have hp : spaceTimeLift τ₀ y₀ = p := by
      rw [spaceTimeLift_apply]; exact Prod.ext hτ₀ (funext hy₀)
    have h0 := hB_bd hN (τ₀, y₀)
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, liftFun2_apply, hp] at h0
    simpa only [driftAtStep_one] using h0

/-- Componentwise **Theorem 4.7 (`thm:boundness`, Eq. (52), line 623)**:
`𝔼[(X^n_c)²] / n` is uniformly bounded over all `N ≥ 1` and `n ≥ 1`. -/
theorem theorem_4_3_comp (v : VelocityField 2) {σ : ℝ} (hσ : σ ≠ 0) (x₀ : Fin 2 → ℝ) (c : Fin 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {N : ℕ}, 0 < N → ∀ {n : ℕ}, 0 < n →
      (∫ ξ, (schemePath2D v σ (1 / (N : ℝ)) ξ x₀ n c) ^ 2
        ∂(Measure.infinitePi (fun _ : ℕ ↦ stdGaussian2D))) / (n : ℝ) ≤ C := by
  obtain ⟨Bw, hBw_nn, hBw⟩ := uniform_discreteCell_bound v hσ c
  let Mg : ℝ := supNorm (v.val c)
  have hMg_nn : 0 ≤ Mg := supNorm_nonneg _
  let C : ℝ := 2 * ((x₀ c) ^ 2 + σ ^ 2 + Mg ^ 2 + 2 * Bw * |x₀ c| + 4 * Bw ^ 2 +
    2 * Bw * (Mg + |σ|))
  refine ⟨C, by positivity, fun {N} hN {n} hn ↦ ?_⟩
  let dt : ℝ := 1 / (N : ℝ)
  have hdt_pos : 0 < dt := by dsimp only [dt]; positivity
  have hdt_le : dt ≤ 1 := by
    dsimp only [dt]
    exact div_le_one_of_le₀ (by exact_mod_cast hN) (by positivity)
  have hsqrt_le : Real.sqrt dt ≤ 1 := Real.sqrt_le_one.mpr hdt_le
  let g := driftAtStep v dt c
  let w := discreteCell2D v σ N g
  have hg_sm := driftAtStep_smooth v dt c
  have hg_mean := driftAtStep_meanZero v dt c
  have hw_sm := (discreteCell2D_lemma v hσ hN hg_sm hg_mean).1
  have hw_bd : ∀ p, |w p| ≤ Bw := hBw hN
  have hg_bd : ∀ p, |g p| ≤ Mg := abs_driftAtStep_le v dt c
  have hdecomp := integral_sq_schemePath2D_eq v hσ hN x₀ c n
  have hX2_int : Integrable (fun ξ ↦ (schemePath2D v σ dt ξ x₀ n c) ^ 2) probP2D := by
    simp_rw [schemePath2D_def]
    exact integrable_sq_schemePath2DFrom v σ dt 0 x₀ n c
  have hbd_int : Integrable (fun ξ ↦
      w (spaceTimeLift ((n : ℝ) * dt) (schemePath2D v σ dt ξ x₀ n)) *
        schemePath2D v σ dt ξ x₀ n c) probP2D := by
    have heq : (fun ξ ↦ w (spaceTimeLift ((n : ℝ) * dt) (schemePath2D v σ dt ξ x₀ n)) *
        schemePath2D v σ dt ξ x₀ n c) =
        fun ξ ↦ schemePath2DFrom v σ dt 0 ξ x₀ n c *
          w (spaceTimeLift ((n : ℝ) * dt) (schemePath2DFrom v σ dt 0 ξ x₀ n)) := funext fun _ ↦ by
      rw [schemePath2D_def, mul_comm]
    have hm : Measurable (fun ξ : ℕ → Fin 2 → ℝ ↦
        w (spaceTimeLift ((n : ℝ) * dt) (schemePath2DFrom v σ dt 0 ξ x₀ n))) :=
      hw_sm.continuous.measurable.comp (measurable_spaceTimeLift.comp (measurable_const.prodMk
        (measurable_schemePath2DFrom v σ dt 0 x₀ n)))
    rw [heq]
    exact integrable_schemePath2DFrom_mul_bounded v σ dt 0 x₀ n c hm.aestronglyMeasurable
      fun _ ↦ hw_bd _
  have hbdy_le : 2 * |∫ ξ, w (spaceTimeLift ((n : ℝ) * dt) (schemePath2D v σ dt ξ x₀ n)) *
      schemePath2D v σ dt ξ x₀ n c ∂probP2D| ≤
      4 * Bw ^ 2 + (1 / 2 : ℝ) * ∫ ξ, (schemePath2D v σ dt ξ x₀ n c) ^ 2 ∂probP2D := by
    have hdom_int : Integrable (fun ξ ↦ 2 * Bw ^ 2 + (1 / 4 : ℝ) *
        (schemePath2D v σ dt ξ x₀ n c) ^ 2) probP2D :=
      (integrable_const _).add (hX2_int.const_mul _)
    have hpt : 2 * |∫ ξ, w (spaceTimeLift ((n : ℝ) * dt) (schemePath2D v σ dt ξ x₀ n)) *
        schemePath2D v σ dt ξ x₀ n c ∂probP2D| ≤
        ∫ ξ, (4 * Bw ^ 2 + (1 / 2 : ℝ) * (schemePath2D v σ dt ξ x₀ n c) ^ 2) ∂probP2D := by
      have h1 : |∫ ξ, w (spaceTimeLift ((n : ℝ) * dt) (schemePath2D v σ dt ξ x₀ n)) *
          schemePath2D v σ dt ξ x₀ n c ∂probP2D| ≤
          ∫ ξ, |w (spaceTimeLift ((n : ℝ) * dt) (schemePath2D v σ dt ξ x₀ n)) *
            schemePath2D v σ dt ξ x₀ n c| ∂probP2D :=
        abs_integral_le_integral_abs
      have h2 : (∫ ξ, |w (spaceTimeLift ((n : ℝ) * dt) (schemePath2D v σ dt ξ x₀ n)) *
          schemePath2D v σ dt ξ x₀ n c| ∂probP2D) ≤
          ∫ ξ, (2 * Bw ^ 2 + (1 / 4 : ℝ) * (schemePath2D v σ dt ξ x₀ n c) ^ 2) ∂probP2D := by
        refine integral_mono hbd_int.abs hdom_int fun ξ ↦ ?_
        rw [abs_mul]
        have hbw : |w (spaceTimeLift ((n : ℝ) * dt) (schemePath2D v σ dt ξ x₀ n))| *
            |schemePath2D v σ dt ξ x₀ n c| ≤
            Bw * |schemePath2D v σ dt ξ x₀ n c| :=
          mul_le_mul_of_nonneg_right (hw_bd _) (abs_nonneg _)
        have hsq : |schemePath2D v σ dt ξ x₀ n c| ^ 2 = (schemePath2D v σ dt ξ x₀ n c) ^ 2 :=
          sq_abs _
        nlinarith [sq_nonneg (2 * Bw - |schemePath2D v σ dt ξ x₀ n c|)]
      have hconst := integral_const_mul (2 : ℝ) (fun ξ ↦
        2 * Bw ^ 2 + (1 / 4 : ℝ) * (schemePath2D v σ dt ξ x₀ n c) ^ 2) (μ := probP2D)
      have heq2 : (fun ξ ↦ 2 * (2 * Bw ^ 2 + (1 / 4 : ℝ) * (schemePath2D v σ dt ξ x₀ n c) ^ 2)) =
          fun ξ ↦ 4 * Bw ^ 2 + (1 / 2 : ℝ) * (schemePath2D v σ dt ξ x₀ n c) ^ 2 :=
        funext fun _ ↦ by ring
      rw [heq2] at hconst
      linarith
    have hint_rhs : (∫ ξ, (4 * Bw ^ 2 + (1 / 2 : ℝ) * (schemePath2D v σ dt ξ x₀ n c) ^ 2)
        ∂probP2D) = 4 * Bw ^ 2 + (1 / 2 : ℝ) *
          ∫ ξ, (schemePath2D v σ dt ξ x₀ n c) ^ 2 ∂probP2D := by
      rw [integral_add (integrable_const _) (hX2_int.const_mul _), integral_const, probReal_univ,
        one_smul, integral_const_mul]
    exact hpt.trans_eq hint_rhs
  have hg2_sum_le : dt ^ 2 * ∑ k ∈ Finset.range n,
      (∫ ξ, (g (spaceTimeLift (((k : ℝ) + 1 / 2) * dt)
        (schemePath2D v σ dt ξ x₀ k))) ^ 2 ∂probP2D) ≤ (n : ℝ) * Mg ^ 2 := by
    have hterm : ∀ k ∈ Finset.range n,
        (∫ ξ, (g (spaceTimeLift (((k : ℝ) + 1 / 2) * dt)
          (schemePath2D v σ dt ξ x₀ k))) ^ 2 ∂probP2D) ≤ Mg ^ 2 := fun k _ ↦ by
      have hm : Measurable (fun ξ : ℕ → Fin 2 → ℝ ↦
          (g (spaceTimeLift (((k : ℝ) + 1 / 2) * dt) (schemePath2DFrom v σ dt 0 ξ x₀ k))) ^ 2) :=
        (hg_sm.measurable.comp (measurable_spaceTimeLift.comp (measurable_const.prodMk
          (measurable_schemePath2DFrom v σ dt 0 x₀ k)))).pow_const 2
      have hi : Integrable (fun ξ ↦ (g (spaceTimeLift (((k : ℝ) + 1 / 2) * dt)
          (schemePath2D v σ dt ξ x₀ k))) ^ 2) probP2D := by
        simp_rw [schemePath2D_def]
        exact Integrable.of_bound hm.aestronglyMeasurable (Mg ^ 2) (Eventually.of_forall fun ξ ↦ by
          rw [Real.norm_eq_abs, abs_sq, ← sq_abs (g _)]
          exact pow_le_pow_left₀ (abs_nonneg _) (hg_bd _) 2)
      have h1 := integral_mono hi (integrable_const (Mg ^ 2)) fun ξ ↦ by
        rw [← sq_abs (g _)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hg_bd _) 2
      simpa [probReal_univ] using h1
    have hsum := Finset.sum_le_sum hterm
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
    have hdt2 : dt ^ 2 ≤ 1 := by
      rw [sq_le_one_iff_abs_le_one, abs_of_nonneg hdt_pos.le]; exact hdt_le
    calc dt ^ 2 * ∑ k ∈ Finset.range n, _
        ≤ dt ^ 2 * ((n : ℝ) * Mg ^ 2) := mul_le_mul_of_nonneg_left hsum (sq_nonneg dt)
      _ ≤ 1 * ((n : ℝ) * Mg ^ 2) := mul_le_mul_of_nonneg_right hdt2 (by positivity)
      _ = (n : ℝ) * Mg ^ 2 := one_mul _
  have hcross_sum_le : 2 * ∑ k ∈ Finset.range n,
      (∫ ξ, w (spaceTimeLift (((k + 1 : ℕ) : ℝ) * dt) (schemePath2D v σ dt ξ x₀ (k + 1))) *
        (schemePath2D v σ dt ξ x₀ (k + 1) c - schemePath2D v σ dt ξ x₀ k c) ∂probP2D) ≤
      2 * (n : ℝ) * Bw * (Mg + |σ|) := by
    have hterm : ∀ k ∈ Finset.range n,
        (∫ ξ, w (spaceTimeLift (((k + 1 : ℕ) : ℝ) * dt) (schemePath2D v σ dt ξ x₀ (k + 1))) *
          (schemePath2D v σ dt ξ x₀ (k + 1) c - schemePath2D v σ dt ξ x₀ k c) ∂probP2D) ≤
          Bw * (Mg + |σ|) := fun k _ ↦ by
      have hdom : Integrable (fun ξ : ℕ → Fin 2 → ℝ ↦ Bw * (Mg + |σ| * |ξ k c|)) probP2D :=
        ((integrable_const Mg).add
          (((memLp_eval_coord k c 2).integrable one_le_two).abs.const_mul |σ|)).const_mul Bw
      have hm : Measurable (fun ξ : ℕ → Fin 2 → ℝ ↦
          w (spaceTimeLift (((k + 1 : ℕ) : ℝ) * dt) (schemePath2DFrom v σ dt 0 ξ x₀ (k + 1))) *
            (schemePath2DFrom v σ dt 0 ξ x₀ (k + 1) c -
              schemePath2DFrom v σ dt 0 ξ x₀ k c)) :=
        (hw_sm.continuous.measurable.comp (measurable_spaceTimeLift.comp (measurable_const.prodMk
          (measurable_schemePath2DFrom v σ dt 0 x₀ (k + 1))))).mul
          (((measurable_pi_apply c).comp (measurable_schemePath2DFrom v σ dt 0 x₀ (k + 1))).sub
            ((measurable_pi_apply c).comp (measurable_schemePath2DFrom v σ dt 0 x₀ k)))
      have hmeas : AEStronglyMeasurable (fun ξ : ℕ → Fin 2 → ℝ ↦
          w (spaceTimeLift (((k + 1 : ℕ) : ℝ) * dt) (schemePath2D v σ dt ξ x₀ (k + 1))) *
            (schemePath2D v σ dt ξ x₀ (k + 1) c - schemePath2D v σ dt ξ x₀ k c)) probP2D := by
        simp_rw [schemePath2D_def]; exact hm.aestronglyMeasurable
      have hint_c : Integrable (fun ξ : ℕ → Fin 2 → ℝ ↦
          w (spaceTimeLift (((k + 1 : ℕ) : ℝ) * dt) (schemePath2D v σ dt ξ x₀ (k + 1))) *
            (schemePath2D v σ dt ξ x₀ (k + 1) c - schemePath2D v σ dt ξ x₀ k c)) probP2D := by
        refine hdom.mono' hmeas (Eventually.of_forall fun ξ ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, schemePath2D_step_sub_eq]
        refine mul_le_mul (hw_bd _) ?_ (abs_nonneg _) hBw_nn
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_of_nonneg hdt_pos.le, abs_mul, abs_mul,
          abs_of_nonneg (Real.sqrt_nonneg dt)]
        have h1 : dt * |driftAtStep v dt c (spaceTimeLift (((k : ℝ) + 1 / 2) * dt)
            (schemePath2D v σ dt ξ x₀ k))| ≤ Mg := by
          calc dt * |driftAtStep v dt c (spaceTimeLift (((k : ℝ) + 1 / 2) * dt)
                (schemePath2D v σ dt ξ x₀ k))| ≤ 1 * Mg :=
              mul_le_mul hdt_le (hg_bd _) (abs_nonneg _) zero_le_one
            _ = Mg := one_mul Mg
        have h2 : |σ| * Real.sqrt dt * |ξ k c| ≤ |σ| * |ξ k c| := by
          calc |σ| * Real.sqrt dt * |ξ k c| ≤ |σ| * 1 * |ξ k c| := by gcongr
            _ = |σ| * |ξ k c| := by ring
        linarith
      have h1 := integral_mono hint_c hdom fun ξ ↦ by
        refine (le_abs_self _).trans ?_
        rw [abs_mul, schemePath2D_step_sub_eq]
        refine mul_le_mul (hw_bd _) ?_ (abs_nonneg _) hBw_nn
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_of_nonneg hdt_pos.le, abs_mul, abs_mul,
          abs_of_nonneg (Real.sqrt_nonneg dt)]
        have hg1 : dt * |driftAtStep v dt c (spaceTimeLift (((k : ℝ) + 1 / 2) * dt)
            (schemePath2D v σ dt ξ x₀ k))| ≤ Mg := by
          calc dt * |driftAtStep v dt c (spaceTimeLift (((k : ℝ) + 1 / 2) * dt)
                (schemePath2D v σ dt ξ x₀ k))| ≤ 1 * Mg :=
              mul_le_mul hdt_le (hg_bd _) (abs_nonneg _) zero_le_one
            _ = Mg := one_mul Mg
        have hξ1 : |σ| * Real.sqrt dt * |ξ k c| ≤ |σ| * |ξ k c| := by
          calc |σ| * Real.sqrt dt * |ξ k c| ≤ |σ| * 1 * |ξ k c| := by gcongr
            _ = |σ| * |ξ k c| := by ring
        exact add_le_add hg1 hξ1
      have hint_dom : (∫ ξ : ℕ → Fin 2 → ℝ, Bw * (Mg + |σ| * |ξ k c|) ∂probP2D) ≤
          Bw * (Mg + |σ|) := by
        rw [integral_const_mul, integral_add (integrable_const Mg)
          (((memLp_eval_coord k c 2).integrable one_le_two).abs.const_mul |σ|),
          integral_const, probReal_univ, one_smul, integral_const_mul]
        have he : (∫ ξ : ℕ → Fin 2 → ℝ, |ξ k c| ∂probP2D) ≤ 1 := integral_abs_eval_coord_le k c
        have hσ_le : |σ| * ∫ ξ : ℕ → Fin 2 → ℝ, |ξ k c| ∂probP2D ≤ |σ| := by
          simpa using mul_le_mul_of_nonneg_left he (abs_nonneg σ)
        exact mul_le_mul_of_nonneg_left (by linarith) hBw_nn
      exact h1.trans hint_dom
    have hsum := Finset.sum_le_sum hterm
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
    linarith
  have hw0_le : 2 * (w (spaceTimeLift 0 x₀) * x₀ c) ≤ 2 * Bw * |x₀ c| := by
    have h1 := le_abs_self (w (spaceTimeLift 0 x₀) * x₀ c)
    rw [abs_mul] at h1
    have h2 : |w (spaceTimeLift 0 x₀)| * |x₀ c| ≤ Bw * |x₀ c| :=
      mul_le_mul_of_nonneg_right (hw_bd _) (abs_nonneg _)
    linarith
  have hbd2 : -2 * (∫ ξ, w (spaceTimeLift ((n : ℝ) * dt) (schemePath2D v σ dt ξ x₀ n)) *
      schemePath2D v σ dt ξ x₀ n c ∂probP2D) ≤
      4 * Bw ^ 2 + (1 / 2 : ℝ) * ∫ ξ, (schemePath2D v σ dt ξ x₀ n c) ^ 2 ∂probP2D := by
    have h1 := neg_le_abs (∫ ξ, w (spaceTimeLift ((n : ℝ) * dt) (schemePath2D v σ dt ξ x₀ n)) *
      schemePath2D v σ dt ξ x₀ n c ∂probP2D)
    linarith
  have hndt : (n : ℝ) * dt * σ ^ 2 ≤ (n : ℝ) * σ ^ 2 := by
    have h1 : (n : ℝ) * dt ≤ (n : ℝ) * 1 := mul_le_mul_of_nonneg_left hdt_le (Nat.cast_nonneg n)
    rw [mul_one] at h1
    exact mul_le_mul_of_nonneg_right h1 (sq_nonneg σ)
  have hmain : (1 / 2 : ℝ) * ∫ ξ, (schemePath2D v σ dt ξ x₀ n c) ^ 2 ∂probP2D ≤
      (x₀ c) ^ 2 + (n : ℝ) * σ ^ 2 + (n : ℝ) * Mg ^ 2 + 2 * Bw * |x₀ c| + 4 * Bw ^ 2 +
        2 * (n : ℝ) * Bw * (Mg + |σ|) := by
    change ∫ ξ, (schemePath2D v σ dt ξ x₀ n c) ^ 2 ∂probP2D = _ at hdecomp
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rw [div_le_iff₀ hn_pos]
  have h1 : 2 * ((x₀ c) ^ 2 + 2 * Bw * |x₀ c| + 4 * Bw ^ 2) ≤
      2 * ((x₀ c) ^ 2 + 2 * Bw * |x₀ c| + 4 * Bw ^ 2) * (n : ℝ) :=
    le_mul_of_one_le_right (by positivity) hn_ge1
  have h2 : ∫ ξ, (schemePath2D v σ dt ξ x₀ n c) ^ 2 ∂probP2D ≤
      2 * ((x₀ c) ^ 2 + 2 * Bw * |x₀ c| + 4 * Bw ^ 2) +
        2 * (σ ^ 2 + Mg ^ 2 + 2 * Bw * (Mg + |σ|)) * (n : ℝ) := by
    linarith
  have hC_eq : C * (n : ℝ) = 2 * ((x₀ c) ^ 2 + 2 * Bw * |x₀ c| + 4 * Bw ^ 2) * (n : ℝ) +
      2 * (σ ^ 2 + Mg ^ 2 + 2 * Bw * (Mg + |σ|)) * (n : ℝ) := by
    dsimp only [C]; ring
  linarith

/-- Euclidean-norm-squared **Theorem 4.7 (`thm:boundness`, Eq. (52), line 623)**:
`𝔼[(X^n_0)² + (X^n_1)²] / n` is uniformly bounded in `(N ≥ 1, n ≥ 1)`. -/
theorem theorem_4_3_euclid (v : VelocityField 2) {σ : ℝ} (hσ : σ ≠ 0) (x₀ : Fin 2 → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {N : ℕ}, 0 < N → ∀ {n : ℕ}, 0 < n →
      (∫ ξ, ((schemePath2D v σ (1 / (N : ℝ)) ξ x₀ n 0) ^ 2 +
          (schemePath2D v σ (1 / (N : ℝ)) ξ x₀ n 1) ^ 2)
        ∂(Measure.infinitePi (fun _ : ℕ ↦ stdGaussian2D))) / (n : ℝ) ≤ C := by
  obtain ⟨C0, hC0_nn, hC0⟩ := theorem_4_3_comp v hσ x₀ 0
  obtain ⟨C1, hC1_nn, hC1⟩ := theorem_4_3_comp v hσ x₀ 1
  refine ⟨C0 + C1, add_nonneg hC0_nn hC1_nn, fun {N} hN {n} hn ↦ ?_⟩
  have hi0 : Integrable (fun ξ ↦ (schemePath2D v σ (1 / (N : ℝ)) ξ x₀ n 0) ^ 2) probP2D := by
    simp_rw [schemePath2D_def]; exact integrable_sq_schemePath2DFrom v σ (1 / (N : ℝ)) 0 x₀ n 0
  have hi1 : Integrable (fun ξ ↦ (schemePath2D v σ (1 / (N : ℝ)) ξ x₀ n 1) ^ 2) probP2D := by
    simp_rw [schemePath2D_def]; exact integrable_sq_schemePath2DFrom v σ (1 / (N : ℝ)) 0 x₀ n 1
  change (∫ ξ, ((schemePath2D v σ (1 / (N : ℝ)) ξ x₀ n 0) ^ 2 +
      (schemePath2D v σ (1 / (N : ℝ)) ξ x₀ n 1) ^ 2) ∂probP2D) / (n : ℝ) ≤ C0 + C1
  rw [integral_add hi0 hi1, add_div]
  exact add_le_add (hC0 hN hn) (hC1 hN hn)

private lemma fin2_norm_sq_le (x : Fin 2 → ℝ) : ‖x‖ ^ 2 ≤ x 0 ^ 2 + x 1 ^ 2 := by
  have hnorm : ‖x‖ ≤ max |x 0| |x 1| := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro c; fin_cases c <;> [exact le_max_left _ _; exact le_max_right _ _]
  have hsq : ‖x‖ ^ 2 ≤ (max |x 0| |x 1|) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  rcases max_cases |x 0| |x 1| with h | h
  · rw [h.1, sq_abs] at hsq; linarith [sq_nonneg (x 1)]
  · rw [h.1, sq_abs] at hsq; linarith [sq_nonneg (x 0)]

/-- **Theorem 4.7 (`thm:boundness`, Eq. (52), line 623)**: the second moment
$\mathbb{E}[\|\mathbf{X}^n\|^2]$ of `schemePath2D` grows at most linearly in $n$, uniformly in
$N \ge 1$ and $n \ge 1$. -/
theorem theorem_4_3 (v : VelocityField 2) {σ : ℝ} (hσ : σ ≠ 0) (x₀ : Fin 2 → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {N : ℕ}, 0 < N → ∀ {n : ℕ}, 0 < n →
      (∫ ξ, ‖schemePath2D v σ (1 / (N : ℝ)) ξ x₀ n‖ ^ 2
        ∂(Measure.infinitePi (fun _ : ℕ ↦ stdGaussian2D))) / (n : ℝ) ≤ C := by
  obtain ⟨C, hC_nn, hC⟩ := theorem_4_3_euclid v hσ x₀
  refine ⟨C, hC_nn, fun {N} hN {n} hn ↦ ?_⟩
  let dt : ℝ := 1 / (N : ℝ)
  have hi0 : Integrable (fun ξ ↦ (schemePath2D v σ dt ξ x₀ n 0) ^ 2) probP2D := by
    simp_rw [schemePath2D_def]; exact integrable_sq_schemePath2DFrom v σ dt 0 x₀ n 0
  have hi1 : Integrable (fun ξ ↦ (schemePath2D v σ dt ξ x₀ n 1) ^ 2) probP2D := by
    simp_rw [schemePath2D_def]; exact integrable_sq_schemePath2DFrom v σ dt 0 x₀ n 1
  have hi_sum : Integrable (fun ξ : ℕ → Fin 2 → ℝ ↦
      (schemePath2D v σ dt ξ x₀ n 0) ^ 2 + (schemePath2D v σ dt ξ x₀ n 1) ^ 2) probP2D :=
    hi0.add hi1
  have hin : Integrable (fun ξ : ℕ → Fin 2 → ℝ ↦ ‖schemePath2D v σ dt ξ x₀ n‖ ^ 2) probP2D := by
    have hm : Measurable (fun ξ : ℕ → Fin 2 → ℝ ↦ ‖schemePath2DFrom v σ dt 0 ξ x₀ n‖ ^ 2) :=
      (measurable_schemePath2DFrom v σ dt 0 x₀ n).norm.pow_const 2
    have hma : AEStronglyMeasurable (fun ξ ↦ ‖schemePath2D v σ dt ξ x₀ n‖ ^ 2) probP2D := by
      simp_rw [schemePath2D_def]; exact hm.aestronglyMeasurable
    refine hi_sum.mono' hma (Eventually.of_forall fun ξ ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact fin2_norm_sq_le _
  have hint_le : (∫ ξ, ‖schemePath2D v σ dt ξ x₀ n‖ ^ 2 ∂probP2D) ≤
      ∫ ξ, ((schemePath2D v σ dt ξ x₀ n 0) ^ 2 + (schemePath2D v σ dt ξ x₀ n 1) ^ 2) ∂probP2D :=
    integral_mono hin hi_sum fun ξ ↦ fin2_norm_sq_le _
  exact (div_le_div_of_nonneg_right hint_le (Nat.cast_nonneg n)).trans (hC hN hn)

end DiscreteMomentsAndTheorem4_3

end Papers.arxiv_2106_00953
