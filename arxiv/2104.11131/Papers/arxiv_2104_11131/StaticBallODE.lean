module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Artur Alho, Simone Calogero, Astrid
   Liljenberg, "Self-gravitating static balls of power-law elastic matter", arXiv:2104.11131
   (v1), https://arxiv.org/abs/2104.11131. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_11131.PowerLawDefs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Static Self-Gravitating Elastic Ball ODE Theory

Formalization of the spherically symmetric static equilibrium system `(1.1)`–`(1.3)` and the
general existence and uniqueness theory for strongly regular static self-gravitating elastic balls
underlying Theorems 1–3 of `arXiv:2104.11131v2`.

## Main declarations

- `enclosedMass`, `meanDensityRatio`: enclosed mass $m(r)$ and mean density ratio $\eta(r)$.
- `enclosedMass_eq_meanDensityRatio`, `continuousOn_meanDensityRatio`,
  `hasDerivAt_meanDensityRatio`, `mul_deriv_meanDensityRatio`.
- `eulerStaticEq_iff_deltaSystem`, `eulerStaticEq_iff_deltaSystem_general`: exact equivalence
  between the Euler equilibrium equation `(1.1)` and the $(\delta,\eta)$ ODE `(1.3a)`.
- `IsRegularStaticBall`, `IsStronglyRegularStaticBall`: regular and strongly regular static
  self-gravitating elastic balls on $[0, R]$.
- `regularStaticBall_center_prad_pos`: necessity of positive central radial pressure.
Local contraction theory lives in `StaticBallLocal.lean` and global continuation / uniqueness
lives in `StaticBallGlobal.lean`.

## Source correspondence

- `Power_law_revision.tex` (`arXiv:2104.11131v2`):
  eqs. `(1.1)`, `(1.2)`, `(1.3)`, and the ODE engine for
  Theorems 1–3 (`svktheo`, `johntheo`, `hadtheo`).
-/

public section

namespace Papers.arxiv_2104_11131

open Real Set Filter MeasureTheory
open scoped Topology

/-! ### 1. Enclosed Mass and Mean Density Ratio -/

/-- Mass enclosed in the ball of radius $r$ for reference density $\mathcal{K}$ and density ratio
$\delta(r) = \rho(r) / \mathcal{K}$: $m(r) = 4\pi \int_0^r \mathcal{K}\delta(s) s^2\,ds$. -/
noncomputable def enclosedMass (K : ℝ) (δ : ℝ → ℝ) (r : ℝ) : ℝ :=
  4 * Real.pi * ∫ s in (0 : ℝ)..r, K * δ s * s ^ 2

theorem enclosedMass_def (K : ℝ) (δ : ℝ → ℝ) (r : ℝ) :
    enclosedMass K δ r = 4 * Real.pi * ∫ s in (0 : ℝ)..r, K * δ s * s ^ 2 := by rfl

@[simp]
theorem enclosedMass_zero (K : ℝ) (δ : ℝ → ℝ) : enclosedMass K δ 0 = 0 := by
  simp [enclosedMass_def]

/-- Dimensionless mean density ratio $\eta(r) = \frac{3}{r^3}\int_0^r \delta(s) s^2\,ds$ for
$r \ne 0$, extended continuously at the center by $\eta(0) = \delta(0)$. -/
noncomputable def meanDensityRatio (δ : ℝ → ℝ) (r : ℝ) : ℝ :=
  if r = 0 then δ 0 else 3 / r ^ 3 * ∫ s in (0 : ℝ)..r, δ s * s ^ 2

theorem meanDensityRatio_def (δ : ℝ → ℝ) (r : ℝ) :
    meanDensityRatio δ r =
      if r = 0 then δ 0 else 3 / r ^ 3 * ∫ s in (0 : ℝ)..r, δ s * s ^ 2 := by rfl

@[simp]
theorem meanDensityRatio_zero (δ : ℝ → ℝ) : meanDensityRatio δ 0 = δ 0 := by
  simp [meanDensityRatio_def]

theorem meanDensityRatio_of_ne_zero (δ : ℝ → ℝ) {r : ℝ} (hr : r ≠ 0) :
    meanDensityRatio δ r = 3 / r ^ 3 * ∫ s in (0 : ℝ)..r, δ s * s ^ 2 := by
  simp [meanDensityRatio_def, hr]

/-- Relation $m(r) = \frac{4\pi}{3}\mathcal{K} r^3 \eta(r)$ for all $r \in \mathbb{R}$. -/
theorem enclosedMass_eq_meanDensityRatio (K : ℝ) (δ : ℝ → ℝ) (r : ℝ) :
    enclosedMass K δ r = 4 * Real.pi / 3 * K * r ^ 3 * meanDensityRatio δ r := by
  by_cases hr : r = 0
  · subst hr; simp
  · rw [enclosedMass_def, meanDensityRatio_of_ne_zero δ hr]
    have hmul : (∫ s in (0 : ℝ)..r, K * δ s * s ^ 2) = K * ∫ s in (0 : ℝ)..r, δ s * s ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun s _ ↦ by ring
    rw [hmul]; field_simp [hr]

/-- Congruence of `meanDensityRatio` for density profiles agreeing on $[0, r]$. -/
theorem meanDensityRatio_congr {δ₁ δ₂ : ℝ → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (h : Set.EqOn δ₁ δ₂ (Set.Icc 0 r)) :
    meanDensityRatio δ₁ r = meanDensityRatio δ₂ r := by
  by_cases hr0 : r = 0
  · subst hr0; simp [h ⟨le_rfl, le_rfl⟩]
  · rw [meanDensityRatio_of_ne_zero δ₁ hr0, meanDensityRatio_of_ne_zero δ₂ hr0]
    congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le hr] at hs; rw [h hs]

private def clampIcc (a b x : ℝ) : ℝ := max a (min b x)

private lemma clampIcc_mem {a b : ℝ} (hab : a ≤ b) (x : ℝ) :
    clampIcc a b x ∈ Set.Icc a b :=
  ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩

private lemma clampIcc_of_mem {a b x : ℝ} (hx : x ∈ Set.Icc a b) :
    clampIcc a b x = x := by
  rw [clampIcc, min_eq_right hx.2, max_eq_right hx.1]

private lemma continuous_clampIcc (a b : ℝ) : Continuous (clampIcc a b) := by
  unfold clampIcc; fun_prop

private lemma lipschitzWith_max_const (a : ℝ) : LipschitzWith 1 (fun x : ℝ ↦ max a x) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simp only [NNReal.coe_one, one_mul, Real.dist_eq]
  rcases le_total a x with hax | hxa <;> rcases le_total a y with hay | hya
  · rw [max_eq_right hax, max_eq_right hay]
  · rw [max_eq_right hax, max_eq_left hya, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith
  · rw [max_eq_left hxa, max_eq_right hay, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith
  · rw [max_eq_left hxa, max_eq_left hya, sub_self, abs_zero]; exact abs_nonneg _

private lemma lipschitzWith_min_const (b : ℝ) : LipschitzWith 1 (fun x : ℝ ↦ min b x) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simp only [NNReal.coe_one, one_mul, Real.dist_eq]
  rcases le_total b x with hbx | hxb <;> rcases le_total b y with hby | hyb
  · rw [min_eq_left hbx, min_eq_left hby, sub_self, abs_zero]; exact abs_nonneg _
  · rw [min_eq_left hbx, min_eq_right hyb, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith
  · rw [min_eq_right hxb, min_eq_left hby, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith
  · rw [min_eq_right hxb, min_eq_right hyb]

private lemma lipschitzWith_clampIcc (a b : ℝ) : LipschitzWith 1 (clampIcc a b) := by
  have h := (lipschitzWith_max_const a).comp (lipschitzWith_min_const b)
  rw [mul_one] at h; exact h

private lemma integral_sq_zero (r : ℝ) : ∫ s in (0 : ℝ)..r, s ^ 2 = r ^ 3 / 3 := by
  rw [integral_pow]; norm_num

private lemma integral_pow_four_unit : ∫ t in (0 : ℝ)..1, t ^ 4 = (1 : ℝ) / 5 := by
  rw [integral_pow]; norm_num

private lemma integral_id_unit : ∫ t in (0 : ℝ)..1, t = (1 : ℝ) / 2 := by
  simpa only [pow_one] using (by rw [integral_pow]; norm_num : ∫ t in (0 : ℝ)..1, t ^ 1 = 1 / 2)

private lemma abs_integral_id_mul_unit_le {f : ℝ → ℝ} {B : ℝ} (hfc : Continuous f)
    (hfB : ∀ t ∈ Set.Icc (0 : ℝ) 1, |f t| ≤ B) :
    |∫ t in (0 : ℝ)..1, t * f t| ≤ B / 2 := by
  have hint : |∫ t in (0 : ℝ)..1, t * f t| ≤ ∫ t in (0 : ℝ)..1, t * B :=
    (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans
      (intervalIntegral.integral_mono_on zero_le_one
        ((continuous_id.mul hfc).abs.intervalIntegrable 0 1)
        ((continuous_id.mul continuous_const).intervalIntegrable 0 1) fun t ht ↦ by
          rw [abs_mul, abs_of_nonneg ht.1]; exact mul_le_mul_of_nonneg_left (hfB t ht) ht.1)
  rw [intervalIntegral.integral_mul_const, integral_id_unit] at hint; linarith

private lemma abs_mul_sub_mul_le (a₁ b₁ a₂ b₂ : ℝ) :
    |a₁ * b₁ - a₂ * b₂| ≤ |a₁| * |b₁ - b₂| + |a₁ - a₂| * |b₂| := by
  have hsp : a₁ * b₁ - a₂ * b₂ = a₁ * (b₁ - b₂) + (a₁ - a₂) * b₂ := by ring
  rw [hsp]
  calc |a₁ * (b₁ - b₂) + (a₁ - a₂) * b₂|
      ≤ |a₁ * (b₁ - b₂)| + |(a₁ - a₂) * b₂| := abs_add_le _ _
    _ = |a₁| * |b₁ - b₂| + |a₁ - a₂| * |b₂| := by rw [abs_mul, abs_mul]

/-- Continuity of `meanDensityRatio δ` on $[0, R]$ when `δ` is continuous on $[0, R]$. -/
theorem continuousOn_meanDensityRatio {R : ℝ} (hR : 0 < R) {δ : ℝ → ℝ}
    (hδ : ContinuousOn δ (Set.Icc 0 R)) :
    ContinuousOn (meanDensityRatio δ) (Set.Icc 0 R) := by
  let δe : ℝ → ℝ := fun s ↦ δ (clampIcc 0 R s)
  have hδe_cont : Continuous δe :=
    hδ.comp_continuous (continuous_clampIcc 0 R) (clampIcc_mem hR.le)
  have hδe_eq : ∀ r ∈ Set.Icc 0 R,
      (∫ s in (0 : ℝ)..r, δ s * s ^ 2) = ∫ s in (0 : ℝ)..r, δe s * s ^ 2 := fun r hr ↦ by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le hr.1] at hs; simp [δe, clampIcc_of_mem ⟨hs.1, hs.2.trans hr.2⟩]
  have hint_cont : Continuous fun r : ℝ ↦ ∫ s in (0 : ℝ)..r, δe s * s ^ 2 :=
    intervalIntegral.continuous_primitive
      (fun a b ↦ (hδe_cont.mul (continuous_pow 2)).intervalIntegrable a b) 0
  intro r hr
  by_cases hr0 : r = 0
  · subst hr0
    rw [ContinuousWithinAt, meanDensityRatio_zero, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨ρ, hρ, hball⟩ :=
      Metric.tendsto_nhdsWithin_nhds.mp (hδ 0 ⟨le_rfl, hR.le⟩) (ε / 2) (half_pos hε)
    refine ⟨ρ, hρ, fun x hx hxd ↦ ?_⟩
    by_cases hx0 : x = 0
    · subst hx0; simpa using hε
    · have hxpos : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
      rw [meanDensityRatio_of_ne_zero δ hx0, Real.dist_eq]
      have h1 : IntervalIntegrable (fun s ↦ δ s * s ^ 2) volume 0 x :=
        ((hδ.mono (Set.Icc_subset_Icc_right hx.2)).mul
          (continuous_pow 2).continuousOn).intervalIntegrable_of_Icc hx.1
      have h2 : IntervalIntegrable (fun s ↦ δ 0 * s ^ 2) volume 0 x :=
        (continuous_const.mul (continuous_pow 2) : Continuous fun s : ℝ ↦ δ 0 * s ^ 2)
          |>.intervalIntegrable 0 x
      have hsub : 3 / x ^ 3 * (∫ s in (0 : ℝ)..x, δ s * s ^ 2) - δ 0 =
          3 / x ^ 3 * ∫ s in (0 : ℝ)..x, (δ s - δ 0) * s ^ 2 := by
        have hdiff : (∫ s in (0 : ℝ)..x, (δ s - δ 0) * s ^ 2) =
            (∫ s in (0 : ℝ)..x, δ s * s ^ 2) - ∫ s in (0 : ℝ)..x, δ 0 * s ^ 2 := by
          rw [← intervalIntegral.integral_sub h1 h2]
          exact intervalIntegral.integral_congr fun s _ ↦ by ring
        rw [hdiff, intervalIntegral.integral_const_mul, integral_sq_zero]; field_simp [hxpos.ne']
      rw [hsub, abs_mul, abs_of_pos (div_pos (by norm_num) (pow_pos hxpos 3))]
      have hbd : |∫ s in (0 : ℝ)..x, (δ s - δ 0) * s ^ 2| ≤ ∫ s in (0 : ℝ)..x, (ε / 2) * s ^ 2 :=
        (intervalIntegral.abs_integral_le_integral_abs hx.1).trans
          (intervalIntegral.integral_mono_on hx.1
            ((((hδ.mono (Set.Icc_subset_Icc_right hx.2)).sub continuousOn_const).mul
              (continuous_pow 2).continuousOn).abs.intervalIntegrable_of_Icc hx.1)
            ((continuous_const.mul (continuous_pow 2) :
              Continuous fun s : ℝ ↦ (ε / 2) * s ^ 2).intervalIntegrable 0 x) fun s hs ↦ by
              rw [abs_mul, abs_of_nonneg (sq_nonneg s)]
              have hsd : dist s 0 < ρ := by
                rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
                rw [Real.dist_eq, sub_zero, abs_of_nonneg hx.1] at hxd
                exact hs.2.trans_lt hxd
              exact mul_le_mul_of_nonneg_right (hball ⟨hs.1, hs.2.trans hx.2⟩ hsd).le (sq_nonneg s))
      rw [intervalIntegral.integral_const_mul, integral_sq_zero] at hbd
      have hcalc : 3 / x ^ 3 * (ε / 2 * (x ^ 3 / 3)) = ε / 2 := by field_simp [hxpos.ne']
      have hle := mul_le_mul_of_nonneg_left hbd
        (div_nonneg (by norm_num : (0 : ℝ) ≤ 3) (pow_nonneg hx.1 3))
      linarith
  · have hrpos : 0 < r := lt_of_le_of_ne hr.1 (Ne.symm hr0)
    have hcont : ContinuousAt (fun x : ℝ ↦ 3 / x ^ 3 * ∫ s in (0 : ℝ)..x, δe s * s ^ 2) r :=
      (continuousAt_const.div (continuous_pow 3).continuousAt (pow_ne_zero 3 hr0)).mul
        hint_cont.continuousAt
    refine hcont.continuousWithinAt.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hrpos), self_mem_nhdsWithin] with x
        hxpos hxIcc
      rw [meanDensityRatio_of_ne_zero δ (ne_of_gt hxpos), hδe_eq x hxIcc]
    · rw [meanDensityRatio_of_ne_zero δ hr0, hδe_eq r hr]

/-- Derivative of `meanDensityRatio δ` within $[0, R]$ for $r \in (0, R]$:
$\eta'(r) = -\frac{3}{r}(\eta(r) - \delta(r))$. -/
theorem hasDerivWithinAt_meanDensityRatio {R : ℝ} (hR : 0 < R) {δ : ℝ → ℝ}
    (hδ : ContinuousOn δ (Set.Icc 0 R)) {r : ℝ} (hr : r ∈ Set.Ioc 0 R) :
    HasDerivWithinAt (meanDensityRatio δ)
      (-3 / r * (meanDensityRatio δ r - δ r)) (Set.Icc 0 R) r := by
  let δe : ℝ → ℝ := fun s ↦ δ (clampIcc 0 R s)
  have hδe_cont : Continuous δe :=
    hδ.comp_continuous (continuous_clampIcc 0 R) (clampIcc_mem hR.le)
  have hmul_cont : Continuous fun s : ℝ ↦ δe s * s ^ 2 := hδe_cont.mul (continuous_pow 2)
  have hI : HasDerivAt (fun x : ℝ ↦ ∫ s in (0 : ℝ)..x, δe s * s ^ 2) (δe r * r ^ 2) r :=
    intervalIntegral.integral_hasDerivAt_right (hmul_cont.intervalIntegrable 0 r)
      (hmul_cont.stronglyMeasurableAtFilter _ _) hmul_cont.continuousAt
  have h3 : HasDerivAt (fun x : ℝ ↦ (3 : ℝ) / x ^ 3) (-9 / r ^ 4) r := by
    have hpow : HasDerivAt (fun x : ℝ ↦ x ^ 3) (3 * r ^ 2) r := by
      simpa using hasDerivAt_pow 3 r
    refine ((hasDerivAt_const r (3 : ℝ)).div hpow (pow_ne_zero 3 hr.1.ne')).congr_deriv ?_
    field_simp [hr.1.ne']; ring
  have hprod : HasDerivAt (fun x : ℝ ↦ 3 / x ^ 3 * ∫ s in (0 : ℝ)..x, δe s * s ^ 2)
      (-3 / r * (meanDensityRatio δ r - δ r)) r := by
    refine (h3.mul hI).congr_deriv ?_
    have hδer : δe r = δ r := by simp [δe, clampIcc_of_mem ⟨hr.1.le, hr.2⟩]
    have hInt : (∫ s in (0 : ℝ)..r, δe s * s ^ 2) = ∫ s in (0 : ℝ)..r, δ s * s ^ 2 := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le hr.1.le] at hs; simp [δe, clampIcc_of_mem ⟨hs.1, hs.2.trans hr.2⟩]
    rw [meanDensityRatio_of_ne_zero δ hr.1.ne', hδer, hInt]; field_simp [hr.1.ne']; ring
  refine hprod.hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hr.1), self_mem_nhdsWithin] with x
      hxpos hxIcc
    rw [meanDensityRatio_of_ne_zero δ (ne_of_gt hxpos)]
    congr 1; refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le hxIcc.1] at hs; simp [δe, clampIcc_of_mem ⟨hs.1, hs.2.trans hxIcc.2⟩]
  · rw [meanDensityRatio_of_ne_zero δ hr.1.ne']
    congr 1; refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le hr.1.le] at hs; simp [δe, clampIcc_of_mem ⟨hs.1, hs.2.trans hr.2⟩]

/-- Two-sided derivative of `meanDensityRatio δ` on $(0, R)$. -/
theorem hasDerivAt_meanDensityRatio {R : ℝ} (hR : 0 < R) {δ : ℝ → ℝ}
    (hδ : ContinuousOn δ (Set.Icc 0 R)) {r : ℝ} (hr : r ∈ Set.Ioo 0 R) :
    HasDerivAt (meanDensityRatio δ) (-3 / r * (meanDensityRatio δ r - δ r)) r :=
  (hasDerivWithinAt_meanDensityRatio hR hδ ⟨hr.1, hr.2.le⟩).hasDerivAt
    (Icc_mem_nhds hr.1 hr.2)

/-- Equivalent form $r \eta'(r) = -3 (\eta(r) - \delta(r))$ on $(0, R)$. -/
theorem mul_deriv_meanDensityRatio {R : ℝ} (hR : 0 < R) {δ : ℝ → ℝ}
    (hδ : ContinuousOn δ (Set.Icc 0 R)) {r : ℝ} (hr : r ∈ Set.Ioo 0 R) :
    r * deriv (meanDensityRatio δ) r = -3 * (meanDensityRatio δ r - δ r) := by
  rw [(hasDerivAt_meanDensityRatio hR hδ hr).deriv]; field_simp [hr.1.ne']

/-- Pointwise bounds on `δ` propagate to `meanDensityRatio δ`. -/
theorem meanDensityRatio_mem_Icc {R : ℝ} {δ : ℝ → ℝ}
    (hδ : ContinuousOn δ (Set.Icc 0 R)) {a b r : ℝ} (hr : r ∈ Set.Icc 0 R)
    (h : ∀ s ∈ Set.Icc 0 r, δ s ∈ Set.Icc a b) :
    meanDensityRatio δ r ∈ Set.Icc a b := by
  by_cases hr0 : r = 0
  · subst hr0; simpa using h 0 ⟨le_rfl, le_rfl⟩
  · have hrpos : 0 < r := lt_of_le_of_ne hr.1 (Ne.symm hr0)
    rw [meanDensityRatio_of_ne_zero δ hr0]
    have hint_δ : IntervalIntegrable (fun s ↦ δ s * s ^ 2) volume 0 r :=
      ((hδ.mono (Set.Icc_subset_Icc_right hr.2)).mul
        (continuous_pow 2).continuousOn).intervalIntegrable_of_Icc hr.1
    have hpos3 : 0 < 3 / r ^ 3 := div_pos (by norm_num) (pow_pos hrpos 3)
    have hlo : a * (r ^ 3 / 3) ≤ ∫ s in (0 : ℝ)..r, δ s * s ^ 2 := by
      rw [← integral_sq_zero, ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_mono_on hr.1
        ((continuous_const.mul (continuous_pow 2) : Continuous fun s : ℝ ↦ a * s ^ 2)
          |>.intervalIntegrable 0 r) hint_δ
        fun s hs ↦ mul_le_mul_of_nonneg_right (h s hs).1 (sq_nonneg s)
    have hhi : (∫ s in (0 : ℝ)..r, δ s * s ^ 2) ≤ b * (r ^ 3 / 3) := by
      rw [← integral_sq_zero, ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_mono_on hr.1 hint_δ
        ((continuous_const.mul (continuous_pow 2) : Continuous fun s : ℝ ↦ b * s ^ 2)
          |>.intervalIntegrable 0 r)
        fun s hs ↦ mul_le_mul_of_nonneg_right (h s hs).2 (sq_nonneg s)
    exact ⟨by calc a = 3 / r ^ 3 * (a * (r ^ 3 / 3)) := by field_simp [hrpos.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left hlo hpos3.le,
      by calc _ ≤ 3 / r ^ 3 * (b * (r ^ 3 / 3)) := mul_le_mul_of_nonneg_left hhi hpos3.le
        _ = b := by field_simp [hrpos.ne']⟩

/-- If `δ` is strictly decreasing and continuous on $[0, r]$ with $r > 0$, then
$\delta(r) < \eta(r) < \delta(0)$. -/
theorem delta_lt_meanDensityRatio_lt_zero {δ : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hδc : ContinuousOn δ (Set.Icc 0 r)) (hanti : StrictAntiOn δ (Set.Icc 0 r)) :
    δ r < meanDensityRatio δ r ∧ meanDensityRatio δ r < δ 0 := by
  rw [meanDensityRatio_of_ne_zero δ hr.ne']
  have hpos3 : 0 < 3 / r ^ 3 := div_pos (by norm_num) (pow_pos hr 3)
  have hint_δ : IntervalIntegrable (fun s ↦ δ s * s ^ 2) volume 0 r :=
    (hδc.mul (continuous_pow 2).continuousOn).intervalIntegrable_of_Icc hr.le
  constructor
  · have hpos : 0 < ∫ s in (0 : ℝ)..r, (δ s - δ r) * s ^ 2 :=
      intervalIntegral.integral_pos hr
        ((hδc.sub continuousOn_const).mul (continuous_pow 2).continuousOn)
        (fun s hs ↦ mul_nonneg
          (sub_nonneg.mpr (hanti.antitoneOn ⟨hs.1.le, hs.2⟩ ⟨hr.le, le_rfl⟩ hs.2)) (sq_nonneg s))
        ⟨r / 2, ⟨by linarith, by linarith⟩, mul_pos
          (sub_pos.mpr (hanti ⟨by linarith, by linarith⟩ ⟨hr.le, le_rfl⟩ (by linarith)))
          (sq_pos_of_pos (half_pos hr))⟩
    have hc : IntervalIntegrable (fun s : ℝ ↦ δ r * s ^ 2) volume 0 r :=
      (continuous_const.mul (continuous_pow 2) : Continuous fun s : ℝ ↦ δ r * s ^ 2)
        |>.intervalIntegrable 0 r
    have hsplit : (∫ s in (0 : ℝ)..r, (δ s - δ r) * s ^ 2) =
        (∫ s in (0 : ℝ)..r, δ s * s ^ 2) - δ r * (r ^ 3 / 3) := by
      rw [← integral_sq_zero, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_sub hint_δ hc]
      exact intervalIntegral.integral_congr fun s _ ↦ by ring
    rw [hsplit, sub_pos] at hpos
    calc δ r = 3 / r ^ 3 * (δ r * (r ^ 3 / 3)) := by field_simp [hr.ne']
      _ < _ := mul_lt_mul_of_pos_left hpos hpos3
  · have hpos : 0 < ∫ s in (0 : ℝ)..r, (δ 0 - δ s) * s ^ 2 :=
      intervalIntegral.integral_pos hr
        ((continuousOn_const.sub hδc).mul (continuous_pow 2).continuousOn)
        (fun s hs ↦ mul_nonneg
          (sub_nonneg.mpr (hanti.antitoneOn ⟨le_rfl, hr.le⟩ ⟨hs.1.le, hs.2⟩ hs.1.le))
          (sq_nonneg s))
        ⟨r / 2, ⟨by linarith, by linarith⟩, mul_pos
          (sub_pos.mpr (hanti ⟨le_rfl, hr.le⟩ ⟨by linarith, by linarith⟩ (half_pos hr)))
          (sq_pos_of_pos (half_pos hr))⟩
    have hc : IntervalIntegrable (fun s : ℝ ↦ δ 0 * s ^ 2) volume 0 r :=
      (continuous_const.mul (continuous_pow 2) : Continuous fun s : ℝ ↦ δ 0 * s ^ 2)
        |>.intervalIntegrable 0 r
    have hsplit : (∫ s in (0 : ℝ)..r, (δ 0 - δ s) * s ^ 2) =
        δ 0 * (r ^ 3 / 3) - ∫ s in (0 : ℝ)..r, δ s * s ^ 2 := by
      rw [← integral_sq_zero, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_sub hc hint_δ]
      exact intervalIntegral.integral_congr fun s _ ↦ by ring
    rw [hsplit, sub_pos] at hpos
    calc _ < 3 / r ^ 3 * (δ 0 * (r ^ 3 / 3)) := mul_lt_mul_of_pos_left hpos hpos3
      _ = δ 0 := by field_simp [hr.ne']

/-! ### 2. Equivalence `(1.1) ↔ (1.3a)` and Definitions of Regular Static Balls -/

/-- Chain rule for $r \mapsto \widehat{p}_{\mathrm{rad}}(\delta(r), \eta(r))$ when
$\widehat{p}_{\mathrm{rad}}$ is differentiable at $(\delta(r), \eta(r))$. -/
theorem hasDerivAt_comp_prad {pRad : ℝ → ℝ → ℝ} {δ η : ℝ → ℝ} {r δ' η' : ℝ}
    (hp : DifferentiableAt ℝ (Function.uncurry pRad) (δ r, η r))
    (hδ : HasDerivAt δ δ' r) (hη : HasDerivAt η η' r) :
    HasDerivAt (fun s ↦ pRad (δ s) (η s))
      (generalAHat pRad (δ r) (η r) * δ' +
        deriv (fun y ↦ pRad (δ r) y) (η r) * η') r := by
  let f : ℝ × ℝ → ℝ := Function.uncurry pRad
  let L := fderiv ℝ f (δ r, η r)
  have hf : HasFDerivAt f L (δ r, η r) := hp.hasFDerivAt
  have h1 : HasDerivAt (fun x : ℝ ↦ pRad x (η r)) (L (1, 0)) (δ r) := by
    simpa [Function.comp_def, f] using hf.comp_hasDerivAt (δ r)
      (HasDerivAt.prodMk (hasDerivAt_id (δ r)) (hasDerivAt_const (δ r) (η r)))
  have h2 : HasDerivAt (fun y : ℝ ↦ pRad (δ r) y) (L (0, 1)) (η r) := by
    simpa [Function.comp_def, f] using hf.comp_hasDerivAt (η r)
      (HasDerivAt.prodMk (hasDerivAt_const (η r) (δ r)) (hasDerivAt_id (η r)))
  have hcomp : HasDerivAt (fun s ↦ pRad (δ s) (η s)) (L (δ', η')) r := by
    simpa [Function.comp_def, f] using hf.comp_hasDerivAt r (HasDerivAt.prodMk hδ hη)
  refine hcomp.congr_deriv ?_
  have hdecomp : (δ', η') = δ' • ((1 : ℝ), (0 : ℝ)) + η' • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  rw [hdecomp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    generalAHat_def, h1.deriv, h2.deriv]; ring

/-- Equivalence `(1.1) ↔ (1.3a)` on $(0, R)$ for constitutive functions `(pRad, pTan)` and
coefficient `bHat` matching `generalBHat pRad pTan` off the diagonal. -/
theorem eulerStaticEq_iff_deltaSystem {pRad pTan bHat : ℝ → ℝ → ℝ} {G K R r : ℝ}
    {δ : ℝ → ℝ} (hR : 0 < R) (hr : r ∈ Set.Ioo 0 R)
    (hδc : ContinuousOn δ (Set.Icc 0 R)) (hδd : DifferentiableAt ℝ δ r)
    (hp : DifferentiableAt ℝ (Function.uncurry pRad) (δ r, meanDensityRatio δ r))
    (hdiag : δ r = meanDensityRatio δ r →
      pTan (δ r) (meanDensityRatio δ r) = pRad (δ r) (meanDensityRatio δ r))
    (hb : δ r ≠ meanDensityRatio δ r →
      bHat (δ r) (meanDensityRatio δ r) = generalBHat pRad pTan (δ r) (meanDensityRatio δ r)) :
    (deriv (fun s ↦ pRad (δ s) (meanDensityRatio δ s)) r =
      2 / r * (pTan (δ r) (meanDensityRatio δ r) - pRad (δ r) (meanDensityRatio δ r)) -
        G * (K * δ r) * enclosedMass K δ r / r ^ 2) ↔
    (generalAHat pRad (δ r) (meanDensityRatio δ r) * deriv δ r =
      bHat (δ r) (meanDensityRatio δ r) / r * (meanDensityRatio δ r - δ r) -
        4 * Real.pi * G / 3 * K ^ 2 * r * meanDensityRatio δ r * δ r) := by
  set η := meanDensityRatio δ with hη_def
  have hηd : HasDerivAt η (-3 / r * (η r - δ r)) r := hasDerivAt_meanDensityRatio hR hδc hr
  have hprad' : deriv (fun s ↦ pRad (δ s) (η s)) r =
      generalAHat pRad (δ r) (η r) * deriv δ r +
        deriv (fun y ↦ pRad (δ r) y) (η r) * (-3 / r * (η r - δ r)) :=
    (hasDerivAt_comp_prad hp hδd.hasDerivAt hηd).deriv
  have hgrav : G * (K * δ r) * enclosedMass K δ r / r ^ 2 =
      4 * Real.pi * G / 3 * K ^ 2 * r * η r * δ r := by
    rw [enclosedMass_eq_meanDensityRatio, ← hη_def]; field_simp [hr.1.ne']
  have hb_term :
      2 / r * (pTan (δ r) (η r) - pRad (δ r) (η r)) -
        deriv (fun y ↦ pRad (δ r) y) (η r) * (-3 / r * (η r - δ r)) =
      bHat (δ r) (η r) / r * (η r - δ r) := by
    by_cases heq : δ r = η r
    · rw [hdiag heq, sub_self, heq, sub_self]; ring
    · have hne : η r - δ r ≠ 0 := sub_ne_zero.mpr (Ne.symm heq)
      rw [hb heq, generalBHat_def]; field_simp [hr.1.ne', hne]; ring
  rw [hprad', hgrav]; constructor <;> intro h <;> linarith

/-- Specialization of `eulerStaticEq_iff_deltaSystem` to `bHat = generalBHat pRad pTan`. -/
theorem eulerStaticEq_iff_deltaSystem_general {pRad pTan : ℝ → ℝ → ℝ} {G K R r : ℝ}
    {δ : ℝ → ℝ} (hR : 0 < R) (hr : r ∈ Set.Ioo 0 R)
    (hδc : ContinuousOn δ (Set.Icc 0 R)) (hδd : DifferentiableAt ℝ δ r)
    (hp : DifferentiableAt ℝ (Function.uncurry pRad) (δ r, meanDensityRatio δ r))
    (hdiag : δ r = meanDensityRatio δ r →
      pTan (δ r) (meanDensityRatio δ r) = pRad (δ r) (meanDensityRatio δ r)) :
    (deriv (fun s ↦ pRad (δ s) (meanDensityRatio δ s)) r =
      2 / r * (pTan (δ r) (meanDensityRatio δ r) - pRad (δ r) (meanDensityRatio δ r)) -
        G * (K * δ r) * enclosedMass K δ r / r ^ 2) ↔
    (generalAHat pRad (δ r) (meanDensityRatio δ r) * deriv δ r =
      generalBHat pRad pTan (δ r) (meanDensityRatio δ r) / r * (meanDensityRatio δ r - δ r) -
        4 * Real.pi * G / 3 * K ^ 2 * r * meanDensityRatio δ r * δ r) :=
  eulerStaticEq_iff_deltaSystem hR hr hδc hδd hp hdiag (fun _ ↦ rfl)

/-- A regular static self-gravitating elastic ball of radius $R > 0$ with reference density
$\mathcal{K}$, central density $\rho(0) = \rho_c$, positive radial pressure in $[0, R)$, and
vanishing radial pressure at the free boundary $r = R$, solving Euler equilibrium `(1.1)`. -/
structure IsRegularStaticBall (pRad pTan : ℝ → ℝ → ℝ) (G K ρc R : ℝ) (δ : ℝ → ℝ) : Prop where
  /-- Strictly positive ball radius $R > 0$. -/
  radius_pos : 0 < R
  /-- Density ratio $\delta$ is $C^1$ (continuously differentiable) on $[0, R]$. -/
  contDiffOn : ContDiffOn ℝ 1 δ (Set.Icc 0 R)
  /-- Strictly positive density ratio on $[0, R]$. -/
  pos : ∀ r ∈ Set.Icc 0 R, 0 < δ r
  /-- Prescribed central density $\rho(0) = \mathcal{K}\delta(0) = \rho_c$. -/
  center_density : K * δ 0 = ρc
  /-- Spherically symmetric static Euler equilibrium equation `(1.1)` on $(0, R)$. -/
  euler_eq : ∀ r ∈ Set.Ioo 0 R,
    deriv (fun s ↦ pRad (δ s) (meanDensityRatio δ s)) r =
      2 / r * (pTan (δ r) (meanDensityRatio δ r) - pRad (δ r) (meanDensityRatio δ r)) -
        G * (K * δ r) * enclosedMass K δ r / r ^ 2
  /-- Positive radial pressure throughout the interior $[0, R)$ (including the center). -/
  prad_pos : ∀ r ∈ Set.Ico 0 R, 0 < pRad (δ r) (meanDensityRatio δ r)
  /-- Free-boundary condition $p_{\mathrm{rad}}(R) = 0$. -/
  prad_boundary : pRad (δ R) (meanDensityRatio δ R) = 0

/-- Density ratio $\delta$ of a regular static ball is continuous on $[0, R]$. -/
theorem IsRegularStaticBall.continuousOn {pRad pTan : ℝ → ℝ → ℝ} {G K ρc R : ℝ} {δ : ℝ → ℝ}
    (h : IsRegularStaticBall pRad pTan G K ρc R δ) : ContinuousOn δ (Set.Icc 0 R) :=
  h.contDiffOn.continuousOn

/-- Density ratio $\delta$ of a regular static ball is differentiable in the interior $(0, R)$. -/
theorem IsRegularStaticBall.differentiableAt {pRad pTan : ℝ → ℝ → ℝ} {G K ρc R : ℝ} {δ : ℝ → ℝ}
    (h : IsRegularStaticBall pRad pTan G K ρc R δ) :
    ∀ r ∈ Set.Ioo 0 R, DifferentiableAt ℝ δ r := fun r hr ↦
  (h.contDiffOn.differentiableOn one_ne_zero r (Set.Ioo_subset_Icc_self hr)).differentiableAt
    (Icc_mem_nhds hr.1 hr.2)

/-- A strongly regular static self-gravitating elastic ball: a regular static ball satisfying the
strict hyperbolicity condition $\partial_\delta \widehat{p}_{\mathrm{rad}}(\delta(r),\eta(r)) > 0$
on all of $[0, R]$. -/
structure IsStronglyRegularStaticBall (pRad pTan : ℝ → ℝ → ℝ) (G K ρc R : ℝ) (δ : ℝ → ℝ) :
    Prop where
  /-- Underlying regular static ball. -/
  toRegular : IsRegularStaticBall pRad pTan G K ρc R δ
  /-- Strict hyperbolicity $\widehat{a}(\delta(r), \eta(r)) > 0$ up to the boundary $[0, R]$. -/
  hyperbolic : ∀ r ∈ Set.Icc 0 R, 0 < generalAHat pRad (δ r) (meanDensityRatio δ r)

/-- Central density ratio $\delta(0) = \rho_c / \mathcal{K}$ for any regular static ball. -/
theorem regularStaticBall_delta_zero {pRad pTan : ℝ → ℝ → ℝ} {G K ρc R : ℝ} {δ : ℝ → ℝ}
    (hK : K ≠ 0) (h : IsRegularStaticBall pRad pTan G K ρc R δ) :
    δ 0 = ρc / K := by
  have h0 := h.center_density; field_simp [hK]; linarith

/-- Necessity of positive central pressure: any regular static ball has $\rho_c / \mathcal{K} > 0$
and $\widehat{p}_{\mathrm{rad}}(\rho_c / \mathcal{K}, \rho_c / \mathcal{K}) > 0$. -/
theorem regularStaticBall_center_prad_pos {pRad pTan : ℝ → ℝ → ℝ} {G K ρc R : ℝ} {δ : ℝ → ℝ}
    (hK : 0 < K) (h : IsRegularStaticBall pRad pTan G K ρc R δ) :
    0 < ρc / K ∧ 0 < pRad (ρc / K) (ρc / K) := by
  have hδ0 : δ 0 = ρc / K := regularStaticBall_delta_zero hK.ne' h
  have hpos : 0 < δ 0 := h.pos 0 ⟨le_rfl, h.radius_pos.le⟩
  have hprad : 0 < pRad (δ 0) (meanDensityRatio δ 0) := h.prad_pos 0 ⟨le_rfl, h.radius_pos⟩
  rw [meanDensityRatio_zero, hδ0] at hprad; rw [hδ0] at hpos
  exact ⟨hpos, hprad⟩

end Papers.arxiv_2104_11131
