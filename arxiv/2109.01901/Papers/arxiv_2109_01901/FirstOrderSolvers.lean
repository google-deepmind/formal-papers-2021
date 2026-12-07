module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siu A. Chin, Durward Cator, "The anatomy of
   Boris type solvers and the Lie operator formalism for deriving large time-step magnetic field
   integrators", arXiv:2109.01901 (v2), https://arxiv.org/abs/2109.01901, DOI:
   https://doi.org/10.1016/j.jcp.2022.111422. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Papers.arxiv_2109_01901.VolumePreservation

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# First-Order and Leap-Frog Magnetic Boris-Type Solvers

Formalizes Section 3 (Eqs. (3.1)–(3.24)) of Chin and Cator (`arXiv:2109.01901v2`)
under standard Lean axioms:
- Effective rotation angles $\theta_B(\theta) = 2\arctan(\theta/2)$ (`borisAngle`, Eq. (3.11))
  and $\theta_C(\theta) = 2\arcsin(\theta/2)$ (`asinAngle`, Eq. (3.17)), exact half-angle and
  full-angle trigonometric identities (Eqs. (3.14)–(3.18)), and small-$\theta$ Taylor remainder
  bounds (Eq. (3.20)).
- The nine first-order and staggered leap-frog magnetic integrators:
  - Velocity-first (`1A`): `stepM1A`, `stepB1A`, `stepC1A` (Eq. (3.2))
  - Position-first (`1B`): `stepM1B`, `stepB1B`, `stepC1B` (Eq. (3.3))
  - Staggered leap-frog (`LF`): `stepMLF`, `stepBLF`, `stepCLF` with half-step initialization
    `initMagLF` (Eqs. (3.9)–(3.10))
- Exact kinetic energy conservation and exact phase-space `MeasurePreserving` volume preservation
  in arbitrary magnetic fields for all nine integrators.
- Exact constant-magnetic-field gyrocenter $(x_c, y_c)$ and gyroradius $R_g$ invariants for all
  $n \in \mathbb{N}$ across all nine solvers (Eqs. (3.4)–(3.19)), large-$\Delta t$ growth bounds,
  the $\Delta t = \pi/4$ four-step square orbit, Parker–Birdsall Figs. 2–3 parameters, and the
  radial Gaussian magnetic field $R_g^B = 1$ calibration (Eqs. (3.22)–(3.24)).

## Main declarations
- `borisAngle`, `asinAngle`, `sin_borisAngle`, `cos_borisAngle`, `sin_asinAngle`, `cos_asinAngle`
- `borisAngle_taylor_bound`, `asinAngle_taylor_bound`
- `stepMag1A`, `stepM1A`, `stepB1A`, `stepC1A`
- `stepMag1B`, `stepM1B`, `stepB1B`, `stepC1B`
- `stepMagLF`, `stepMLF`, `stepBLF`, `stepCLF`, `initMagLF`
- `stepM1B_const_gyrocircle`, `stepM1A_const_gyrocircle`, `stepMLF_const_gyrocircle`
- `stepB1B_const_gyrocircle`, `stepB1A_const_gyrocircle`, `stepBLF_const_gyrocircle`
- `stepC1B_const_gyrocircle`, `stepC1A_const_gyrocircle`, `stepCLF_const_gyrocircle`

## Source correspondence
- `ManyborRevisedFinal.tex`, Section 3, Eqs. (3.1)–(3.24).

## Formalization Notes
- None in this module.
-/

public section

namespace Papers.arxiv_2109_01901

open MeasureTheory
open scoped EuclideanSpace RealInnerProductSpace

/-! ### Boris and Arcsine Effective Rotation Angles (Eqs. (3.11)–(3.20)) -/

section EffectiveAngles

/-- Boris effective rotation angle $\theta_B(\theta) = 2\arctan(\theta/2)$ satisfying
$\tan(\theta_B/2) = \theta/2$ (Eq. (3.11)). -/
@[nolint defsWithUnderscore]
noncomputable def borisAngle (θ : ℝ) : ℝ := 2 * Real.arctan (θ / 2)

/-- Arcsine effective rotation angle $\theta_C(\theta) = 2\arcsin(\theta/2)$ satisfying
$\sin(\theta_C/2) = \theta/2$ on $|\theta| \le 2$ (Eq. (3.17)). -/
@[nolint defsWithUnderscore]
noncomputable def asinAngle (θ : ℝ) : ℝ := 2 * Real.arcsin (θ / 2)

theorem borisAngle_def : borisAngle = fun θ ↦ 2 * Real.arctan (θ / 2) := by
  ext θ; rw [borisAngle]

@[simp] theorem borisAngle_apply (θ : ℝ) : borisAngle θ = 2 * Real.arctan (θ / 2) := by
  rw [borisAngle]

theorem borisAngle_zero : borisAngle 0 = 0 := by simp

theorem asinAngle_def : asinAngle = fun θ ↦ 2 * Real.arcsin (θ / 2) := by
  ext θ; rw [asinAngle]

@[simp] theorem asinAngle_apply (θ : ℝ) : asinAngle θ = 2 * Real.arcsin (θ / 2) := by
  rw [asinAngle]

theorem asinAngle_zero : asinAngle 0 = 0 := by simp

/-- Half-angle tangent identity $\tan(\theta_B/2) = \theta/2$ (Eq. (3.11)). -/
theorem tan_half_borisAngle (θ : ℝ) : Real.tan (borisAngle θ / 2) = θ / 2 := by
  rw [borisAngle_apply, mul_div_cancel_left₀ _ two_ne_zero, Real.tan_arctan]

/-- Half-angle sine identity $\sin(\theta_B/2) = (\theta/2)/\sqrt{1 + \theta^2/4}$. -/
theorem sin_half_borisAngle (θ : ℝ) :
    Real.sin (borisAngle θ / 2) = (θ / 2) / Real.sqrt (1 + θ ^ 2 / 4) := by
  rw [borisAngle_apply, mul_div_cancel_left₀ _ two_ne_zero, Real.sin_arctan]
  have hsq : (θ / 2) ^ 2 = θ ^ 2 / 4 := by ring
  rw [hsq]

/-- Half-angle cosine identity $\cos(\theta_B/2) = 1/\sqrt{1 + \theta^2/4}$. -/
theorem cos_half_borisAngle (θ : ℝ) :
    Real.cos (borisAngle θ / 2) = 1 / Real.sqrt (1 + θ ^ 2 / 4) := by
  rw [borisAngle_apply, mul_div_cancel_left₀ _ two_ne_zero, Real.cos_arctan]
  have hsq : (θ / 2) ^ 2 = θ ^ 2 / 4 := by ring
  rw [hsq]

/-- Rational sine formula $\sin\theta_B = \frac{\theta}{1 + \theta^2/4}$ (Eq. (3.14)). -/
theorem sin_borisAngle (θ : ℝ) : Real.sin (borisAngle θ) = θ / (1 + θ ^ 2 / 4) := by
  have h2 : borisAngle θ = 2 * (borisAngle θ / 2) := by ring
  rw [h2, Real.sin_two_mul, sin_half_borisAngle, cos_half_borisAngle]
  have hpos : 0 < 1 + θ ^ 2 / 4 := by positivity
  have hsq : Real.sqrt (1 + θ ^ 2 / 4) ^ 2 = 1 + θ ^ 2 / 4 := Real.sq_sqrt hpos.le
  calc 2 * ((θ / 2) / Real.sqrt (1 + θ ^ 2 / 4)) * (1 / Real.sqrt (1 + θ ^ 2 / 4))
      = θ / (Real.sqrt (1 + θ ^ 2 / 4) ^ 2) := by ring
    _ = θ / (1 + θ ^ 2 / 4) := by rw [hsq]

/-- Rational cosine formula $\cos\theta_B = \frac{1 - \theta^2/4}{1 + \theta^2/4}$
(Eq. (3.15)). -/
theorem cos_borisAngle (θ : ℝ) :
    Real.cos (borisAngle θ) = (1 - θ ^ 2 / 4) / (1 + θ ^ 2 / 4) := by
  have h2 : borisAngle θ = 2 * (borisAngle θ / 2) := by ring
  rw [h2, Real.cos_two_mul, cos_half_borisAngle]
  have hpos : 0 < 1 + θ ^ 2 / 4 := by positivity
  have hsq : Real.sqrt (1 + θ ^ 2 / 4) ^ 2 = 1 + θ ^ 2 / 4 := Real.sq_sqrt hpos.le
  calc 2 * (1 / Real.sqrt (1 + θ ^ 2 / 4)) ^ 2 - 1
      = 2 / (Real.sqrt (1 + θ ^ 2 / 4) ^ 2) - 1 := by ring
    _ = 2 / (1 + θ ^ 2 / 4) - 1 := by rw [hsq]
    _ = (1 - θ ^ 2 / 4) / (1 + θ ^ 2 / 4) := by field_simp [hpos.ne']; ring

/-- Half-angle sine identity $\sin(\theta_C/2) = \theta/2$ for $|\theta| \le 2$ (Eq. (3.17)). -/
theorem sin_half_asinAngle {θ : ℝ} (hθ : |θ| ≤ 2) :
    Real.sin (asinAngle θ / 2) = θ / 2 := by
  rw [abs_le] at hθ
  rw [asinAngle_apply, mul_div_cancel_left₀ _ two_ne_zero, Real.sin_arcsin] <;> linarith

/-- Half-angle cosine identity $\cos(\theta_C/2) = \sqrt{1 - \theta^2/4}$ (Eq. (3.17)). -/
theorem cos_half_asinAngle (θ : ℝ) :
    Real.cos (asinAngle θ / 2) = Real.sqrt (1 - θ ^ 2 / 4) := by
  rw [asinAngle_apply, mul_div_cancel_left₀ _ two_ne_zero, Real.cos_arcsin]
  have hsq : (θ / 2) ^ 2 = θ ^ 2 / 4 := by ring
  rw [hsq]

/-- Full-angle sine identity $\sin\theta_C = \theta\sqrt{1 - \theta^2/4}$ for $|\theta| \le 2$
(Eq. (3.18)). -/
theorem sin_asinAngle {θ : ℝ} (hθ : |θ| ≤ 2) :
    Real.sin (asinAngle θ) = θ * Real.sqrt (1 - θ ^ 2 / 4) := by
  have h2 : asinAngle θ = 2 * (asinAngle θ / 2) := by ring
  rw [h2, Real.sin_two_mul, sin_half_asinAngle hθ, cos_half_asinAngle]
  ring

/-- Full-angle cosine identity $\cos\theta_C = 1 - \theta^2/2$ for $|\theta| \le 2$
(Eq. (3.18)). -/
theorem cos_asinAngle {θ : ℝ} (hθ : |θ| ≤ 2) :
    Real.cos (asinAngle θ) = 1 - θ ^ 2 / 2 := by
  have h2 : asinAngle θ = 2 * (asinAngle θ / 2) := by ring
  rw [h2, Real.cos_two_mul', cos_half_asinAngle, sin_half_asinAngle hθ]
  have hnonneg : 0 ≤ 1 - θ ^ 2 / 4 := by
    rw [abs_le] at hθ
    nlinarith [hθ.1, hθ.2]
  rw [Real.sq_sqrt hnonneg]
  ring

private lemma hasDerivAt_borisRemainder (t : ℝ) :
    HasDerivAt (fun x ↦ borisAngle x - (x - x ^ 3 / 12))
      ((t ^ 4 / 16) / (1 + t ^ 2 / 4)) t := by
  have h1 : HasDerivAt borisAngle (1 / (1 + t ^ 2 / 4)) t := by
    have ha : HasDerivAt (fun x ↦ 2 * Real.arctan (x / 2))
        (2 * ((1 + (t / 2) ^ 2)⁻¹ * (1 / 2))) t := by
      simpa using ((Real.hasDerivAt_arctan (t / 2)).comp t
        ((hasDerivAt_id t).div_const 2)).const_mul 2
    rw [borisAngle_def]
    convert ha using 1
    have hpos : 0 < 1 + t ^ 2 / 4 := by positivity
    have hpos2 : 0 < 1 + (t / 2) ^ 2 := by positivity
    field_simp [hpos.ne', hpos2.ne']
    ring
  have h2 : HasDerivAt (fun x : ℝ ↦ x - x ^ 3 / 12) (1 - t ^ 2 / 4) t := by
    have hp : HasDerivAt (fun x : ℝ ↦ x ^ 3 / 12) ((3 * t ^ 2) / 12) t := by
      simpa using ((hasDerivAt_pow 3 t).div_const 12)
    have hsub := (hasDerivAt_id' t).sub hp
    convert hsub using 1
    ring
  convert h1.sub h2 using 1
  have hpos : 0 < 1 + t ^ 2 / 4 := by positivity
  field_simp [hpos.ne']
  ring

/-- Small-$\theta$ Taylor remainder bound for the Boris angle (Eq. (3.20)):
$|\theta_B(\theta) - (\theta - \theta^3/12)| \le |\theta|^5 / 80$. -/
theorem borisAngle_taylor_bound (θ : ℝ) :
    |borisAngle θ - (θ - θ ^ 3 / 12)| ≤ |θ| ^ 5 / 80 := by
  let f : ℝ → ℝ := fun x ↦ borisAngle x - (x - x ^ 3 / 12)
  let g : ℝ → ℝ := fun x ↦ x ^ 5 / 80 - f x
  have hf_mono : Monotone f := by
    refine monotone_of_deriv_nonneg (fun x ↦ (hasDerivAt_borisRemainder x).differentiableAt)
      fun x ↦ ?_
    rw [(hasDerivAt_borisRemainder x).deriv]
    positivity
  have hg_deriv : ∀ x : ℝ, HasDerivAt g (x ^ 4 / 16 - (x ^ 4 / 16) / (1 + x ^ 2 / 4)) x := by
    intro x
    have hp : HasDerivAt (fun y : ℝ ↦ y ^ 5 / 80) ((5 * x ^ 4) / 80) x := by
      simpa using ((hasDerivAt_pow 5 x).div_const 80)
    convert hp.sub (hasDerivAt_borisRemainder x) using 1
    ring
  have hg_mono : Monotone g := by
    refine monotone_of_deriv_nonneg (fun x ↦ (hg_deriv x).differentiableAt) fun x ↦ ?_
    rw [(hg_deriv x).deriv]
    have hpos : 0 < 1 + x ^ 2 / 4 := by positivity
    rw [sub_nonneg, div_le_iff₀ hpos]
    nlinarith [sq_nonneg x, sq_nonneg (x ^ 2)]
  have hf0 : f 0 = 0 := by simp [f]
  have hg0 : g 0 = 0 := by simp [g, f]
  rcases le_total 0 θ with hθ | hθ
  · have h1 : 0 ≤ f θ := hf0 ▸ hf_mono hθ
    have h2 : 0 ≤ g θ := hg0 ▸ hg_mono hθ
    have h3 : f θ ≤ θ ^ 5 / 80 := sub_nonneg.mp h2
    rw [abs_of_nonneg h1, abs_of_nonneg hθ]
    exact h3
  · have h1 : f θ ≤ 0 := hf0 ▸ hf_mono hθ
    have h2 : g θ ≤ 0 := hg0 ▸ hg_mono hθ
    have h3 : θ ^ 5 / 80 ≤ f θ := sub_nonpos.mp h2
    rw [abs_of_nonpos h1, abs_of_nonpos hθ]
    have hp5 : (-θ) ^ 5 = -(θ ^ 5) := by ring
    rw [hp5]
    linarith

private lemma hasDerivAt_asinRemainder {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    HasDerivAt (fun x ↦ asinAngle x - (x + x ^ 3 / 24))
      (1 / Real.sqrt (1 - t ^ 2 / 4) - (1 + t ^ 2 / 8)) t := by
  have hlt1 : t / 2 < 1 := by linarith [ht.2]
  have hgt1 : -1 < t / 2 := by linarith [ht.1]
  have h1 : HasDerivAt asinAngle (1 / Real.sqrt (1 - t ^ 2 / 4)) t := by
    have ha : HasDerivAt (fun x ↦ 2 * Real.arcsin (x / 2))
        (2 * ((1 / Real.sqrt (1 - (t / 2) ^ 2)) * (1 / 2))) t := by
      simpa using ((Real.hasDerivAt_arcsin hgt1.ne' hlt1.ne).comp t
        ((hasDerivAt_id t).div_const 2)).const_mul 2
    rw [asinAngle_def]
    convert ha using 1
    have hsq : (t / 2) ^ 2 = t ^ 2 / 4 := by ring
    rw [hsq]
    ring
  have h2 : HasDerivAt (fun x : ℝ ↦ x + x ^ 3 / 24) (1 + t ^ 2 / 8) t := by
    have hp : HasDerivAt (fun x : ℝ ↦ x ^ 3 / 24) ((3 * t ^ 2) / 24) t := by
      simpa using ((hasDerivAt_pow 3 t).div_const 24)
    have hadd := (hasDerivAt_id' t).add hp
    convert hadd using 1
    ring
  exact h1.sub h2

private lemma asinDeriv_bounds {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    0 ≤ 1 / Real.sqrt (1 - t ^ 2 / 4) - (1 + t ^ 2 / 8) ∧
      1 / Real.sqrt (1 - t ^ 2 / 4) - (1 + t ^ 2 / 8) ≤ 5 * t ^ 4 := by
  have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
  have hrad_ge : 3 / 4 ≤ 1 - t ^ 2 / 4 := by linarith
  have hrad_pos : 0 < 1 - t ^ 2 / 4 := by linarith
  have hsqrt_pos : 0 < Real.sqrt (1 - t ^ 2 / 4) := Real.sqrt_pos.mpr hrad_pos
  have hsqrt_sq : Real.sqrt (1 - t ^ 2 / 4) ^ 2 = 1 - t ^ 2 / 4 := Real.sq_sqrt hrad_pos.le
  constructor
  · rw [sub_nonneg, le_div_iff₀ hsqrt_pos]
    nlinarith [sq_nonneg (1 - (1 + t ^ 2 / 8) * Real.sqrt (1 - t ^ 2 / 4)),
      sq_nonneg t, sq_nonneg (t ^ 2)]
  · rw [sub_le_iff_le_add, div_le_iff₀ hsqrt_pos]
    have ht4 : t ^ 4 ≤ 1 := by nlinarith [sq_nonneg t, sq_nonneg (t ^ 2)]
    have hsqrt_ge : 1 - t ^ 2 / 8 - t ^ 4 / 16 ≤ Real.sqrt (1 - t ^ 2 / 4) := by
      refine Real.le_sqrt_of_sq_le ?_
      have hdiff : (1 - t ^ 2 / 4) - (1 - t ^ 2 / 8 - t ^ 4 / 16) ^ 2 =
          (t ^ 4 / 256) * (28 - 4 * t ^ 2 - t ^ 4) := by ring
      have hnonneg : 0 ≤ (t ^ 4 / 256) * (28 - 4 * t ^ 2 - t ^ 4) := by
        have h1 : 0 ≤ t ^ 4 / 256 := by positivity
        have h2 : 0 ≤ 28 - 4 * t ^ 2 - t ^ 4 := by linarith
        exact mul_nonneg h1 h2
      linarith
    have hprod_ge : 1 ≤ (1 + t ^ 2 / 8 + 5 * t ^ 4) * (1 - t ^ 2 / 8 - t ^ 4 / 16) := by
      have hdiff : (1 + t ^ 2 / 8 + 5 * t ^ 4) * (1 - t ^ 2 / 8 - t ^ 4 / 16) - 1 =
          (t ^ 4 / 128) * (630 - 81 * t ^ 2 - 40 * t ^ 4) := by ring
      have hnonneg : 0 ≤ (t ^ 4 / 128) * (630 - 81 * t ^ 2 - 40 * t ^ 4) := by
        have h1 : 0 ≤ t ^ 4 / 128 := by positivity
        have h2 : 0 ≤ 630 - 81 * t ^ 2 - 40 * t ^ 4 := by linarith
        exact mul_nonneg h1 h2
      linarith
    have hpos_fac : 0 ≤ 1 + t ^ 2 / 8 + 5 * t ^ 4 := by positivity
    have hcomm : (1 + t ^ 2 / 8 + 5 * t ^ 4) * Real.sqrt (1 - t ^ 2 / 4) =
        (5 * t ^ 4 + (1 + t ^ 2 / 8)) * Real.sqrt (1 - t ^ 2 / 4) := by ring
    rw [← hcomm]
    exact hprod_ge.trans (mul_le_mul_of_nonneg_left hsqrt_ge hpos_fac)

/-- Small-$\theta$ Taylor remainder bound for the arcsine angle on $|\theta| \le 1$ (Eq. (3.20)):
$|\theta_C(\theta) - (\theta + \theta^3/24)| \le |\theta|^5$. -/
theorem asinAngle_taylor_bound {θ : ℝ} (hθ : |θ| ≤ 1) :
    |asinAngle θ - (θ + θ ^ 3 / 24)| ≤ |θ| ^ 5 := by
  let f : ℝ → ℝ := fun x ↦ asinAngle x - (x + x ^ 3 / 24)
  let g : ℝ → ℝ := fun x ↦ x ^ 5 - f x
  have hf_mono : MonotoneOn f (Set.Icc (-1 : ℝ) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc (-1) 1) ?_ ?_ ?_
    · intro x hx; exact (hasDerivAt_asinRemainder hx).continuousAt.continuousWithinAt
    · intro x hx; rw [interior_Icc] at hx
      exact (hasDerivAt_asinRemainder ⟨hx.1.le, hx.2.le⟩).differentiableAt.differentiableWithinAt
    · intro x hx; rw [interior_Icc] at hx
      have hx' : x ∈ Set.Icc (-1 : ℝ) 1 := ⟨hx.1.le, hx.2.le⟩
      rw [(hasDerivAt_asinRemainder hx').deriv]
      exact (asinDeriv_bounds hx').1
  have hg_deriv : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      HasDerivAt g (5 * x ^ 4 - (1 / Real.sqrt (1 - x ^ 2 / 4) - (1 + x ^ 2 / 8))) x := by
    intro x hx
    have hp : HasDerivAt (fun y : ℝ ↦ y ^ 5) (5 * x ^ 4) x := by simpa using hasDerivAt_pow 5 x
    exact hp.sub (hasDerivAt_asinRemainder hx)
  have hg_mono : MonotoneOn g (Set.Icc (-1 : ℝ) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc (-1) 1) ?_ ?_ ?_
    · intro x hx; exact (hg_deriv x hx).continuousAt.continuousWithinAt
    · intro x hx; rw [interior_Icc] at hx
      exact (hg_deriv x ⟨hx.1.le, hx.2.le⟩).differentiableAt.differentiableWithinAt
    · intro x hx; rw [interior_Icc] at hx
      have hx' : x ∈ Set.Icc (-1 : ℝ) 1 := ⟨hx.1.le, hx.2.le⟩
      rw [(hg_deriv x hx').deriv]
      linarith [(asinDeriv_bounds hx').2]
  have hθ_mem : θ ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp hθ
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hf0 : f 0 = 0 := by simp [f]
  have hg0 : g 0 = 0 := by simp [g, f]
  rcases le_total 0 θ with hpos | hneg
  · have h1 : 0 ≤ f θ := hf0 ▸ hf_mono h0_mem hθ_mem hpos
    have h2 : 0 ≤ g θ := hg0 ▸ hg_mono h0_mem hθ_mem hpos
    rw [abs_of_nonneg h1, abs_of_nonneg hpos]
    exact sub_nonneg.mp h2
  · have h1 : f θ ≤ 0 := hf0 ▸ hf_mono hθ_mem h0_mem hneg
    have h2 : g θ ≤ 0 := hg0 ▸ hg_mono hθ_mem h0_mem hneg
    have h3 : θ ^ 5 ≤ f θ := sub_nonpos.mp h2
    rw [abs_of_nonpos h1, abs_of_nonpos hneg]
    have hp5 : (-θ) ^ 5 = -(θ ^ 5) := by ring
    rw [hp5]
    linarith

end EffectiveAngles

/-! ### Nine First-Order and Leap-Frog Magnetic Integrators (Eqs. (3.1)–(3.18)) -/

section Integrators

/-- Phase space $\mathbb{R}^3 \times \mathbb{R}^3$ of positions and velocities. -/
@[nolint defsWithUnderscore]
abbrev PhaseSpace := EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)

/-- Generalized velocity-first magnetic integrator $\mathcal{T}_{1A}^\phi =
\exp(\Delta t T)\exp(\Delta t V_B^\phi)$ (Eqs. (3.1)–(3.2)). -/
@[nolint defsWithUnderscore]
noncomputable def stepMag1A (ϕ : ℝ → ℝ) (ω : EuclideanSpace ℝ (Fin 3) → ℝ)
    (bHat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (dt : ℝ) :
    PhaseSpace → PhaseSpace :=
  flowT dt ∘ flowVB ω bHat ϕ dt

/-- First-order exact-angle velocity-first magnetic integrator M1A (Eq. (3.2)). -/
@[nolint defsWithUnderscore]
noncomputable def stepM1A :
    (EuclideanSpace ℝ (Fin 3) → ℝ) → (EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) →
      ℝ → PhaseSpace → PhaseSpace :=
  stepMag1A id

/-- First-order Boris-angle velocity-first magnetic integrator B1A (Eqs. (3.11)–(3.15)). -/
@[nolint defsWithUnderscore]
noncomputable def stepB1A :
    (EuclideanSpace ℝ (Fin 3) → ℝ) → (EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) →
      ℝ → PhaseSpace → PhaseSpace :=
  stepMag1A borisAngle

/-- First-order arcsine-angle velocity-first magnetic integrator C1A (Eqs. (3.17)–(3.18)). -/
@[nolint defsWithUnderscore]
noncomputable def stepC1A :
    (EuclideanSpace ℝ (Fin 3) → ℝ) → (EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) →
      ℝ → PhaseSpace → PhaseSpace :=
  stepMag1A asinAngle

/-- Generalized position-first magnetic integrator $\mathcal{T}_{1B}^\phi =
\exp(\Delta t V_B^\phi)\exp(\Delta t T)$ (Eqs. (3.1), (3.3)). -/
@[nolint defsWithUnderscore]
noncomputable def stepMag1B (ϕ : ℝ → ℝ) (ω : EuclideanSpace ℝ (Fin 3) → ℝ)
    (bHat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (dt : ℝ) :
    PhaseSpace → PhaseSpace :=
  flowVB ω bHat ϕ dt ∘ flowT dt

/-- First-order exact-angle position-first magnetic integrator M1B (Eq. (3.3)). -/
@[nolint defsWithUnderscore]
noncomputable def stepM1B :
    (EuclideanSpace ℝ (Fin 3) → ℝ) → (EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) →
      ℝ → PhaseSpace → PhaseSpace :=
  stepMag1B id

/-- First-order Boris-angle position-first magnetic integrator B1B (Eqs. (3.11)–(3.15)). -/
@[nolint defsWithUnderscore]
noncomputable def stepB1B :
    (EuclideanSpace ℝ (Fin 3) → ℝ) → (EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) →
      ℝ → PhaseSpace → PhaseSpace :=
  stepMag1B borisAngle

/-- First-order arcsine-angle position-first magnetic integrator C1B (Eqs. (3.17)–(3.18)). -/
@[nolint defsWithUnderscore]
noncomputable def stepC1B :
    (EuclideanSpace ℝ (Fin 3) → ℝ) → (EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) →
      ℝ → PhaseSpace → PhaseSpace :=
  stepMag1B asinAngle

/-- Generalized staggered magnetic leap-frog integrator (Eqs. (3.9)–(3.10)). -/
@[nolint defsWithUnderscore]
noncomputable def stepMagLF (ϕ : ℝ → ℝ) (ω : EuclideanSpace ℝ (Fin 3) → ℝ)
    (bHat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (dt : ℝ)
    (z : PhaseSpace) : PhaseSpace :=
  let r' := z.1 + dt • z.2
  (r', vBGen ω bHat ϕ r' z.2 dt)

/-- Staggered exact-angle magnetic leap-frog integrator MLF (Eqs. (3.9)–(3.10)). -/
@[nolint defsWithUnderscore]
noncomputable def stepMLF :
    (EuclideanSpace ℝ (Fin 3) → ℝ) → (EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) →
      ℝ → PhaseSpace → PhaseSpace :=
  stepMagLF id

/-- Conventional staggered Boris leap-frog integrator BLF (Eqs. (3.11)–(3.15)). -/
@[nolint defsWithUnderscore]
noncomputable def stepBLF :
    (EuclideanSpace ℝ (Fin 3) → ℝ) → (EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) →
      ℝ → PhaseSpace → PhaseSpace :=
  stepMagLF borisAngle

/-- Staggered arcsine magnetic leap-frog integrator CLF (Eqs. (3.17)–(3.18)). -/
@[nolint defsWithUnderscore]
noncomputable def stepCLF :
    (EuclideanSpace ℝ (Fin 3) → ℝ) → (EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) →
      ℝ → PhaseSpace → PhaseSpace :=
  stepMagLF asinAngle

/-- Half-step backward position initialization $\mathbf{r}_{-1/2} = \mathbf{r}_0 -
(\Delta t / 2)\mathbf{v}_0$ for staggered leap-frog solvers. -/
@[nolint defsWithUnderscore]
noncomputable def initMagLF (dt : ℝ) (z : PhaseSpace) : PhaseSpace :=
  (z.1 - (dt / 2) • z.2, z.2)

theorem stepMag1A_def (ϕ : ℝ → ℝ) (ω : EuclideanSpace ℝ (Fin 3) → ℝ)
    (bHat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (dt : ℝ) :
    stepMag1A ϕ ω bHat dt = flowT dt ∘ flowVB ω bHat ϕ dt := by
  rw [stepMag1A]

@[simp] theorem stepMag1A_apply (ϕ : ℝ → ℝ) (ω : EuclideanSpace ℝ (Fin 3) → ℝ)
    (bHat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (dt : ℝ)
    (r v : EuclideanSpace ℝ (Fin 3)) :
    stepMag1A ϕ ω bHat dt (r, v) =
      (r + dt • vBGen ω bHat ϕ r v dt, vBGen ω bHat ϕ r v dt) := by
  rw [stepMag1A_def, Function.comp_apply, flowVB_apply, flowT_apply]

theorem stepM1A_def : stepM1A = stepMag1A id := by rw [stepM1A]

@[simp] theorem stepM1A_apply (ω : EuclideanSpace ℝ (Fin 3) → ℝ)
    (bHat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (dt : ℝ)
    (r v : EuclideanSpace ℝ (Fin 3)) :
    stepM1A ω bHat dt (r, v) = (r + dt • vB ω bHat r v dt, vB ω bHat r v dt) := by
  rw [stepM1A_def, stepMag1A_apply, vBGen_id]

theorem stepB1A_def : stepB1A = stepMag1A borisAngle := by rw [stepB1A]

@[simp] theorem stepB1A_apply (ω : EuclideanSpace ℝ (Fin 3) → ℝ)
    (bHat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (dt : ℝ)
    (r v : EuclideanSpace ℝ (Fin 3)) :
    stepB1A ω bHat dt (r, v) =
      (r + dt • vBGen ω bHat borisAngle r v dt, vBGen ω bHat borisAngle r v dt) := by
  rw [stepB1A_def, stepMag1A_apply]

theorem stepC1A_def : stepC1A = stepMag1A asinAngle := by rw [stepC1A]

@[simp] theorem stepC1A_apply (ω : EuclideanSpace ℝ (Fin 3) → ℝ)
    (bHat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (dt : ℝ)
    (r v : EuclideanSpace ℝ (Fin 3)) :
    stepC1A ω bHat dt (r, v) =
      (r + dt • vBGen ω bHat asinAngle r v dt, vBGen ω bHat asinAngle r v dt) := by
  rw [stepC1A_def, stepMag1A_apply]

theorem stepMag1B_def (ϕ : ℝ → ℝ) (ω : EuclideanSpace ℝ (Fin 3) → ℝ)
    (bHat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (dt : ℝ) :
    stepMag1B ϕ ω bHat dt = flowVB ω bHat ϕ dt ∘ flowT dt := by
  rw [stepMag1B]

@[simp] theorem stepMag1B_apply (ϕ : ℝ → ℝ) (ω : EuclideanSpace ℝ (Fin 3) → ℝ)
    (bHat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (dt : ℝ)
    (r v : EuclideanSpace ℝ (Fin 3)) :
    stepMag1B ϕ ω bHat dt (r, v) = (r + dt • v, vBGen ω bHat ϕ (r + dt • v) v dt) := by
  rw [stepMag1B_def, Function.comp_apply, flowT_apply, flowVB_apply]

theorem stepM1B_def : stepM1B = stepMag1B id := by rw [stepM1B]

@[simp] theorem stepM1B_apply (ω : EuclideanSpace ℝ (Fin 3) → ℝ)
    (bHat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (dt : ℝ)
    (r v : EuclideanSpace ℝ (Fin 3)) :
    stepM1B ω bHat dt (r, v) = (r + dt • v, vB ω bHat (r + dt • v) v dt) := by
  rw [stepM1B_def, stepMag1B_apply, vBGen_id]

theorem stepB1B_def : stepB1B = stepMag1B borisAngle := by rw [stepB1B]

@[simp] theorem stepB1B_apply (ω : EuclideanSpace ℝ (Fin 3) → ℝ)
    (bHat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (dt : ℝ)
    (r v : EuclideanSpace ℝ (Fin 3)) :
    stepB1B ω bHat dt (r, v) =
      (r + dt • v, vBGen ω bHat borisAngle (r + dt • v) v dt) := by
  rw [stepB1B_def, stepMag1B_apply]

theorem stepC1B_def : stepC1B = stepMag1B asinAngle := by rw [stepC1B]

@[simp] theorem stepC1B_apply (ω : EuclideanSpace ℝ (Fin 3) → ℝ)
    (bHat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (dt : ℝ)
    (r v : EuclideanSpace ℝ (Fin 3)) :
    stepC1B ω bHat dt (r, v) =
      (r + dt • v, vBGen ω bHat asinAngle (r + dt • v) v dt) := by
  rw [stepC1B_def, stepMag1B_apply]

theorem stepMagLF_def (ϕ : ℝ → ℝ) (ω : EuclideanSpace ℝ (Fin 3) → ℝ)
    (bHat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (dt : ℝ) :
    stepMagLF ϕ ω bHat dt = fun z ↦
      let r' := z.1 + dt • z.2
      (r', vBGen ω bHat ϕ r' z.2 dt) := by
  ext z <;> rw [stepMagLF]

@[simp] theorem stepMagLF_apply (ϕ : ℝ → ℝ) (ω : EuclideanSpace ℝ (Fin 3) → ℝ)
    (bHat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (dt : ℝ)
    (r v : EuclideanSpace ℝ (Fin 3)) :
    stepMagLF ϕ ω bHat dt (r, v) = (r + dt • v, vBGen ω bHat ϕ (r + dt • v) v dt) := by
  rw [stepMagLF_def]

theorem stepMagLF_eq_stepMag1B (ϕ : ℝ → ℝ) (ω : EuclideanSpace ℝ (Fin 3) → ℝ)
    (bHat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (dt : ℝ) :
    stepMagLF ϕ ω bHat dt = stepMag1B ϕ ω bHat dt := by
  ext ⟨r, v⟩ <;> simp

theorem stepMLF_def : stepMLF = stepMagLF id := by rw [stepMLF]

@[simp] theorem stepMLF_apply (ω : EuclideanSpace ℝ (Fin 3) → ℝ)
    (bHat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (dt : ℝ)
    (r v : EuclideanSpace ℝ (Fin 3)) :
    stepMLF ω bHat dt (r, v) = (r + dt • v, vB ω bHat (r + dt • v) v dt) := by
  rw [stepMLF_def, stepMagLF_apply, vBGen_id]

theorem stepBLF_def : stepBLF = stepMagLF borisAngle := by rw [stepBLF]

@[simp] theorem stepBLF_apply (ω : EuclideanSpace ℝ (Fin 3) → ℝ)
    (bHat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (dt : ℝ)
    (r v : EuclideanSpace ℝ (Fin 3)) :
    stepBLF ω bHat dt (r, v) =
      (r + dt • v, vBGen ω bHat borisAngle (r + dt • v) v dt) := by
  rw [stepBLF_def, stepMagLF_apply]

theorem stepCLF_def : stepCLF = stepMagLF asinAngle := by rw [stepCLF]

@[simp] theorem stepCLF_apply (ω : EuclideanSpace ℝ (Fin 3) → ℝ)
    (bHat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (dt : ℝ)
    (r v : EuclideanSpace ℝ (Fin 3)) :
    stepCLF ω bHat dt (r, v) =
      (r + dt • v, vBGen ω bHat asinAngle (r + dt • v) v dt) := by
  rw [stepCLF_def, stepMagLF_apply]

theorem initMagLF_def (dt : ℝ) :
    initMagLF dt = fun z ↦ (z.1 - (dt / 2) • z.2, z.2) := by
  ext z <;> rw [initMagLF]

@[simp] theorem initMagLF_apply (dt : ℝ) (r v : EuclideanSpace ℝ (Fin 3)) :
    initMagLF dt (r, v) = (r - (dt / 2) • v, v) := by
  rw [initMagLF_def]

theorem initMagLF_eq_flowT (dt : ℝ) : initMagLF dt = flowT (-(dt / 2)) := by
  ext ⟨r, v⟩ <;> simp [sub_eq_add_neg, neg_smul]

/-! #### Exact Kinetic Energy Conservation in General Magnetic Fields -/

theorem stepMag1A_norm_snd {ω : EuclideanSpace ℝ (Fin 3) → ℝ}
    {bHat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hb : ∀ r, ‖bHat r‖ = 1) (ϕ : ℝ → ℝ) (dt : ℝ) (z : PhaseSpace) :
    ‖(stepMag1A ϕ ω bHat dt z).2‖ = ‖z.2‖ := by
  rcases z with ⟨r, v⟩; simp [norm_vBGen hb]

theorem stepMag1B_norm_snd {ω : EuclideanSpace ℝ (Fin 3) → ℝ}
    {bHat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hb : ∀ r, ‖bHat r‖ = 1) (ϕ : ℝ → ℝ) (dt : ℝ) (z : PhaseSpace) :
    ‖(stepMag1B ϕ ω bHat dt z).2‖ = ‖z.2‖ := by
  rcases z with ⟨r, v⟩; simp [norm_vBGen hb]

theorem stepMagLF_norm_snd {ω : EuclideanSpace ℝ (Fin 3) → ℝ}
    {bHat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hb : ∀ r, ‖bHat r‖ = 1) (ϕ : ℝ → ℝ) (dt : ℝ) (z : PhaseSpace) :
    ‖(stepMagLF ϕ ω bHat dt z).2‖ = ‖z.2‖ := by
  rw [stepMagLF_eq_stepMag1B]; exact stepMag1B_norm_snd hb ϕ dt z

theorem stepM1A_norm_snd {ω : EuclideanSpace ℝ (Fin 3) → ℝ}
    {bHat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hb : ∀ r, ‖bHat r‖ = 1) (dt : ℝ) (z : PhaseSpace) :
    ‖(stepM1A ω bHat dt z).2‖ = ‖z.2‖ :=
  stepMag1A_norm_snd hb id dt z

theorem stepB1A_norm_snd {ω : EuclideanSpace ℝ (Fin 3) → ℝ}
    {bHat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hb : ∀ r, ‖bHat r‖ = 1) (dt : ℝ) (z : PhaseSpace) :
    ‖(stepB1A ω bHat dt z).2‖ = ‖z.2‖ :=
  stepMag1A_norm_snd hb borisAngle dt z

theorem stepC1A_norm_snd {ω : EuclideanSpace ℝ (Fin 3) → ℝ}
    {bHat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hb : ∀ r, ‖bHat r‖ = 1) (dt : ℝ) (z : PhaseSpace) :
    ‖(stepC1A ω bHat dt z).2‖ = ‖z.2‖ :=
  stepMag1A_norm_snd hb asinAngle dt z

theorem stepM1B_norm_snd {ω : EuclideanSpace ℝ (Fin 3) → ℝ}
    {bHat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hb : ∀ r, ‖bHat r‖ = 1) (dt : ℝ) (z : PhaseSpace) :
    ‖(stepM1B ω bHat dt z).2‖ = ‖z.2‖ :=
  stepMag1B_norm_snd hb id dt z

theorem stepB1B_norm_snd {ω : EuclideanSpace ℝ (Fin 3) → ℝ}
    {bHat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hb : ∀ r, ‖bHat r‖ = 1) (dt : ℝ) (z : PhaseSpace) :
    ‖(stepB1B ω bHat dt z).2‖ = ‖z.2‖ :=
  stepMag1B_norm_snd hb borisAngle dt z

theorem stepC1B_norm_snd {ω : EuclideanSpace ℝ (Fin 3) → ℝ}
    {bHat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hb : ∀ r, ‖bHat r‖ = 1) (dt : ℝ) (z : PhaseSpace) :
    ‖(stepC1B ω bHat dt z).2‖ = ‖z.2‖ :=
  stepMag1B_norm_snd hb asinAngle dt z

theorem stepMLF_norm_snd {ω : EuclideanSpace ℝ (Fin 3) → ℝ}
    {bHat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hb : ∀ r, ‖bHat r‖ = 1) (dt : ℝ) (z : PhaseSpace) :
    ‖(stepMLF ω bHat dt z).2‖ = ‖z.2‖ :=
  stepMagLF_norm_snd hb id dt z

theorem stepBLF_norm_snd {ω : EuclideanSpace ℝ (Fin 3) → ℝ}
    {bHat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hb : ∀ r, ‖bHat r‖ = 1) (dt : ℝ) (z : PhaseSpace) :
    ‖(stepBLF ω bHat dt z).2‖ = ‖z.2‖ :=
  stepMagLF_norm_snd hb borisAngle dt z

theorem stepCLF_norm_snd {ω : EuclideanSpace ℝ (Fin 3) → ℝ}
    {bHat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hb : ∀ r, ‖bHat r‖ = 1) (dt : ℝ) (z : PhaseSpace) :
    ‖(stepCLF ω bHat dt z).2‖ = ‖z.2‖ :=
  stepMagLF_norm_snd hb asinAngle dt z

/-! #### Exact Phase-Space Volume Preservation in General Magnetic Fields -/

private lemma measurable_borisAngle : Measurable borisAngle := by
  rw [borisAngle_def]
  exact measurable_const.mul (Real.continuous_arctan.measurable.comp (measurable_id.div_const 2))

private lemma measurable_asinAngle : Measurable asinAngle := by
  rw [asinAngle_def]
  exact measurable_const.mul (Real.continuous_arcsin.measurable.comp (measurable_id.div_const 2))

theorem measurePreserving_stepMag1A {ω : EuclideanSpace ℝ (Fin 3) → ℝ}
    {bHat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {ϕ : ℝ → ℝ}
    (hb : ∀ r, ‖bHat r‖ = 1) (hω : Measurable ω) (hb_meas : Measurable bHat)
    (hϕ : Measurable ϕ) (dt : ℝ) :
    MeasurePreserving (stepMag1A ϕ ω bHat dt) volume volume := by
  rw [stepMag1A_def]
  exact (measurePreserving_flowT dt).comp (measurePreserving_flowVB hb hω hb_meas hϕ dt)

theorem measurePreserving_stepMag1B {ω : EuclideanSpace ℝ (Fin 3) → ℝ}
    {bHat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {ϕ : ℝ → ℝ}
    (hb : ∀ r, ‖bHat r‖ = 1) (hω : Measurable ω) (hb_meas : Measurable bHat)
    (hϕ : Measurable ϕ) (dt : ℝ) :
    MeasurePreserving (stepMag1B ϕ ω bHat dt) volume volume := by
  rw [stepMag1B_def]
  exact (measurePreserving_flowVB hb hω hb_meas hϕ dt).comp (measurePreserving_flowT dt)

theorem measurePreserving_stepMagLF {ω : EuclideanSpace ℝ (Fin 3) → ℝ}
    {bHat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {ϕ : ℝ → ℝ}
    (hb : ∀ r, ‖bHat r‖ = 1) (hω : Measurable ω) (hb_meas : Measurable bHat)
    (hϕ : Measurable ϕ) (dt : ℝ) :
    MeasurePreserving (stepMagLF ϕ ω bHat dt) volume volume := by
  rw [stepMagLF_eq_stepMag1B]
  exact measurePreserving_stepMag1B hb hω hb_meas hϕ dt

theorem measurePreserving_initMagLF (dt : ℝ) :
    MeasurePreserving (initMagLF dt) volume volume := by
  rw [initMagLF_eq_flowT]
  exact measurePreserving_flowT (-(dt / 2))

theorem measurePreserving_stepM1A {ω : EuclideanSpace ℝ (Fin 3) → ℝ}
    {bHat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hb : ∀ r, ‖bHat r‖ = 1) (hω : Measurable ω) (hb_meas : Measurable bHat) (dt : ℝ) :
    MeasurePreserving (stepM1A ω bHat dt) volume volume := by
  rw [stepM1A_def]; exact measurePreserving_stepMag1A hb hω hb_meas measurable_id dt

theorem measurePreserving_stepB1A {ω : EuclideanSpace ℝ (Fin 3) → ℝ}
    {bHat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hb : ∀ r, ‖bHat r‖ = 1) (hω : Measurable ω) (hb_meas : Measurable bHat) (dt : ℝ) :
    MeasurePreserving (stepB1A ω bHat dt) volume volume := by
  rw [stepB1A_def]; exact measurePreserving_stepMag1A hb hω hb_meas measurable_borisAngle dt

theorem measurePreserving_stepC1A {ω : EuclideanSpace ℝ (Fin 3) → ℝ}
    {bHat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hb : ∀ r, ‖bHat r‖ = 1) (hω : Measurable ω) (hb_meas : Measurable bHat) (dt : ℝ) :
    MeasurePreserving (stepC1A ω bHat dt) volume volume := by
  rw [stepC1A_def]; exact measurePreserving_stepMag1A hb hω hb_meas measurable_asinAngle dt

theorem measurePreserving_stepM1B {ω : EuclideanSpace ℝ (Fin 3) → ℝ}
    {bHat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hb : ∀ r, ‖bHat r‖ = 1) (hω : Measurable ω) (hb_meas : Measurable bHat) (dt : ℝ) :
    MeasurePreserving (stepM1B ω bHat dt) volume volume := by
  rw [stepM1B_def]; exact measurePreserving_stepMag1B hb hω hb_meas measurable_id dt

theorem measurePreserving_stepB1B {ω : EuclideanSpace ℝ (Fin 3) → ℝ}
    {bHat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hb : ∀ r, ‖bHat r‖ = 1) (hω : Measurable ω) (hb_meas : Measurable bHat) (dt : ℝ) :
    MeasurePreserving (stepB1B ω bHat dt) volume volume := by
  rw [stepB1B_def]; exact measurePreserving_stepMag1B hb hω hb_meas measurable_borisAngle dt

theorem measurePreserving_stepC1B {ω : EuclideanSpace ℝ (Fin 3) → ℝ}
    {bHat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hb : ∀ r, ‖bHat r‖ = 1) (hω : Measurable ω) (hb_meas : Measurable bHat) (dt : ℝ) :
    MeasurePreserving (stepC1B ω bHat dt) volume volume := by
  rw [stepC1B_def]; exact measurePreserving_stepMag1B hb hω hb_meas measurable_asinAngle dt

theorem measurePreserving_stepMLF {ω : EuclideanSpace ℝ (Fin 3) → ℝ}
    {bHat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hb : ∀ r, ‖bHat r‖ = 1) (hω : Measurable ω) (hb_meas : Measurable bHat) (dt : ℝ) :
    MeasurePreserving (stepMLF ω bHat dt) volume volume := by
  rw [stepMLF_def]; exact measurePreserving_stepMagLF hb hω hb_meas measurable_id dt

theorem measurePreserving_stepBLF {ω : EuclideanSpace ℝ (Fin 3) → ℝ}
    {bHat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hb : ∀ r, ‖bHat r‖ = 1) (hω : Measurable ω) (hb_meas : Measurable bHat) (dt : ℝ) :
    MeasurePreserving (stepBLF ω bHat dt) volume volume := by
  rw [stepBLF_def]; exact measurePreserving_stepMagLF hb hω hb_meas measurable_borisAngle dt

theorem measurePreserving_stepCLF {ω : EuclideanSpace ℝ (Fin 3) → ℝ}
    {bHat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hb : ∀ r, ‖bHat r‖ = 1) (hω : Measurable ω) (hb_meas : Measurable bHat) (dt : ℝ) :
    MeasurePreserving (stepCLF ω bHat dt) volume volume := by
  rw [stepCLF_def]; exact measurePreserving_stepMagLF hb hω hb_meas measurable_asinAngle dt

end Integrators

/-! ### Exact Constant-Field Gyrocenter and Gyroradius Invariance (Eqs. (3.4)–(3.21)) -/

section ConstantFieldGyrocircle

private lemma rotVec_zHat (ψ ux uy uz : ℝ) :
    rotVec (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)) ψ !₂[ux, uy, uz] =
      !₂[ux * Real.cos ψ - uy * Real.sin ψ, ux * Real.sin ψ + uy * Real.cos ψ, uz] := by
  ext i
  fin_cases i <;> simp [rotVec_def, cross3_apply, cross3_ofLp, cross_apply]
  all_goals ring

private lemma trig_telescope_cos (n : ℕ) (α : ℝ) :
    (Real.cos ((n - 1 / 2) * α) - Real.cos (α / 2)) -
      2 * Real.sin (α / 2) * Real.sin (n * α) =
    Real.cos (((n + 1 : ℕ) - 1 / 2) * α) - Real.cos (α / 2) := by
  have h1 : ((n + 1 : ℕ) - 1 / 2) * α = n * α + α / 2 := by push_cast; ring
  have h2 : (n - 1 / 2) * α = n * α - α / 2 := by ring
  rw [h1, h2, Real.cos_add, Real.cos_sub]
  ring

private lemma trig_telescope_sin (n : ℕ) (α : ℝ) :
    (Real.sin ((n - 1 / 2) * α) + Real.sin (α / 2)) +
      2 * Real.sin (α / 2) * Real.cos (n * α) =
    Real.sin (((n + 1 : ℕ) - 1 / 2) * α) + Real.sin (α / 2) := by
  have h1 : ((n + 1 : ℕ) - 1 / 2) * α = n * α + α / 2 := by push_cast; ring
  have h2 : (n - 1 / 2) * α = n * α - α / 2 := by ring
  rw [h1, h2, Real.sin_add, Real.sin_sub]
  ring

private lemma norm_sq_vec3 (x y : ℝ) :
    ‖(!₂[x, y, 0] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]

private lemma norm_sq_sub_zero_center (x : ℝ) :
    ‖(!₂[x, 0, 0] : EuclideanSpace ℝ (Fin 3)) - !₂[0, 0, 0]‖ ^ 2 = x ^ 2 := by
  have hsub : (!₂[x, 0, 0] : EuclideanSpace ℝ (Fin 3)) - !₂[0, 0, 0] = !₂[x, 0, 0] := by
    ext i; fin_cases i <;> simp
  rw [hsub, norm_sq_vec3]; ring

private lemma stepMag1B_const_z_iterate (ϕ : ℝ → ℝ) (ω rg y_init dt : ℝ)
    (hsin : Real.sin (ϕ (ω * dt) / 2) ≠ 0) (n : ℕ) :
    (stepMag1B ϕ (fun _ ↦ ω) (fun _ ↦ (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3))) dt)^[n]
        (!₂[rg, y_init, 0], !₂[0, ω * rg, 0]) =
      (!₂[rg + rg * (ω * dt) *
          (Real.cos ((n - 1 / 2) * ϕ (ω * dt)) - Real.cos (ϕ (ω * dt) / 2)) /
            (2 * Real.sin (ϕ (ω * dt) / 2)),
        y_init + rg * (ω * dt) *
          (Real.sin ((n - 1 / 2) * ϕ (ω * dt)) + Real.sin (ϕ (ω * dt) / 2)) /
            (2 * Real.sin (ϕ (ω * dt) / 2)),
        0],
       !₂[-(ω * rg) * Real.sin (n * ϕ (ω * dt)), (ω * rg) * Real.cos (n * ϕ (ω * dt)), 0]) := by
  set α := ϕ (ω * dt)
  set θ := ω * dt
  have h2s : 2 * Real.sin (α / 2) ≠ 0 := mul_ne_zero two_ne_zero hsin
  induction n with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Nat.cast_zero, zero_sub, zero_mul, Real.sin_zero,
      mul_zero, Real.cos_zero, mul_one]
    have hc : Real.cos (-(1 / 2) * α) = Real.cos (α / 2) := by
      rw [show -(1 / 2) * α = -(α / 2) by ring, Real.cos_neg]
    have hs : Real.sin (-(1 / 2) * α) = -Real.sin (α / 2) := by
      rw [show -(1 / 2) * α = -(α / 2) by ring, Real.sin_neg]
    rw [hc, hs]
    ext i <;> fin_cases i <;> simp [α]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, stepMag1B_apply, vBGen_def, rotVec_zHat]
    have hvx : -(ω * rg) * Real.sin (n * α) * Real.cos α -
        ω * rg * Real.cos (n * α) * Real.sin α = -(ω * rg) * Real.sin (((n + 1 : ℕ)) * α) := by
      have ha : ((n + 1 : ℕ) : ℝ) * α = n * α + α := by push_cast; ring
      rw [ha, Real.sin_add]; ring
    have hvy : -(ω * rg) * Real.sin (n * α) * Real.sin α +
        ω * rg * Real.cos (n * α) * Real.cos α = ω * rg * Real.cos (((n + 1 : ℕ)) * α) := by
      have ha : ((n + 1 : ℕ) : ℝ) * α = n * α + α := by push_cast; ring
      rw [ha, Real.cos_add]; ring
    have hpx : rg + rg * θ * (Real.cos ((n - 1 / 2) * α) - Real.cos (α / 2)) /
          (2 * Real.sin (α / 2)) + dt * (-(ω * rg) * Real.sin (n * α)) =
        rg + rg * θ * (Real.cos (((n + 1 : ℕ) - 1 / 2) * α) - Real.cos (α / 2)) /
          (2 * Real.sin (α / 2)) := by
      have hdt : dt * (-(ω * rg) * Real.sin (n * α)) =
          -(rg * θ * (2 * Real.sin (α / 2) * Real.sin (n * α))) / (2 * Real.sin (α / 2)) := by
        dsimp [θ]; field_simp [h2s]
      rw [hdt, ← trig_telescope_cos n α]
      ring
    have hpy : y_init + rg * θ * (Real.sin ((n - 1 / 2) * α) + Real.sin (α / 2)) /
          (2 * Real.sin (α / 2)) + dt * (ω * rg * Real.cos (n * α)) =
        y_init + rg * θ * (Real.sin (((n + 1 : ℕ) - 1 / 2) * α) + Real.sin (α / 2)) /
          (2 * Real.sin (α / 2)) := by
      have hdt : dt * (ω * rg * Real.cos (n * α)) =
          (rg * θ * (2 * Real.sin (α / 2) * Real.cos (n * α))) / (2 * Real.sin (α / 2)) := by
        dsimp [θ]; field_simp [h2s]
      rw [hdt, ← trig_telescope_sin n α]
      ring
    refine Prod.ext ?_ ?_
    · ext i; fin_cases i
      · exact hpx
      · exact hpy
      · simp
    · ext i; fin_cases i
      · exact hvx
      · exact hvy
      · simp

private lemma stepMag1B_const_z_gyrocircle (ϕ : ℝ → ℝ) (ω rg y_init dt : ℝ)
    (hsin : Real.sin (ϕ (ω * dt) / 2) ≠ 0) (n : ℕ) :
    let α := ϕ (ω * dt)
    let θ := ω * dt
    let xc := rg * (1 - (θ / 2) / Real.tan (α / 2))
    let yc := y_init + rg * θ / 2
    let Rg := rg * ((θ / 2) / Real.sin (α / 2))
    ‖((stepMag1B ϕ (fun _ ↦ ω) (fun _ ↦ (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3))) dt)^[n]
        (!₂[rg, y_init, 0], !₂[0, ω * rg, 0])).1 - !₂[xc, yc, 0]‖ ^ 2 = Rg ^ 2 := by
  dsimp only
  set α := ϕ (ω * dt)
  set θ := ω * dt
  have h2s : 2 * Real.sin (α / 2) ≠ 0 := mul_ne_zero two_ne_zero hsin
  rw [stepMag1B_const_z_iterate ϕ ω rg y_init dt hsin n]
  have hdx : rg + rg * θ * (Real.cos ((n - 1 / 2) * α) - Real.cos (α / 2)) /
        (2 * Real.sin (α / 2)) - rg * (1 - (θ / 2) / Real.tan (α / 2)) =
      rg * ((θ / 2) / Real.sin (α / 2)) * Real.cos ((n - 1 / 2) * α) := by
    rw [Real.tan_eq_sin_div_cos]; field_simp [hsin, h2s]; ring
  have hdy : y_init + rg * θ * (Real.sin ((n - 1 / 2) * α) + Real.sin (α / 2)) /
        (2 * Real.sin (α / 2)) - (y_init + rg * θ / 2) =
      rg * ((θ / 2) / Real.sin (α / 2)) * Real.sin ((n - 1 / 2) * α) := by
    field_simp [hsin, h2s]; ring
  have hsub : (!₂[rg + rg * θ * (Real.cos ((n - 1 / 2) * α) - Real.cos (α / 2)) /
        (2 * Real.sin (α / 2)),
      y_init + rg * θ * (Real.sin ((n - 1 / 2) * α) + Real.sin (α / 2)) /
        (2 * Real.sin (α / 2)), 0] : EuclideanSpace ℝ (Fin 3)) -
      !₂[rg * (1 - (θ / 2) / Real.tan (α / 2)), y_init + rg * θ / 2, 0] =
      !₂[rg * ((θ / 2) / Real.sin (α / 2)) * Real.cos ((n - 1 / 2) * α),
        rg * ((θ / 2) / Real.sin (α / 2)) * Real.sin ((n - 1 / 2) * α), 0] := by
    ext i; fin_cases i
    · exact hdx
    · exact hdy
    · simp
  rw [hsub, norm_sq_vec3]
  calc (rg * ((θ / 2) / Real.sin (α / 2)) * Real.cos ((n - 1 / 2) * α)) ^ 2 +
        (rg * ((θ / 2) / Real.sin (α / 2)) * Real.sin ((n - 1 / 2) * α)) ^ 2
      = (rg * ((θ / 2) / Real.sin (α / 2))) ^ 2 *
          (Real.cos ((n - 1 / 2) * α) ^ 2 + Real.sin ((n - 1 / 2) * α) ^ 2) := by ring
    _ = (rg * ((θ / 2) / Real.sin (α / 2))) ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]

private lemma stepMag1A_const_fst_eq_stepMag1B (ϕ : ℝ → ℝ) (ω : ℝ)
    (bHat : EuclideanSpace ℝ (Fin 3)) (dt : ℝ) (r₀ v₀ : EuclideanSpace ℝ (Fin 3)) (n : ℕ) :
    ((stepMag1A ϕ (fun _ ↦ ω) (fun _ ↦ bHat) dt)^[n] (r₀, v₀)).1 =
      ((stepMag1B ϕ (fun _ ↦ ω) (fun _ ↦ bHat) dt)^[n + 1] (r₀ - dt • v₀, v₀)).1 := by
  have hrel : ∀ k : ℕ, ∃ v',
      (stepMag1B ϕ (fun _ ↦ ω) (fun _ ↦ bHat) dt)^[k + 1] (r₀ - dt • v₀, v₀) =
        (((stepMag1A ϕ (fun _ ↦ ω) (fun _ ↦ bHat) dt)^[k] (r₀, v₀)).1, v') ∧
        vBGen (fun _ ↦ ω) (fun _ ↦ bHat) ϕ
          (((stepMag1A ϕ (fun _ ↦ ω) (fun _ ↦ bHat) dt)^[k] (r₀, v₀)).1)
          (((stepMag1A ϕ (fun _ ↦ ω) (fun _ ↦ bHat) dt)^[k] (r₀, v₀)).2) dt = v' := by
    intro k
    induction k with
    | zero =>
      refine ⟨vBGen (fun _ ↦ ω) (fun _ ↦ bHat) ϕ r₀ v₀ dt, ?_, rfl⟩
      simp [sub_add_cancel]
    | succ k ih =>
      rcases ih with ⟨v', hstate, hv'⟩
      set zk := (stepMag1A ϕ (fun _ ↦ ω) (fun _ ↦ bHat) dt)^[k] (r₀, v₀)
      have h1A : stepMag1A ϕ (fun _ ↦ ω) (fun _ ↦ bHat) dt zk = (zk.1 + dt • v', v') := by
        rcases zk with ⟨rk, vk⟩
        simp only [stepMag1A_apply]
        rw [hv']
      refine ⟨vBGen (fun _ ↦ ω) (fun _ ↦ bHat) ϕ (zk.1 + dt • v') v' dt, ?_, ?_⟩
      · rw [Function.iterate_succ_apply' _ (k + 1), hstate, Function.iterate_succ_apply',
          h1A, stepMag1B_apply]
      · rw [Function.iterate_succ_apply', h1A]
  rcases hrel n with ⟨v', hstate, _⟩
  rw [hstate]

private lemma initMagLF_const_z (rg ω dt : ℝ) :
    initMagLF dt (!₂[rg, 0, 0], !₂[0, ω * rg, 0]) =
      (!₂[rg, -(rg * (ω * dt) / 2), 0], !₂[0, ω * rg, 0]) := by
  rw [initMagLF_apply]
  ext i <;> fin_cases i <;> simp; ring

private lemma sub_dt_smul_v0 (rg ω dt : ℝ) :
    (!₂[rg, 0, 0] : EuclideanSpace ℝ (Fin 3)) - dt • !₂[0, ω * rg, 0] =
      !₂[rg, -(rg * (ω * dt)), 0] := by
  ext i; fin_cases i <;> simp; ring

/-- Exact gyrocenter $(x_c, y_c)$ and gyroradius $R_g$ invariance for `M1B` for all
$n \in \mathbb{N}$ (Eqs. (3.4)–(3.6)). -/
theorem stepM1B_const_gyrocircle {ω v₀ dt : ℝ} (hω : ω ≠ 0)
    (hsin : Real.sin (ω * dt / 2) ≠ 0) (n : ℕ) :
    let rg := v₀ / ω
    let θ := ω * dt
    let xc := rg * (1 - (θ / 2) / Real.tan (θ / 2))
    let yc := rg * θ / 2
    let Rg := rg * ((θ / 2) / Real.sin (θ / 2))
    ‖((stepM1B (fun _ ↦ ω) (fun _ ↦ (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3))) dt)^[n]
        (!₂[rg, 0, 0], !₂[0, v₀, 0])).1 - !₂[xc, yc, 0]‖ ^ 2 = Rg ^ 2 := by
  dsimp only
  set rg := v₀ / ω
  have hv₀ : v₀ = ω * rg := (mul_div_cancel₀ v₀ hω).symm
  rw [stepM1B_def, hv₀]
  simpa using stepMag1B_const_z_gyrocircle id ω rg 0 dt hsin n

/-- Exact gyrocenter $(x_c, y_c)$ and gyroradius $R_g$ invariance for `M1A` for all
$n \in \mathbb{N}$ (Eq. (3.7)). -/
theorem stepM1A_const_gyrocircle {ω v₀ dt : ℝ} (hω : ω ≠ 0)
    (hsin : Real.sin (ω * dt / 2) ≠ 0) (n : ℕ) :
    let rg := v₀ / ω
    let θ := ω * dt
    let xc := rg * (1 - (θ / 2) / Real.tan (θ / 2))
    let yc := -(rg * θ / 2)
    let Rg := rg * ((θ / 2) / Real.sin (θ / 2))
    ‖((stepM1A (fun _ ↦ ω) (fun _ ↦ (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3))) dt)^[n]
        (!₂[rg, 0, 0], !₂[0, v₀, 0])).1 - !₂[xc, yc, 0]‖ ^ 2 = Rg ^ 2 := by
  dsimp only
  set rg := v₀ / ω
  have hv₀ : v₀ = ω * rg := (mul_div_cancel₀ v₀ hω).symm
  rw [stepM1A_def, stepMag1A_const_fst_eq_stepMag1B, hv₀, sub_dt_smul_v0]
  have h := stepMag1B_const_z_gyrocircle id ω rg (-(rg * (ω * dt))) dt hsin (n + 1)
  dsimp only at h
  have hy : -(rg * (ω * dt)) + rg * (ω * dt) / 2 = -(rg * (ω * dt) / 2) := by ring
  simpa [hy] using h

/-- Exact gyrocenter $(x_c, 0)$ and gyroradius $R_g$ invariance for `MLF` from `initMagLF` for all
$n \in \mathbb{N}$ (Eqs. (3.9)–(3.10)). -/
theorem stepMLF_const_gyrocircle {ω v₀ dt : ℝ} (hω : ω ≠ 0)
    (hsin : Real.sin (ω * dt / 2) ≠ 0) (n : ℕ) :
    let rg := v₀ / ω
    let θ := ω * dt
    let xc := rg * (1 - (θ / 2) / Real.tan (θ / 2))
    let Rg := rg * ((θ / 2) / Real.sin (θ / 2))
    ‖((stepMLF (fun _ ↦ ω) (fun _ ↦ (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3))) dt)^[n]
        (initMagLF dt (!₂[rg, 0, 0], !₂[0, v₀, 0]))).1 - !₂[xc, 0, 0]‖ ^ 2 = Rg ^ 2 := by
  dsimp only
  set rg := v₀ / ω
  have hv₀ : v₀ = ω * rg := (mul_div_cancel₀ v₀ hω).symm
  rw [stepMLF_def, stepMagLF_eq_stepMag1B, hv₀, initMagLF_const_z]
  have h := stepMag1B_const_z_gyrocircle id ω rg (-(rg * (ω * dt) / 2)) dt hsin n
  dsimp only at h
  have hy : -(rg * (ω * dt) / 2) + rg * (ω * dt) / 2 = 0 := by ring
  simpa [hy] using h

private lemma stepMag1B_zero_dt_iterate (ϕ : ℝ → ℝ) (ω : ℝ)
    (bHat r₀ v₀ : EuclideanSpace ℝ (Fin 3)) (n : ℕ) :
    ((stepMag1B ϕ (fun _ ↦ ω) (fun _ ↦ bHat) 0)^[n] (r₀, v₀)).1 = r₀ := by
  have hgen : ∀ k : ℕ, ∀ v : EuclideanSpace ℝ (Fin 3),
      ((stepMag1B ϕ (fun _ ↦ ω) (fun _ ↦ bHat) 0)^[k] (r₀, v)).1 = r₀ := by
    intro k
    induction k with
    | zero => intro v; rfl
    | succ k ih =>
      intro v
      rw [Function.iterate_succ_apply, stepMag1B_apply, zero_smul, add_zero]
      exact ih _
  exact hgen n v₀

private lemma boris_params_simplify {rg θ : ℝ} (hθ : θ ≠ 0) :
    Real.sin (borisAngle θ / 2) ≠ 0 ∧
      rg * (1 - (θ / 2) / Real.tan (borisAngle θ / 2)) = 0 ∧
      rg * ((θ / 2) / Real.sin (borisAngle θ / 2)) = rg * Real.sqrt (1 + θ ^ 2 / 4) := by
  have hpos : 0 < 1 + θ ^ 2 / 4 := by positivity
  have hsqrt : Real.sqrt (1 + θ ^ 2 / 4) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hhalf : θ / 2 ≠ 0 := div_ne_zero hθ two_ne_zero
  have hsin : Real.sin (borisAngle θ / 2) ≠ 0 := by
    rw [sin_half_borisAngle]; exact div_ne_zero hhalf hsqrt
  refine ⟨hsin, ?_, ?_⟩
  · rw [tan_half_borisAngle, div_self hhalf, sub_self, mul_zero]
  · rw [sin_half_borisAngle]; field_simp [hhalf, hsqrt]

/-- Exact gyrocenter $(0, r_g\theta/2)$ and gyroradius $R_g = r_g\sqrt{1 + \theta^2/4}$ invariance
for `B1B` for all $n \in \mathbb{N}$ (Eqs. (3.11)–(3.15)). -/
theorem stepB1B_const_gyrocircle {ω v₀ : ℝ} (hω : ω ≠ 0) (dt : ℝ) (n : ℕ) :
    let rg := v₀ / ω
    let θ := ω * dt
    let yc := rg * θ / 2
    let Rg := rg * Real.sqrt (1 + θ ^ 2 / 4)
    ‖((stepB1B (fun _ ↦ ω) (fun _ ↦ (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3))) dt)^[n]
        (!₂[rg, 0, 0], !₂[0, v₀, 0])).1 - !₂[0, yc, 0]‖ ^ 2 = Rg ^ 2 := by
  dsimp only
  set rg := v₀ / ω
  rcases eq_or_ne (ω * dt) 0 with hθ | hθ
  · have hdt : dt = 0 := (mul_eq_zero.mp hθ).resolve_left hω
    subst hdt
    rw [stepB1B_def, stepMag1B_zero_dt_iterate]
    simp [norm_sq_sub_zero_center]
  · obtain ⟨hsin, hxc, hRg⟩ := boris_params_simplify (rg := rg) hθ
    have hv₀ : v₀ = ω * rg := (mul_div_cancel₀ v₀ hω).symm
    rw [stepB1B_def, hv₀]
    have h := stepMag1B_const_z_gyrocircle borisAngle ω rg 0 dt hsin n
    dsimp only at h
    rw [hxc, hRg, zero_add] at h
    exact h

/-- Exact gyrocenter $(0, -r_g\theta/2)$ and gyroradius $R_g = r_g\sqrt{1 + \theta^2/4}$ invariance
for `B1A` for all $n \in \mathbb{N}$ (Eqs. (3.11)–(3.15)). -/
theorem stepB1A_const_gyrocircle {ω v₀ : ℝ} (hω : ω ≠ 0) (dt : ℝ) (n : ℕ) :
    let rg := v₀ / ω
    let θ := ω * dt
    let yc := -(rg * θ / 2)
    let Rg := rg * Real.sqrt (1 + θ ^ 2 / 4)
    ‖((stepB1A (fun _ ↦ ω) (fun _ ↦ (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3))) dt)^[n]
        (!₂[rg, 0, 0], !₂[0, v₀, 0])).1 - !₂[0, yc, 0]‖ ^ 2 = Rg ^ 2 := by
  dsimp only
  set rg := v₀ / ω
  rcases eq_or_ne (ω * dt) 0 with hθ | hθ
  · have hdt : dt = 0 := (mul_eq_zero.mp hθ).resolve_left hω
    subst hdt
    rw [stepB1A_def, stepMag1A_const_fst_eq_stepMag1B, zero_smul, sub_zero,
      stepMag1B_zero_dt_iterate]
    simp [norm_sq_sub_zero_center]
  · obtain ⟨hsin, hxc, hRg⟩ := boris_params_simplify (rg := rg) hθ
    have hv₀ : v₀ = ω * rg := (mul_div_cancel₀ v₀ hω).symm
    rw [stepB1A_def, stepMag1A_const_fst_eq_stepMag1B, hv₀, sub_dt_smul_v0]
    have h := stepMag1B_const_z_gyrocircle borisAngle ω rg (-(rg * (ω * dt))) dt hsin (n + 1)
    dsimp only at h
    have hy : -(rg * (ω * dt)) + rg * (ω * dt) / 2 = -(rg * (ω * dt) / 2) := by ring
    rw [hxc, hRg, hy] at h
    exact h

/-- Exact centered gyrocircle $(0, 0)$ and gyroradius $R_g = r_g\sqrt{1 + \theta^2/4}$ invariance
for `BLF` from `initMagLF` for all $n \in \mathbb{N}$ (Eqs. (3.11)–(3.15)). -/
theorem stepBLF_const_gyrocircle {ω v₀ : ℝ} (hω : ω ≠ 0) (dt : ℝ) (n : ℕ) :
    let rg := v₀ / ω
    let θ := ω * dt
    let Rg := rg * Real.sqrt (1 + θ ^ 2 / 4)
    ‖((stepBLF (fun _ ↦ ω) (fun _ ↦ (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3))) dt)^[n]
        (initMagLF dt (!₂[rg, 0, 0], !₂[0, v₀, 0]))).1 - !₂[0, 0, 0]‖ ^ 2 = Rg ^ 2 := by
  dsimp only
  set rg := v₀ / ω
  rcases eq_or_ne (ω * dt) 0 with hθ | hθ
  · have hdt : dt = 0 := (mul_eq_zero.mp hθ).resolve_left hω
    subst hdt
    rw [stepBLF_def, stepMagLF_eq_stepMag1B, initMagLF_apply, zero_div, zero_smul, sub_zero,
      stepMag1B_zero_dt_iterate]
    simp [norm_sq_sub_zero_center]
  · obtain ⟨hsin, hxc, hRg⟩ := boris_params_simplify (rg := rg) hθ
    have hv₀ : v₀ = ω * rg := (mul_div_cancel₀ v₀ hω).symm
    rw [stepBLF_def, stepMagLF_eq_stepMag1B, hv₀, initMagLF_const_z]
    have h := stepMag1B_const_z_gyrocircle borisAngle ω rg (-(rg * (ω * dt) / 2)) dt hsin n
    dsimp only at h
    have hy : -(rg * (ω * dt) / 2) + rg * (ω * dt) / 2 = 0 := by ring
    rw [hxc, hRg, hy] at h
    exact h

private lemma asin_params_simplify {rg θ : ℝ} (hθ_le : |θ| ≤ 2) (hθ : θ ≠ 0) :
    Real.sin (asinAngle θ / 2) ≠ 0 ∧
      rg * (1 - (θ / 2) / Real.tan (asinAngle θ / 2)) =
        rg * (1 - Real.sqrt (1 - θ ^ 2 / 4)) ∧
      rg * ((θ / 2) / Real.sin (asinAngle θ / 2)) = rg := by
  have hhh : θ / 2 ≠ 0 := div_ne_zero hθ two_ne_zero
  have hsin : Real.sin (asinAngle θ / 2) ≠ 0 := by rw [sin_half_asinAngle hθ_le]; exact hhh
  refine ⟨hsin, ?_, ?_⟩
  · rw [Real.tan_eq_sin_div_cos, sin_half_asinAngle hθ_le, cos_half_asinAngle]
    have hdiv : (θ / 2) / ((θ / 2) / Real.sqrt (1 - θ ^ 2 / 4)) =
        Real.sqrt (1 - θ ^ 2 / 4) := by field_simp [hhh]
    rw [hdiv]
  · rw [sin_half_asinAngle hθ_le, div_self hhh, mul_one]

/-- Exact gyrocenter $(r_g(1 - \sqrt{1 - \theta^2/4}), r_g\theta/2)$ and exact gyroradius
$R_g = r_g$ invariance for `C1B` for all $n \in \mathbb{N}$ when $|\theta| \le 2$
(Eqs. (3.17)–(3.19)). -/
theorem stepC1B_const_gyrocircle {ω v₀ dt : ℝ} (hω : ω ≠ 0) (hθ_le : |ω * dt| ≤ 2) (n : ℕ) :
    let rg := v₀ / ω
    let θ := ω * dt
    let xc := rg * (1 - Real.sqrt (1 - θ ^ 2 / 4))
    let yc := rg * θ / 2
    ‖((stepC1B (fun _ ↦ ω) (fun _ ↦ (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3))) dt)^[n]
        (!₂[rg, 0, 0], !₂[0, v₀, 0])).1 - !₂[xc, yc, 0]‖ ^ 2 = rg ^ 2 := by
  dsimp only
  set rg := v₀ / ω
  rcases eq_or_ne (ω * dt) 0 with hθ | hθ
  · have hdt : dt = 0 := (mul_eq_zero.mp hθ).resolve_left hω
    subst hdt
    rw [stepC1B_def, stepMag1B_zero_dt_iterate]
    simp [norm_sq_sub_zero_center]
  · obtain ⟨hsin, hxc, hRg⟩ := asin_params_simplify (rg := rg) hθ_le hθ
    have hv₀ : v₀ = ω * rg := (mul_div_cancel₀ v₀ hω).symm
    rw [stepC1B_def, hv₀]
    have h := stepMag1B_const_z_gyrocircle asinAngle ω rg 0 dt hsin n
    dsimp only at h
    rw [hxc, hRg, zero_add] at h
    exact h

/-- Exact gyrocenter $(r_g(1 - \sqrt{1 - \theta^2/4}), -r_g\theta/2)$ and exact gyroradius
$R_g = r_g$ invariance for `C1A` for all $n \in \mathbb{N}$ when $|\theta| \le 2$
(Eqs. (3.17)–(3.19)). -/
theorem stepC1A_const_gyrocircle {ω v₀ dt : ℝ} (hω : ω ≠ 0) (hθ_le : |ω * dt| ≤ 2) (n : ℕ) :
    let rg := v₀ / ω
    let θ := ω * dt
    let xc := rg * (1 - Real.sqrt (1 - θ ^ 2 / 4))
    let yc := -(rg * θ / 2)
    ‖((stepC1A (fun _ ↦ ω) (fun _ ↦ (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3))) dt)^[n]
        (!₂[rg, 0, 0], !₂[0, v₀, 0])).1 - !₂[xc, yc, 0]‖ ^ 2 = rg ^ 2 := by
  dsimp only
  set rg := v₀ / ω
  rcases eq_or_ne (ω * dt) 0 with hθ | hθ
  · have hdt : dt = 0 := (mul_eq_zero.mp hθ).resolve_left hω
    subst hdt
    rw [stepC1A_def, stepMag1A_const_fst_eq_stepMag1B, zero_smul, sub_zero,
      stepMag1B_zero_dt_iterate]
    simp [norm_sq_sub_zero_center]
  · obtain ⟨hsin, hxc, hRg⟩ := asin_params_simplify (rg := rg) hθ_le hθ
    have hv₀ : v₀ = ω * rg := (mul_div_cancel₀ v₀ hω).symm
    rw [stepC1A_def, stepMag1A_const_fst_eq_stepMag1B, hv₀, sub_dt_smul_v0]
    have h := stepMag1B_const_z_gyrocircle asinAngle ω rg (-(rg * (ω * dt))) dt hsin (n + 1)
    dsimp only at h
    have hy : -(rg * (ω * dt)) + rg * (ω * dt) / 2 = -(rg * (ω * dt) / 2) := by ring
    rw [hxc, hRg, hy] at h
    exact h

/-- Exact gyrocenter $(r_g(1 - \sqrt{1 - \theta^2/4}), 0)$ and exact gyroradius $R_g = r_g$
invariance for `CLF` from `initMagLF` for all $n \in \mathbb{N}$ when $|\theta| \le 2$
(Eqs. (3.17)–(3.19)). -/
theorem stepCLF_const_gyrocircle {ω v₀ dt : ℝ} (hω : ω ≠ 0) (hθ_le : |ω * dt| ≤ 2) (n : ℕ) :
    let rg := v₀ / ω
    let θ := ω * dt
    let xc := rg * (1 - Real.sqrt (1 - θ ^ 2 / 4))
    ‖((stepCLF (fun _ ↦ ω) (fun _ ↦ (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3))) dt)^[n]
        (initMagLF dt (!₂[rg, 0, 0], !₂[0, v₀, 0]))).1 - !₂[xc, 0, 0]‖ ^ 2 = rg ^ 2 := by
  dsimp only
  set rg := v₀ / ω
  rcases eq_or_ne (ω * dt) 0 with hθ | hθ
  · have hdt : dt = 0 := (mul_eq_zero.mp hθ).resolve_left hω
    subst hdt
    rw [stepCLF_def, stepMagLF_eq_stepMag1B, initMagLF_apply, zero_div, zero_smul, sub_zero,
      stepMag1B_zero_dt_iterate]
    simp [norm_sq_sub_zero_center]
  · obtain ⟨hsin, hxc, hRg⟩ := asin_params_simplify (rg := rg) hθ_le hθ
    have hv₀ : v₀ = ω * rg := (mul_div_cancel₀ v₀ hω).symm
    rw [stepCLF_def, stepMagLF_eq_stepMag1B, hv₀, initMagLF_const_z]
    have h := stepMag1B_const_z_gyrocircle asinAngle ω rg (-(rg * (ω * dt) / 2)) dt hsin n
    dsimp only at h
    have hy : -(rg * (ω * dt) / 2) + rg * (ω * dt) / 2 = 0 := by ring
    rw [hxc, hRg, hy] at h
    exact h

end ConstantFieldGyrocircle

/-! ### Large-$\Delta t$ Gyroradius Growth Bounds and Section 3 Benchmarks -/

section LargeStepAndBenchmarks

/-- Linear asymptotic lower bound $r_g |\theta| / 2 \le R_g^B(\theta)$ on the Boris gyroradius
for $r_g \ge 0$. -/
theorem borisGyroradius_ge {rg : ℝ} (hrg : 0 ≤ rg) (θ : ℝ) :
    rg * |θ| / 2 ≤ rg * Real.sqrt (1 + θ ^ 2 / 4) := by
  have h1 : |θ| / 2 ≤ Real.sqrt (1 + θ ^ 2 / 4) := by
    rw [← Real.sqrt_sq (abs_nonneg θ), sq_abs]
    have hsq : Real.sqrt (θ ^ 2) / 2 = Real.sqrt (θ ^ 2 / 4) := by
      rw [Real.sqrt_div (sq_nonneg θ), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    rw [hsq]
    exact Real.sqrt_le_sqrt (by linarith)
  calc rg * |θ| / 2 = rg * (|θ| / 2) := by ring
    _ ≤ rg * Real.sqrt (1 + θ ^ 2 / 4) := mul_le_mul_of_nonneg_left h1 hrg

/-- Asymptotic gap bound $R_g^B(\theta) - r_g |\theta| / 2 \le r_g / |\theta|$ for $r_g \ge 0$
and $\theta \neq 0$. -/
theorem borisGyroradius_sub_le {rg θ : ℝ} (hrg : 0 ≤ rg) (hθ : θ ≠ 0) :
    rg * Real.sqrt (1 + θ ^ 2 / 4) - rg * |θ| / 2 ≤ rg / |θ| := by
  have habs : 0 < |θ| := abs_pos.mpr hθ
  have hpos : 0 < 1 + θ ^ 2 / 4 := by positivity
  have hsq : Real.sqrt (1 + θ ^ 2 / 4) ^ 2 = 1 + θ ^ 2 / 4 := Real.sq_sqrt hpos.le
  have hle : |θ| / 2 ≤ Real.sqrt (1 + θ ^ 2 / 4) := by
    simpa using borisGyroradius_ge zero_le_one θ
  have hdiff : Real.sqrt (1 + θ ^ 2 / 4) - |θ| / 2 ≤ 1 / |θ| := by
    have hid : (Real.sqrt (1 + θ ^ 2 / 4) - |θ| / 2) *
        (Real.sqrt (1 + θ ^ 2 / 4) + |θ| / 2) = 1 := by
      calc (Real.sqrt (1 + θ ^ 2 / 4) - |θ| / 2) * (Real.sqrt (1 + θ ^ 2 / 4) + |θ| / 2)
          = Real.sqrt (1 + θ ^ 2 / 4) ^ 2 - (|θ| / 2) ^ 2 := by ring
        _ = (1 + θ ^ 2 / 4) - θ ^ 2 / 4 := by rw [hsq, div_pow, sq_abs]; norm_num
        _ = 1 := by ring
    rw [le_div_iff₀ habs]
    nlinarith [sub_nonneg.mpr hle]
  calc rg * Real.sqrt (1 + θ ^ 2 / 4) - rg * |θ| / 2
      = rg * (Real.sqrt (1 + θ ^ 2 / 4) - |θ| / 2) := by ring
    _ ≤ rg * (1 / |θ|) := mul_le_mul_of_nonneg_left hdiff hrg
    _ = rg / |θ| := by ring

/-- Exact-angle gyroradius lower bound $r_g |\theta| / 2 \le |R_g^M(\theta)|$ whenever
$r_g \ge 0$ and $\sin(\theta/2) \neq 0$. -/
theorem exactAngleGyroradius_abs_ge {rg θ : ℝ} (hrg : 0 ≤ rg)
    (hsin : Real.sin (θ / 2) ≠ 0) :
    rg * |θ| / 2 ≤ |rg * ((θ / 2) / Real.sin (θ / 2))| := by
  have habs_sin_le : |Real.sin (θ / 2)| ≤ 1 := Real.abs_sin_le_one (θ / 2)
  have habs_sin_pos : 0 < |Real.sin (θ / 2)| := abs_pos.mpr hsin
  have h1 : |θ| / 2 ≤ (|θ| / 2) / |Real.sin (θ / 2)| := by
    rw [le_div_iff₀ habs_sin_pos]
    nlinarith [abs_nonneg θ]
  rw [abs_mul, abs_of_nonneg hrg, abs_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc rg * |θ| / 2 = rg * (|θ| / 2) := by ring
    _ ≤ rg * ((|θ| / 2) / |Real.sin (θ / 2)|) := mul_le_mul_of_nonneg_left h1 hrg

/-- Arbitrarily large blow-up of $|R_g^M(\theta)|$ near $\theta = 2\pi k$ ($k \in \mathbb{Z}
\setminus \{0\}$) for any $r_g > 0$: for every $\varepsilon > 0$ and $M \in \mathbb{R}$,
there exists $\theta$ with $|\theta - 2\pi k| < \varepsilon$, $\sin(\theta/2) \neq 0$, and
$|R_g^M(\theta)| > M$. -/
theorem exactAngleGyroradius_blowup {rg : ℝ} (hrg : 0 < rg) {k : ℤ} (hk : k ≠ 0)
    {ε : ℝ} (hε : 0 < ε) (M : ℝ) :
    ∃ θ : ℝ, |θ - 2 * Real.pi * k| < ε ∧ Real.sin (θ / 2) ≠ 0 ∧
      M < |rg * ((θ / 2) / Real.sin (θ / 2))| := by
  let B := max (|M| + 1) 1
  let δ := min (min (ε / 2) 1) (rg / B)
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hδ_pos : 0 < δ := lt_min (lt_min (half_pos hε) zero_lt_one) (div_pos hrg hB_pos)
  have hδ_lt_ε : δ < ε :=
    lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (half_lt_self hε)
  have hδ_le1 : δ ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hδ_le2 : δ ≤ rg / B := min_le_right _ _
  refine ⟨2 * Real.pi * k + δ, ?_, ?_, ?_⟩
  · rw [show 2 * Real.pi * k + δ - 2 * Real.pi * k = δ by ring, abs_of_pos hδ_pos]
    exact hδ_lt_ε
  · have hhalf : (2 * Real.pi * k + δ) / 2 = δ / 2 + k * Real.pi := by ring
    rw [hhalf, Real.sin_add_int_mul_pi]
    have hs_pos : 0 < Real.sin (δ / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.two_le_pi])
    exact mul_ne_zero (zpow_ne_zero k (by norm_num : (-1 : ℝ) ≠ 0)) hs_pos.ne'
  · have hhalf : (2 * Real.pi * k + δ) / 2 = δ / 2 + k * Real.pi := by ring
    rw [hhalf, Real.sin_add_int_mul_pi, abs_mul, abs_of_pos hrg, abs_div,
      abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
    have hs_pos : 0 < Real.sin (δ / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.two_le_pi])
    have hs_le : Real.sin (δ / 2) ≤ δ / 2 := Real.sin_le (by linarith)
    have hk_abs : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
    have hnum : (1 : ℝ) ≤ |δ / 2 + (k : ℝ) * Real.pi| := by
      have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
      rcases le_or_gt 0 (k : ℝ) with hk_pos | hk_neg
      · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by
          rw [abs_of_nonneg hk_pos] at hk_abs; exact hk_abs
        rw [abs_of_pos (by nlinarith)]
        nlinarith
      · have hk1 : (k : ℝ) ≤ -1 := by
          rw [abs_of_neg hk_neg] at hk_abs; linarith
        rw [abs_of_neg (by nlinarith)]
        nlinarith
    have hquot : 1 / (δ / 2) ≤ |δ / 2 + (k : ℝ) * Real.pi| / |Real.sin (δ / 2)| := by
      rw [abs_of_pos hs_pos]
      exact div_le_div₀ (by positivity) hnum hs_pos hs_le
    have hB_lt : B < rg * (1 / (δ / 2)) := by
      have h1 : B * δ ≤ rg := (le_div_iff₀' hB_pos).mp hδ_le2
      have hBδ_pos : 0 < B * δ := mul_pos hB_pos hδ_pos
      have h2 : B * (δ / 2) < rg := by linarith
      rw [mul_one_div, lt_div_iff₀ (half_pos hδ_pos)]
      exact h2
    have hM_lt_B : M < B :=
      lt_of_le_of_lt (le_abs_self M) (lt_of_lt_of_le (by linarith) (le_max_left _ _))
    have hmul := mul_le_mul_of_nonneg_left hquot hrg.le
    linarith

private lemma step_pi_div_four_eval (x y vx vy : ℝ) :
    stepM1B (fun _ ↦ 2) (fun _ ↦ (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3))) (Real.pi / 4)
        (!₂[x, y, 0], !₂[vx, vy, 0]) =
      (!₂[x + Real.pi / 4 * vx, y + Real.pi / 4 * vy, 0], !₂[-vy, vx, 0]) := by
  have hθ : (2 : ℝ) * (Real.pi / 4) = Real.pi / 2 := by ring
  rw [stepM1B_apply, vB_def, hθ, rotVec_zHat, Real.cos_pi_div_two, Real.sin_pi_div_two]
  refine Prod.ext ?_ ?_ <;> (ext i; fin_cases i <;> simp)

/-- Concrete Section 3 four-step square orbit for `M1B` at $\omega = 2, v_0 = 1, r_g = 1/2,
\Delta t = \pi / 4, \theta = \pi / 2$ (Fig. `alg1`). -/
theorem stepM1B_four_step_square :
    let ω : EuclideanSpace ℝ (Fin 3) → ℝ := fun _ ↦ 2
    let bHat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun _ ↦ !₂[0, 0, 1]
    let dt := Real.pi / 4
    let z₀ : PhaseSpace := (!₂[1 / 2, 0, 0], !₂[0, 1, 0])
    stepM1B ω bHat dt z₀ = (!₂[1 / 2, Real.pi / 4, 0], !₂[-1, 0, 0]) ∧
      (stepM1B ω bHat dt)^[2] z₀ = (!₂[1 / 2 - Real.pi / 4, Real.pi / 4, 0], !₂[0, -1, 0]) ∧
      (stepM1B ω bHat dt)^[3] z₀ = (!₂[1 / 2 - Real.pi / 4, 0, 0], !₂[1, 0, 0]) ∧
      (stepM1B ω bHat dt)^[4] z₀ = z₀ := by
  dsimp only
  have hs1 : stepM1B (fun _ ↦ 2) (fun _ ↦ !₂[0, 0, 1]) (Real.pi / 4)
      (!₂[1 / 2, 0, 0], !₂[0, 1, 0]) = (!₂[1 / 2, Real.pi / 4, 0], !₂[-1, 0, 0]) := by
    rw [step_pi_div_four_eval]
    refine Prod.ext ?_ ?_ <;> (ext i; fin_cases i <;> simp)
  have hs2 : stepM1B (fun _ ↦ 2) (fun _ ↦ !₂[0, 0, 1]) (Real.pi / 4)
      (!₂[1 / 2, Real.pi / 4, 0], !₂[-1, 0, 0]) =
        (!₂[1 / 2 - Real.pi / 4, Real.pi / 4, 0], !₂[0, -1, 0]) := by
    rw [step_pi_div_four_eval]
    refine Prod.ext ?_ ?_ <;> (ext i; fin_cases i <;> simp); ring
  have hs3 : stepM1B (fun _ ↦ 2) (fun _ ↦ !₂[0, 0, 1]) (Real.pi / 4)
      (!₂[1 / 2 - Real.pi / 4, Real.pi / 4, 0], !₂[0, -1, 0]) =
        (!₂[1 / 2 - Real.pi / 4, 0, 0], !₂[1, 0, 0]) := by
    rw [step_pi_div_four_eval]
    refine Prod.ext ?_ ?_ <;> (ext i; fin_cases i <;> simp)
  have hs4 : stepM1B (fun _ ↦ 2) (fun _ ↦ !₂[0, 0, 1]) (Real.pi / 4)
      (!₂[1 / 2 - Real.pi / 4, 0, 0], !₂[1, 0, 0]) = (!₂[1 / 2, 0, 0], !₂[0, 1, 0]) := by
    rw [step_pi_div_four_eval]
    refine Prod.ext ?_ ?_ <;> (ext i; fin_cases i <;> simp)
  refine ⟨hs1, ?_, ?_, ?_⟩
  · rw [Function.iterate_succ_apply', Function.iterate_one, hs1, hs2]
  · rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_one,
      hs1, hs2, hs3]
  · rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_one, hs1, hs2, hs3, hs4]

/-- Concrete Section 3 centered four-step square orbit for `MLF` at $\omega = 2, v_0 = 1,
r_g = 1/2, \Delta t = \pi / 4, \theta = \pi / 2$ (Fig. `alglf`). -/
theorem stepMLF_four_step_square :
    let ω : EuclideanSpace ℝ (Fin 3) → ℝ := fun _ ↦ 2
    let bHat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun _ ↦ !₂[0, 0, 1]
    let dt := Real.pi / 4
    let z₀ := initMagLF dt (!₂[1 / 2, 0, 0], !₂[0, 1, 0])
    stepMLF ω bHat dt z₀ = (!₂[1 / 2, Real.pi / 8, 0], !₂[-1, 0, 0]) ∧
      (stepMLF ω bHat dt)^[2] z₀ = (!₂[1 / 2 - Real.pi / 4, Real.pi / 8, 0], !₂[0, -1, 0]) ∧
      (stepMLF ω bHat dt)^[3] z₀ = (!₂[1 / 2 - Real.pi / 4, -Real.pi / 8, 0], !₂[1, 0, 0]) ∧
      (stepMLF ω bHat dt)^[4] z₀ = z₀ := by
  dsimp only
  have hmlf : stepMLF (fun _ ↦ 2) (fun _ ↦ (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)))
      (Real.pi / 4) = stepM1B (fun _ ↦ 2) (fun _ ↦ !₂[0, 0, 1]) (Real.pi / 4) := by
    rw [stepMLF_def, stepM1B_def, stepMagLF_eq_stepMag1B]
  rw [hmlf]
  have hinit : initMagLF (Real.pi / 4) (!₂[1 / 2, 0, 0], !₂[0, 1, 0]) =
      (!₂[1 / 2, -Real.pi / 8, 0], !₂[0, 1, 0]) := by
    rw [initMagLF_apply]
    ext i <;> fin_cases i <;> simp; ring
  rw [hinit]
  have hs1 : stepM1B (fun _ ↦ 2) (fun _ ↦ !₂[0, 0, 1]) (Real.pi / 4)
      (!₂[1 / 2, -Real.pi / 8, 0], !₂[0, 1, 0]) =
        (!₂[1 / 2, Real.pi / 8, 0], !₂[-1, 0, 0]) := by
    rw [step_pi_div_four_eval]
    refine Prod.ext ?_ ?_ <;> (ext i; fin_cases i <;> simp); ring
  have hs2 : stepM1B (fun _ ↦ 2) (fun _ ↦ !₂[0, 0, 1]) (Real.pi / 4)
      (!₂[1 / 2, Real.pi / 8, 0], !₂[-1, 0, 0]) =
        (!₂[1 / 2 - Real.pi / 4, Real.pi / 8, 0], !₂[0, -1, 0]) := by
    rw [step_pi_div_four_eval]
    refine Prod.ext ?_ ?_ <;> (ext i; fin_cases i <;> simp); ring
  have hs3 : stepM1B (fun _ ↦ 2) (fun _ ↦ !₂[0, 0, 1]) (Real.pi / 4)
      (!₂[1 / 2 - Real.pi / 4, Real.pi / 8, 0], !₂[0, -1, 0]) =
        (!₂[1 / 2 - Real.pi / 4, -Real.pi / 8, 0], !₂[1, 0, 0]) := by
    rw [step_pi_div_four_eval]
    refine Prod.ext ?_ ?_ <;> (ext i; fin_cases i <;> simp); ring
  have hs4 : stepM1B (fun _ ↦ 2) (fun _ ↦ !₂[0, 0, 1]) (Real.pi / 4)
      (!₂[1 / 2 - Real.pi / 4, -Real.pi / 8, 0], !₂[1, 0, 0]) =
        (!₂[1 / 2, -Real.pi / 8, 0], !₂[0, 1, 0]) := by
    rw [step_pi_div_four_eval]
    refine Prod.ext ?_ ?_ <;> (ext i; fin_cases i <;> simp)
  refine ⟨hs1, ?_, ?_, ?_⟩
  · rw [Function.iterate_succ_apply', Function.iterate_one, hs1, hs2]
  · rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_one,
      hs1, hs2, hs3]
  · rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_one, hs1, hs2, hs3, hs4]

/-- Parker–Birdsall Fig. 3 parameters ($\omega = 100, \Delta t = 0.5, v_0 = 2$):
$r_g = 0.02$, $\theta = 50$, $2 R_g^B = 0.04 \sqrt{626}$, and $y_c = \pm 0.5$. -/
theorem parkerBirdsall_fig3_params :
    let ω : ℝ := 100
    let dt : ℝ := 0.5
    let v₀ : ℝ := 2
    let rg := v₀ / ω
    let θ := ω * dt
    rg = 0.02 ∧ θ = 50 ∧ 2 * (rg * Real.sqrt (1 + θ ^ 2 / 4)) = 0.04 * Real.sqrt 626 ∧
      rg * θ / 2 = 0.5 := by
  dsimp only
  refine ⟨by norm_num, by norm_num, ?_, by norm_num⟩
  have h1 : (1 : ℝ) + (100 * 0.5) ^ 2 / 4 = 626 := by norm_num
  rw [h1]
  ring

/-- Parker–Birdsall Fig. 2 parameters ($\omega = 80, \Delta t = 0.16, v_\perp = 0.16$):
$r_g = 0.002$, $\theta = 12.8$, and $2 R_g^B = 0.004 \sqrt{1 + 12.8^2 / 4}$. -/
theorem parkerBirdsall_fig2_params :
    let ω : ℝ := 80
    let dt : ℝ := 0.16
    let v_perp : ℝ := 0.16
    let rg := v_perp / ω
    let θ := ω * dt
    rg = 0.002 ∧ θ = 12.8 ∧
      2 * (rg * Real.sqrt (1 + θ ^ 2 / 4)) = 0.004 * Real.sqrt (1 + 12.8 ^ 2 / 4) := by
  dsimp only
  refine ⟨by norm_num, by norm_num, ?_⟩
  norm_num; ring

/-- Radial Gaussian magnetic field
$\mathbf{B}(\mathbf{r}) = B_0 e^{-\|\mathbf{r}\|^2}\hat{\mathbf{z}}$ gyrofrequency
$\omega(\mathbf{r}) = B_0 e^{-\|\mathbf{r}\|^2}$ (Eq. (3.22)). -/
@[nolint defsWithUnderscore]
noncomputable def gaussianGyrofreq (B₀ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  B₀ * Real.exp (-‖r‖ ^ 2)

theorem gaussianGyrofreq_def (B₀ : ℝ) :
    gaussianGyrofreq B₀ = fun r ↦ B₀ * Real.exp (-‖r‖ ^ 2) := by
  ext r; rw [gaussianGyrofreq]

@[simp] theorem gaussianGyrofreq_apply (B₀ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    gaussianGyrofreq B₀ r = B₀ * Real.exp (-‖r‖ ^ 2) := by
  rw [gaussianGyrofreq]

/-- On the circle $\|\mathbf{r}\| = r_g$, the Gaussian gyrofrequency is constant and equal to
$B_0 e^{-r_g^2}$ (Eq. (3.22)). -/
theorem gaussianGyrofreq_on_circle (B₀ : ℝ) {r : EuclideanSpace ℝ (Fin 3)} {rg : ℝ}
    (hr : ‖r‖ = rg) :
    gaussianGyrofreq B₀ r = B₀ * Real.exp (-rg ^ 2) := by
  rw [gaussianGyrofreq_apply, hr]

/-- Exact circular-orbit velocity $v_0 = B_0 r_g e^{-r_g^2}$ recovers $v_0 / \omega(r_g) = r_g$
(Eq. (3.23)). -/
theorem gaussian_orbit_radius {B₀ : ℝ} (hB₀ : B₀ ≠ 0) (rg : ℝ) :
    (B₀ * rg * Real.exp (-rg ^ 2)) / (B₀ * Real.exp (-rg ^ 2)) = rg := by
  have hexp : Real.exp (-rg ^ 2) ≠ 0 := Real.exp_ne_zero _
  field_simp [hB₀, hexp]

/-- Large-step radial Gaussian calibration (Eq. (3.24)): for $r_g = 0.1$, $B_0 \neq 0$, orbital
velocity $v_0 = B_0 r_g e^{-r_g^2}$, period $T = 2\pi r_g / v_0$, and
$\Delta t = (\sqrt{99} / \pi) T$, we obtain $\theta = \omega(r_g) \Delta t = 2\sqrt{99}$ and
$R_g^B = r_g \sqrt{1 + \theta^2 / 4} = 1$. -/
theorem gaussian_large_step_unit_gyroradius {B₀ : ℝ} (hB₀ : B₀ ≠ 0) :
    let rg : ℝ := 1 / 10
    let ω₀ := B₀ * Real.exp (-rg ^ 2)
    let v₀ := B₀ * rg * Real.exp (-rg ^ 2)
    let T := 2 * Real.pi * rg / v₀
    let dt := (Real.sqrt 99 / Real.pi) * T
    let θ := ω₀ * dt
    θ = 2 * Real.sqrt 99 ∧ rg * Real.sqrt (1 + θ ^ 2 / 4) = 1 := by
  dsimp only
  have hexp : Real.exp (-((1 / 10 : ℝ) ^ 2)) ≠ 0 := Real.exp_ne_zero _
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hθ : B₀ * Real.exp (-((1 / 10 : ℝ) ^ 2)) *
      (Real.sqrt 99 / Real.pi * (2 * Real.pi * (1 / 10) /
        (B₀ * (1 / 10) * Real.exp (-((1 / 10 : ℝ) ^ 2))))) = 2 * Real.sqrt 99 := by
    field_simp [hB₀, hexp, hpi]
  refine ⟨hθ, ?_⟩
  rw [hθ]
  have hsq : (2 * Real.sqrt 99) ^ 2 = 4 * (Real.sqrt 99 ^ 2) := by ring
  rw [hsq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 99)]
  have h100 : (1 : ℝ) + 4 * 99 / 4 = 10 ^ 2 := by norm_num
  rw [h100, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 10)]
  norm_num

end LargeStepAndBenchmarks

end Papers.arxiv_2109_01901
