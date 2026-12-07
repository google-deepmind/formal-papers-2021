/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.LargeArg
public import Papers.arxiv_2102_01137.Defs

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Modified Bessel Time Weight `ρ(t)` for Einstein–de Sitter Waves

Formalization of the time-dependent test-function multiplier
`ρ(t) := t^{(1 + μ) / 2} K_{(μ - 1) / (2(1 - k))}(φ_k(t))`, together with its adjoint ODE,
logarithmic derivative identities, and two-sided and asymptotic estimates.

## Main declarations

* `Papers.arxiv_2102_01137.besselOrder`, `Papers.arxiv_2102_01137.besselWeight`: the Bessel
  order `ν = (μ - 1) / (2(1 - k))` and time multiplier `ρ(t)`.
* `Papers.arxiv_2102_01137.besselWeight_pos`,
  `Papers.arxiv_2102_01137.contDiffOn_besselWeight_Ioi`:
  positivity and `C^∞` smoothness on `(0, ∞)`.
* `Papers.arxiv_2102_01137.deriv_besselWeight_div_eq_logDeriv`,
  `Papers.arxiv_2102_01137.deriv_besselWeight_div_eq`,
  `Papers.arxiv_2102_01137.sub_deriv_besselWeight_div_pos_at_one`: logarithmic derivative
  formulas and positivity of `μ - ρ'(1)/ρ(1)`.
* `Papers.arxiv_2102_01137.ode_besselWeight`: the adjoint ordinary differential equation
  `ρ''(t) - t^{-2k} ρ(t) - (d/dt)((μ / t) ρ(t)) = 0`.
* `Papers.arxiv_2102_01137.exists_besselWeight_bounds`,
  `Papers.arxiv_2102_01137.tendsto_rpow_mul_deriv_div_besselWeight`: two-sided asymptotic
  bounds and logarithmic-derivative limit `t^k ρ'(t)/ρ(t) → -1`.
* `Papers.arxiv_2102_01137.exists_besselWeight_largeTime_double_bounds`: large-time lower
  bounds for `φ_k(t) K_ν(φ_k(t))²` and its reciprocal.

## Source correspondence

* `arXiv:2102.01137v2`:
  - ``, ``: `Papers.arxiv_2102_01137.besselWeight`
  - ``: `Papers.arxiv_2102_01137.ode_besselWeight`
  - `` (``, ``):
    `Papers.arxiv_2102_01137.exists_besselWeight_bounds`,
    `Papers.arxiv_2102_01137.tendsto_rpow_mul_deriv_div_besselWeight`
  - ``, ``:
    `Papers.arxiv_2102_01137.deriv_besselWeight_div_eq_logDeriv`,
    `Papers.arxiv_2102_01137.deriv_besselWeight_div_eq`
  - ``, ``:
    `Papers.arxiv_2102_01137.exists_besselWeight_largeTime_double_bounds`

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2102_01137

open MeasureTheory Set Filter TopologicalSpace
open scoped ContDiff Topology

/-! ### Bessel order, time weight `ρ(t)`, positivity, and smoothness -/

/-- The modified Bessel order `ν := (μ - 1) / (2 (1 - k))`. -/
def besselOrder (k μ : ℝ) : ℝ :=
  (μ - 1) / (2 * (1 - k))

/-- Unfolding of `besselOrder`. -/
theorem besselOrder_def (k μ : ℝ) : besselOrder k μ = (μ - 1) / (2 * (1 - k)) := by
  rfl

/-- The time-dependent Bessel multiplier
`ρ(t) := t^{(1 + μ)/2} K_{(μ - 1)/(2(1 - k))}(φ_k(t))`. -/
def besselWeight (k μ t : ℝ) : ℝ :=
  t ^ ((1 + μ) / 2) * Real.besselK (besselOrder k μ) (scaleFun k t)

/-- Unfolding of `besselWeight`. -/
theorem besselWeight_def (k μ t : ℝ) :
    besselWeight k μ t = t ^ ((1 + μ) / 2) * Real.besselK (besselOrder k μ) (scaleFun k t) := by
  rfl

/-- Positivity `0 < ρ(t)` for `k < 1` and `0 < t`. -/
theorem besselWeight_pos {k μ t : ℝ} (hk : k < 1) (ht : 0 < t) :
    0 < besselWeight k μ t :=
  mul_pos (Real.rpow_pos_of_pos ht _) (Real.besselK_pos _ (scaleFun_pos hk ht))

/-- Nonzero condition `ρ(t) ≠ 0` for `k < 1` and `0 < t`. -/
theorem besselWeight_ne_zero {k μ t : ℝ} (hk : k < 1) (ht : 0 < t) :
    besselWeight k μ t ≠ 0 :=
  (besselWeight_pos hk ht).ne'

/-- `C^∞` smoothness of `scaleFun k` on `(0, ∞)`. -/
theorem contDiffOn_scaleFun_Ioi {k : ℝ} : ContDiffOn ℝ ∞ (scaleFun k) (Ioi 0) := by
  intro t (ht : 0 < t)
  have hfn : scaleFun k = fun s : ℝ ↦ s ^ (1 - k) / (1 - k) := funext (scaleFun_def k)
  rw [hfn]
  exact ((Real.contDiffAt_rpow_const_of_ne ht.ne').div_const (1 - k)).contDiffWithinAt

/-- `C^∞` smoothness of `besselWeight k μ` on `(0, ∞)` when `k < 1`. -/
theorem contDiffOn_besselWeight_Ioi {k μ : ℝ} (hk : k < 1) :
    ContDiffOn ℝ ∞ (besselWeight k μ) (Ioi 0) := by
  intro t (ht : 0 < t)
  have hfn : besselWeight k μ = fun s : ℝ ↦
      s ^ ((1 + μ) / 2) * Real.besselK (besselOrder k μ) (scaleFun k s) :=
    funext (besselWeight_def k μ)
  rw [hfn]
  have h1 : ContDiffAt ℝ ∞ (fun s : ℝ ↦ s ^ ((1 + μ) / 2)) t :=
    Real.contDiffAt_rpow_const_of_ne ht.ne'
  have hsc : ContDiffAt ℝ ∞ (scaleFun k) t :=
    contDiffOn_scaleFun_Ioi.contDiffAt (isOpen_Ioi.mem_nhds ht)
  have hK : ContDiffAt ℝ ∞ (Real.besselK (besselOrder k μ)) (scaleFun k t) :=
    (Real.contDiffOn_besselK_Ioi (besselOrder k μ)).contDiffAt
      (isOpen_Ioi.mem_nhds (scaleFun_pos hk ht))
  exact (h1.mul (hK.comp t hsc)).contDiffWithinAt

/-- Continuity of `besselWeight k μ` on `(0, ∞)`. -/
theorem continuousOn_besselWeight_Ioi {k μ : ℝ} (hk : k < 1) :
    ContinuousOn (besselWeight k μ) (Ioi 0) :=
  (contDiffOn_besselWeight_Ioi hk).continuousOn

/-- Differentiability of `besselWeight k μ` at every `t > 0` when `k < 1`. -/
theorem differentiableAt_besselWeight {k μ t : ℝ} (hk : k < 1) (ht : 0 < t) :
    DifferentiableAt ℝ (besselWeight k μ) t :=
  ((contDiffOn_besselWeight_Ioi hk).contDiffAt (isOpen_Ioi.mem_nhds ht)).differentiableAt
    (by simp)

/-- Continuity of `deriv (besselWeight k μ)` on `(0, ∞)`. -/
theorem continuousOn_deriv_besselWeight_Ioi {k μ : ℝ} (hk : k < 1) :
    ContinuousOn (deriv (besselWeight k μ)) (Ioi 0) :=
  (contDiffOn_besselWeight_Ioi hk).continuousOn_deriv_of_isOpen isOpen_Ioi (by simp)

/-- Differentiability of `deriv (besselWeight k μ)` at every `t > 0` when `k < 1`. -/
theorem differentiableAt_deriv_besselWeight {k μ t : ℝ} (hk : k < 1) (ht : 0 < t) :
    DifferentiableAt ℝ (deriv (besselWeight k μ)) t := by
  have hd1 : ContDiffOn ℝ 1 (deriv (besselWeight k μ)) (Ioi 0) :=
    ((contDiffOn_besselWeight_Ioi hk).of_le (by norm_num : (2 : ℕ∞) ≤ ∞)).deriv_of_isOpen
      isOpen_Ioi (by norm_num)
  exact (hd1.contDiffAt (isOpen_Ioi.mem_nhds ht)).differentiableAt one_ne_zero

/-! ### First derivative, logarithmic derivative identities, and adjoint ODE -/

/-- Explicit first derivative of `besselWeight k μ` on `(0, ∞)`. -/
theorem hasDerivAt_besselWeight {k μ t : ℝ} (hk : k < 1) (ht : 0 < t) :
    HasDerivAt (besselWeight k μ)
      (((1 + μ) / (2 * t)) * besselWeight k μ t +
        t ^ ((1 + μ) / 2 - k) * deriv (Real.besselK (besselOrder k μ)) (scaleFun k t)) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ s ^ ((1 + μ) / 2))
      (((1 + μ) / 2) * t ^ ((1 + μ) / 2 - 1)) t :=
    Real.hasDerivAt_rpow_const (Or.inl ht.ne')
  have hK : HasDerivAt (Real.besselK (besselOrder k μ))
      (deriv (Real.besselK (besselOrder k μ)) (scaleFun k t)) (scaleFun k t) :=
    (((Real.contDiffOn_besselK_Ioi (besselOrder k μ)).contDiffAt
      (isOpen_Ioi.mem_nhds (scaleFun_pos hk ht))).differentiableAt (by simp)).hasDerivAt
  have hKsc : HasDerivAt (fun s ↦ Real.besselK (besselOrder k μ) (scaleFun k s))
      (deriv (Real.besselK (besselOrder k μ)) (scaleFun k t) * t ^ (-k)) t :=
    hK.comp t (hasDerivAt_scaleFun hk.ne ht)
  have hmul : HasDerivAt (besselWeight k μ)
      (((1 + μ) / 2 * t ^ ((1 + μ) / 2 - 1)) * Real.besselK (besselOrder k μ) (scaleFun k t) +
        t ^ ((1 + μ) / 2) * (deriv (Real.besselK (besselOrder k μ)) (scaleFun k t) * t ^ (-k)))
      t := by
    have hfn : besselWeight k μ = fun s : ℝ ↦
        s ^ ((1 + μ) / 2) * Real.besselK (besselOrder k μ) (scaleFun k s) :=
      funext (besselWeight_def k μ)
    rw [hfn]
    exact h1.mul hKsc
  refine hmul.congr_deriv ?_
  have hr1 : t ^ ((1 + μ) / 2 - 1) = t ^ ((1 + μ) / 2) * t⁻¹ := by
    rw [Real.rpow_sub ht, Real.rpow_one, div_eq_mul_inv]
  have hr2 : t ^ ((1 + μ) / 2) * t ^ (-k) = t ^ ((1 + μ) / 2 - k) := by
    rw [← Real.rpow_add ht, sub_eq_add_neg]
  rw [hr1, mul_comm (deriv (Real.besselK (besselOrder k μ)) (scaleFun k t)) (t ^ (-k)),
    ← mul_assoc (t ^ ((1 + μ) / 2)), hr2, besselWeight_def]
  ring

/-- Logarithmic derivative identity:
`ρ'(t) / ρ(t) = (μ + 1) / (2 t) + t^{-k} K_ν'(φ_k(t)) / K_ν(φ_k(t))`. -/
theorem deriv_besselWeight_div_eq_logDeriv {k μ t : ℝ} (hk : k < 1) (ht : 0 < t) :
    deriv (besselWeight k μ) t / besselWeight k μ t =
      (μ + 1) / (2 * t) +
        t ^ (-k) * deriv (Real.besselK (besselOrder k μ)) (scaleFun k t) /
          Real.besselK (besselOrder k μ) (scaleFun k t) := by
  have hd := (hasDerivAt_besselWeight (k := k) (μ := μ) hk ht).deriv
  have hKpos : 0 < Real.besselK (besselOrder k μ) (scaleFun k t) :=
    Real.besselK_pos _ (scaleFun_pos hk ht)
  have htpow : 0 < t ^ ((1 + μ) / 2) := Real.rpow_pos_of_pos ht _
  have hrpow : t ^ ((1 + μ) / 2 - k) = t ^ ((1 + μ) / 2) * t ^ (-k) := by
    rw [← Real.rpow_add ht, sub_eq_add_neg]
  rw [hd, hrpow, besselWeight_def]
  field_simp [ht.ne', htpow.ne', hKpos.ne']
  ring

/-- Contiguous logarithmic derivative identity:
`ρ'(t) / ρ(t) = μ / t - t^{-k} K_{ν + 1}(φ_k(t)) / K_ν(φ_k(t))`. -/
theorem deriv_besselWeight_div_eq {k μ t : ℝ} (hk : k < 1) (ht : 0 < t) :
    deriv (besselWeight k μ) t / besselWeight k μ t =
      μ / t -
        t ^ (-k) * Real.besselK (besselOrder k μ + 1) (scaleFun k t) /
          Real.besselK (besselOrder k μ) (scaleFun k t) := by
  have hsc : 0 < scaleFun k t := scaleFun_pos hk ht
  have hKpos : 0 < Real.besselK (besselOrder k μ) (scaleFun k t) :=
    Real.besselK_pos _ hsc
  have hKd := Real.deriv_besselK (besselOrder k μ) hsc
  rw [deriv_besselWeight_div_eq_logDeriv hk ht, hKd, besselOrder_def, scaleFun_def]
  have hk1 : 1 - k ≠ 0 := (sub_pos.mpr hk).ne'
  have hpow : t ^ (-k) * t ^ (-(1 - k)) = t⁻¹ := by
    rw [← Real.rpow_add ht, show -k + -(1 - k) = -1 by ring, Real.rpow_neg_one]
  have hdiv : t ^ (-k) / (t ^ (1 - k) / (1 - k)) = (1 - k) * t⁻¹ := by
    rw [div_eq_mul_inv, inv_div, div_eq_mul_inv, ← Real.rpow_neg ht.le, mul_left_comm, hpow]
  have hterm : t ^ (-k) * ((μ - 1) / (2 * (1 - k)) / (t ^ (1 - k) / (1 - k)) *
      Real.besselK ((μ - 1) / (2 * (1 - k))) (t ^ (1 - k) / (1 - k)) -
      Real.besselK ((μ - 1) / (2 * (1 - k)) + 1) (t ^ (1 - k) / (1 - k))) /
      Real.besselK ((μ - 1) / (2 * (1 - k))) (t ^ (1 - k) / (1 - k)) =
      (μ - 1) / (2 * t) -
        t ^ (-k) * Real.besselK ((μ - 1) / (2 * (1 - k)) + 1) (t ^ (1 - k) / (1 - k)) /
          Real.besselK ((μ - 1) / (2 * (1 - k))) (t ^ (1 - k) / (1 - k)) := by
    have hrw1 : t ^ (-k) * ((μ - 1) / (2 * (1 - k)) / (t ^ (1 - k) / (1 - k))) =
        (μ - 1) / (2 * t) := by
      calc t ^ (-k) * ((μ - 1) / (2 * (1 - k)) / (t ^ (1 - k) / (1 - k)))
          = (μ - 1) / (2 * (1 - k)) * (t ^ (-k) / (t ^ (1 - k) / (1 - k))) := by ring
        _ = (μ - 1) / (2 * (1 - k)) * ((1 - k) * t⁻¹) := by rw [hdiv]
        _ = (μ - 1) / (2 * t) := by field_simp [hk1, ht.ne']
    calc t ^ (-k) * ((μ - 1) / (2 * (1 - k)) / (t ^ (1 - k) / (1 - k)) *
          Real.besselK ((μ - 1) / (2 * (1 - k))) (t ^ (1 - k) / (1 - k)) -
          Real.besselK ((μ - 1) / (2 * (1 - k)) + 1) (t ^ (1 - k) / (1 - k))) /
          Real.besselK ((μ - 1) / (2 * (1 - k))) (t ^ (1 - k) / (1 - k))
        = (t ^ (-k) * ((μ - 1) / (2 * (1 - k)) / (t ^ (1 - k) / (1 - k)))) *
            Real.besselK ((μ - 1) / (2 * (1 - k))) (t ^ (1 - k) / (1 - k)) /
            Real.besselK ((μ - 1) / (2 * (1 - k))) (t ^ (1 - k) / (1 - k)) -
            t ^ (-k) * Real.besselK ((μ - 1) / (2 * (1 - k)) + 1) (t ^ (1 - k) / (1 - k)) /
              Real.besselK ((μ - 1) / (2 * (1 - k))) (t ^ (1 - k) / (1 - k)) := by ring
      _ = _ := by
          rw [besselOrder_def, scaleFun_def] at hKpos
          rw [mul_div_cancel_right₀ _ hKpos.ne', hrw1]
  rw [hterm]
  field_simp [ht.ne', hKpos.ne']
  ring

/-- Strict bound `ρ'(t) / ρ(t) < μ / t` for `k < 1` and `0 < t`. -/
theorem deriv_besselWeight_div_lt {k μ t : ℝ} (hk : k < 1) (ht : 0 < t) :
    deriv (besselWeight k μ) t / besselWeight k μ t < μ / t := by
  rw [deriv_besselWeight_div_eq hk ht]
  have hpos : 0 < t ^ (-k) * Real.besselK (besselOrder k μ + 1) (scaleFun k t) /
      Real.besselK (besselOrder k μ) (scaleFun k t) :=
    div_pos (mul_pos (Real.rpow_pos_of_pos ht _)
      (Real.besselK_pos _ (scaleFun_pos hk ht)))
      (Real.besselK_pos _ (scaleFun_pos hk ht))
  linarith

/-- Positivity `0 < μ - ρ'(1) / ρ(1)` used in the initial-data constant `C(f, g)`. -/
theorem sub_deriv_besselWeight_div_pos_at_one {k μ : ℝ} (hk : k < 1) :
    0 < μ - deriv (besselWeight k μ) 1 / besselWeight k μ 1 := by
  have hlt := deriv_besselWeight_div_lt (μ := μ) hk zero_lt_one
  rw [div_one] at hlt
  linarith

private lemma deriv_deriv_besselWeight_eq {k μ t : ℝ} (hk : k < 1) (ht : 0 < t) :
    let a : ℝ := (1 + μ) / 2
    let ν : ℝ := besselOrder k μ
    let z : ℝ := scaleFun k t
    deriv (deriv (besselWeight k μ)) t =
      a * ((a - 1) * t ^ (a - 2)) * Real.besselK ν z +
        a * t ^ (a - k - 1) * deriv (Real.besselK ν) z +
        ((a - k) * t ^ (a - k - 1) * deriv (Real.besselK ν) z +
          (t ^ (-2 * k) * (t ^ a * Real.besselK ν z) +
            ((μ - 1) ^ 2 / 4) * t ^ (a - 2) * Real.besselK ν z -
            (1 - k) * t ^ (a - k - 1) * deriv (Real.besselK ν) z)) := by
  set a : ℝ := (1 + μ) / 2
  set ν : ℝ := besselOrder k μ
  set z : ℝ := scaleFun k t
  have hsc_pos : 0 < z := scaleFun_pos hk ht
  have hk1 : 1 - k ≠ 0 := (sub_pos.mpr hk).ne'
  have hev_deriv : deriv (besselWeight k μ) =ᶠ[𝓝 t] fun s : ℝ ↦
      a * s ^ (a - 1) * Real.besselK ν (scaleFun k s) +
        s ^ (a - k) * deriv (Real.besselK ν) (scaleFun k s) := by
    filter_upwards [eventually_gt_nhds ht] with s hs
    have hds := (hasDerivAt_besselWeight (μ := μ) hk hs).deriv
    have hpow1 : s ^ (a - 1) = s ^ a * s⁻¹ := by
      rw [Real.rpow_sub hs, Real.rpow_one, div_eq_mul_inv]
    rw [hds, besselWeight_def, hpow1]
    dsimp only [a, ν]
    ring
  have hK_cd : ContDiffOn ℝ 2 (Real.besselK ν) (Ioi 0) :=
    (Real.contDiffOn_besselK_Ioi ν).of_le (by norm_num)
  have hKd_cd : ContDiffOn ℝ 1 (deriv (Real.besselK ν)) (Ioi 0) :=
    hK_cd.deriv_of_isOpen isOpen_Ioi (by norm_num)
  have hK_d1 : HasDerivAt (Real.besselK ν) (deriv (Real.besselK ν) z) z :=
    ((hK_cd.contDiffAt (isOpen_Ioi.mem_nhds hsc_pos)).differentiableAt (by norm_num)).hasDerivAt
  have hK_d2 : HasDerivAt (deriv (Real.besselK ν)) (deriv (deriv (Real.besselK ν)) z) z :=
    ((hKd_cd.contDiffAt (isOpen_Ioi.mem_nhds hsc_pos)).differentiableAt one_ne_zero).hasDerivAt
  have hsc_d : HasDerivAt (scaleFun k) (t ^ (-k)) t := hasDerivAt_scaleFun hk.ne ht
  have h_t1 : HasDerivAt (fun s : ℝ ↦ a * s ^ (a - 1) * Real.besselK ν (scaleFun k s))
      (a * ((a - 1) * t ^ (a - 2)) * Real.besselK ν z +
        a * t ^ (a - 1) * (deriv (Real.besselK ν) z * t ^ (-k))) t := by
    have hp : HasDerivAt (fun s : ℝ ↦ a * s ^ (a - 1)) (a * ((a - 1) * t ^ (a - 2))) t := by
      have hr := Real.hasDerivAt_rpow_const (p := a - 1) (Or.inl ht.ne')
      exact (hr.const_mul a).congr_deriv (by rw [show a - 1 - 1 = a - 2 by ring])
    exact hp.mul (hK_d1.comp t hsc_d)
  have h_t2 : HasDerivAt (fun s : ℝ ↦ s ^ (a - k) * deriv (Real.besselK ν) (scaleFun k s))
      (((a - k) * t ^ (a - k - 1)) * deriv (Real.besselK ν) z +
        t ^ (a - k) * (deriv (deriv (Real.besselK ν)) z * t ^ (-k))) t := by
    have hp : HasDerivAt (fun s : ℝ ↦ s ^ (a - k)) ((a - k) * t ^ (a - k - 1)) t :=
      Real.hasDerivAt_rpow_const (Or.inl ht.ne')
    exact hp.mul (hK_d2.comp t hsc_d)
  have hρ'' := (h_t1.add h_t2).congr_of_eventuallyEq hev_deriv
  have hK'' : deriv (deriv (Real.besselK ν)) z =
      (1 + ν ^ 2 / z ^ 2) * Real.besselK ν z - (1 / z) * deriv (Real.besselK ν) z := by
    have hode := Real.sq_mul_deriv_deriv_besselK_sub ν hsc_pos
    field_simp [hsc_pos.ne']
    linarith [hode]
  have hpow_z : z = t ^ (1 - k) / (1 - k) := scaleFun_def k t
  have h_inv_z2 : t ^ (a - k) * t ^ (-k) * (1 / z ^ 2) = (1 - k) ^ 2 * t ^ (a - 2) := by
    have ht2 : (t ^ (1 - k)) ^ 2 = t ^ ((1 - k) * 2) := by
      rw [← Real.rpow_natCast (t ^ (1 - k)) 2, Nat.cast_ofNat, ← Real.rpow_mul ht.le]
    rw [hpow_z, div_pow, ht2, one_div, inv_div]
    have hexp : t ^ (a - k) * t ^ (-k) * (t ^ ((1 - k) * 2))⁻¹ = t ^ (a - 2) := by
      rw [← Real.rpow_neg ht.le, ← Real.rpow_add ht, ← Real.rpow_add ht]
      congr 1; ring
    calc t ^ (a - k) * t ^ (-k) * ((1 - k) ^ 2 / t ^ ((1 - k) * 2))
        = (1 - k) ^ 2 * (t ^ (a - k) * t ^ (-k) * (t ^ ((1 - k) * 2))⁻¹) := by ring
      _ = (1 - k) ^ 2 * t ^ (a - 2) := by rw [hexp]
  have h_inv_z : t ^ (a - k) * t ^ (-k) * (1 / z) = (1 - k) * t ^ (a - k - 1) := by
    rw [hpow_z, one_div, inv_div, div_eq_mul_inv, ← Real.rpow_neg ht.le]
    have hexp : t ^ (a - k) * t ^ (-k) * t ^ (-(1 - k)) = t ^ (a - k - 1) := by
      rw [← Real.rpow_add ht, ← Real.rpow_add ht]; congr 1; ring
    calc t ^ (a - k) * t ^ (-k) * ((1 - k) * t ^ (-(1 - k)))
        = (1 - k) * (t ^ (a - k) * t ^ (-k) * t ^ (-(1 - k))) := by ring
      _ = (1 - k) * t ^ (a - k - 1) := by rw [hexp]
  have hpow_2k : t ^ (a - k) * t ^ (-k) = t ^ (-2 * k) * t ^ a := by
    rw [← Real.rpow_add ht, ← Real.rpow_add ht]; congr 1; ring
  have hpow_ak : t ^ (a - 1) * t ^ (-k) = t ^ (a - k - 1) := by
    rw [← Real.rpow_add ht]; congr 1; ring
  have h_nu : (1 - k) ^ 2 * ν ^ 2 = (μ - 1) ^ 2 / 4 := by
    dsimp [ν]; rw [besselOrder_def]; field_simp [hk1]; ring
  have h_t2_rew : t ^ (a - k) * (deriv (deriv (Real.besselK ν)) z * t ^ (-k)) =
      t ^ (-2 * k) * (t ^ a * Real.besselK ν z) +
        ((μ - 1) ^ 2 / 4) * t ^ (a - 2) * Real.besselK ν z -
        (1 - k) * t ^ (a - k - 1) * deriv (Real.besselK ν) z := by
    calc t ^ (a - k) * (deriv (deriv (Real.besselK ν)) z * t ^ (-k))
        = (t ^ (a - k) * t ^ (-k)) *
            ((1 + ν ^ 2 / z ^ 2) * Real.besselK ν z - (1 / z) * deriv (Real.besselK ν) z) := by
          rw [hK'']; ring
      _ = (t ^ (a - k) * t ^ (-k)) * Real.besselK ν z +
            ν ^ 2 * (t ^ (a - k) * t ^ (-k) * (1 / z ^ 2)) * Real.besselK ν z -
            (t ^ (a - k) * t ^ (-k) * (1 / z)) * deriv (Real.besselK ν) z := by ring
      _ = t ^ (-2 * k) * (t ^ a * Real.besselK ν z) +
            ((1 - k) ^ 2 * ν ^ 2) * t ^ (a - 2) * Real.besselK ν z -
            (1 - k) * t ^ (a - k - 1) * deriv (Real.besselK ν) z := by
          rw [h_inv_z2, h_inv_z, hpow_2k]; ring
      _ = _ := by rw [h_nu]
  have h1' : a * t ^ (a - 1) * (deriv (Real.besselK ν) z * t ^ (-k)) =
      a * t ^ (a - k - 1) * deriv (Real.besselK ν) z := by
    calc a * t ^ (a - 1) * (deriv (Real.besselK ν) z * t ^ (-k))
        = a * (t ^ (a - 1) * t ^ (-k)) * deriv (Real.besselK ν) z := by ring
      _ = a * t ^ (a - k - 1) * deriv (Real.besselK ν) z := by rw [hpow_ak]
  rw [hρ''.deriv, h_t2_rew, h1']

private lemma deriv_damping_mul_besselWeight_eq {k μ t : ℝ} (hk : k < 1) (ht : 0 < t) :
    let a : ℝ := (1 + μ) / 2
    let ν : ℝ := besselOrder k μ
    let z : ℝ := scaleFun k t
    deriv (fun s ↦ (μ / s) * besselWeight k μ s) t =
      (μ * (a - 1)) * t ^ (a - 2) * Real.besselK ν z +
        μ * t ^ (a - k - 1) * deriv (Real.besselK ν) z := by
  set a : ℝ := (1 + μ) / 2
  set ν : ℝ := besselOrder k μ
  set z : ℝ := scaleFun k t
  have hdam : HasDerivAt (fun s : ℝ ↦ (μ / s) * besselWeight k μ s)
      ((-μ / t ^ 2) * besselWeight k μ t + (μ / t) * deriv (besselWeight k μ) t) t := by
    have hcoeff : HasDerivAt (fun s : ℝ ↦ μ / s) (-μ / t ^ 2) t := by
      rw [show (fun s : ℝ ↦ μ / s) = fun s ↦ μ * s⁻¹ by ext s; ring]
      exact ((hasDerivAt_inv ht.ne').const_mul μ).congr_deriv (by ring)
    exact hcoeff.mul (differentiableAt_besselWeight hk ht).hasDerivAt
  have hρ' := (hasDerivAt_besselWeight (μ := μ) hk ht).deriv
  have hr2 : t ^ (-2 : ℝ) * t ^ a = t ^ (a - 2) := by
    rw [← Real.rpow_add ht]; congr 1; ring
  have hr3 : t⁻¹ * t ^ (a - k) = t ^ (a - k - 1) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add ht]; congr 1; ring
  have hinv2 : (-μ / t ^ 2) * (t ^ a * Real.besselK ν z) =
      (-μ) * t ^ (a - 2) * Real.besselK ν z := by
    have ht2 : (t ^ (2 : ℕ))⁻¹ = t ^ (-2 : ℝ) := by
      rw [← Real.rpow_natCast, Nat.cast_ofNat, ← Real.rpow_neg ht.le]
    calc (-μ / t ^ 2) * (t ^ a * Real.besselK ν z)
        = (-μ) * ((t ^ (2 : ℕ))⁻¹ * t ^ a) * Real.besselK ν z := by ring
      _ = (-μ) * t ^ (a - 2) * Real.besselK ν z := by rw [ht2, hr2]
  have heq0 : (μ / t) * (((1 + μ) / (2 * t)) * (t ^ a * Real.besselK ν z) +
      t ^ (a - k) * deriv (Real.besselK ν) z) =
      (μ * a) * t ^ (a - 2) * Real.besselK ν z +
        μ * t ^ (a - k - 1) * deriv (Real.besselK ν) z := by
    have ht_sq : t⁻¹ * t⁻¹ * t ^ a = t ^ (a - 2) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add ht, ← Real.rpow_add ht]; congr 1; ring
    rw [show (1 + μ) / (2 * t) = a / t by dsimp [a]; ring]
    calc (μ / t) * (a / t * (t ^ a * Real.besselK ν z) +
          t ^ (a - k) * deriv (Real.besselK ν) z)
        = (μ * a) * (t⁻¹ * t⁻¹ * t ^ a) * Real.besselK ν z +
            μ * (t⁻¹ * t ^ (a - k)) * deriv (Real.besselK ν) z := by ring
      _ = (μ * a) * t ^ (a - 2) * Real.besselK ν z +
            μ * t ^ (a - k - 1) * deriv (Real.besselK ν) z := by rw [ht_sq, hr3]
  rw [hdam.deriv, hρ', besselWeight_def, hinv2, heq0]
  ring

/-- **Adjoint Bessel ODE**:
`ρ''(t) - t^{-2k} ρ(t) - (d/dt)((μ / t) ρ(t)) = 0` for all `k < 1` and `0 < t`. -/
theorem ode_besselWeight {k μ t : ℝ} (hk : k < 1) (ht : 0 < t) :
    deriv (deriv (besselWeight k μ)) t - t ^ (-2 * k) * besselWeight k μ t -
      deriv (fun s ↦ (μ / s) * besselWeight k μ s) t = 0 := by
  set a : ℝ := (1 + μ) / 2
  set ν : ℝ := besselOrder k μ
  set z : ℝ := scaleFun k t
  rw [deriv_deriv_besselWeight_eq hk ht, deriv_damping_mul_besselWeight_eq hk ht, besselWeight_def]
  have hc1 : a * (a - 1) + (μ - 1) ^ 2 / 4 - μ * (a - 1) = 0 := by dsimp [a]; ring
  have hc2 : a + (a - k) - (1 - k) - μ = 0 := by dsimp [a]; ring
  calc (a * ((a - 1) * t ^ (a - 2)) * Real.besselK ν z +
        a * t ^ (a - k - 1) * deriv (Real.besselK ν) z +
        ((a - k) * t ^ (a - k - 1) * deriv (Real.besselK ν) z +
          (t ^ (-2 * k) * (t ^ a * Real.besselK ν z) +
            (μ - 1) ^ 2 / 4 * t ^ (a - 2) * Real.besselK ν z -
            (1 - k) * t ^ (a - k - 1) * deriv (Real.besselK ν) z))) -
        t ^ (-2 * k) * (t ^ a * Real.besselK ν z) -
        (μ * (a - 1) * t ^ (a - 2) * Real.besselK ν z +
          μ * t ^ (a - k - 1) * deriv (Real.besselK ν) z)
      = (a * (a - 1) + (μ - 1) ^ 2 / 4 - μ * (a - 1)) * (t ^ (a - 2) * Real.besselK ν z) +
          (a + (a - k) - (1 - k) - μ) * (t ^ (a - k - 1) * deriv (Real.besselK ν) z) := by ring
    _ = 0 := by rw [hc1, hc2]; ring

/-! ### Two-sided bounds and asymptotic logarithmic derivative limit -/

private lemma scaleFun_asymp_factor {k μ t : ℝ} (hk : k < 1) (ht : 0 < t) :
    besselWeight k μ t / (t ^ ((k + μ) / 2) * Real.exp (-scaleFun k t)) =
      Real.sqrt ((1 - k) * Real.pi / 2) *
        (Real.sqrt (2 * scaleFun k t / Real.pi) * Real.exp (scaleFun k t) *
          Real.besselK (besselOrder k μ) (scaleFun k t)) := by
  have h1k : 0 < 1 - k := sub_pos.mpr hk
  have h2k : 0 < 2 * scaleFun k t / Real.pi := div_pos (mul_pos two_pos (scaleFun_pos hk ht))
    Real.pi_pos
  have hpow : t ^ ((1 + μ) / 2) / t ^ ((k + μ) / 2) = t ^ ((1 - k) / 2) := by
    rw [← Real.rpow_sub ht]
    congr 1
    ring
  have hsqrt : Real.sqrt ((1 - k) * Real.pi / 2) * Real.sqrt (2 * scaleFun k t / Real.pi) =
      t ^ ((1 - k) / 2) := by
    rw [← Real.sqrt_mul (by positivity), scaleFun_def]
    have hcancel : (1 - k) * Real.pi / 2 * (2 * (t ^ (1 - k) / (1 - k)) / Real.pi) =
        t ^ (1 - k) := by
      field_simp [h1k.ne', Real.pi_ne_zero]
    rw [hcancel, Real.sqrt_eq_rpow, ← Real.rpow_mul ht.le]
    congr 1
    ring
  rw [besselWeight_def, Real.exp_neg]
  calc t ^ ((1 + μ) / 2) * Real.besselK (besselOrder k μ) (scaleFun k t) /
        (t ^ ((k + μ) / 2) * (Real.exp (scaleFun k t))⁻¹)
      = (t ^ ((1 + μ) / 2) / t ^ ((k + μ) / 2)) * Real.exp (scaleFun k t) *
          Real.besselK (besselOrder k μ) (scaleFun k t) := by
          rw [div_mul_eq_div_div, div_inv_eq_mul]; ring
    _ = (Real.sqrt ((1 - k) * Real.pi / 2) * Real.sqrt (2 * scaleFun k t / Real.pi)) *
          Real.exp (scaleFun k t) * Real.besselK (besselOrder k μ) (scaleFun k t) := by
          rw [hpow, ← hsqrt]
    _ = _ := by ring

/-- Two-sided asymptotic bounds for `ρ(t)`: for `k < 1`, there exists `C₁ > 0` such that
`C₁⁻¹ t^{(k + μ)/2} exp(-φ_k(t)) ≤ ρ(t) ≤ C₁ t^{(k + μ)/2} exp(-φ_k(t))` for all `t ≥ 1`. -/
theorem exists_besselWeight_bounds {k μ : ℝ} (hk : k < 1) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ t : ℝ, 1 ≤ t →
      C₁⁻¹ * t ^ ((k + μ) / 2) * Real.exp (-scaleFun k t) ≤ besselWeight k μ t ∧
        besselWeight k μ t ≤ C₁ * t ^ ((k + μ) / 2) * Real.exp (-scaleFun k t) := by
  let q : ℝ → ℝ := fun t ↦
    besselWeight k μ t / (t ^ ((k + μ) / 2) * Real.exp (-scaleFun k t))
  set c : ℝ := Real.sqrt ((1 - k) * Real.pi / 2)
  have h1k : 0 < 1 - k := sub_pos.mpr hk
  have hc : 0 < c := Real.sqrt_pos.mpr (by positivity)
  have hlim : Tendsto q atTop (𝓝 c) := by
    have hK := (Real.tendsto_sqrt_mul_exp_mul_besselK (besselOrder k μ)).comp
      (tendsto_scaleFun_atTop hk)
    have hmul : Tendsto (fun t ↦ c * (Real.sqrt (2 * scaleFun k t / Real.pi) *
        Real.exp (scaleFun k t) * Real.besselK (besselOrder k μ) (scaleFun k t))) atTop
        (𝓝 (c * 1)) :=
      tendsto_const_nhds.mul hK
    rw [mul_one] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact (scaleFun_asymp_factor hk ht).symm
  have hev : ∀ᶠ t in atTop, c / 2 < q t ∧ q t < 2 * c :=
    (hlim.eventually (Ioo_mem_nhds (by linarith) (by linarith)))
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp hev
  let R : ℝ := max 1 R₀
  have hR_ge : 1 ≤ R := le_max_left 1 R₀
  have hq_cont : ContinuousOn q (Icc 1 R) := by
    refine ((continuousOn_besselWeight_Ioi hk).mono
      (fun (x : ℝ) (h : x ∈ Icc 1 R) ↦ zero_lt_one.trans_le h.1)).div ?_ ?_
    · refine (ContinuousOn.rpow_const continuousOn_id fun (x : ℝ) (hx : x ∈ Icc 1 R) ↦
        Or.inl (zero_lt_one.trans_le hx.1).ne').mul ?_
      exact Real.continuous_exp.comp_continuousOn ((continuousOn_scaleFun k).mono
        (fun (x : ℝ) (h : x ∈ Icc 1 R) ↦ zero_lt_one.trans_le h.1)).neg
    · intro x hx
      have hx0 : 0 < x := zero_lt_one.trans_le hx.1
      exact (mul_pos (Real.rpow_pos_of_pos hx0 _) (Real.exp_pos _)).ne'
  obtain ⟨tMin, htMin_mem, htMin⟩ :=
    isCompact_Icc.exists_isMinOn ⟨1, left_mem_Icc.mpr hR_ge⟩ hq_cont
  obtain ⟨tMax, htMax_mem, htMax⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨1, left_mem_Icc.mpr hR_ge⟩ hq_cont
  have hq_pos : ∀ {t : ℝ}, 1 ≤ t → 0 < q t := fun {t} ht ↦ by
    have ht0 : 0 < t := zero_lt_one.trans_le ht
    exact div_pos (besselWeight_pos hk ht0)
      (mul_pos (Real.rpow_pos_of_pos ht0 _) (Real.exp_pos _))
  have hm_pos : 0 < q tMin := hq_pos htMin_mem.1
  have hM_pos : 0 < q tMax := hq_pos htMax_mem.1
  let C₁ : ℝ := max (max (2 * c) ((c / 2)⁻¹)) (max (q tMax) ((q tMin)⁻¹))
  have hC₁ : 0 < C₁ := lt_of_lt_of_le (by positivity)
    ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨C₁, hC₁, fun t ht ↦ ?_⟩
  have hden_pos : 0 < t ^ ((k + μ) / 2) * Real.exp (-scaleFun k t) :=
    mul_pos (Real.rpow_pos_of_pos (zero_lt_one.trans_le ht) _) (Real.exp_pos _)
  have hqt : C₁⁻¹ ≤ q t ∧ q t ≤ C₁ := by
    by_cases htR : R ≤ t
    · have hbd := hR₀ t ((le_max_right 1 R₀).trans htR)
      have hlo : C₁⁻¹ ≤ c / 2 := by
        rw [inv_le_comm₀ hC₁ (by positivity)]
        exact (le_max_right _ _).trans (le_max_left _ _)
      have hhi : 2 * c ≤ C₁ := (le_max_left _ _).trans (le_max_left _ _)
      exact ⟨hlo.trans hbd.1.le, hbd.2.le.trans hhi⟩
    · push Not at htR
      have ht_icc : t ∈ Icc 1 R := ⟨ht, htR.le⟩
      have hlo : C₁⁻¹ ≤ q tMin := by
        rw [inv_le_comm₀ hC₁ hm_pos]
        exact (le_max_right _ _).trans (le_max_right _ _)
      have hhi : q tMax ≤ C₁ := (le_max_left _ _).trans (le_max_right _ _)
      exact ⟨hlo.trans (htMin ht_icc), (htMax ht_icc).trans hhi⟩
  refine ⟨?_, ?_⟩
  · have hmul := mul_le_mul_of_nonneg_right hqt.1 hden_pos.le
    dsimp only [q] at hmul
    rw [div_mul_cancel₀ _ hden_pos.ne'] at hmul
    linarith
  · have hmul := mul_le_mul_of_nonneg_right hqt.2 hden_pos.le
    dsimp only [q] at hmul
    rw [div_mul_cancel₀ _ hden_pos.ne'] at hmul
    linarith

/-- Asymptotic logarithmic derivative limit:
for `k < 1` and any `μ : ℝ`, `lim_{t → ∞} t^k ρ'(t) / ρ(t) = -1`. -/
theorem tendsto_rpow_mul_deriv_div_besselWeight {k : ℝ} (μ : ℝ) (hk : k < 1) :
    Tendsto (fun t : ℝ ↦ t ^ k * deriv (besselWeight k μ) t / besselWeight k μ t)
      atTop (𝓝 (-1)) := by
  have h1 : Tendsto (fun t : ℝ ↦ ((μ + 1) / 2) * t ^ (k - 1)) atTop (𝓝 0) := by
    simpa [neg_sub] using (tendsto_rpow_neg_atTop (sub_pos.mpr hk)).const_mul ((μ + 1) / 2)
  have hK : Tendsto (fun t : ℝ ↦ -(-deriv (Real.besselK (besselOrder k μ)) (scaleFun k t) /
      Real.besselK (besselOrder k μ) (scaleFun k t))) atTop (𝓝 (-1)) :=
    ((Real.tendsto_neg_deriv_div_besselK (besselOrder k μ)).comp
      (tendsto_scaleFun_atTop hk)).neg
  have hsum : Tendsto (fun t : ℝ ↦ ((μ + 1) / 2) * t ^ (k - 1) +
      -(-deriv (Real.besselK (besselOrder k μ)) (scaleFun k t) /
        Real.besselK (besselOrder k μ) (scaleFun k t))) atTop (𝓝 (-1)) := by
    simpa using h1.add hK
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have hratio := deriv_besselWeight_div_eq_logDeriv (μ := μ) hk ht
  have hkk : t ^ k * t ^ (-k) = 1 := by
    rw [← Real.rpow_add ht, add_neg_cancel, Real.rpow_zero]
  have hk1 : t ^ k * t⁻¹ = t ^ (k - 1) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add ht, sub_eq_add_neg]
  calc ((μ + 1) / 2) * t ^ (k - 1) +
        -(-deriv (Real.besselK (besselOrder k μ)) (scaleFun k t) /
          Real.besselK (besselOrder k μ) (scaleFun k t))
      = t ^ k * ((μ + 1) / (2 * t)) +
          (t ^ k * t ^ (-k)) * deriv (Real.besselK (besselOrder k μ)) (scaleFun k t) /
            Real.besselK (besselOrder k μ) (scaleFun k t) := by
          rw [← hk1, hkk, one_mul]; ring
    _ = t ^ k * ((μ + 1) / (2 * t) +
          t ^ (-k) * deriv (Real.besselK (besselOrder k μ)) (scaleFun k t) /
            Real.besselK (besselOrder k μ) (scaleFun k t)) := by ring
    _ = t ^ k * (deriv (besselWeight k μ) t / besselWeight k μ t) := by rw [← hratio]
    _ = t ^ k * deriv (besselWeight k μ) t / besselWeight k μ t := by ring

/-! ### Large-time double bounds -/

/-- Large-time two-sided Bessel bounds:
there exists `T₀ > 2` such that for all `t ≥ T₀ / 2`, both
`√(φ_k(t)) K_ν(φ_k(t)) > (√π / 2) exp(-φ_k(t))` and
`√(φ_k(t))⁻¹ K_ν(φ_k(t))⁻¹ > √π⁻¹ exp(φ_k(t))`, together with their squares. -/
theorem exists_besselWeight_largeTime_double_bounds {k μ : ℝ} (hk : k < 1) :
    ∃ T₀ : ℝ, 2 < T₀ ∧ ∀ t : ℝ, T₀ / 2 ≤ t →
      (Real.sqrt (scaleFun k t) * Real.besselK (besselOrder k μ) (scaleFun k t) >
          Real.sqrt Real.pi / 2 * Real.exp (-scaleFun k t) ∧
        (Real.sqrt (scaleFun k t))⁻¹ * (Real.besselK (besselOrder k μ) (scaleFun k t))⁻¹ >
          (Real.sqrt Real.pi)⁻¹ * Real.exp (scaleFun k t)) ∧
      (scaleFun k t * (Real.besselK (besselOrder k μ) (scaleFun k t)) ^ 2 >
          Real.pi / 4 * Real.exp (-2 * scaleFun k t) ∧
        (scaleFun k t)⁻¹ * (Real.besselK (besselOrder k μ) (scaleFun k t)) ^ (-2 : ℤ) >
          Real.pi⁻¹ * Real.exp (2 * scaleFun k t)) := by
  let r : ℝ → ℝ := fun t ↦
    Real.sqrt (2 * scaleFun k t / Real.pi) * Real.exp (scaleFun k t) *
      Real.besselK (besselOrder k μ) (scaleFun k t)
  have hr_lim : Tendsto r atTop (𝓝 1) :=
    (Real.tendsto_sqrt_mul_exp_mul_besselK (besselOrder k μ)).comp (tendsto_scaleFun_atTop hk)
  have hhi_gt : (1 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt zero_le_one]
    norm_num
  have hlo_lt : 1 / Real.sqrt 2 < 1 :=
    (div_lt_one (zero_lt_one.trans hhi_gt)).mpr hhi_gt
  have hev : ∀ᶠ t in atTop, 1 / Real.sqrt 2 < r t ∧ r t < Real.sqrt 2 :=
    hr_lim.eventually (Ioo_mem_nhds hlo_lt hhi_gt)
  obtain ⟨M, hM⟩ := eventually_atTop.mp hev
  let T₀ : ℝ := max 3 (2 * M)
  have hT0_gt : 2 < T₀ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  refine ⟨T₀, hT0_gt, fun t ht ↦ ?_⟩
  have htM : M ≤ t := by
    have h1 : 2 * M ≤ T₀ := le_max_right _ _
    linarith
  have ht_pos : 0 < t := by
    have h2 : (3 : ℝ) ≤ T₀ := le_max_left _ _
    linarith
  have hsc_pos : 0 < scaleFun k t := scaleFun_pos hk ht_pos
  have hK_pos : 0 < Real.besselK (besselOrder k μ) (scaleFun k t) :=
    Real.besselK_pos _ hsc_pos
  have ⟨hr1, hr2⟩ := hM t htM
  have hrel : Real.sqrt (scaleFun k t) * Real.exp (scaleFun k t) *
      Real.besselK (besselOrder k μ) (scaleFun k t) =
      Real.sqrt (Real.pi / 2) * r t := by
    dsimp only [r]
    rw [← mul_assoc (Real.sqrt (Real.pi / 2)), ← mul_assoc (Real.sqrt (Real.pi / 2)),
      ← Real.sqrt_mul (div_nonneg Real.pi_pos.le zero_le_two),
      show Real.pi / 2 * (2 * scaleFun k t / Real.pi) = scaleFun k t by
        field_simp [Real.pi_ne_zero]]
  have h1a : Real.sqrt Real.pi / 2 * Real.exp (-scaleFun k t) <
      Real.sqrt (scaleFun k t) * Real.besselK (besselOrder k μ) (scaleFun k t) := by
    have hs_eq : Real.sqrt (Real.pi / 2) * (1 / Real.sqrt 2) = Real.sqrt Real.pi / 2 := by
      rw [Real.sqrt_div Real.pi_pos.le, mul_one_div, div_div, Real.mul_self_sqrt zero_le_two]
    have hmul : Real.sqrt Real.pi / 2 < Real.sqrt (scaleFun k t) * Real.exp (scaleFun k t) *
        Real.besselK (besselOrder k μ) (scaleFun k t) := by
      rw [hrel, ← hs_eq]
      exact mul_lt_mul_of_pos_left hr1 (Real.sqrt_pos.mpr (by positivity))
    rw [Real.exp_neg, mul_inv_lt_iff₀ (Real.exp_pos _)]
    linarith
  have h1b : (Real.sqrt Real.pi)⁻¹ * Real.exp (scaleFun k t) <
      (Real.sqrt (scaleFun k t))⁻¹ * (Real.besselK (besselOrder k μ) (scaleFun k t))⁻¹ := by
    have hs_eq : Real.sqrt (Real.pi / 2) * Real.sqrt 2 = Real.sqrt Real.pi := by
      rw [← Real.sqrt_mul (div_nonneg Real.pi_pos.le zero_le_two),
        div_mul_cancel₀ _ two_ne_zero]
    have hmul : Real.sqrt (scaleFun k t) * Real.exp (scaleFun k t) *
        Real.besselK (besselOrder k μ) (scaleFun k t) < Real.sqrt Real.pi := by
      rw [hrel, ← hs_eq]
      exact mul_lt_mul_of_pos_left hr2 (Real.sqrt_pos.mpr (by positivity))
    have hprod_pos :
        0 < Real.sqrt (scaleFun k t) * Real.besselK (besselOrder k μ) (scaleFun k t) :=
      mul_pos (Real.sqrt_pos.mpr hsc_pos) hK_pos
    have h1' : Real.exp (scaleFun k t) *
        (Real.sqrt (scaleFun k t) * Real.besselK (besselOrder k μ) (scaleFun k t)) <
        Real.sqrt Real.pi := by
      linarith
    have h2' := mul_lt_mul_of_pos_left h1' (inv_pos.mpr (Real.sqrt_pos.mpr Real.pi_pos))
    rw [inv_mul_cancel₀ (Real.sqrt_pos.mpr Real.pi_pos).ne', ← mul_assoc] at h2'
    have h3' := mul_lt_mul_of_pos_right h2' (inv_pos.mpr hprod_pos)
    rw [one_mul, mul_assoc ((Real.sqrt Real.pi)⁻¹ * Real.exp (scaleFun k t)),
      mul_inv_cancel₀ hprod_pos.ne', mul_one, mul_inv] at h3'
    exact h3'
  have h2a : Real.pi / 4 * Real.exp (-2 * scaleFun k t) <
      scaleFun k t * (Real.besselK (besselOrder k μ) (scaleFun k t)) ^ 2 := by
    have hsq := pow_lt_pow_left₀ h1a (by positivity) two_ne_zero
    rw [mul_pow, mul_pow, Real.sq_sqrt hsc_pos.le, div_pow, Real.sq_sqrt Real.pi_pos.le,
      ← Real.exp_nat_mul] at hsq
    simpa [show (2 : ℝ) ^ 2 = 4 by norm_num,
      show (2 : ℝ) * -scaleFun k t = -2 * scaleFun k t by ring] using hsq
  have h2b : Real.pi⁻¹ * Real.exp (2 * scaleFun k t) <
      (scaleFun k t)⁻¹ * (Real.besselK (besselOrder k μ) (scaleFun k t)) ^ (-2 : ℤ) := by
    have hsq := pow_lt_pow_left₀ h1b (by positivity) two_ne_zero
    rw [mul_pow, mul_pow, inv_pow, inv_pow, Real.sq_sqrt Real.pi_pos.le,
      Real.sq_sqrt hsc_pos.le, ← Real.exp_nat_mul, Nat.cast_ofNat] at hsq
    simpa [zpow_neg, zpow_two, inv_pow] using hsq
  exact ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩

end Papers.arxiv_2102_01137

end
