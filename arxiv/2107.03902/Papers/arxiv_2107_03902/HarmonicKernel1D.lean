module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yating Niu, "Liouville type theorem of
   integral equation with anisotropic struture", arXiv:2107.03902,
   https://arxiv.org/abs/2107.03902. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Beta
public import Papers.arxiv_2107_03902.Defs
public import Papers.arxiv_2107_03902.MovingPlanes
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Basic

/-!
# 1D Harmonic Kernel Integral Identity and Case-2 ODE Reductions

This module establishes the 1D Poisson/harmonic kernel integral identity, computes the horizontal
integral of the anisotropic Neumann Green's function $K_b(x,y)$ over $\mathbb{R}^{n-1}$, and
derives the Case-2 1D anisotropic ODE reductions for vertical-only solutions of both the single
integral equation (Section 3, lines 690–699) and the integral system (Section 4, lines 834–848) of
Yating Niu, *Liouville type theorem of integral equation with anisotropic structure*
(`arXiv:2107.03902v2`), under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2107_03902

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

variable {n : ℕ}

/-! ### Part 1: Master 1D Harmonic / Poisson Integral Identity -/

private noncomputable def poissonWeight (r θ : ℝ) : ℝ :=
  1 + r ^ 2 - 2 * r * Real.cos θ

private theorem poissonWeight_ge_one_sub_abs_sq (r θ : ℝ) :
    (1 - |r|) ^ 2 ≤ poissonWeight r θ := by
  unfold poissonWeight
  have h1 : r * Real.cos θ ≤ |r| := by
    calc r * Real.cos θ ≤ |r * Real.cos θ| := le_abs_self _
      _ = |r| * |Real.cos θ| := abs_mul r (Real.cos θ)
      _ ≤ |r| * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one θ) (abs_nonneg r)
      _ = |r| := mul_one _
  nlinarith [sq_abs r]

private theorem poissonWeight_pos {r : ℝ} (hr : |r| < 1) (θ : ℝ) :
    0 < poissonWeight r θ :=
  lt_of_lt_of_le (sq_pos_of_pos (sub_pos.mpr hr)) (poissonWeight_ge_one_sub_abs_sq r θ)

private theorem hasDerivAt_poissonWeight_left (r θ : ℝ) :
    HasDerivAt (fun x ↦ poissonWeight x θ) (2 * r - 2 * Real.cos θ) r := by
  have h1 : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (0 + 2 * r ^ (2 - 1)) r :=
    (hasDerivAt_const r (1 : ℝ)).fun_add (hasDerivAt_pow 2 r)
  have h2 : HasDerivAt (fun x : ℝ ↦ 2 * x * Real.cos θ) (2 * 1 * Real.cos θ) r :=
    ((hasDerivAt_id r).const_mul (2 : ℝ)).mul_const (Real.cos θ)
  unfold poissonWeight
  convert h1.fun_sub h2 using 1
  ring

private theorem hasDerivAt_poissonWeight_right (r θ : ℝ) :
    HasDerivAt (fun t ↦ poissonWeight r t) (2 * r * Real.sin θ) θ := by
  have h2 : HasDerivAt (fun t ↦ 2 * r * Real.cos t) (2 * r * (-Real.sin θ)) θ :=
    (Real.hasDerivAt_cos θ).const_mul (2 * r)
  unfold poissonWeight
  convert (hasDerivAt_const θ (1 + r ^ 2)).fun_sub h2 using 1
  ring

private noncomputable def poissonF0 (β r θ : ℝ) : ℝ :=
  (poissonWeight r θ) ^ (-(β / 2)) * (Real.sin θ) ^ β

private noncomputable def poissonF1 (β r θ : ℝ) : ℝ :=
  -β * (r - Real.cos θ) * (poissonWeight r θ) ^ (-(β / 2) - 1) * (Real.sin θ) ^ β

private noncomputable def poissonF2 (β r θ : ℝ) : ℝ :=
  -β * (poissonWeight r θ) ^ (-(β / 2) - 2) *
    (poissonWeight r θ - (β + 2) * (r - Real.cos θ) ^ 2) * (Real.sin θ) ^ β

private theorem hasDerivAt_poissonF0 {β r : ℝ} (hr : |r| < 1) (θ : ℝ) :
    HasDerivAt (fun x ↦ poissonF0 β x θ) (poissonF1 β r θ) r := by
  have hW : 0 < poissonWeight r θ := poissonWeight_pos hr θ
  have hd := ((hasDerivAt_poissonWeight_left r θ).rpow_const (p := -(β / 2))
    (Or.inl hW.ne')).mul_const ((Real.sin θ) ^ β)
  unfold poissonF0
  convert hd using 1
  unfold poissonF1; ring

private theorem hasDerivAt_poissonF1 {β r : ℝ} (hr : |r| < 1) (θ : ℝ) :
    HasDerivAt (fun x ↦ poissonF1 β x θ) (poissonF2 β r θ) r := by
  have hW : 0 < poissonWeight r θ := poissonWeight_pos hr θ
  have hlin : HasDerivAt (fun x ↦ -β * (x - Real.cos θ)) (-β * 1) r :=
    ((hasDerivAt_id r).sub_const (Real.cos θ)).const_mul (-β)
  have hpow := (hasDerivAt_poissonWeight_left r θ).rpow_const (p := -(β / 2) - 1) (Or.inl hW.ne')
  unfold poissonF1
  convert (hlin.fun_mul hpow).mul_const ((Real.sin θ) ^ β) using 1
  have hsplit : (poissonWeight r θ) ^ (-(β / 2) - 1) =
      (poissonWeight r θ) ^ (-(β / 2) - 2) * poissonWeight r θ := by
    rw [← Real.rpow_add_one hW.ne']
    congr 1; ring
  have hexp : -(β / 2) - 1 - 1 = -(β / 2) - 2 := by ring
  unfold poissonF2
  rw [hexp, hsplit]; ring

private theorem continuousOn_poissonF0 {β r : ℝ} (hβ : 0 < β) (hr : |r| < 1) :
    ContinuousOn (fun θ ↦ poissonF0 β r θ) (Icc 0 Real.pi) := fun θ _ ↦
  (((hasDerivAt_poissonWeight_right r θ).continuousAt.rpow_const
      (Or.inl (poissonWeight_pos hr θ).ne')).mul
    (Real.continuous_sin.continuousAt.rpow_const (Or.inr hβ.le))).continuousWithinAt

private theorem continuousOn_poissonF1 {β r : ℝ} (hβ : 0 < β) (hr : |r| < 1) :
    ContinuousOn (fun θ ↦ poissonF1 β r θ) (Icc 0 Real.pi) := fun θ _ ↦
  ((((continuousAt_const.sub Real.continuous_cos.continuousAt).const_mul (-β)).mul
      ((hasDerivAt_poissonWeight_right r θ).continuousAt.rpow_const
        (Or.inl (poissonWeight_pos hr θ).ne'))).mul
    (Real.continuous_sin.continuousAt.rpow_const (Or.inr hβ.le))).continuousWithinAt

private theorem continuousOn_poissonF2 {β r : ℝ} (hβ : 0 < β) (hr : |r| < 1) :
    ContinuousOn (fun θ ↦ poissonF2 β r θ) (Icc 0 Real.pi) := fun θ _ ↦ by
  have hcW := (hasDerivAt_poissonWeight_right r θ).continuousAt
  exact ((((hcW.rpow_const (Or.inl (poissonWeight_pos hr θ).ne')).const_mul (-β)).mul
      (hcW.sub (((continuousAt_const.sub Real.continuous_cos.continuousAt).pow 2).const_mul
        (β + 2)))).mul
    (Real.continuous_sin.continuousAt.rpow_const (Or.inr hβ.le))).continuousWithinAt

private theorem poisson_ball_bounds {r₀ : ℝ} (hr₀ : |r₀| < 1) :
    let δ := (1 - |r₀|) / 2
    0 < δ ∧ ∀ r ∈ ball r₀ δ, |r| < 1 - δ ∧ ∀ θ : ℝ, δ ^ 2 ≤ poissonWeight r θ := by
  refine ⟨by linarith, fun r hr ↦ ?_⟩
  rw [Metric.mem_ball, Real.dist_eq] at hr
  have h1 : |r| - |r₀| ≤ |r - r₀| := abs_sub_abs_le_abs_sub r r₀
  have hlt : |r| < 1 - (1 - |r₀|) / 2 := by linarith
  refine ⟨hlt, fun θ ↦ le_trans (by nlinarith) (poissonWeight_ge_one_sub_abs_sq r θ)⟩

private theorem hasDerivAt_integral_poissonF0 {β r₀ : ℝ} (hβ : 0 < β) (hr₀ : |r₀| < 1) :
    HasDerivAt (fun r ↦ ∫ θ in (0 : ℝ)..Real.pi, poissonF0 β r θ)
      (∫ θ in (0 : ℝ)..Real.pi, poissonF1 β r₀ θ) r₀ := by
  simp_rw [intervalIntegral.integral_of_le Real.pi_pos.le]
  obtain ⟨hδ, hball⟩ := poisson_ball_bounds hr₀
  set δ := (1 - |r₀|) / 2
  have hnhds : ball r₀ δ ∈ 𝓝 r₀ := Metric.ball_mem_nhds r₀ hδ
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := poissonF0 β)
    (F' := poissonF1 β) (bound := fun _ ↦ β * 2 * (δ ^ 2) ^ (-(β / 2) - 1)) hnhds
    (by filter_upwards [hnhds] with r hr
        exact ((continuousOn_poissonF0 hβ (by linarith [(hball r hr).1])).mono
          Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
    (((continuousOn_poissonF0 hβ hr₀).integrableOn_Icc).mono_set Ioc_subset_Icc_self)
    (((continuousOn_poissonF1 hβ hr₀).mono Ioc_subset_Icc_self).aestronglyMeasurable
      measurableSet_Ioc)
    ?_ (integrableOn_const (hs := measure_Ioc_lt_top.ne))
    (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ _ r hr
        exact hasDerivAt_poissonF0 (by linarith [(hball r hr).1]) θ)).2
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ r hr
  have hr1 : |r| < 1 := by linarith [(hball r hr).1]
  have hWδ : δ ^ 2 ≤ poissonWeight r θ := (hball r hr).2 θ
  have hWpos : 0 < poissonWeight r θ := lt_of_lt_of_le (sq_pos_of_pos hδ) hWδ
  have hsin0 : 0 ≤ Real.sin θ := Real.sin_nonneg_of_mem_Icc ⟨hθ.1.le, hθ.2⟩
  have hsin_pow : |(Real.sin θ) ^ β| ≤ 1 := by
    rw [abs_of_nonneg (Real.rpow_nonneg hsin0 _)]
    exact Real.rpow_le_one hsin0 (Real.sin_le_one θ) hβ.le
  have hrcos : |r - Real.cos θ| ≤ 2 :=
    (abs_sub r (Real.cos θ)).trans (by linarith [Real.abs_cos_le_one θ])
  have hWpow : |(poissonWeight r θ) ^ (-(β / 2) - 1)| ≤ (δ ^ 2) ^ (-(β / 2) - 1) := by
    have hexp : -(β / 2) - 1 = -(β / 2 + 1) := by ring
    rw [abs_of_nonneg (Real.rpow_nonneg hWpos.le _), hexp,
      Real.rpow_neg hWpos.le, Real.rpow_neg (sq_nonneg δ)]
    exact inv_anti₀ (Real.rpow_pos_of_pos (sq_pos_of_pos hδ) _)
      (Real.rpow_le_rpow (sq_nonneg δ) hWδ (by linarith))
  unfold poissonF1
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos hβ]
  calc β * |r - Real.cos θ| * |(poissonWeight r θ) ^ (-(β / 2) - 1)| * |(Real.sin θ) ^ β|
      ≤ β * 2 * (δ ^ 2) ^ (-(β / 2) - 1) * 1 := by gcongr
    _ = _ := mul_one _

private theorem hasDerivAt_integral_poissonF1 {β r₀ : ℝ} (hβ : 0 < β) (hr₀ : |r₀| < 1) :
    HasDerivAt (fun r ↦ ∫ θ in (0 : ℝ)..Real.pi, poissonF1 β r θ)
      (∫ θ in (0 : ℝ)..Real.pi, poissonF2 β r₀ θ) r₀ := by
  simp_rw [intervalIntegral.integral_of_le Real.pi_pos.le]
  obtain ⟨hδ, hball⟩ := poisson_ball_bounds hr₀
  set δ := (1 - |r₀|) / 2
  have hnhds : ball r₀ δ ∈ 𝓝 r₀ := Metric.ball_mem_nhds r₀ hδ
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := poissonF1 β)
    (F' := poissonF2 β) (bound := fun _ ↦ β * (δ ^ 2) ^ (-(β / 2) - 2) * (4 + (β + 2) * 4)) hnhds
    (by filter_upwards [hnhds] with r hr
        exact ((continuousOn_poissonF1 hβ (by linarith [(hball r hr).1])).mono
          Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
    (((continuousOn_poissonF1 hβ hr₀).integrableOn_Icc).mono_set Ioc_subset_Icc_self)
    (((continuousOn_poissonF2 hβ hr₀).mono Ioc_subset_Icc_self).aestronglyMeasurable
      measurableSet_Ioc)
    ?_ (integrableOn_const (hs := measure_Ioc_lt_top.ne))
    (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ _ r hr
        exact hasDerivAt_poissonF1 (by linarith [(hball r hr).1]) θ)).2
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ r hr
  have hr1 : |r| < 1 := by linarith [(hball r hr).1]
  have hWδ : δ ^ 2 ≤ poissonWeight r θ := (hball r hr).2 θ
  have hWpos : 0 < poissonWeight r θ := lt_of_lt_of_le (sq_pos_of_pos hδ) hWδ
  have hsin0 : 0 ≤ Real.sin θ := Real.sin_nonneg_of_mem_Icc ⟨hθ.1.le, hθ.2⟩
  have hsin_pow : |(Real.sin θ) ^ β| ≤ 1 := by
    rw [abs_of_nonneg (Real.rpow_nonneg hsin0 _)]
    exact Real.rpow_le_one hsin0 (Real.sin_le_one θ) hβ.le
  have hrcos : |r - Real.cos θ| ≤ 2 :=
    (abs_sub r (Real.cos θ)).trans (by linarith [Real.abs_cos_le_one θ])
  have hrcos_sq : (r - Real.cos θ) ^ 2 ≤ 4 := by
    rw [← sq_abs]; nlinarith [abs_nonneg (r - Real.cos θ)]
  have hWle : poissonWeight r θ ≤ 4 := by
    unfold poissonWeight
    have hrc : |r * Real.cos θ| ≤ 1 := by
      rw [abs_mul]; nlinarith [Real.abs_cos_le_one θ, abs_nonneg r, abs_nonneg (Real.cos θ)]
    nlinarith [(abs_le.mp hrc).1, sq_abs r, abs_nonneg r]
  have hmid : |poissonWeight r θ - (β + 2) * (r - Real.cos θ) ^ 2| ≤ 4 + (β + 2) * 4 :=
    (abs_sub _ _).trans (by
      rw [abs_of_pos hWpos, abs_of_nonneg (by positivity)]; nlinarith)
  have hWpow : |(poissonWeight r θ) ^ (-(β / 2) - 2)| ≤ (δ ^ 2) ^ (-(β / 2) - 2) := by
    have hexp : -(β / 2) - 2 = -(β / 2 + 2) := by ring
    rw [abs_of_nonneg (Real.rpow_nonneg hWpos.le _), hexp,
      Real.rpow_neg hWpos.le, Real.rpow_neg (sq_nonneg δ)]
    exact inv_anti₀ (Real.rpow_pos_of_pos (sq_pos_of_pos hδ) _)
      (Real.rpow_le_rpow (sq_nonneg δ) hWδ (by linarith))
  unfold poissonF2
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos hβ]
  calc β * |(poissonWeight r θ) ^ (-(β / 2) - 2)| *
        |poissonWeight r θ - (β + 2) * (r - Real.cos θ) ^ 2| * |(Real.sin θ) ^ β|
      ≤ β * (δ ^ 2) ^ (-(β / 2) - 2) * (4 + (β + 2) * 4) * 1 := by gcongr
    _ = _ := mul_one _

private theorem integral_poisson_radial_ode_zero {β r : ℝ} (hβ : 0 < β)
    (hr0 : 0 < r) (hr1 : r < 1) :
    (β + 1) * r ^ β * (∫ θ in (0 : ℝ)..Real.pi, poissonF1 β r θ) +
      r ^ (β + 1) * (∫ θ in (0 : ℝ)..Real.pi, poissonF2 β r θ) = 0 := by
  have hr_abs : |r| < 1 := by rwa [abs_of_pos hr0]
  have hint1 : IntervalIntegrable (poissonF1 β r) volume 0 Real.pi :=
    (continuousOn_poissonF1 hβ hr_abs).intervalIntegrable_of_Icc Real.pi_pos.le
  have hint2 : IntervalIntegrable (poissonF2 β r) volume 0 Real.pi :=
    (continuousOn_poissonF2 hβ hr_abs).intervalIntegrable_of_Icc Real.pi_pos.le
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (hint1.const_mul _) (hint2.const_mul _)]
  let H : ℝ → ℝ := fun θ ↦
    β * r ^ β * (Real.sin θ) ^ (β + 1) * (poissonWeight r θ) ^ (-(β / 2) - 1)
  have hH_cont : ContinuousOn H (Icc 0 Real.pi) := fun θ _ ↦
    (((Real.continuous_sin.continuousAt.rpow_const (Or.inr (by linarith))).const_mul _).mul
      ((hasDerivAt_poissonWeight_right r θ).continuousAt.rpow_const
        (Or.inl (poissonWeight_pos hr_abs θ).ne'))).continuousWithinAt
  have hH_deriv : ∀ θ ∈ Ioo (0 : ℝ) Real.pi,
      HasDerivAt H ((β + 1) * r ^ β * poissonF1 β r θ + r ^ (β + 1) * poissonF2 β r θ) θ := by
    intro θ hθ
    have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
    have hW : 0 < poissonWeight r θ := poissonWeight_pos hr_abs θ
    have hd1 := ((Real.hasDerivAt_sin θ).rpow_const (p := β + 1) (Or.inl hsin.ne')).const_mul
      (β * r ^ β)
    have hd2 := (hasDerivAt_poissonWeight_right r θ).rpow_const (p := -(β / 2) - 1) (Or.inl hW.ne')
    convert hd1.fun_mul hd2 using 1
    have hWsplit : (poissonWeight r θ) ^ (-(β / 2) - 1) =
        (poissonWeight r θ) ^ (-(β / 2) - 2) * poissonWeight r θ := by
      rw [← Real.rpow_add_one hW.ne']
      congr 1; ring
    have hrpow : r ^ (β + 1) = r ^ β * r := by rw [Real.rpow_add hr0, Real.rpow_one]
    have hsinpow : (Real.sin θ) ^ (β + 1) = (Real.sin θ) ^ β * Real.sin θ := by
      rw [Real.rpow_add hsin, Real.rpow_one]
    have hexp1 : β + 1 - 1 = β := by ring
    have hexp2 : -(β / 2) - 1 - 1 = -(β / 2) - 2 := by ring
    unfold poissonF1 poissonF2
    rw [hexp1, hexp2, hWsplit, hrpow, hsinpow]
    unfold poissonWeight
    linear_combination
      (β * (β + 2) * r ^ β * r * (Real.sin θ) ^ β *
        (1 + r ^ 2 - 2 * r * Real.cos θ) ^ (-(β / 2) - 2)) * Real.sin_sq θ
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le Real.pi_pos.le hH_cont hH_deriv
    ((hint1.const_mul _).add (hint2.const_mul _))]
  simp [H, Real.sin_zero, Real.sin_pi, Real.zero_rpow (by linarith : β + 1 ≠ 0)]

/-- Master 1D harmonic/Poisson integral identity: for $d > 2$ and $s \in [0, 1)$,
$$\int_0^\pi (1 + s^2 - 2s\cos\theta)^{-(d-2)/2} (\sin\theta)^{d-2}\,d\theta
  = \int_0^\pi (\sin\theta)^{d-2}\,d\theta.$$ -/
theorem integral_poisson_rpow_sin {d s : ℝ} (hd : 2 < d) (hs0 : 0 ≤ s) (hs1 : s < 1) :
    ∫ θ in (0 : ℝ)..Real.pi,
      (1 + s ^ 2 - 2 * s * Real.cos θ) ^ (-((d - 2) / 2)) * (Real.sin θ) ^ (d - 2) =
    ∫ θ in (0 : ℝ)..Real.pi, (Real.sin θ) ^ (d - 2) := by
  set β := d - 2
  have hβ : 0 < β := sub_pos.mpr hd
  let I : ℝ → ℝ := fun r ↦ ∫ θ in (0 : ℝ)..Real.pi, poissonF0 β r θ
  let I₁ : ℝ → ℝ := fun r ↦ ∫ θ in (0 : ℝ)..Real.pi, poissonF1 β r θ
  let G : ℝ → ℝ := fun r ↦ r ^ (β + 1) * I₁ r
  have hI₁_zero : ∀ r ∈ Ioo (0 : ℝ) 1, I₁ r = 0 := by
    intro r hr
    have hG_cont : ContinuousOn G (Icc 0 r) :=
      ContinuousOn.mul
        (fun x _ ↦ (continuousAt_id.rpow_const (Or.inr (by linarith))).continuousWithinAt)
        (fun x hx ↦ (hasDerivAt_integral_poissonF1 hβ
          (by rw [abs_of_nonneg hx.1]; exact lt_of_le_of_lt hx.2 hr.2))
            |>.continuousAt.continuousWithinAt)
    have hG_deriv : ∀ x ∈ Ioo 0 r, HasDerivAt G 0 x := by
      intro x hx
      have hx1 : x < 1 := lt_trans hx.2 hr.2
      have hd1 : HasDerivAt (fun t : ℝ ↦ t ^ (β + 1)) ((β + 1) * x ^ β) x := by
        convert (hasDerivAt_id' x).rpow_const (p := β + 1) (Or.inl hx.1.ne') using 1
        simp
      have hd2 := hasDerivAt_integral_poissonF1 hβ (by rwa [abs_of_pos hx.1])
      convert hd1.fun_mul hd2 using 1
      exact (integral_poisson_radial_ode_zero hβ hx.1 hx1).symm
    obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope G (fun _ ↦ 0) hr.1 hG_cont hG_deriv
    have hG0 : G 0 = 0 := by simp [G, Real.zero_rpow (by linarith : β + 1 ≠ 0)]
    have hGr : G r = 0 := by
      have := (div_eq_zero_iff.mp hslope.symm).resolve_right (sub_ne_zero.mpr hr.1.ne')
      linarith
    exact (mul_eq_zero.mp hGr).resolve_left (Real.rpow_pos_of_pos hr.1 _).ne'
  have hIs : I s = I 0 := by
    rcases eq_or_lt_of_le hs0 with rfl | hs_pos
    · rfl
    · have hI_cont : ContinuousOn I (Icc 0 s) := fun x hx ↦
        (hasDerivAt_integral_poissonF0 hβ
          (by rw [abs_of_nonneg hx.1]; exact lt_of_le_of_lt hx.2 hs1))
            |>.continuousAt.continuousWithinAt
      have hI_d0 : ∀ x ∈ Ioo 0 s, HasDerivAt I 0 x := fun x hx ↦ by
        have hd0 : HasDerivAt I (I₁ x) x :=
          hasDerivAt_integral_poissonF0 hβ
            (by rw [abs_of_pos hx.1]; exact lt_trans hx.2 hs1)
        rwa [hI₁_zero x ⟨hx.1, lt_trans hx.2 hs1⟩] at hd0
      obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope I (fun _ ↦ 0) hs_pos hI_cont hI_d0
      have := (div_eq_zero_iff.mp hslope.symm).resolve_right (sub_ne_zero.mpr hs_pos.ne')
      linarith
  have hI0 : I 0 = ∫ θ in (0 : ℝ)..Real.pi, (Real.sin θ) ^ β := by
    simp [I, poissonF0, poissonWeight]
  simpa [I, poissonF0, poissonWeight, β] using hIs.trans hI0

private theorem integral_Ioo_unitInterval_eq_sin {d s : ℝ} :
    ∫ τ in Ioo (0 : ℝ) 1,
      ((1 - s) ^ 2 * (1 - τ) + (1 + s) ^ 2 * τ) ^ (-((d - 2) / 2)) *
        (τ * (1 - τ)) ^ ((d - 1) / 2 - 1) =
    (2 : ℝ) ^ (2 - d) * ∫ θ in (0 : ℝ)..Real.pi,
      (1 + s ^ 2 - 2 * s * Real.cos θ) ^ (-((d - 2) / 2)) * (Real.sin θ) ^ (d - 2) := by
  let φ : ℝ → ℝ := fun θ ↦ (1 - Real.cos θ) / 2
  have himg : φ '' Ioo 0 Real.pi = Ioo 0 1 := by
    ext τ; simp only [mem_image, mem_Ioo, φ]
    constructor
    · rintro ⟨θ, ⟨h0, hpi⟩, rfl⟩
      have hc1 : Real.cos θ < 1 := by
        simpa [Real.cos_zero] using
          Real.strictAntiOn_cos ⟨le_refl 0, Real.pi_pos.le⟩ ⟨h0.le, hpi.le⟩ h0
      have hc2 : -1 < Real.cos θ := by
        simpa [Real.cos_pi] using
          Real.strictAntiOn_cos ⟨h0.le, hpi.le⟩ ⟨Real.pi_pos.le, le_refl _⟩ hpi
      constructor <;> linarith
    · rintro ⟨h0, h1⟩
      exact ⟨Real.arccos (1 - 2 * τ),
        ⟨Real.arccos_pos.mpr (by linarith), Real.arccos_lt_pi.mpr (by linarith)⟩,
        by rw [Real.cos_arccos (by linarith) (by linarith)]; ring⟩
  have hderiv : ∀ θ ∈ Ioo (0 : ℝ) Real.pi,
      HasDerivWithinAt φ (Real.sin θ / 2) (Ioo 0 Real.pi) θ := by
    intro θ _
    have h1 : HasDerivAt (fun t ↦ 1 - Real.cos t) (0 - (-Real.sin θ)) θ :=
      (hasDerivAt_const θ (1 : ℝ)).fun_sub (Real.hasDerivAt_cos θ)
    have h2 : HasDerivAt φ ((0 - (-Real.sin θ)) / 2) θ := h1.div_const 2
    simpa using h2.hasDerivWithinAt
  have hinj : InjOn φ (Ioo 0 Real.pi) := fun θ₁ h₁ θ₂ h₂ heq ↦
    Real.injOn_cos ⟨h₁.1.le, h₁.2.le⟩ ⟨h₂.1.le, h₂.2.le⟩ (by simp only [φ] at heq; linarith)
  rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj,
    intervalIntegral.integral_of_le Real.pi_pos.le, integral_Ioc_eq_integral_Ioo,
    ← MeasureTheory.integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hlin : (1 - s) ^ 2 * (1 - φ θ) + (1 + s) ^ 2 * φ θ =
      1 + s ^ 2 - 2 * s * Real.cos θ := by simp only [φ]; ring
  have hprod : φ θ * (1 - φ θ) = (Real.sin θ) ^ 2 / 4 := by
    simp only [φ]; linarith [Real.sin_sq θ]
  have hpow : ((Real.sin θ) ^ 2 / 4) ^ ((d - 1) / 2 - 1) * (Real.sin θ / 2) =
      (2 : ℝ) ^ (2 - d) * (Real.sin θ) ^ (d - 2) := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [Real.div_rpow (sq_nonneg _) (by norm_num : (0 : ℝ) ≤ 4),
      ← Real.rpow_natCast (Real.sin θ) 2, ← Real.rpow_mul hsin.le, h4,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hsin_mul : (Real.sin θ) ^ ((2 : ℕ) * ((d - 1) / 2 - 1)) * Real.sin θ =
        (Real.sin θ) ^ (d - 2) := by
      rw [← Real.rpow_add_one hsin.ne']
      congr 1; push_cast; ring
    have htwo : ((2 : ℝ) ^ ((2 : ℝ) * ((d - 1) / 2 - 1)))⁻¹ * (2 : ℝ)⁻¹ = (2 : ℝ) ^ (2 - d) := by
      rw [← Real.rpow_neg two_pos.le, ← Real.rpow_neg_one (2 : ℝ), ← Real.rpow_add two_pos]
      congr 1; ring
    calc (Real.sin θ) ^ ((2 : ℕ) * ((d - 1) / 2 - 1)) /
          (2 : ℝ) ^ ((2 : ℝ) * ((d - 1) / 2 - 1)) * (Real.sin θ / 2)
        = ((2 : ℝ) ^ ((2 : ℝ) * ((d - 1) / 2 - 1)))⁻¹ * (2 : ℝ)⁻¹ *
          ((Real.sin θ) ^ ((2 : ℕ) * ((d - 1) / 2 - 1)) * Real.sin θ) := by ring
      _ = (2 : ℝ) ^ (2 - d) * (Real.sin θ) ^ (d - 2) := by rw [htwo, hsin_mul]
  rw [smul_eq_mul, abs_of_pos (half_pos hsin), hlin, hprod]
  linear_combination (1 + s ^ 2 - 2 * s * Real.cos θ) ^ (-((d - 2) / 2)) * hpow

/-- Unit-interval form of the 1D Poisson/harmonic integral identity: for $d > 2$ and
$0 \le m \le M$ with $M > 0$,
$$\int_0^1 ((M - m)^2(1 - \tau) + (M + m)^2 \tau)^{-(d-2)/2}
  (\tau(1 - \tau))^{(d-1)/2 - 1}\,d\tau
  = M^{-(d-2)} B\!\left(\frac{d-1}{2}, \frac{d-1}{2}\right).$$ -/
theorem integral_poisson_rpow_unitInterval {d M m : ℝ} (hd : 2 < d) (hM : 0 < M)
    (hm0 : 0 ≤ m) (hmM : m ≤ M) :
    ∫ τ in Set.Ioo (0 : ℝ) 1,
      ((M - m) ^ 2 * (1 - τ) + (M + m) ^ 2 * τ) ^ (-((d - 2) / 2)) *
        (τ * (1 - τ)) ^ ((d - 1) / 2 - 1) =
    M ^ (-(d - 2)) * ProbabilityTheory.beta ((d - 1) / 2) ((d - 1) / 2) := by
  have hd1 : 0 < (d - 1) / 2 := by linarith
  have hbeta_eq :
      ∫ τ in Ioo (0 : ℝ) 1, (τ * (1 - τ)) ^ ((d - 1) / 2 - 1) =
        ProbabilityTheory.beta ((d - 1) / 2) ((d - 1) / 2) := by
    rw [← TauCeti.integral_rpow_mul_one_sub_rpow hd1 hd1,
      intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦
      Real.mul_rpow hτ.1.le (sub_nonneg.mpr hτ.2.le)
  rcases eq_or_lt_of_le hmM with rfl | hm_lt
  · have hcongr :
        (∫ τ in Ioo (0 : ℝ) 1,
          ((m - m) ^ 2 * (1 - τ) + (m + m) ^ 2 * τ) ^ (-((d - 2) / 2)) *
            (τ * (1 - τ)) ^ ((d - 1) / 2 - 1)) =
        (2 * m) ^ (-(d - 2)) *
          ∫ τ in Ioo (0 : ℝ) 1, τ ^ ((1 : ℝ) / 2 - 1) * (1 - τ) ^ ((d - 1) / 2 - 1) := by
      rw [← MeasureTheory.integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
      have hτ0 : 0 < τ := hτ.1
      have hτ1 : 0 ≤ 1 - τ := sub_nonneg.mpr hτ.2.le
      have hsq : (m - m) ^ 2 * (1 - τ) + (m + m) ^ 2 * τ = (2 * m) ^ 2 * τ := by ring
      rw [hsq, Real.mul_rpow (sq_nonneg _) hτ0.le, Real.mul_rpow hτ0.le hτ1]
      have hpow2m : ((2 * m) ^ 2) ^ (-((d - 2) / 2)) = (2 * m) ^ (-(d - 2)) := by
        rw [← Real.rpow_natCast (2 * m) 2, ← Real.rpow_mul (by positivity)]
        congr 1; push_cast; ring
      have hpowτ : τ ^ (-((d - 2) / 2)) * τ ^ ((d - 1) / 2 - 1) = τ ^ ((1 : ℝ) / 2 - 1) := by
        rw [← Real.rpow_add hτ0]; congr 1; ring
      rw [hpow2m]
      linear_combination (2 * m) ^ (-(d - 2)) * (1 - τ) ^ ((d - 1) / 2 - 1) * hpowτ
    rw [hcongr, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      TauCeti.integral_rpow_mul_one_sub_rpow (by norm_num) hd1,
      ProbabilityTheory.beta_one_half_left_eq_two_rpow_mul_beta_self,
      Real.mul_rpow two_pos.le hM.le]
    have h2cancel : (2 : ℝ) ^ (-(d - 2)) * (2 : ℝ) ^ (2 * ((d - 1) / 2) - 1) = 1 := by
      rw [← Real.rpow_add two_pos]
      have hexp : -(d - 2) + (2 * ((d - 1) / 2) - 1) = 0 := by ring
      rw [hexp, Real.rpow_zero]
    linear_combination
      m ^ (-(d - 2)) * ProbabilityTheory.beta ((d - 1) / 2) ((d - 1) / 2) * h2cancel
  · set s := m / M
    have hs0 : 0 ≤ s := div_nonneg hm0 hM.le
    have hs1 : s < 1 := (div_lt_one hM).mpr hm_lt
    have hscale :
        (∫ τ in Ioo (0 : ℝ) 1,
          ((M - m) ^ 2 * (1 - τ) + (M + m) ^ 2 * τ) ^ (-((d - 2) / 2)) *
            (τ * (1 - τ)) ^ ((d - 1) / 2 - 1)) =
        M ^ (-(d - 2)) *
          ∫ τ in Ioo (0 : ℝ) 1,
            ((1 - s) ^ 2 * (1 - τ) + (1 + s) ^ 2 * τ) ^ (-((d - 2) / 2)) *
              (τ * (1 - τ)) ^ ((d - 1) / 2 - 1) := by
      rw [← MeasureTheory.integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
      have hfac : (M - m) ^ 2 * (1 - τ) + (M + m) ^ 2 * τ =
          M ^ 2 * ((1 - s) ^ 2 * (1 - τ) + (1 + s) ^ 2 * τ) := by
        simp only [s]; field_simp [hM.ne']
      have hnn : 0 ≤ (1 - s) ^ 2 * (1 - τ) + (1 + s) ^ 2 * τ :=
        add_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hτ.2.le))
          (mul_nonneg (sq_nonneg _) hτ.1.le)
      rw [hfac, Real.mul_rpow (sq_nonneg M) hnn]
      have hMpow : (M ^ 2) ^ (-((d - 2) / 2)) = M ^ (-(d - 2)) := by
        rw [← Real.rpow_natCast M 2, ← Real.rpow_mul hM.le]; congr 1; push_cast; ring
      rw [hMpow, mul_assoc]
    have hbase_rhs :
        (2 : ℝ) ^ (2 - d) * ∫ θ in (0 : ℝ)..Real.pi, (Real.sin θ) ^ (d - 2) =
          ProbabilityTheory.beta ((d - 1) / 2) ((d - 1) / 2) := by
      have hbase := integral_Ioo_unitInterval_eq_sin (d := d) (s := 0)
      have hlhs :
          (∫ τ in Ioo (0 : ℝ) 1,
            ((1 - (0 : ℝ)) ^ 2 * (1 - τ) + (1 + 0) ^ 2 * τ) ^ (-((d - 2) / 2)) *
              (τ * (1 - τ)) ^ ((d - 1) / 2 - 1)) =
          ProbabilityTheory.beta ((d - 1) / 2) ((d - 1) / 2) := by
        rw [← hbeta_eq]
        exact setIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ by
          have : (1 - (0 : ℝ)) ^ 2 * (1 - τ) + (1 + 0) ^ 2 * τ = 1 := by ring
          rw [this, Real.one_rpow, one_mul]
      rw [← hlhs, hbase]
      congr 1
      exact intervalIntegral.integral_congr fun θ _ ↦ by
        have : 1 + (0 : ℝ) ^ 2 - 2 * 0 * Real.cos θ = 1 := by ring
        rw [this, Real.one_rpow, one_mul]
    rw [hscale, integral_Ioo_unitInterval_eq_sin, integral_poisson_rpow_sin hd hs0 hs1,
      hbase_rhs]

/-! ### Part 2: Coordinate Splitting `joinLast` and Horizontal Integral of `greenKernelK` -/

/-- Combine a horizontal vector $y' \in \mathbb{R}^{n-1}$ and vertical coordinate
$y_n \in \mathbb{R}$ into $y = (y', y_n) \in \mathbb{R}^n$. -/
noncomputable def joinLast (n : ℕ)
    (y' : EuclideanSpace ℝ (Fin (n - 1))) (yₙ : ℝ) : EuclideanSpace ℝ (Fin n) :=
  (WithLp.equiv 2 (Fin n → ℝ)).symm fun i ↦
    if h : i.val < n - 1 then y' ⟨i.val, h⟩ else yₙ

theorem joinLast_def (n : ℕ)
    (y' : EuclideanSpace ℝ (Fin (n - 1))) (yₙ : ℝ) :
    joinLast n y' yₙ =
      (WithLp.equiv 2 (Fin n → ℝ)).symm fun i ↦
        if h : i.val < n - 1 then y' ⟨i.val, h⟩ else yₙ := by rfl

@[simp]
theorem joinLast_lastIdx (n : ℕ) [NeZero n]
    (y' : EuclideanSpace ℝ (Fin (n - 1))) (yₙ : ℝ) :
    joinLast n y' yₙ (lastIdx n) = yₙ := by
  change (if h : (lastIdx n).val < n - 1 then y' ⟨(lastIdx n).val, h⟩ else yₙ) = yₙ
  simp [val_lastIdx]

@[simp]
theorem joinLast_of_lt (n : ℕ)
    (y' : EuclideanSpace ℝ (Fin (n - 1))) (yₙ : ℝ) {i : Fin n} (hi : i.val < n - 1) :
    joinLast n y' yₙ i = y' ⟨i.val, hi⟩ := by
  change (if h : i.val < n - 1 then y' ⟨i.val, h⟩ else yₙ) = y' ⟨i.val, hi⟩
  simp [hi]

/-- Horizontal projection $x \mapsto x' \in \mathbb{R}^{n-1}$ dropping the last coordinate. -/
noncomputable def dropLastCoord (n : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin (n - 1)) :=
  (WithLp.equiv 2 (Fin (n - 1) → ℝ)).symm fun i ↦ x ⟨i.val, by omega⟩

theorem dropLastCoord_def (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    dropLastCoord n x =
      (WithLp.equiv 2 (Fin (n - 1) → ℝ)).symm fun i ↦ x ⟨i.val, by omega⟩ := by rfl

@[simp]
theorem dropLastCoord_apply (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin (n - 1)) :
    dropLastCoord n x i = x ⟨i.val, by omega⟩ := by rfl

@[simp]
theorem joinLast_dropLastCoord (n : ℕ) [NeZero n] (x : EuclideanSpace ℝ (Fin n)) :
    joinLast n (dropLastCoord n x) (x (lastIdx n)) = x := by
  ext i
  by_cases hi : i.val < n - 1
  · rw [joinLast_of_lt n _ _ hi, dropLastCoord_apply]
  · have hlast : i = lastIdx n := by
      ext; have := i.isLt; have := NeZero.pos n; rw [val_lastIdx]; omega
    subst hlast; exact joinLast_lastIdx n _ _

@[simp]
theorem dropLastCoord_joinLast (n : ℕ)
    (y' : EuclideanSpace ℝ (Fin (n - 1))) (yₙ : ℝ) :
    dropLastCoord n (joinLast n y' yₙ) = y' := by
  ext i; rw [dropLastCoord_apply, joinLast_of_lt n y' yₙ i.isLt]

/-- Measurable equivalence $\mathbb{R}^{n-1} \times \mathbb{R} \simeq_m \mathbb{R}^n$ given by
`joinLast`. -/
noncomputable def joinLastMeasurableEquiv (n : ℕ) [NeZero n] :
    EuclideanSpace ℝ (Fin (n - 1)) × ℝ ≃ᵐ EuclideanSpace ℝ (Fin n) where
  toFun p := joinLast n p.1 p.2
  invFun x := (dropLastCoord n x, x (lastIdx n))
  left_inv p := by ext <;> simp
  right_inv x := joinLast_dropLastCoord n x
  measurable_toFun := by
    have hpi : Continuous (fun q : EuclideanSpace ℝ (Fin (n - 1)) × ℝ ↦
        fun i : Fin n ↦ if h : i.val < n - 1 then q.1 ⟨i.val, h⟩ else q.2) := by
      refine continuous_pi fun i ↦ ?_
      by_cases h : i.val < n - 1
      · simp only [h, ↓reduceDIte]
        exact (EuclideanSpace.proj (⟨i.val, h⟩ : Fin (n - 1))).continuous.comp continuous_fst
      · simp only [h, ↓reduceDIte]
        exact continuous_snd
    exact ((EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.comp hpi).measurable
  measurable_invFun := by
    have h1 : Continuous (dropLastCoord n) := by
      have hpi : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦
          fun i : Fin (n - 1) ↦ x ⟨i.val, by omega⟩) :=
        continuous_pi fun i ↦ (EuclideanSpace.proj (⟨i.val, by omega⟩ : Fin n)).continuous
      exact (EuclideanSpace.equiv (Fin (n - 1)) ℝ).symm.continuous.comp hpi
    exact (h1.prodMk (EuclideanSpace.proj (lastIdx n)).continuous).measurable

@[simp]
theorem joinLastMeasurableEquiv_apply (n : ℕ) [NeZero n]
    (p : EuclideanSpace ℝ (Fin (n - 1)) × ℝ) :
    joinLastMeasurableEquiv n p = joinLast n p.1 p.2 := by rfl

theorem measurePreserving_joinLastMeasurableEquiv (n : ℕ) [NeZero n] :
    MeasurePreserving (joinLastMeasurableEquiv n) volume volume := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  let e1 : EuclideanSpace ℝ (Fin m) × ℝ ≃ᵐ (Fin m → ℝ) × ℝ :=
    MeasurableEquiv.prodCongr (MeasurableEquiv.toLp 2 (Fin m → ℝ)).symm (MeasurableEquiv.refl ℝ)
  let e2 : (Fin m → ℝ) × ℝ ≃ᵐ ℝ × (Fin m → ℝ) := MeasurableEquiv.prodComm
  let e3 : ℝ × (Fin m → ℝ) ≃ᵐ (Fin (m + 1) → ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) (Fin.last m)).symm
  let e4 : (Fin (m + 1) → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin (m + 1)) :=
    MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)
  have hcomp : MeasurePreserving (e4 ∘ e3 ∘ e2 ∘ e1) volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (m + 1))).symm.comp
      ((MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ)
          (Fin.last m)).symm.comp
        (Measure.measurePreserving_swap.comp
          ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin m)).prod
            (MeasurePreserving.id volume))))
  have heq : (joinLastMeasurableEquiv (m + 1) :
      EuclideanSpace ℝ (Fin m) × ℝ → EuclideanSpace ℝ (Fin (m + 1))) = e4 ∘ e3 ∘ e2 ∘ e1 := by
    funext ⟨y', yₙ⟩
    ext i
    change joinLast (m + 1) y' yₙ i =
      Fin.insertNth (α := fun _ : Fin (m + 1) ↦ ℝ) (Fin.last m) yₙ (WithLp.ofLp y') i
    by_cases hi : i.val < m
    · rw [joinLast_of_lt (m + 1) y' yₙ (by omega : i.val < m + 1 - 1)]
      have hcast : i = (Fin.last m).succAbove ⟨i.val, hi⟩ := by
        ext; simp [Fin.succAbove_of_castSucc_lt, Fin.lt_def, hi]
      conv_rhs => rw [hcast]
      rw [Fin.insertNth_apply_succAbove]
    · have hlast : i = Fin.last m := by ext; simp only [Fin.val_last]; omega
      subst hlast
      rw [Fin.insertNth_apply_same]
      have hidx : Fin.last m = lastIdx (m + 1) := by ext; simp [val_lastIdx]
      rw [hidx, joinLast_lastIdx]
  rwa [heq]

private theorem norm_sub_joinLast_sq [NeZero n] (x : EuclideanSpace ℝ (Fin n))
    (y' : EuclideanSpace ℝ (Fin (n - 1))) (yₙ : ℝ) :
    ‖x - joinLast n y' yₙ‖ ^ 2 =
      ‖dropLastCoord n x - y'‖ ^ 2 + (x (lastIdx n) - yₙ) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (lastIdx n))]
  have hlast : ‖(x - joinLast n y' yₙ) (lastIdx n)‖ ^ 2 = (x (lastIdx n) - yₙ) ^ 2 := by
    simp [Real.norm_eq_abs, sq_abs]
  rw [hlast, add_comm]
  congr 1
  refine Finset.sum_bij (fun (i : Fin n) hi ↦
      ⟨i.val, by
        have hne : i ≠ lastIdx n := (Finset.mem_erase.mp hi).1
        have h1 := i.isLt
        have h2 : i.val ≠ n - 1 := fun h ↦ hne (by ext; rw [val_lastIdx]; exact h)
        omega⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun i₁ _ i₂ _ h ↦ by ext; exact congrArg (Fin.val : Fin (n - 1) → ℕ) h)
    (fun j _ ↦ ⟨⟨j.val, by have := NeZero.pos n; have := j.isLt; omega⟩,
      Finset.mem_erase.mpr ⟨fun heq ↦ by
        have h := congrArg Fin.val heq; rw [val_lastIdx] at h; dsimp only at h
        have := j.isLt; omega, Finset.mem_univ _⟩, rfl⟩)
    fun i hi ↦ ?_
  have hne : i ≠ lastIdx n := (Finset.mem_erase.mp hi).1
  have hlt : i.val < n - 1 := by
    have h1 := i.isLt
    have h2 : i.val ≠ n - 1 := fun h ↦ hne (by ext; rw [val_lastIdx]; exact h)
    omega
  simp [PiLp.sub_apply, joinLast_of_lt n y' yₙ hlt, dropLastCoord_apply]

private theorem vertReflect_joinLast [NeZero n]
    (y' : EuclideanSpace ℝ (Fin (n - 1))) (yₙ : ℝ) :
    vertReflect (joinLast n y' yₙ) = joinLast n y' (-yₙ) := by
  ext i
  by_cases hi : i.val < n - 1
  · have hne : i ≠ lastIdx n := fun h ↦ by
      have hv := congrArg Fin.val h; rw [val_lastIdx] at hv; omega
    simp [vertReflect_apply, hne, joinLast_of_lt n _ _ hi]
  · have hlast : i = lastIdx n := by
      ext; have := i.isLt; have := NeZero.pos n; rw [val_lastIdx]; omega
    subst hlast; simp

private theorem integral_norm_sq_add_rpow {k : ℕ} {r A : ℝ}
    (hr : (k : ℝ) < r) (hA : 0 < A) :
    ∫ z : EuclideanSpace ℝ (Fin k), (‖z‖ ^ 2 + A) ^ (-r / 2) =
      A ^ (-((r - (k : ℝ)) / 2)) * Real.pi ^ ((k : ℝ) / 2) *
        Real.Gamma ((r - (k : ℝ)) / 2) / Real.Gamma (r / 2) := by
  have hfin : (Module.finrank ℝ (EuclideanSpace ℝ (Fin k)) : ℝ) = (k : ℝ) := by simp
  have hsqA : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA
  have hbase : ∫ w : EuclideanSpace ℝ (Fin k), (1 + ‖w‖ ^ 2) ^ (-r / 2) =
      Real.pi ^ ((k : ℝ) / 2) * Real.Gamma ((r - (k : ℝ)) / 2) / Real.Gamma (r / 2) := by
    simpa [hfin] using
      (TauCeti.integral_rpow_neg_one_add_norm_sq (V := EuclideanSpace ℝ (Fin k)) (r := r)
        (by rwa [hfin]))
  have hscale :
      (∫ z : EuclideanSpace ℝ (Fin k), (‖z‖ ^ 2 + A) ^ (-r / 2)) =
      (Real.sqrt A) ^ (k : ℝ) *
        ∫ w : EuclideanSpace ℝ (Fin k), (‖Real.sqrt A • w‖ ^ 2 + A) ^ (-r / 2) := by
    have hch := Measure.integral_comp_smul_of_nonneg
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin k))))
      (fun z : EuclideanSpace ℝ (Fin k) ↦ (‖z‖ ^ 2 + A) ^ (-r / 2)) (Real.sqrt A) (hR := hsqA.le)
    rw [finrank_euclideanSpace_fin, smul_eq_mul, ← Real.rpow_natCast] at hch
    have hmul := congrArg (fun t ↦ (Real.sqrt A) ^ (k : ℝ) * t) hch
    rw [← mul_assoc, mul_inv_cancel₀ (Real.rpow_pos_of_pos hsqA (k : ℝ)).ne', one_mul] at hmul
    exact hmul.symm
  have hfactor :
      (∫ w : EuclideanSpace ℝ (Fin k), (‖Real.sqrt A • w‖ ^ 2 + A) ^ (-r / 2)) =
      A ^ (-r / 2) * ∫ w : EuclideanSpace ℝ (Fin k), (1 + ‖w‖ ^ 2) ^ (-r / 2) := by
    rw [← MeasureTheory.integral_const_mul]
    congr 1; ext w
    rw [norm_smul, Real.norm_of_nonneg hsqA.le, mul_pow, Real.sq_sqrt hA.le]
    have h1 : A * ‖w‖ ^ 2 + A = A * (1 + ‖w‖ ^ 2) := by ring
    rw [h1, Real.mul_rpow hA.le (by positivity)]
  have hcomb : (Real.sqrt A) ^ (k : ℝ) * A ^ (-r / 2) = A ^ (-((r - (k : ℝ)) / 2)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hA.le, ← Real.rpow_add hA]; congr 1; ring
  rw [hscale, hfactor, hbase]
  calc (Real.sqrt A) ^ (k : ℝ) *
        (A ^ (-r / 2) *
          (Real.pi ^ ((k : ℝ) / 2) * Real.Gamma ((r - (k : ℝ)) / 2) / Real.Gamma (r / 2)))
      = ((Real.sqrt A) ^ (k : ℝ) * A ^ (-r / 2)) *
        Real.pi ^ ((k : ℝ) / 2) * Real.Gamma ((r - (k : ℝ)) / 2) / Real.Gamma (r / 2) := by ring
    _ = _ := by rw [hcomb]

theorem lintegral_greenKernelK_horizontal [NeZero n] (hn : 3 ≤ n) {b : ℝ} (hb : 1 < b)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ upperHalfSpace n) {yₙ : ℝ} (hyₙ : 0 < yₙ) :
    ∫⁻ y' : EuclideanSpace ℝ (Fin (n - 1)), ENNReal.ofReal (greenKernelK b x (joinLast n y' yₙ)) =
      ENNReal.ofReal ((b - 1)⁻¹ * (max (x (lastIdx n)) yₙ) ^ (1 - b)) := by
  have hb0 : 0 < b := by linarith
  have hxₙ : 0 < x (lastIdx n) := mem_upperHalfSpace_iff.mp hx
  have hn' : (3 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  set r : ℝ := (n : ℝ) + b - 2
  have hr_gt : ((n - 1 : ℕ) : ℝ) < r := by rw [hcast]; linarith
  let A : ℝ → ℝ := fun τ ↦ (x (lastIdx n) - yₙ) ^ 2 * (1 - τ) + (x (lastIdx n) + yₙ) ^ 2 * τ
  have hA_pos : ∀ τ ∈ Ioo (0 : ℝ) 1, 0 < A τ := fun τ hτ ↦ by
    have hτ0 : 0 < τ := hτ.1
    have h1 : 0 ≤ (x (lastIdx n) - yₙ) ^ 2 * (1 - τ) :=
      mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hτ.2.le)
    have h2 : 0 < (x (lastIdx n) + yₙ) ^ 2 * τ := by positivity
    linarith
  have hK_lintegral : ∀ y' : EuclideanSpace ℝ (Fin (n - 1)), y' ≠ dropLastCoord n x →
      ENNReal.ofReal (greenKernelK b x (joinLast n y' yₙ)) =
        ENNReal.ofReal (greenConstD n b) *
          ∫⁻ τ in Ioo (0 : ℝ) 1,
            ENNReal.ofReal ((‖dropLastCoord n x - y'‖ ^ 2 + A τ) ^ (-r / 2) *
              (τ * (1 - τ)) ^ (b / 2 - 1)) := by
    intro y' hy'
    have hdist_pos : 0 < ‖dropLastCoord n x - y'‖ ^ 2 :=
      sq_pos_of_pos (norm_sub_pos_iff.mpr hy'.symm)
    rw [greenKernelK_def, ENNReal.ofReal_mul (greenConstD_pos hn hb0).le]
    congr 1
    have hcongr : ∀ τ ∈ Ioo (0 : ℝ) 1,
        (‖x - joinLast n y' yₙ‖ ^ 2 * (1 - τ) +
          ‖x - vertReflect (joinLast n y' yₙ)‖ ^ 2 * τ) ^ (-(((n : ℝ) + b - 2) / 2)) *
          (τ * (1 - τ)) ^ (b / 2 - 1) =
        (‖dropLastCoord n x - y'‖ ^ 2 + A τ) ^ (-r / 2) * (τ * (1 - τ)) ^ (b / 2 - 1) := by
      intro τ _
      rw [vertReflect_joinLast, norm_sub_joinLast_sq, norm_sub_joinLast_sq]
      have h1 :
          (‖dropLastCoord n x - y'‖ ^ 2 + (x (lastIdx n) - yₙ) ^ 2) * (1 - τ) +
            (‖dropLastCoord n x - y'‖ ^ 2 + (x (lastIdx n) - -yₙ) ^ 2) * τ =
          ‖dropLastCoord n x - y'‖ ^ 2 + A τ := by simp only [A]; ring
      have h2 : -(((n : ℝ) + b - 2) / 2) = -r / 2 := by simp only [r]; ring
      rw [h1, h2]
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr]
    have hint : IntegrableOn
        (fun τ : ℝ ↦ (‖dropLastCoord n x - y'‖ ^ 2 + A τ) ^ (-r / 2) *
          (τ * (1 - τ)) ^ (b / 2 - 1)) (Ioo 0 1) volume := by
      have hbeta : IntegrableOn (fun τ : ℝ ↦ τ ^ (b / 2 - 1) * (1 - τ) ^ (b / 2 - 1))
          (Ioo 0 1) volume :=
        TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨by linarith, by linarith⟩
      refine (hbeta.const_mul ((‖dropLastCoord n x - y'‖ ^ 2) ^ (-r / 2))).mono'
        (ContinuousOn.aestronglyMeasurable (fun τ hτ ↦ by
          have hcA : ContinuousAt A τ := by unfold A; fun_prop
          exact (((continuousAt_const.add hcA).rpow_const
              (Or.inl (add_pos hdist_pos (hA_pos τ hτ)).ne')).mul
            ((continuousAt_id.mul (continuousAt_const.sub continuousAt_id)).rpow_const
              (Or.inl (mul_pos hτ.1 (sub_pos.mpr hτ.2)).ne'))).continuousWithinAt)
          measurableSet_Ioo) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
      have hpos : 0 < ‖dropLastCoord n x - y'‖ ^ 2 + A τ := add_pos hdist_pos (hA_pos τ hτ)
      have hnn := mul_nonneg (Real.rpow_nonneg hpos.le (-r / 2))
        (Real.rpow_nonneg (mul_nonneg hτ.1.le (sub_nonneg.mpr hτ.2.le)) (b / 2 - 1))
      rw [Real.norm_of_nonneg hnn, Real.mul_rpow hτ.1.le (sub_nonneg.mpr hτ.2.le)]
      refine mul_le_mul_of_nonneg_right ?_
        (mul_nonneg (Real.rpow_nonneg hτ.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr hτ.2.le) _))
      have hexp : -r / 2 = -(r / 2) := by ring
      rw [hexp, Real.rpow_neg hpos.le, Real.rpow_neg hdist_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hdist_pos _)
        (Real.rpow_le_rpow hdist_pos.le (le_add_of_nonneg_right (hA_pos τ hτ).le) (by linarith))
    refine ofReal_integral_eq_lintegral_ofReal hint ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
    exact mul_nonneg (Real.rpow_nonneg (add_pos hdist_pos (hA_pos τ hτ)).le _)
      (Real.rpow_nonneg (mul_nonneg hτ.1.le (sub_nonneg.mpr hτ.2.le)) _)
  have hae_ne : ∀ᵐ y' : EuclideanSpace ℝ (Fin (n - 1)) ∂volume, y' ≠ dropLastCoord n x := by
    have : Nonempty (Fin (n - 1)) := ⟨⟨0, by omega⟩⟩
    rw [ae_iff]
    simp
  rw [lintegral_congr_ae (hae_ne.mono hK_lintegral),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hmeas : AEMeasurable
      (Function.uncurry fun (y' : EuclideanSpace ℝ (Fin (n - 1))) (τ : ℝ) ↦
        ENNReal.ofReal ((‖dropLastCoord n x - y'‖ ^ 2 + A τ) ^ (-r / 2) *
          (τ * (1 - τ)) ^ (b / 2 - 1)))
      (volume.prod (volume.restrict (Ioo (0 : ℝ) 1))) := by
    refine (ENNReal.measurable_ofReal.comp ?_).aemeasurable
    have h1 : Continuous fun p : EuclideanSpace ℝ (Fin (n - 1)) × ℝ ↦
        ‖dropLastCoord n x - p.1‖ ^ 2 + A p.2 := by unfold A; fun_prop
    have h2 : Measurable fun p : EuclideanSpace ℝ (Fin (n - 1)) × ℝ ↦ p.2 * (1 - p.2) := by
      fun_prop
    exact (h1.measurable.pow_const (-r / 2)).mul (h2.pow_const (b / 2 - 1))
  rw [lintegral_lintegral_swap hmeas]
  have hΓ_pos1 : 0 < Real.Gamma (((n : ℝ) + b - 2) / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hΓ_pos2 : 0 < Real.Gamma (b / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hΓ_pos3 : 0 < Real.Gamma ((b - 1) / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hΓ_pos4 : 0 < Real.Gamma (b - 1) := Real.Gamma_pos_of_pos (by linarith)
  have hC_pos : 0 < Real.pi ^ (((n : ℝ) - 1) / 2) * Real.Gamma ((b - 1) / 2) /
      Real.Gamma (((n : ℝ) + b - 2) / 2) := by positivity
  have hinner : ∀ τ ∈ Ioo (0 : ℝ) 1,
      (∫⁻ y' : EuclideanSpace ℝ (Fin (n - 1)),
        ENNReal.ofReal ((‖dropLastCoord n x - y'‖ ^ 2 + A τ) ^ (-r / 2) *
          (τ * (1 - τ)) ^ (b / 2 - 1))) =
      ENNReal.ofReal (Real.pi ^ (((n : ℝ) - 1) / 2) *
        Real.Gamma ((b - 1) / 2) / Real.Gamma (((n : ℝ) + b - 2) / 2)) *
      ENNReal.ofReal ((A τ) ^ (-((b - 1) / 2)) * (τ * (1 - τ)) ^ (b / 2 - 1)) := by
    intro τ hτ
    have hAτ : 0 < A τ := hA_pos τ hτ
    have hpull :
        (∫⁻ y' : EuclideanSpace ℝ (Fin (n - 1)),
          ENNReal.ofReal ((‖dropLastCoord n x - y'‖ ^ 2 + A τ) ^ (-r / 2) *
            (τ * (1 - τ)) ^ (b / 2 - 1))) =
        (∫⁻ z : EuclideanSpace ℝ (Fin (n - 1)), ENNReal.ofReal ((‖z‖ ^ 2 + A τ) ^ (-r / 2))) *
        ENNReal.ofReal ((τ * (1 - τ)) ^ (b / 2 - 1)) := by
      have htrans := lintegral_sub_left_eq_self (μ := volume)
        (fun z : EuclideanSpace ℝ (Fin (n - 1)) ↦
          ENNReal.ofReal ((‖z‖ ^ 2 + A τ) ^ (-r / 2) * (τ * (1 - τ)) ^ (b / 2 - 1)))
        (dropLastCoord n x)
      rw [htrans]
      rw [lintegral_congr fun z ↦ ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _)]
      exact lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
    rw [hpull]
    have hint_z : Integrable (fun z : EuclideanSpace ℝ (Fin (n - 1)) ↦
        (‖z‖ ^ 2 + A τ) ^ (-r / 2)) volume := by
      have hfin : (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n - 1))) : ℝ) < r := by
        rw [finrank_euclideanSpace_fin]; exact hr_gt
      refine (TauCeti.integrable_rpow_neg_sq_add_norm_sq
        (volume : Measure (EuclideanSpace ℝ (Fin (n - 1)))) (c := Real.sqrt (A τ)) (r := r)
        (Real.sqrt_pos.mpr hAτ).ne' hfin).congr (Eventually.of_forall fun z ↦ ?_)
      dsimp only; rw [Real.sq_sqrt hAτ.le, add_comm]
    rw [← ofReal_integral_eq_lintegral_ofReal hint_z
        (Eventually.of_forall fun z ↦ Real.rpow_nonneg (by positivity) _),
      integral_norm_sq_add_rpow hr_gt hAτ, hcast]
    have hr_sub : r - ((n : ℝ) - 1) = b - 1 := by simp only [r]; ring
    have hr_eq : r = (n : ℝ) + b - 2 := rfl
    rw [hr_sub, hr_eq]
    have hnn1 : 0 ≤ (A τ) ^ (-((b - 1) / 2)) * Real.pi ^ (((n : ℝ) - 1) / 2) *
        Real.Gamma ((b - 1) / 2) / Real.Gamma (((n : ℝ) + b - 2) / 2) := by positivity
    rw [← ENNReal.ofReal_mul hnn1, ← ENNReal.ofReal_mul hC_pos.le]
    congr 1; ring
  rw [setLIntegral_congr_fun measurableSet_Ioo hinner,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  set M := max (x (lastIdx n)) yₙ
  set m := min (x (lastIdx n)) yₙ
  have hM : 0 < M := lt_max_of_lt_left hxₙ
  have hm0 : 0 ≤ m := le_min hxₙ.le hyₙ.le
  have hmM : m ≤ M := min_le_max
  have hA_Mm : ∀ τ, A τ = (M - m) ^ 2 * (1 - τ) + (M + m) ^ 2 * τ := fun τ ↦ by
    simp only [A, M, m]
    rcases le_total (x (lastIdx n)) yₙ with hle | hle
    · rw [max_eq_right hle, min_eq_left hle]; ring
    · rw [max_eq_left hle, min_eq_right hle]
  have hτ_int : IntegrableOn
      (fun τ : ℝ ↦ (A τ) ^ (-((b - 1) / 2)) * (τ * (1 - τ)) ^ (b / 2 - 1)) (Ioo 0 1) volume := by
    have hbeta : IntegrableOn (fun τ : ℝ ↦ τ ^ ((1 : ℝ) / 2 - 1) * (1 - τ) ^ (b / 2 - 1))
        (Ioo 0 1) volume :=
      TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨by norm_num, by linarith⟩
    refine (hbeta.const_mul (((x (lastIdx n) + yₙ) ^ 2) ^ (-((b - 1) / 2)))).mono'
      (ContinuousOn.aestronglyMeasurable (fun τ hτ ↦ by
        have hcA : ContinuousAt A τ := by unfold A; fun_prop
        exact ((hcA.rpow_const (Or.inl (hA_pos τ hτ).ne')).mul
          ((continuousAt_id.mul (continuousAt_const.sub continuousAt_id)).rpow_const
            (Or.inl (mul_pos hτ.1 (sub_pos.mpr hτ.2)).ne'))).continuousWithinAt)
        measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
    have hτ0 : 0 < τ := hτ.1
    have hτ1 : 0 ≤ 1 - τ := sub_nonneg.mpr hτ.2.le
    have hA_low : 0 < (x (lastIdx n) + yₙ) ^ 2 * τ := by positivity
    have hA_ge : (x (lastIdx n) + yₙ) ^ 2 * τ ≤ A τ := by
      simp only [A]; linarith [mul_nonneg (sq_nonneg (x (lastIdx n) - yₙ)) hτ1]
    have hpow_le : (A τ) ^ (-((b - 1) / 2)) ≤
        ((x (lastIdx n) + yₙ) ^ 2 * τ) ^ (-((b - 1) / 2)) := by
      rw [Real.rpow_neg (hA_pos τ hτ).le, Real.rpow_neg hA_low.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hA_low _)
        (Real.rpow_le_rpow hA_low.le hA_ge (by linarith))
    have hnn := mul_nonneg (Real.rpow_nonneg (hA_pos τ hτ).le (-((b - 1) / 2)))
      (Real.rpow_nonneg (mul_nonneg hτ0.le hτ1) (b / 2 - 1))
    rw [Real.norm_of_nonneg hnn]
    calc (A τ) ^ (-((b - 1) / 2)) * (τ * (1 - τ)) ^ (b / 2 - 1)
        ≤ ((x (lastIdx n) + yₙ) ^ 2 * τ) ^ (-((b - 1) / 2)) *
          (τ * (1 - τ)) ^ (b / 2 - 1) :=
      mul_le_mul_of_nonneg_right hpow_le (Real.rpow_nonneg (mul_nonneg hτ0.le hτ1) _)
      _ = ((x (lastIdx n) + yₙ) ^ 2) ^ (-((b - 1) / 2)) *
          (τ ^ ((1 : ℝ) / 2 - 1) * (1 - τ) ^ (b / 2 - 1)) := by
        rw [Real.mul_rpow (sq_nonneg _) hτ0.le, Real.mul_rpow hτ0.le hτ1]
        have hpowτ : τ ^ (-((b - 1) / 2)) * τ ^ (b / 2 - 1) = τ ^ ((1 : ℝ) / 2 - 1) := by
          rw [← Real.rpow_add hτ0]; congr 1; ring
        linear_combination ((x (lastIdx n) + yₙ) ^ 2) ^ (-((b - 1) / 2)) *
          (1 - τ) ^ (b / 2 - 1) * hpowτ
  have hτ_nn : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun τ : ℝ ↦ (A τ) ^ (-((b - 1) / 2)) * (τ * (1 - τ)) ^ (b / 2 - 1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
    exact mul_nonneg (Real.rpow_nonneg (hA_pos τ hτ).le _)
      (Real.rpow_nonneg (mul_nonneg hτ.1.le (sub_nonneg.mpr hτ.2.le)) _)
  rw [← ofReal_integral_eq_lintegral_ofReal hτ_int hτ_nn]
  have hpois := integral_poisson_rpow_unitInterval (d := b + 1) (M := M) (m := m)
    (by linarith) hM hm0 hmM
  have heval :
      (∫ τ in Ioo (0 : ℝ) 1, (A τ) ^ (-((b - 1) / 2)) * (τ * (1 - τ)) ^ (b / 2 - 1)) =
      M ^ (1 - b) * ProbabilityTheory.beta (b / 2) (b / 2) := by
    have h1 : b + 1 - 2 = b - 1 := by ring
    have h2 : (b + 1 - 1) / 2 = b / 2 := by ring
    have h3 : -(b - 1) = 1 - b := by ring
    rw [h1, h2, h3] at hpois
    simpa [hA_Mm] using hpois
  rw [heval, ← ENNReal.ofReal_mul hC_pos.le, ← ENNReal.ofReal_mul (greenConstD_pos hn hb0).le]
  congr 1
  rw [greenConstD_def, ProbabilityTheory.beta]
  have hdup := Real.Gamma_mul_Gamma_add_half ((b - 1) / 2)
  have hdup' : Real.Gamma ((b - 1) / 2) * Real.Gamma (b / 2) =
      Real.Gamma (b - 1) * (2 : ℝ) ^ (2 - b) * Real.sqrt Real.pi := by
    have h1 : (b - 1) / 2 + 1 / 2 = b / 2 := by ring
    have h2 : 2 * ((b - 1) / 2) = b - 1 := by ring
    have h3 : 1 - (b - 1) = 2 - b := by ring
    rwa [h1, h2, h3] at hdup
  have hΓb : Real.Gamma (b / 2 + b / 2) = (b - 1) * Real.Gamma (b - 1) := by
    have h1 : b / 2 + b / 2 = (b - 1) + 1 := by ring
    rw [h1, Real.Gamma_add_one (by linarith : b - 1 ≠ 0)]
  have hpi : Real.pi ^ (-((n : ℝ) / 2)) * Real.pi ^ (((n : ℝ) - 1) / 2) *
      Real.sqrt Real.pi = 1 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add Real.pi_pos, ← Real.rpow_add Real.pi_pos]
    have hexp : -((n : ℝ) / 2) + ((n : ℝ) - 1) / 2 + 1 / 2 = 0 := by ring
    rw [hexp, Real.rpow_zero]
  have htwo : (2 : ℝ) ^ (b - 2) * (2 : ℝ) ^ (2 - b) = 1 := by
    rw [← Real.rpow_add two_pos]
    have hexp : b - 2 + (2 - b) = 0 := by ring
    rw [hexp, Real.rpow_zero]
  have hb1 : b - 1 ≠ 0 := by linarith
  rw [hΓb]
  field_simp [hΓ_pos1.ne', hΓ_pos2.ne', hΓ_pos4.ne', hb1]
  calc (2 : ℝ) ^ (b - 2) * Real.pi ^ (-((n : ℝ) / 2)) * Real.Gamma (b / 2) *
        Real.pi ^ (((n : ℝ) - 1) / 2) * Real.Gamma ((b - 1) / 2)
      = (2 : ℝ) ^ (b - 2) * Real.pi ^ (-((n : ℝ) / 2)) * Real.pi ^ (((n : ℝ) - 1) / 2) *
        (Real.Gamma ((b - 1) / 2) * Real.Gamma (b / 2)) := by ring
    _ = (2 : ℝ) ^ (b - 2) * Real.pi ^ (-((n : ℝ) / 2)) * Real.pi ^ (((n : ℝ) - 1) / 2) *
        (Real.Gamma (b - 1) * (2 : ℝ) ^ (2 - b) * Real.sqrt Real.pi) := by rw [hdup']
    _ = ((2 : ℝ) ^ (b - 2) * (2 : ℝ) ^ (2 - b)) *
        (Real.pi ^ (-((n : ℝ) / 2)) * Real.pi ^ (((n : ℝ) - 1) / 2) * Real.sqrt Real.pi) *
        Real.Gamma (b - 1) := by ring
    _ = Real.Gamma (b - 1) := by rw [htwo, hpi, one_mul, one_mul]

/-- Horizontal integral of the anisotropic Neumann Green's function $K_b(x,y)$ over
$\mathbb{R}^{n-1}$: for $n \ge 3$, $b > 1$, $x \in \mathbb{R}^n_+$, and $y_n > 0$,
$$\int_{\mathbb{R}^{n-1}} K_b(x, (y', y_n))\,dy' = \frac{1}{b-1} (\max(x_n, y_n))^{1-b}.$$ -/
theorem integral_greenKernelK_horizontal [NeZero n] (hn : 3 ≤ n) {b : ℝ} (hb : 1 < b)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ upperHalfSpace n) {yₙ : ℝ} (hyₙ : 0 < yₙ) :
    ∫ y' : EuclideanSpace ℝ (Fin (n - 1)), greenKernelK b x (joinLast n y' yₙ) =
      (b - 1)⁻¹ * (max (x (lastIdx n)) yₙ) ^ (1 - b) := by
  have hb0 : 0 < b := by linarith
  have hnn : ∀ y' : EuclideanSpace ℝ (Fin (n - 1)), 0 ≤ greenKernelK b x (joinLast n y' yₙ) :=
    fun y' ↦ greenKernelK_nonneg hn hb0 x (joinLast n y' yₙ)
  have hmeas : AEStronglyMeasurable
      (fun y' : EuclideanSpace ℝ (Fin (n - 1)) ↦ greenKernelK b x (joinLast n y' yₙ)) volume := by
    have hjoin_meas : Measurable (fun y' : EuclideanSpace ℝ (Fin (n - 1)) ↦ joinLast n y' yₙ) :=
      (joinLastMeasurableEquiv n).measurable.comp (measurable_id.prodMk measurable_const)
    have hvert_meas : Measurable
        (fun y' : EuclideanSpace ℝ (Fin (n - 1)) ↦ vertReflect (joinLast n y' yₙ)) := by
      have h : Measurable (fun y' : EuclideanSpace ℝ (Fin (n - 1)) ↦ joinLast n y' (-yₙ)) :=
        (joinLastMeasurableEquiv n).measurable.comp (measurable_id.prodMk measurable_const)
      simpa [vertReflect_joinLast] using h
    have hF : Measurable (fun p : EuclideanSpace ℝ (Fin (n - 1)) × ℝ ↦
        (‖x - joinLast n p.1 yₙ‖ ^ 2 * (1 - p.2) +
          ‖x - vertReflect (joinLast n p.1 yₙ)‖ ^ 2 * p.2) ^ (-(((n : ℝ) + b - 2) / 2)) *
          (p.2 * (1 - p.2)) ^ (b / 2 - 1)) := by
      have h1 : Measurable fun p : EuclideanSpace ℝ (Fin (n - 1)) × ℝ ↦
          ‖x - joinLast n p.1 yₙ‖ ^ 2 * (1 - p.2) +
            ‖x - vertReflect (joinLast n p.1 yₙ)‖ ^ 2 * p.2 :=
        ((((measurable_const.sub (hjoin_meas.comp measurable_fst)).norm.pow_const 2).mul
            (measurable_const.sub measurable_snd)).add
          (((measurable_const.sub (hvert_meas.comp measurable_fst)).norm.pow_const 2).mul
            measurable_snd))
      exact (h1.pow_const _).mul
        ((measurable_snd.mul (measurable_const.sub measurable_snd)).pow_const _)
    have hint_sm : StronglyMeasurable fun y' : EuclideanSpace ℝ (Fin (n - 1)) ↦
        greenConstD n b * ∫ τ in Ioo (0 : ℝ) 1,
          (‖x - joinLast n y' yₙ‖ ^ 2 * (1 - τ) +
            ‖x - vertReflect (joinLast n y' yₙ)‖ ^ 2 * τ) ^ (-(((n : ℝ) + b - 2) / 2)) *
            (τ * (1 - τ)) ^ (b / 2 - 1) :=
      (hF.stronglyMeasurable.integral_prod_right'
        (ν := volume.restrict (Ioo (0 : ℝ) 1))).const_mul _
    simpa only [greenKernelK_def] using hint_sm.aestronglyMeasurable
  have hval_nn : 0 ≤ (b - 1)⁻¹ * (max (x (lastIdx n)) yₙ) ^ (1 - b) := by
    have hM : 0 < max (x (lastIdx n)) yₙ := lt_max_of_lt_right hyₙ
    have : 0 < b - 1 := sub_pos.mpr hb
    positivity
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hnn) hmeas,
    lintegral_greenKernelK_horizontal hn hb hx hyₙ, ENNReal.toReal_ofReal hval_nn]

end Papers.arxiv_2107_03902
