module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luciano Abadias, Edgardo Alvarez, Stiven
   Díaz, "Subordination principle, Wright functions and large-time behaviour for the discrete in
   time fractional diffusion equation", arXiv:2102.10105v2, https://arxiv.org/abs/2102.10105.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Papers.arxiv_2102_10105.DiscreteFractionalCalculus
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Discrete Scaled Wright Function and Finite Algebraic Identities

This module formalizes Definition 4.2 and Proposition 4.3(i), (ii),
(v), (vi), (vii), (viii) of Abadias, Alvarez, and Díaz (`arXiv:2102.10105v2`,
`main.tex`, lines 682–858), proved under standard Lean axioms.

## Main Declarations

* `Papers.«arxiv-2102.10105».discreteScaledWrightIntegrand` and
  `Papers.«arxiv-2102.10105».discreteScaledWright`: Cauchy circle-integral definition of
  `φ^h_{α,β}(n, j)` (Definition 4.2 / Eq. (4.2)).
* `Papers.«arxiv-2102.10105».discreteScaledWright_eq_sum`, `discreteScaledWright_add`,
  `discreteScaledWright_sub_succ`, `discreteScaledWright_zero_succ`, `discreteScaledWright_nonneg`,
  `discreteScaledWright_pos_of_lt_one`, `hasSum_discreteScaledWright_zero_left`,
  `tsum_discreteScaledWright_zero_left`: Proposition 4.3(i), (ii), (v), (vi), (vii), and (viii).
-/

public section

namespace Papers.arxiv_2102_10105

open Filter Topology MeasureTheory Set Metric
open scoped Real NNReal ENNReal

/-! ### Definition 4.2 and Proposition 4.3(i): Discrete Scaled Wright Function -/

/-- Complex Cauchy integrand `(1 - h ((1 - z) / h)^α)^j / ((1 - z) / h)^β` for the discrete scaled
Wright function (`main.tex:685`, Eq. (4.2)). -/
noncomputable def discreteScaledWrightIntegrand (h α β : ℝ) (j : ℕ) (z : ℂ) : ℂ :=
  (1 - (h : ℂ) * ((1 - z) / (h : ℂ)) ^ (α : ℂ)) ^ j / ((1 - z) / (h : ℂ)) ^ (β : ℂ)

/-- Unapplied definitional equality for `discreteScaledWrightIntegrand`. -/
theorem discreteScaledWrightIntegrand_def (h α β : ℝ) (j : ℕ) :
    discreteScaledWrightIntegrand h α β j = fun z =>
      (1 - (h : ℂ) * ((1 - z) / (h : ℂ)) ^ (α : ℂ)) ^ j /
        ((1 - z) / (h : ℂ)) ^ (β : ℂ) := by rfl

/-- Evaluation formula for `discreteScaledWrightIntegrand`. -/
@[simp] theorem discreteScaledWrightIntegrand_apply (h α β : ℝ) (j : ℕ) (z : ℂ) :
    discreteScaledWrightIntegrand h α β j z =
      (1 - (h : ℂ) * ((1 - z) / (h : ℂ)) ^ (α : ℂ)) ^ j /
        ((1 - z) / (h : ℂ)) ^ (β : ℂ) := by rfl

/-- Discrete scaled Wright function `φ^h_{α,β}(n, j)` defined by the counterclockwise Cauchy circle
integral on `|z| = 1 / 2 ∈ (0, 1)` (Definition 4.2 / Eq. (4.2)). -/
noncomputable def discreteScaledWright (h α β : ℝ) (n j : ℕ) : ℝ :=
  ((2 * Real.pi * Complex.I)⁻¹ *
    ∮ z in C(0, 1 / 2), z⁻¹ ^ (n + 1) * discreteScaledWrightIntegrand h α β j z).re

/-- Unapplied definitional equality for `discreteScaledWright`. -/
theorem discreteScaledWright_def (h α β : ℝ) :
    discreteScaledWright h α β = fun n j => ((2 * Real.pi * Complex.I)⁻¹ *
      ∮ z in C(0, 1 / 2), z⁻¹ ^ (n + 1) * discreteScaledWrightIntegrand h α β j z).re := by rfl

/-- Evaluation formula for `discreteScaledWright`. -/
@[simp] theorem discreteScaledWright_apply (h α β : ℝ) (n j : ℕ) :
    discreteScaledWright h α β n j = ((2 * Real.pi * Complex.I)⁻¹ *
      ∮ z in C(0, 1 / 2), z⁻¹ ^ (n + 1) * discreteScaledWrightIntegrand h α β j z).re := by rfl

private lemma div_ofReal_cpow_of_ne_zero {u : ℂ} (hu : u ≠ 0) {h : ℝ} (hh : 0 < h) (s : ℂ) :
    (u / (h : ℂ)) ^ s = u ^ s / (h : ℂ) ^ s := by
  have hh_ne : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  have hne : ((h⁻¹ : ℝ) : ℂ) * u ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (inv_pos.mpr hh).ne') hu
  rw [show u / (h : ℂ) = ((h⁻¹ : ℝ) : ℂ) * u by push_cast; ring, Complex.cpow_def_of_ne_zero hne,
    Complex.log_ofReal_mul (inv_pos.mpr hh) hu, Real.log_inv, Complex.ofReal_neg, add_mul,
    neg_mul, Complex.exp_add, Complex.exp_neg, ← Complex.cpow_def_of_ne_zero hu,
    Complex.cpow_def_of_ne_zero hh_ne, Complex.ofReal_log hh.le, mul_comm, div_eq_mul_inv]

private lemma one_sub_mem_slitPlane_of_norm_lt_one {z : ℂ} (hz : ‖z‖ < 1) :
    1 - z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]; left
  have hre := Complex.re_le_norm z; rw [Complex.sub_re, Complex.one_re]; linarith

private lemma discreteScaledWrightIntegrand_eq_sum_of_norm_lt_one {h : ℝ} (hh : 0 < h)
    (α β : ℝ) (j : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    discreteScaledWrightIntegrand h α β j z =
      ((h ^ β : ℝ) : ℂ) * ∑ i ∈ Finset.range (j + 1),
        (((j.choose i : ℝ) * (-1 : ℝ) ^ i * h ^ ((i : ℝ) - α * (i : ℝ)) : ℝ) : ℂ) *
          (1 / (1 - z) ^ (((β - α * (i : ℝ)) : ℝ) : ℂ)) := by
  have hu : 1 - z ≠ 0 := Complex.slitPlane_ne_zero (one_sub_mem_slitPlane_of_norm_lt_one hz)
  rw [discreteScaledWrightIntegrand_apply, div_ofReal_cpow_of_ne_zero hu hh (α : ℂ),
    div_ofReal_cpow_of_ne_zero hu hh (β : ℂ), ← Complex.ofReal_cpow hh.le α,
    ← Complex.ofReal_cpow hh.le β]
  have hhα : (h : ℂ) * ((1 - z) ^ (α : ℂ) / ((h ^ α : ℝ) : ℂ)) =
      ((h ^ (1 - α) : ℝ) : ℂ) * (1 - z) ^ (α : ℂ) := by
    rw [← show h * (h ^ α)⁻¹ = h ^ (1 - α) by rw [Real.rpow_sub hh, Real.rpow_one, div_eq_mul_inv]]
    push_cast; ring
  have hhβ_ne : ((h ^ β : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hh β).ne'
  rw [hhα, sub_eq_neg_add, add_pow,
    show ∀ w : ℂ, w / ((1 - z) ^ (β : ℂ) / ((h ^ β : ℝ) : ℂ)) =
      ((h ^ β : ℝ) : ℂ) * (w / (1 - z) ^ (β : ℂ)) from fun _ => by field_simp, Finset.sum_div]
  congr 1; refine Finset.sum_congr rfl fun i _ => ?_
  have hrp : (h ^ (1 - α)) ^ i = h ^ ((i : ℝ) - α * (i : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hh.le]; congr 1; ring
  have hpow : (-(((h ^ (1 - α) : ℝ) : ℂ) * (1 - z) ^ (α : ℂ))) ^ i =
      (-1 : ℂ) ^ i * ((h ^ ((i : ℝ) - α * (i : ℝ)) : ℝ) : ℂ) * (1 - z) ^ ((α : ℂ) * (i : ℂ)) := by
    rw [neg_eq_neg_one_mul, mul_pow, mul_pow, ← Complex.ofReal_pow, hrp, ← Complex.cpow_mul_nat]
    ring
  have hcpow_div : (1 - z) ^ ((α : ℂ) * (i : ℂ)) / (1 - z) ^ (β : ℂ) =
      1 / (1 - z) ^ (((β - α * (i : ℝ)) : ℝ) : ℂ) := by
    rw [← Complex.cpow_sub _ _ hu, show (α : ℂ) * (i : ℂ) - (β : ℂ) =
      -(((β - α * (i : ℝ)) : ℝ) : ℂ) by push_cast; ring, Complex.cpow_neg, one_div]
  rw [one_pow, mul_one, hpow, ← hcpow_div]; push_cast; ring

/-- Cauchy contour coefficient representation of complex Cesàro numbers (Eq. (3.1)) on any
circle `C(0, r)` with `r ∈ (0, 1)`. -/
theorem circleIntegral_inv_pow_one_div_one_sub_cpow (γ : ℂ) (n : ℕ) {r : ℝ}
    (hr : r ∈ Ioo (0 : ℝ) 1) :
    (2 * Real.pi * Complex.I)⁻¹ * (∮ z in C(0, r), z⁻¹ ^ (n + 1) * (1 / (1 - z) ^ γ)) =
      cesaroNumber γ n := by
  let R : ℝ≥0 := ⟨r, hr.1.le⟩
  have hp := Complex.one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero γ
  have hsub : closedBall (0 : ℂ) (R : ℝ) ⊆ Metric.eball (0 : ℂ) 1 := fun z hz => by
    rw [mem_closedBall, dist_zero_right] at hz
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ENNReal.ofReal_lt_one]
    exact hz.trans_lt hr.2
  have hcauchy := ((hp.analyticOnNhd.mono hsub).differentiableOn).hasFPowerSeriesOnBall hr.1
  have happ := congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ => p n (fun _ => 1))
    (hcauchy.hasFPowerSeriesAt.eq_formalMultilinearSeries hp.hasFPowerSeriesAt)
  rw [cauchyPowerSeries_apply, FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul,
    smul_eq_mul, mul_one, ← Ring.multichoose_eq, ← cesaroNumber_def] at happ
  rw [← happ]; simp only [sub_zero, one_div, smul_eq_mul, pow_succ, ← mul_assoc]; rfl

private lemma circleIntegral_discreteScaledWrightIntegrand_eq_sum {h : ℝ} (hh : 0 < h)
    (α β : ℝ) (n j : ℕ) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    (2 * Real.pi * Complex.I)⁻¹ *
      (∮ z in C(0, r), z⁻¹ ^ (n + 1) * discreteScaledWrightIntegrand h α β j z) =
    ((h ^ β * ∑ i ∈ Finset.range (j + 1),
      (j.choose i : ℝ) * (-1 : ℝ) ^ i * h ^ ((i : ℝ) - α * (i : ℝ)) *
        cesaroNumberReal (β - α * (i : ℝ)) n : ℝ) : ℂ) := by
  let c : ℕ → ℂ := fun i =>
    ((h ^ β * ((j.choose i : ℝ) * (-1 : ℝ) ^ i * h ^ ((i : ℝ) - α * (i : ℝ))) : ℝ) : ℂ)
  let γ : ℕ → ℂ := fun i => (((β - α * (i : ℝ)) : ℝ) : ℂ)
  have hz0 : ∀ z ∈ sphere (0 : ℂ) r, z ≠ 0 := fun z hz h0 =>
    hr.1.ne (by rw [← mem_sphere_zero_iff_norm.mp hz, h0, norm_zero])
  have hsub : sphere (0 : ℂ) r ⊆ Metric.eball (0 : ℂ) 1 := fun z hz => by
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, mem_sphere_zero_iff_norm.mp hz,
      ENNReal.ofReal_lt_one]; exact hr.2
  have hcongr : (∮ z in C(0, r), z⁻¹ ^ (n + 1) * discreteScaledWrightIntegrand h α β j z) =
      ∮ z in C(0, r), ∑ i ∈ Finset.range (j + 1), c i * (z⁻¹ ^ (n + 1) * (1 / (1 - z) ^ γ i)) := by
    refine circleIntegral.integral_congr hr.1.le fun z hz => ?_
    rw [discreteScaledWrightIntegrand_eq_sum_of_norm_lt_one hh α β j
      ((mem_sphere_zero_iff_norm.mp hz).trans_lt hr.2), ← mul_assoc, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by dsimp [c, γ]; push_cast; ring
  have hint : ∀ i ∈ Finset.range (j + 1), CircleIntegrable
      (fun z : ℂ => c i * (z⁻¹ ^ (n + 1) * (1 / (1 - z) ^ γ i))) 0 r := fun i _ =>
    (continuousOn_const.mul (((continuousOn_id.inv₀ hz0).pow (n + 1)).mul
      (((Complex.one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero (γ i)).analyticOnNhd.mono
        hsub).continuousOn))).circleIntegrable hr.1.le
  rw [hcongr, circleIntegral.integral_fun_sum hint, Finset.mul_sum, Complex.ofReal_mul,
    Complex.ofReal_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [circleIntegral.integral_const_mul, mul_left_comm (2 * Real.pi * Complex.I)⁻¹,
    circleIntegral_inv_pow_one_div_one_sub_cpow (γ i) n hr]
  dsimp [c, γ]; rw [← ofReal_cesaroNumber]; push_cast; ring

/-- **Proposition 4.3(i)** (`\label{Prop-Levy}`, `main.tex:702, 748–750`): explicit binomial-Cesàro
expansion of `discreteScaledWright h α β n j` for all `0 < h`, `α β : ℝ`, and `n j : ℕ`. -/
theorem discreteScaledWright_eq_sum {h : ℝ} (hh : 0 < h) (α β : ℝ) (n j : ℕ) :
    discreteScaledWright h α β n j = h ^ β * ∑ i ∈ Finset.range (j + 1),
      (j.choose i : ℝ) * (-1 : ℝ) ^ i * h ^ ((i : ℝ) - α * (i : ℝ)) *
        cesaroNumberReal (β - α * (i : ℝ)) n := by
  rw [discreteScaledWright_apply, circleIntegral_discreteScaledWrightIntegrand_eq_sum hh α β n j
    ⟨by norm_num, by norm_num⟩, Complex.ofReal_re]

/-- Radius invariance and real-valuedness of the Cauchy contour integral defining
`discreteScaledWright` (`Definition 4.2`, `main.tex:685–688`) for every `r ∈ (0, 1)`. -/
theorem circleIntegral_discreteScaledWrightIntegrand {h : ℝ} (hh : 0 < h) (α β : ℝ) (n j : ℕ)
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    (2 * Real.pi * Complex.I)⁻¹ *
      (∮ z in C(0, r), z⁻¹ ^ (n + 1) * discreteScaledWrightIntegrand h α β j z) =
    (discreteScaledWright h α β n j : ℂ) := by
  rw [circleIntegral_discreteScaledWrightIntegrand_eq_sum hh α β n j hr,
    discreteScaledWright_eq_sum hh α β n j]

/-! ### Proposition 4.3(ii), (v), (vi), (vii), (viii): Algebraic, Positivity & Sum Identities -/

/-- Evaluation of `discreteScaledWright` at `j = 0`: `φ^h_{α,β}(n, 0) = h^β k^β(n)`. -/
theorem discreteScaledWright_zero_right {h : ℝ} (hh : 0 < h) (α β : ℝ) (n : ℕ) :
    discreteScaledWright h α β n 0 = h ^ β * cesaroNumberReal β n := by
  rw [discreteScaledWright_eq_sum hh α β n 0, Finset.sum_range_one]; simp

/-- At `β = 0` and `j = 0`, `discreteScaledWright` is the Kronecker delta (`main.tex:827`). -/
theorem discreteScaledWright_zero_zero_right {h : ℝ} (hh : 0 < h) (α : ℝ) (n : ℕ) :
    discreteScaledWright h α 0 n 0 = if n = 0 then 1 else 0 := by
  rw [discreteScaledWright_zero_right hh α 0 n, Real.rpow_zero, one_mul, cesaroNumberReal_zero_left]

/-- Strict positivity `0 < φ^h_{α,β}(n, 0)` for `0 < h` and `0 < β`. -/
theorem discreteScaledWright_pos_zero_right {h : ℝ} (hh : 0 < h) (α : ℝ) {β : ℝ} (hβ : 0 < β)
    (n : ℕ) : 0 < discreteScaledWright h α β n 0 := by
  rw [discreteScaledWright_zero_right hh α β n]
  exact mul_pos (Real.rpow_pos_of_pos hh β) (cesaroNumberReal_pos hβ n)

/-- Evaluation at `n = 0`: `φ^h_{α,β}(0, j) = h^β (1 - h^{1-α})^j`. -/
theorem discreteScaledWright_zero_left {h : ℝ} (hh : 0 < h) (α β : ℝ) (j : ℕ) :
    discreteScaledWright h α β 0 j = h ^ β * (1 - h ^ (1 - α)) ^ j := by
  rw [discreteScaledWright_eq_sum hh α β 0 j]; congr 1; rw [sub_eq_neg_add, add_pow]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hrp : (h ^ (1 - α)) ^ i = h ^ ((i : ℝ) - α * (i : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hh.le]; congr 1; ring
  rw [cesaroNumberReal_zero_right, mul_one, one_pow, mul_one, neg_eq_neg_one_mul (h ^ (1 - α)),
    mul_pow, hrp]
  ring

/-- **Proposition 4.3(ii)** (`\label{Prop-Levy}`, `main.tex:706, 754–762`): Cesàro convolution
semigroup identity in `β + γ` for all `0 < h`, `α β γ : ℝ`, and `n j : ℕ`. -/
theorem discreteScaledWright_add {h : ℝ} (hh : 0 < h) (α β γ : ℝ) (n j : ℕ) :
    discreteScaledWright h α (β + γ) n j =
      h ^ β * ∑ i ∈ Finset.range (n + 1), cesaroNumberReal β (n - i) *
        discreteScaledWright h α γ i j := by
  rw [discreteScaledWright_eq_sum hh α (β + γ) n j, Real.rpow_add hh β γ, mul_assoc]; congr 1
  simp_rw [discreteScaledWright_eq_sum hh α γ _ j, ← mul_left_comm (h ^ γ), ← Finset.mul_sum]
  congr 1; simp_rw [Finset.mul_sum]
  calc ∑ w ∈ Finset.range (j + 1), (j.choose w : ℝ) * (-1 : ℝ) ^ w * h ^ ((w : ℝ) - α * (w : ℝ)) *
          cesaroNumberReal (β + γ - α * (w : ℝ)) n
      = ∑ w ∈ Finset.range (j + 1), ∑ i ∈ Finset.range (n + 1),
          (j.choose w : ℝ) * (-1 : ℝ) ^ w * h ^ ((w : ℝ) - α * (w : ℝ)) *
            (cesaroNumberReal β (n - i) * cesaroNumberReal (γ - α * (w : ℝ)) i) :=
        Finset.sum_congr rfl fun w _ => by
          rw [show β + γ - α * (w : ℝ) = β + (γ - α * (w : ℝ)) by ring,
            ← cesaroNumberReal_add, Finset.mul_sum]
    _ = ∑ i ∈ Finset.range (n + 1), ∑ w ∈ Finset.range (j + 1), cesaroNumberReal β (n - i) *
          ((j.choose w : ℝ) * (-1 : ℝ) ^ w * h ^ ((w : ℝ) - α * (w : ℝ)) *
            cesaroNumberReal (γ - α * (w : ℝ)) i) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **Proposition 4.3(v)** (`\label{Prop-Levy}`, `main.tex:719, 799–807`): forward difference
recurrence in `j`, `φ^h_{α,β}(n, j) - φ^h_{α,β}(n, j + 1) = h φ^h_{α,β-α}(n, j)`. -/
theorem discreteScaledWright_sub_succ {h : ℝ} (hh : 0 < h) (α β : ℝ) (n j : ℕ) :
    discreteScaledWright h α β n j - discreteScaledWright h α β n (j + 1) =
      h * discreteScaledWright h α (β - α) n j := by
  rw [discreteScaledWright_eq_sum hh α β n j, discreteScaledWright_eq_sum hh α β n (j + 1),
    discreteScaledWright_eq_sum hh α (β - α) n j, ← mul_sub]
  let A : ℕ → ℝ := fun i =>
    (-1 : ℝ) ^ i * (h ^ ((i : ℝ) - α * (i : ℝ)) * cesaroNumberReal (β - α * (i : ℝ)) n)
  simp_rw [mul_assoc]
  have h1 : ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * A i =
      A 0 + ∑ i ∈ Finset.range (j + 1), (j.choose (i + 1) : ℝ) * A (i + 1) := by
    rw [Finset.sum_range_succ', add_comm, Nat.choose_zero_right, Nat.cast_one, one_mul,
      Finset.sum_range_succ (fun i => (j.choose (i + 1) : ℝ) * A (i + 1)) j,
      Nat.choose_succ_self, Nat.cast_zero, zero_mul, add_zero]
  have h2 : ∑ i ∈ Finset.range (j + 2), ((j + 1).choose i : ℝ) * A i =
      A 0 + ∑ i ∈ Finset.range (j + 1), ((j + 1).choose (i + 1) : ℝ) * A (i + 1) := by
    rw [Finset.sum_range_succ', add_comm, Nat.choose_zero_right, Nat.cast_one, one_mul]
  rw [h1, h2, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, Finset.mul_sum,
    ← mul_assoc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hchoose : (j.choose (i + 1) : ℝ) - ((j + 1).choose (i + 1) : ℝ) = -(j.choose i : ℝ) := by
    rw [Nat.choose_succ_succ, Nat.cast_add]; ring
  have hrp : h ^ β * h ^ (((i + 1 : ℕ) : ℝ) - α * ((i + 1 : ℕ) : ℝ)) =
      h * h ^ (β - α) * h ^ ((i : ℝ) - α * (i : ℝ)) := by
    conv_rhs => left; left; rw [← Real.rpow_one h]
    rw [← Real.rpow_add hh, ← Real.rpow_add hh, ← Real.rpow_add hh]; congr 1; push_cast; ring
  dsimp [A]
  rw [← sub_mul, hchoose, pow_succ (-1 : ℝ) i,
    show β - α * ((i + 1 : ℕ) : ℝ) = (β - α) - α * (i : ℝ) by push_cast; ring]
  linear_combination -(j.choose i : ℝ) * (-1 : ℝ) ^ i * (-1 : ℝ) *
    cesaroNumberReal (β - α - α * (i : ℝ)) n * hrp

/-- **Proposition 4.3(vi)** (`\label{Prop-Levy}`, `main.tex:723, 811–823`): discrete convolution
semigroup identity in `j` at `β = 0`. -/
theorem discreteScaledWright_zero_succ {h : ℝ} (hh : 0 < h) (α : ℝ) (n j : ℕ) :
    discreteScaledWright h α 0 n (j + 1) = ∑ p ∈ Finset.range (n + 1),
      discreteScaledWright h α 0 (n - p) j * discreteScaledWright h α 0 p 1 := by
  have hj1 : ∀ p : ℕ, discreteScaledWright h α 0 p 1 =
      cesaroNumberReal 0 p - h ^ (1 - α) * cesaroNumberReal (-α) p := fun p => by
    rw [discreteScaledWright_eq_sum hh α 0 p 1, Finset.sum_range_succ, Finset.sum_range_one,
      Real.rpow_zero, one_mul]; simp; ring
  simp_rw [hj1, mul_sub, Finset.sum_sub_distrib]
  have hfirst : ∑ p ∈ Finset.range (n + 1),
      discreteScaledWright h α 0 (n - p) j * cesaroNumberReal 0 p =
      discreteScaledWright h α 0 n j := by
    rw [Finset.sum_eq_single 0] <;> simp +contextual [cesaroNumberReal_zero_left]
  have hrefl : ∑ p ∈ Finset.range (n + 1),
      discreteScaledWright h α 0 (n - p) j * (h ^ (1 - α) * cesaroNumberReal (-α) p) =
      h ^ (1 - α) * ∑ q ∈ Finset.range (n + 1),
        cesaroNumberReal (-α) (n - q) * discreteScaledWright h α 0 q j := by
    rw [Finset.mul_sum, ← Finset.sum_range_reflect (fun q =>
      h ^ (1 - α) * (cesaroNumberReal (-α) (n - q) * discreteScaledWright h α 0 q j)) (n + 1)]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Nat.succ_sub_one, Nat.sub_sub_self (Nat.le_of_lt_succ (Finset.mem_range.mp hp))]; ring
  have hadd := discreteScaledWright_add hh α (-α) 0 n j; rw [add_zero] at hadd
  have hsecond : ∑ p ∈ Finset.range (n + 1),
      discreteScaledWright h α 0 (n - p) j * (h ^ (1 - α) * cesaroNumberReal (-α) p) =
      h * discreteScaledWright h α (0 - α) n j := by
    rw [hrefl, show (0 : ℝ) - α = -α by ring, hadd, ← mul_assoc,
      show h ^ (1 - α) = h * h ^ (-α) by
        rw [show 1 - α = 1 + -α by ring, Real.rpow_add hh, Real.rpow_one]]
  rw [hfirst, hsecond, ← discreteScaledWright_sub_succ hh α 0 n j]; ring

private lemma neg_cesaroNumberReal_neg_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (m : ℕ) :
    0 < -cesaroNumberReal (-α) (m + 1) := by
  induction m with
  | zero => rw [cesaroNumberReal_succ, cesaroNumberReal_zero_right]; simp [hα0]
  | succ m ih =>
    rw [cesaroNumberReal_succ, neg_mul_eq_mul_neg]
    exact mul_pos (div_pos (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]) (by positivity)) ih

private lemma discreteScaledWright_zero_one_pos_of_pos {h α : ℝ} (hh : 0 < h) (hα0 : 0 < α)
    (hα1 : α < 1) {n : ℕ} (hn : 1 ≤ n) : 0 < discreteScaledWright h α 0 n 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
  rw [discreteScaledWright_eq_sum hh α 0 (m + 1) 1, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.cast_zero, mul_zero,
    sub_self, Real.rpow_zero, cesaroNumberReal_zero_left, Nat.succ_ne_zero, ↓reduceIte, zero_add,
    Nat.choose_self, pow_one, mul_one, zero_sub]
  linarith [mul_pos (Real.rpow_pos_of_pos hh (1 - α)) (neg_cesaroNumberReal_neg_pos hα0 hα1 m)]

/-- **Proposition 4.3(vii)** (`\label{Prop-Levy}`, `main.tex:727, 827–835`): nonnegativity of
`discreteScaledWright h α β n j` for `0 < α < 1`, `0 ≤ β`, and `0 < h ≤ 1`. -/
theorem discreteScaledWright_nonneg {h α β : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1) (hα0 : 0 < α)
    (hα1 : α < 1) (hβ : 0 ≤ β) (n j : ℕ) : 0 ≤ discreteScaledWright h α β n j := by
  have hzero_j1 : ∀ p : ℕ, 0 ≤ discreteScaledWright h α 0 p 1 := fun p => by
    rcases eq_or_ne p 0 with rfl | hp0
    · rw [discreteScaledWright_zero_left hh0 α 0 1, Real.rpow_zero, one_mul, pow_one]
      linarith [Real.rpow_le_one hh0.le hh1 (by linarith : 0 ≤ 1 - α)]
    · exact (discreteScaledWright_zero_one_pos_of_pos hh0 hα0 hα1
        (Nat.one_le_iff_ne_zero.mpr hp0)).le
  have hzero : ∀ k m : ℕ, 0 ≤ discreteScaledWright h α 0 m k := by
    intro k; induction k with
    | zero => intro m; rw [discreteScaledWright_zero_zero_right hh0]; split_ifs <;> norm_num
    | succ k ih =>
      intro m; rw [discreteScaledWright_zero_succ hh0]
      exact Finset.sum_nonneg fun p _ => mul_nonneg (ih (m - p)) (hzero_j1 p)
  rcases hβ.eq_or_lt with rfl | hβ_pos
  · exact hzero j n
  · have hadd := discreteScaledWright_add hh0 α β 0 n j; rw [add_zero] at hadd; rw [hadd]
    exact mul_nonneg (Real.rpow_nonneg hh0.le β) (Finset.sum_nonneg fun i _ =>
      mul_nonneg (cesaroNumberReal_pos hβ_pos (n - i)).le (hzero j i))

/-- Strict positivity `0 < φ^h_{α,β}(n, j)` for `0 < h < 1`, `0 < α < 1`, `0 ≤ β`, and `1 ≤ j`. -/
theorem discreteScaledWright_pos_of_lt_one {h α β : ℝ} (hh0 : 0 < h) (hh1 : h < 1) (hα0 : 0 < α)
    (hα1 : α < 1) (hβ : 0 ≤ β) (n : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    0 < discreteScaledWright h α β n j := by
  have h01 : 0 < discreteScaledWright h α 0 0 1 := by
    rw [discreteScaledWright_zero_left hh0 α 0 1, Real.rpow_zero, one_mul, pow_one]
    linarith [Real.rpow_lt_one hh0.le hh1 (by linarith : 0 < 1 - α)]
  have hzero_nn : ∀ m k, 0 ≤ discreteScaledWright h α 0 m k := fun m k =>
    discreteScaledWright_nonneg hh0 hh1.le hα0 hα1 le_rfl m k
  have hzero_pos : ∀ k m : ℕ, 0 < discreteScaledWright h α 0 m (k + 1) := by
    intro k; induction k with
    | zero =>
      intro m; rcases eq_or_ne m 0 with rfl | hm0
      · exact h01
      · exact discreteScaledWright_zero_one_pos_of_pos hh0 hα0 hα1 (Nat.one_le_iff_ne_zero.mpr hm0)
    | succ k ih =>
      intro m; rw [discreteScaledWright_zero_succ hh0]
      refine Finset.sum_pos' (fun p _ => mul_nonneg (hzero_nn (m - p) (k + 1)) (hzero_nn p 1))
        ⟨0, Finset.mem_range.mpr (Nat.succ_pos _), ?_⟩
      simpa only [Nat.sub_zero] using mul_pos (ih m) h01
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hj)
  rcases hβ.eq_or_lt with rfl | hβ_pos
  · exact hzero_pos k n
  · have hadd := discreteScaledWright_add hh0 α β 0 n (k + 1); rw [add_zero] at hadd; rw [hadd]
    refine mul_pos (Real.rpow_pos_of_pos hh0 β) (Finset.sum_pos'
      (fun i _ => mul_nonneg (cesaroNumberReal_pos hβ_pos (n - i)).le (hzero_nn i (k + 1)))
      ⟨n, Finset.mem_range.mpr (Nat.lt_succ_self n),
        by simpa only [Nat.sub_self, cesaroNumberReal_zero_right, one_mul] using hzero_pos k n⟩)

private lemma summable_norm_and_hasSum_discreteScaledWright_zero_one {h α : ℝ} (hh : 0 < h)
    (hα0 : 0 < α) (hα1 : α < 1) :
    Summable (fun n : ℕ => ‖discreteScaledWright h α 0 n 1‖) ∧
      HasSum (fun n : ℕ => discreteScaledWright h α 0 n 1) 1 := by
  have hj1 : ∀ n : ℕ, discreteScaledWright h α 0 (n + 1) 1 =
      -h ^ (1 - α) * cesaroNumberReal (-α) (n + 1) := fun n => by
    rw [discreteScaledWright_eq_sum hh α 0 (n + 1) 1, Finset.sum_range_succ, Finset.sum_range_one]
    simp [cesaroNumberReal_zero_left]
  have hpos : ∀ n : ℕ, 0 ≤ discreteScaledWright h α 0 (n + 1) 1 := fun n =>
    (discreteScaledWright_zero_one_pos_of_pos hh hα0 hα1 (Nat.succ_pos n)).le
  have hpart : ∀ N : ℕ, ∑ n ∈ Finset.range N, discreteScaledWright h α 0 (n + 1) 1 =
      h ^ (1 - α) - h ^ (1 - α) * cesaroNumberReal (1 - α) N := fun N => by
    have hsum_ces := cesaroNumberReal_add 1 (-α) N
    simp only [cesaroNumberReal_one_left, one_mul, show (1 : ℝ) + -α = 1 - α by ring] at hsum_ces
    have hsum_tail : ∑ n ∈ Finset.range N, (-cesaroNumberReal (-α) (n + 1)) =
        1 - cesaroNumberReal (1 - α) N := by
      rw [Finset.sum_neg_distrib]; rw [Finset.sum_range_succ'] at hsum_ces
      simp only [cesaroNumberReal_zero_right] at hsum_ces; linarith
    calc ∑ n ∈ Finset.range N, discreteScaledWright h α 0 (n + 1) 1
        = h ^ (1 - α) * ∑ n ∈ Finset.range N, (-cesaroNumberReal (-α) (n + 1)) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ => by rw [hj1 n]; ring
      _ = h ^ (1 - α) - h ^ (1 - α) * cesaroNumberReal (1 - α) N := by rw [hsum_tail]; ring
  have hs_tail : Summable (fun n : ℕ => discreteScaledWright h α 0 (n + 1) 1) :=
    summable_of_sum_range_le hpos fun N => by
      rw [hpart N]
      have hnn := mul_nonneg (Real.rpow_pos_of_pos hh (1 - α)).le
        (cesaroNumberReal_pos (by linarith : 0 < 1 - α) N).le
      linarith
  have hces_lim : Tendsto (fun N : ℕ => cesaroNumberReal (1 - α) N) atTop (𝓝 0) := by
    have hprod := (tendsto_cesaroNumberReal_div_rpow (by linarith : 0 < 1 - α)).mul
      (((tendsto_rpow_neg_atTop hα0).comp tendsto_natCast_atTop_atTop).div_const
        (Real.Gamma (1 - α)))
    rw [one_mul, zero_div] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hG0 : Real.Gamma (1 - α) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith : 0 < 1 - α)).ne'
    simp only [Function.comp_apply, show (1 - α : ℝ) - 1 = -α by ring]; field_simp
  have hhas_tail : HasSum (fun n : ℕ => discreteScaledWright h α 0 (n + 1) 1) (h ^ (1 - α)) := by
    refine (hasSum_iff_tendsto_nat_of_nonneg hpos _).mpr ?_
    simp_rw [hpart]
    simpa using (tendsto_const_nhds (x := h ^ (1 - α))).sub
      ((tendsto_const_nhds (x := h ^ (1 - α))).mul hces_lim)
  have hhas : HasSum (fun n : ℕ => discreteScaledWright h α 0 n 1) 1 := by
    rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one, discreteScaledWright_zero_left hh α 0 1,
      Real.rpow_zero, one_mul, pow_one, show (1 : ℝ) - (1 - h ^ (1 - α)) = h ^ (1 - α) by ring]
    exact hhas_tail
  have hsnorm : Summable (fun n : ℕ => ‖discreteScaledWright h α 0 n 1‖) := by
    rw [← summable_nat_add_iff 1]
    exact hs_tail.congr fun n => (Real.norm_of_nonneg (hpos n)).symm
  exact ⟨hsnorm, hhas⟩

private lemma summable_norm_and_hasSum_discreteScaledWright_zero_left {h α : ℝ} (hh : 0 < h)
    (hα0 : 0 < α) (hα1 : α < 1) (j : ℕ) :
    Summable (fun n : ℕ => ‖discreteScaledWright h α 0 n j‖) ∧
      HasSum (fun n : ℕ => discreteScaledWright h α 0 n j) 1 := by
  induction j with
  | zero =>
    have hfn := discreteScaledWright_zero_zero_right hh α
    have h0 : HasSum (fun n : ℕ => discreteScaledWright h α 0 n 0) 1 := by
      have h1 := hasSum_single (0 : ℕ) (f := fun n : ℕ => discreteScaledWright h α 0 n 0)
        fun b hb => by rw [hfn b, ite_eq_right_iff.mpr fun h => (hb h).elim]
      rwa [hfn 0, ite_eq_left_iff.mpr (fun h => (h rfl).elim)] at h1
    exact ⟨h0.summable.congr fun n => (Real.norm_of_nonneg
      (by rw [hfn n]; split_ifs <;> norm_num)).symm, h0⟩
  | succ j ih =>
    have hj1 := summable_norm_and_hasSum_discreteScaledWright_zero_one hh hα0 hα1
    have hconv : ∀ n : ℕ, discreteScaledWright h α 0 n (j + 1) = ∑ p ∈ Finset.range (n + 1),
        discreteScaledWright h α 0 p 1 * discreteScaledWright h α 0 (n - p) j := fun n => by
      rw [discreteScaledWright_zero_succ hh α n j]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    have hsn := (summable_norm_sum_mul_range_of_summable_norm hj1.1 ih.1).congr
      fun n => congrArg norm (hconv n).symm
    have hhs := hasSum_sum_range_mul_of_summable_norm hj1.1 ih.1
    rw [hj1.2.tsum_eq, ih.2.tsum_eq, one_mul] at hhs
    exact ⟨hsn, hhs.congr_fun hconv⟩

/-- **Proposition 4.3(viii)** (`\label{Prop-Levy}`, `main.tex:731, 839`): for all `0 < α < 1`,
`0 < h`, and `j : ℕ`, `∑_{i=0}^∞ φ^h_{α,0}(i, j) = 1`. -/
theorem hasSum_discreteScaledWright_zero_left {h α : ℝ} (hh : 0 < h) (hα0 : 0 < α) (hα1 : α < 1)
    (j : ℕ) : HasSum (fun i : ℕ => discreteScaledWright h α 0 i j) 1 :=
  (summable_norm_and_hasSum_discreteScaledWright_zero_left hh hα0 hα1 j).2

/-- Absolute summability of `i ↦ φ^h_{α,0}(i, j)` for all `0 < α < 1`, `0 < h`, and `j : ℕ`. -/
theorem summable_abs_discreteScaledWright_zero_left {h α : ℝ} (hh : 0 < h) (hα0 : 0 < α)
    (hα1 : α < 1) (j : ℕ) : Summable (fun i : ℕ => |discreteScaledWright h α 0 i j|) := by
  simpa [Real.norm_eq_abs] using
    (summable_norm_and_hasSum_discreteScaledWright_zero_left hh hα0 hα1 j).1

/-- `tsum` form of Proposition 4.3(viii): `∑' i : ℕ, φ^h_{α,0}(i, j) = 1`. -/
theorem tsum_discreteScaledWright_zero_left {h α : ℝ} (hh : 0 < h) (hα0 : 0 < α) (hα1 : α < 1)
    (j : ℕ) : ∑' i : ℕ, discreteScaledWright h α 0 i j = 1 :=
  (hasSum_discreteScaledWright_zero_left hh hα0 hα1 j).tsum_eq

end Papers.arxiv_2102_10105

end
