module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Zwierzyński, "The Singular Evolutoids
   Set and the Extended Evolutoids Front", arXiv:2107.08605, https://arxiv.org/abs/2107.08605.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Papers.arxiv_2107_08605.Defs
public import Papers.arxiv_2107_08605.Evolutoids

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases

/-!
# Flat-Undulation Counterexample to Literal Proposition 2.2 (i)

This module proves under standard Lean axioms that literal Proposition 2.2 (i) of
Michał Zwierzyński, *The Singular Evolutoids Set and the Extended Evolutoids Front*
(`arXiv:2107.08605v2`, `Z_SES_and_EEF_2021.tex` lines 180–183) fails without a finite-order
curvature-vanishing hypothesis at the undulation point: there exists a $C^\infty$ unit-speed
nowhere-locally-linear planar curve `flatAsymptoteCurve` with an infinite-order flat undulation
point at $s = 0$ whose rotated tangent line `evolutoidLine α flatAsymptoteCurve 0` is **not**
an asymptote of `evolutoid α flatAsymptoteCurve` as $s \to 0$ for any $\alpha \in (0, \pi)$.

## Main declarations

- `flatAsymptoteCurv`: smooth oscillating flat-undulation curvature
  $\kappa(s) = \mathrm{expNegInvGlue}(s^2)\sin^2(s^{-1}) + \mathrm{expNegInvGlue}(s^4)$.
- `flatAsymptoteAngle`, `flatAsymptoteCurve`: smooth unit-speed planar curve integrated from
  `flatAsymptoteCurv`, with `contDiff_flatAsymptoteCurve`, `isUnitSpeedAt_flatAsymptoteCurve`,
  `planarSignedCurvature_flatAsymptoteCurve`, `isUndulationAt_flatAsymptoteCurve`,
  `isInflectionOrUndulationAt_flatAsymptoteCurve`, and `not_locally_linear_flatAsymptoteCurve`.
- `errata_prop_2_2_i_flat_undulation_not_asymptote`: disproof of literal Proposition 2.2 (i) for
  every $\alpha \in (0, \pi)$.
-/

public section

open Filter Topology MeasureTheory Set Polynomial
open scoped ContDiff Real InnerProductSpace EuclideanSpace

namespace Papers.arxiv_2107_08605

/-! ### Section 1: Smooth Oscillating Flat-Undulation Curvature -/

section FlatAsymptoteCurv

/-- Smooth oscillating flat-undulation curvature function
$\kappa(s) = \mathrm{expNegInvGlue}(s^2)\sin^2(s^{-1}) + \mathrm{expNegInvGlue}(s^4)$. -/
noncomputable def flatAsymptoteCurv (s : ℝ) : ℝ :=
  expNegInvGlue (s ^ 2) * Real.sin (s⁻¹) ^ 2 + expNegInvGlue (s ^ 4)

/-- Definitional unfolding of `flatAsymptoteCurv`. -/
theorem flatAsymptoteCurv_def (s : ℝ) :
    flatAsymptoteCurv s =
      expNegInvGlue (s ^ 2) * Real.sin (s⁻¹) ^ 2 + expNegInvGlue (s ^ 4) := by rfl

/-- `flatAsymptoteCurv` vanishes at $s = 0$. -/
@[simp]
theorem flatAsymptoteCurv_zero : flatAsymptoteCurv 0 = 0 := by
  simp [flatAsymptoteCurv_def, expNegInvGlue.zero]

/-- `flatAsymptoteCurv` is strictly positive for every $s \neq 0$. -/
theorem flatAsymptoteCurv_pos {s : ℝ} (hs : s ≠ 0) : 0 < flatAsymptoteCurv s := by
  rw [flatAsymptoteCurv_def]
  have h1 : 0 ≤ expNegInvGlue (s ^ 2) * Real.sin (s⁻¹) ^ 2 :=
    mul_nonneg (expNegInvGlue.nonneg _) (sq_nonneg _)
  have h2 : 0 < expNegInvGlue (s ^ 4) := expNegInvGlue.pos_of_pos (by positivity)
  linarith

private lemma flatAsymptoteCurv_nonneg (s : ℝ) : 0 ≤ flatAsymptoteCurv s := by
  by_cases hs : s = 0
  · subst hs; simp
  · exact (flatAsymptoteCurv_pos hs).le

private lemma expNegInvGlue_le_one (x : ℝ) : expNegInvGlue x ≤ 1 := by
  rw [expNegInvGlue]
  split_ifs with hx
  · norm_num
  · push Not at hx
    exact Real.exp_le_one_iff.mpr (by rw [neg_nonpos]; exact inv_nonneg.mpr hx.le)

private lemma flatAsymptoteCurv_le_two (s : ℝ) : flatAsymptoteCurv s ≤ 2 := by
  rw [flatAsymptoteCurv_def]
  have h1 : expNegInvGlue (s ^ 2) * Real.sin (s⁻¹) ^ 2 ≤ 1 * 1 :=
    mul_le_mul (expNegInvGlue_le_one _) (by nlinarith [Real.sin_sq_le_one (s⁻¹)])
      (sq_nonneg _) zero_le_one
  linarith [expNegInvGlue_le_one (s ^ 4)]

private noncomputable def oscFun2 (a b : ℝ[X]) (s : ℝ) : ℝ :=
  (a.eval s⁻¹ * Real.sin (2 * s⁻¹) + b.eval s⁻¹ * Real.cos (2 * s⁻¹)) * expNegInvGlue (s ^ 2)

private noncomputable def oscDerivA2 (a b : ℝ[X]) : ℝ[X] :=
  C 2 * X ^ 3 * a - X ^ 2 * derivative a + C 2 * X ^ 2 * b

private noncomputable def oscDerivB2 (a b : ℝ[X]) : ℝ[X] :=
  C 2 * X ^ 3 * b - X ^ 2 * derivative b - C 2 * X ^ 2 * a

private lemma abs_eval_le_const_mul_one_add_sq_pow (p : ℝ[X]) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ, |p.eval u| ≤ C * (1 + (u ^ 2) ^ p.natDegree) := by
  let d := p.natDegree
  refine ⟨∑ k ∈ Finset.range (d + 1), |p.coeff k|,
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, fun u ↦ ?_⟩
  rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
  rw [abs_mul, abs_pow]
  have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hpow : |u| ^ k ≤ 1 + (u ^ 2) ^ d := by
    by_cases hu : |u| ≤ 1
    · linarith [pow_le_one₀ (n := k) (abs_nonneg u) hu, show (0 : ℝ) ≤ (u ^ 2) ^ d by positivity]
    · push Not at hu
      have h1 : |u| ^ k ≤ |u| ^ d := pow_le_pow_right₀ hu.le hkd
      have h2 : |u| ≤ u ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg u]
      linarith [pow_le_pow_left₀ (abs_nonneg u) h2 d]
  exact mul_le_mul_of_nonneg_left hpow (abs_nonneg _)

private lemma tendsto_oscFun2_zero (a b : ℝ[X]) :
    Tendsto (oscFun2 a b) (𝓝 (0 : ℝ)) (𝓝 0) := by
  obtain ⟨Ca, hCa, ha⟩ := abs_eval_le_const_mul_one_add_sq_pow a
  obtain ⟨Cb, hCb, hb⟩ := abs_eval_le_const_mul_one_add_sq_pow b
  let d := max a.natDegree b.natDegree
  let q : ℝ[X] := C 2 * (1 + X ^ d)
  have hglue : Tendsto (fun s : ℝ ↦ (Ca + Cb) * (q.eval (s ^ 2)⁻¹ * expNegInvGlue (s ^ 2)))
      (𝓝 (0 : ℝ)) (𝓝 0) := by
    have h0 := (expNegInvGlue.tendsto_polynomial_inv_mul_zero q).comp
      (by simpa using (continuous_pow 2).tendsto (0 : ℝ))
    simpa [mul_zero] using h0.const_mul (Ca + Cb)
  refine squeeze_zero_norm (fun s ↦ ?_) hglue
  rw [Real.norm_eq_abs, oscFun2, abs_mul, abs_of_nonneg (expNegInvGlue.nonneg _)]
  have hpow_le : ∀ m : ℕ, m ≤ d → 1 + ((s⁻¹) ^ 2) ^ m ≤ 2 * (1 + ((s ^ 2)⁻¹) ^ d) := by
    intro m hm; rw [inv_pow]
    have hd_nn : 0 ≤ ((s ^ 2)⁻¹) ^ d := by positivity
    by_cases hs : (s ^ 2)⁻¹ ≤ 1
    · linarith [pow_le_one₀ (n := m) (by positivity : (0 : ℝ) ≤ (s ^ 2)⁻¹) hs]
    · push Not at hs; linarith [pow_le_pow_right₀ hs.le hm]
  have h1 : |a.eval s⁻¹ * Real.sin (2 * s⁻¹) + b.eval s⁻¹ * Real.cos (2 * s⁻¹)| ≤
      |a.eval s⁻¹| + |b.eval s⁻¹| := by
    calc _ ≤ |a.eval s⁻¹ * Real.sin (2 * s⁻¹)| + |b.eval s⁻¹ * Real.cos (2 * s⁻¹)| :=
          abs_add_le _ _
      _ = |a.eval s⁻¹| * |Real.sin (2 * s⁻¹)| + |b.eval s⁻¹| * |Real.cos (2 * s⁻¹)| := by
          rw [abs_mul, abs_mul]
      _ ≤ |a.eval s⁻¹| * 1 + |b.eval s⁻¹| * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _))
            (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _))
      _ = |a.eval s⁻¹| + |b.eval s⁻¹| := by ring
  have h2 : |a.eval s⁻¹| + |b.eval s⁻¹| ≤ (Ca + Cb) * q.eval (s ^ 2)⁻¹ := by
    have ha' := (ha s⁻¹).trans
      (mul_le_mul_of_nonneg_left (hpow_le a.natDegree (le_max_left _ _)) hCa)
    have hb' := (hb s⁻¹).trans
      (mul_le_mul_of_nonneg_left (hpow_le b.natDegree (le_max_right _ _)) hCb)
    have hq : q.eval (s ^ 2)⁻¹ = 2 * (1 + ((s ^ 2)⁻¹) ^ d) := by simp [q]
    rw [hq]; linarith
  calc _ ≤ ((Ca + Cb) * q.eval (s ^ 2)⁻¹) * expNegInvGlue (s ^ 2) :=
        mul_le_mul_of_nonneg_right (h1.trans h2) (expNegInvGlue.nonneg _)
    _ = (Ca + Cb) * (q.eval (s ^ 2)⁻¹ * expNegInvGlue (s ^ 2)) := by ring

private lemma hasDerivAt_expNegInvGlue_sq {s : ℝ} (hs : s ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ expNegInvGlue (t ^ 2)) (2 * s⁻¹ ^ 3 * expNegInvGlue (s ^ 2)) s := by
  have h1 : HasDerivAt expNegInvGlue ((s ^ 2)⁻¹ ^ 2 * expNegInvGlue (s ^ 2)) (s ^ 2) := by
    simpa only [eval_one, one_mul, derivative_one, sub_zero, mul_one, eval_pow, eval_X] using
      expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul (1 : ℝ[X]) (s ^ 2)
  have h2 := h1.comp (h := fun t : ℝ ↦ t ^ 2) s (hasDerivAt_pow 2 s)
  refine h2.congr_deriv ?_
  field_simp [hs]; ring

private lemma hasDerivAt_oscFun2 (a b : ℝ[X]) (s : ℝ) :
    HasDerivAt (oscFun2 a b) (oscFun2 (oscDerivA2 a b) (oscDerivB2 a b) s) s := by
  by_cases hs : s = 0
  · subst hs
    have h0 : oscFun2 (oscDerivA2 a b) (oscDerivB2 a b) 0 = 0 := by
      simp [oscFun2, expNegInvGlue.zero]
    rw [h0, hasDerivAt_iff_tendsto_slope_zero]
    have hev : (fun t : ℝ ↦ t⁻¹ • (oscFun2 a b (0 + t) - oscFun2 a b 0)) =ᶠ[𝓝[≠] (0 : ℝ)]
        oscFun2 (X * a) (X * b) := by
      filter_upwards [self_mem_nhdsWithin] with t _
      simp only [zero_add, oscFun2, smul_eq_mul, eval_mul, eval_X, expNegInvGlue.zero,
        zero_pow (by norm_num : 2 ≠ 0), mul_zero, sub_zero]; ring
    exact ((tendsto_oscFun2_zero (X * a) (X * b)).mono_left nhdsWithin_le_nhds).congr' hev.symm
  · have hinv : HasDerivAt (fun t : ℝ ↦ t⁻¹) (-(s⁻¹ ^ 2)) s :=
      (hasDerivAt_inv hs).congr_deriv (by rw [inv_pow])
    have h2inv : HasDerivAt (fun t : ℝ ↦ 2 * t⁻¹) (-2 * s⁻¹ ^ 2) s :=
      (hinv.const_mul (2 : ℝ)).congr_deriv (by ring)
    have ha_d : HasDerivAt (fun t : ℝ ↦ a.eval t⁻¹) (-(s⁻¹ ^ 2) * (derivative a).eval s⁻¹) s :=
      ((a.hasDerivAt s⁻¹).comp s hinv).congr_deriv (by ring)
    have hb_d : HasDerivAt (fun t : ℝ ↦ b.eval t⁻¹) (-(s⁻¹ ^ 2) * (derivative b).eval s⁻¹) s :=
      ((b.hasDerivAt s⁻¹).comp s hinv).congr_deriv (by ring)
    have hsin_d := (Real.hasDerivAt_sin (2 * s⁻¹)).comp s h2inv
    have hcos_d := (Real.hasDerivAt_cos (2 * s⁻¹)).comp s h2inv
    have hprod := ((ha_d.fun_mul hsin_d).fun_add (hb_d.fun_mul hcos_d)).fun_mul
      (hasDerivAt_expNegInvGlue_sq hs)
    refine hprod.congr_deriv ?_
    simp only [oscFun2, oscDerivA2, oscDerivB2, Function.comp_apply, eval_add, eval_sub, eval_mul,
      eval_pow, eval_X, eval_C]; ring

private lemma contDiff_oscFun2 : ∀ (n : ℕ) (a b : ℝ[X]), ContDiff ℝ n (oscFun2 a b)
  | 0, a, b => contDiff_zero.mpr
      (Differentiable.continuous fun s ↦ (hasDerivAt_oscFun2 a b s).differentiableAt)
  | n + 1, a, b => by
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
    refine ⟨fun s ↦ (hasDerivAt_oscFun2 a b s).differentiableAt, by simp, ?_⟩
    rw [show deriv (oscFun2 a b) = oscFun2 (oscDerivA2 a b) (oscDerivB2 a b)
      from funext fun s ↦ (hasDerivAt_oscFun2 a b s).deriv]
    exact contDiff_oscFun2 n _ _

private lemma flatAsymptoteCurv_eq_oscFun2 (s : ℝ) :
    flatAsymptoteCurv s =
      (1 / 2 : ℝ) * expNegInvGlue (s ^ 2) - (1 / 2 : ℝ) * oscFun2 0 1 s +
        expNegInvGlue (s ^ 4) := by
  rw [flatAsymptoteCurv_def, oscFun2]
  simp only [eval_zero, zero_mul, eval_one, one_mul, zero_add]
  have hsin : Real.sin (s⁻¹) ^ 2 = (1 - Real.cos (2 * s⁻¹)) / 2 := by
    linarith [Real.cos_two_mul (s⁻¹), Real.sin_sq_add_cos_sq (s⁻¹)]
  rw [hsin]; ring

/-- `flatAsymptoteCurv` is $C^\infty$ on all of `ℝ`. -/
theorem contDiff_flatAsymptoteCurv : ContDiff ℝ ∞ flatAsymptoteCurv := by
  rw [show flatAsymptoteCurv = fun s ↦
      (1 / 2 : ℝ) * expNegInvGlue (s ^ 2) - (1 / 2 : ℝ) * oscFun2 0 1 s + expNegInvGlue (s ^ 4)
    from funext flatAsymptoteCurv_eq_oscFun2]
  exact ((contDiff_const.mul (expNegInvGlue.contDiff.comp (contDiff_id.pow 2))).sub
    (contDiff_const.mul (contDiff_infty.mpr fun n ↦ contDiff_oscFun2 n 0 1))).add
    (expNegInvGlue.contDiff.comp (contDiff_id.pow 4))

end FlatAsymptoteCurv

/-! ### Section 2: Smooth Unit-Speed Planar Curve Integrated from `flatAsymptoteCurv` -/

section FlatAsymptoteCurve

/-- Integrated tangent angle $\theta(s) = \int_0^s \kappa(u)\,du$ of `flatAsymptoteCurve`. -/
noncomputable def flatAsymptoteAngle (s : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..s, flatAsymptoteCurv u

/-- Definitional unfolding of `flatAsymptoteAngle`. -/
theorem flatAsymptoteAngle_def (s : ℝ) :
    flatAsymptoteAngle s = ∫ u in (0 : ℝ)..s, flatAsymptoteCurv u := by rfl

/-- Explicit $C^\infty$ unit-speed nowhere-locally-linear planar curve with an infinite-order flat
undulation point at $s = 0$, constructed by integrating `flatAsymptoteCurv`. -/
noncomputable def flatAsymptoteCurve (s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![∫ u in (0 : ℝ)..s, Real.cos (flatAsymptoteAngle u),
    ∫ u in (0 : ℝ)..s, Real.sin (flatAsymptoteAngle u)]

/-- Definitional unfolding of `flatAsymptoteCurve`. -/
theorem flatAsymptoteCurve_def (s : ℝ) :
    flatAsymptoteCurve s =
      WithLp.toLp 2 ![∫ u in (0 : ℝ)..s, Real.cos (flatAsymptoteAngle u),
        ∫ u in (0 : ℝ)..s, Real.sin (flatAsymptoteAngle u)] := by rfl

private lemma hasDerivAt_toLp2 {f g : ℝ → ℝ} {f' g' s : ℝ}
    (hf : HasDerivAt f f' s) (hg : HasDerivAt g g' s) :
    HasDerivAt (fun t ↦ (WithLp.toLp 2 ![f t, g t] : EuclideanSpace ℝ (Fin 2)))
      (WithLp.toLp 2 ![f', g']) s := by
  have hfun : (fun t ↦ (WithLp.toLp 2 ![f t, g t] : EuclideanSpace ℝ (Fin 2))) =
      fun t ↦ f t • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
        g t • EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
    ext t i; fin_cases i <;> simp [EuclideanSpace.basisFun_apply]
  have hval : (WithLp.toLp 2 ![f', g'] : EuclideanSpace ℝ (Fin 2)) =
      f' • EuclideanSpace.basisFun (Fin 2) ℝ 0 + g' • EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
    ext i; fin_cases i <;> simp [EuclideanSpace.basisFun_apply]
  rw [hfun, hval]
  exact (hf.smul_const _).add (hg.smul_const _)

private lemma contDiff_toLp2 {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun t ↦ (WithLp.toLp 2 ![f t, g t] : EuclideanSpace ℝ (Fin 2))) := by
  have hfun : (fun t ↦ (WithLp.toLp 2 ![f t, g t] : EuclideanSpace ℝ (Fin 2))) =
      fun t ↦ f t • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
        g t • EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
    ext t i; fin_cases i <;> simp [EuclideanSpace.basisFun_apply]
  rw [hfun]
  exact (hf.smul contDiff_const).add (hg.smul contDiff_const)

private lemma hasDerivAt_flatAsymptoteAngle (s : ℝ) :
    HasDerivAt flatAsymptoteAngle (flatAsymptoteCurv s) s :=
  intervalIntegral.integral_hasDerivAt_right
    (contDiff_flatAsymptoteCurv.continuous.intervalIntegrable 0 s)
    (contDiff_flatAsymptoteCurv.continuous.stronglyMeasurableAtFilter _ _)
    contDiff_flatAsymptoteCurv.continuous.continuousAt

private lemma contDiff_flatAsymptoteAngle : ContDiff ℝ ∞ flatAsymptoteAngle := by
  refine contDiff_infty.mpr fun n ↦ ?_
  cases n with
  | zero =>
    exact contDiff_zero.mpr
      (Differentiable.continuous fun s ↦ (hasDerivAt_flatAsymptoteAngle s).differentiableAt)
  | succ k =>
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
    refine ⟨fun s ↦ (hasDerivAt_flatAsymptoteAngle s).differentiableAt, by simp, ?_⟩
    rw [show deriv flatAsymptoteAngle = flatAsymptoteCurv
      from funext fun s ↦ (hasDerivAt_flatAsymptoteAngle s).deriv]
    exact contDiff_flatAsymptoteCurv.of_le (by simp : (k : ℕ∞ω) ≤ ∞)

private lemma hasDerivAt_flatAsymptoteCurve (s : ℝ) :
    HasDerivAt flatAsymptoteCurve
      (WithLp.toLp 2 ![Real.cos (flatAsymptoteAngle s), Real.sin (flatAsymptoteAngle s)]) s := by
  have hc : Continuous (fun u ↦ Real.cos (flatAsymptoteAngle u)) :=
    Real.continuous_cos.comp contDiff_flatAsymptoteAngle.continuous
  have hs : Continuous (fun u ↦ Real.sin (flatAsymptoteAngle u)) :=
    Real.continuous_sin.comp contDiff_flatAsymptoteAngle.continuous
  exact hasDerivAt_toLp2
    (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 s)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt)
    (intervalIntegral.integral_hasDerivAt_right (hs.intervalIntegrable 0 s)
      (hs.stronglyMeasurableAtFilter _ _) hs.continuousAt)

/-- `flatAsymptoteCurve` is $C^\infty$ on all of `ℝ`. -/
theorem contDiff_flatAsymptoteCurve : ContDiff ℝ ∞ flatAsymptoteCurve := by
  refine contDiff_infty.mpr fun n ↦ ?_
  cases n with
  | zero =>
    exact contDiff_zero.mpr
      (Differentiable.continuous fun s ↦ (hasDerivAt_flatAsymptoteCurve s).differentiableAt)
  | succ k =>
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
    refine ⟨fun s ↦ (hasDerivAt_flatAsymptoteCurve s).differentiableAt, by simp, ?_⟩
    rw [show deriv flatAsymptoteCurve = fun s ↦ (WithLp.toLp 2
        ![Real.cos (flatAsymptoteAngle s), Real.sin (flatAsymptoteAngle s)] :
          EuclideanSpace ℝ (Fin 2))
      from funext fun s ↦ (hasDerivAt_flatAsymptoteCurve s).deriv]
    exact (contDiff_toLp2 (Real.contDiff_cos.comp contDiff_flatAsymptoteAngle)
      (Real.contDiff_sin.comp contDiff_flatAsymptoteAngle)).of_le (by simp : (k : ℕ∞ω) ≤ ∞)

/-- `flatAsymptoteCurve` is unit-speed everywhere. -/
theorem isUnitSpeedAt_flatAsymptoteCurve (s : ℝ) : IsUnitSpeedAt flatAsymptoteCurve s := by
  rw [isUnitSpeedAt_iff, (hasDerivAt_flatAsymptoteCurve s).deriv,
    ← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, Fin.sum_univ_two, star_trivial, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [show Real.cos (flatAsymptoteAngle s) * Real.cos (flatAsymptoteAngle s) +
      Real.sin (flatAsymptoteAngle s) * Real.sin (flatAsymptoteAngle s) = 1 by
    linarith [Real.sin_sq_add_cos_sq (flatAsymptoteAngle s)], Real.sqrt_one]

/-- The signed curvature of `flatAsymptoteCurve` equals `flatAsymptoteCurv` everywhere. -/
theorem planarSignedCurvature_flatAsymptoteCurve (s : ℝ) :
    EuclideanGeometry.planarSignedCurvature flatAsymptoteCurve s = flatAsymptoteCurv s := by
  have hd1 : deriv flatAsymptoteCurve = fun t ↦ (WithLp.toLp 2
      ![Real.cos (flatAsymptoteAngle t), Real.sin (flatAsymptoteAngle t)] :
        EuclideanSpace ℝ (Fin 2)) :=
    funext fun t ↦ (hasDerivAt_flatAsymptoteCurve t).deriv
  have hd2 : deriv (deriv flatAsymptoteCurve) s = WithLp.toLp 2
      ![-Real.sin (flatAsymptoteAngle s) * flatAsymptoteCurv s,
        Real.cos (flatAsymptoteAngle s) * flatAsymptoteCurv s] := by
    rw [hd1]
    exact (hasDerivAt_toLp2
      ((Real.hasDerivAt_cos (flatAsymptoteAngle s)).comp s (hasDerivAt_flatAsymptoteAngle s))
      ((Real.hasDerivAt_sin (flatAsymptoteAngle s)).comp s
        (hasDerivAt_flatAsymptoteAngle s))).deriv
  have hnorm : ‖deriv flatAsymptoteCurve s‖ = 1 :=
    (isUnitSpeedAt_iff _ _).mp (isUnitSpeedAt_flatAsymptoteCurve s)
  rw [EuclideanGeometry.planarSignedCurvature_def, hnorm, one_pow, div_one, hd2,
    (hasDerivAt_flatAsymptoteCurve s).deriv, EuclideanGeometry.planarCross_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [show Real.cos (flatAsymptoteAngle s) *
        (Real.cos (flatAsymptoteAngle s) * flatAsymptoteCurv s) -
      Real.sin (flatAsymptoteAngle s) *
        (-Real.sin (flatAsymptoteAngle s) * flatAsymptoteCurv s) =
      (Real.sin (flatAsymptoteAngle s) ^ 2 + Real.cos (flatAsymptoteAngle s) ^ 2) *
        flatAsymptoteCurv s by ring, Real.sin_sq_add_cos_sq, one_mul]

/-- `flatAsymptoteCurve` has an undulation point at $s = 0$. -/
theorem isUndulationAt_flatAsymptoteCurve : IsUndulationAt flatAsymptoteCurve 0 := by
  rw [isUndulationAt_def]
  refine ⟨(isUnitSpeedAt_flatAsymptoteCurve 0).isRegularAt,
    by rw [planarSignedCurvature_flatAsymptoteCurve, flatAsymptoteCurv_zero], Or.inl ?_⟩
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [planarSignedCurvature_flatAsymptoteCurve]
  exact flatAsymptoteCurv_pos ht

/-- `flatAsymptoteCurve` has an inflection or undulation point at $s = 0$. -/
theorem isInflectionOrUndulationAt_flatAsymptoteCurve :
    IsInflectionOrUndulationAt flatAsymptoteCurve 0 :=
  isUndulationAt_flatAsymptoteCurve.isInflectionOrUndulationAt

/-- `flatAsymptoteCurve` is nowhere locally a straight line. -/
theorem not_locally_linear_flatAsymptoteCurve (s : ℝ) :
    ¬ ∀ᶠ u in 𝓝 s, EuclideanGeometry.planarSignedCurvature flatAsymptoteCurve u = 0 := by
  intro h
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp h
  by_cases hs : s = 0
  · subst hs
    have h0 := hball (show dist (δ / 2) 0 < δ by
      rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]; linarith)
    rw [planarSignedCurvature_flatAsymptoteCurve] at h0
    exact (flatAsymptoteCurv_pos (half_pos hδ).ne').ne' h0
  · have h0 := hball (by simp [hδ] : dist s s < δ)
    rw [planarSignedCurvature_flatAsymptoteCurve] at h0
    exact (flatAsymptoteCurv_pos hs).ne' h0

end FlatAsymptoteCurve

/-! ### Section 3: Disproof of Literal Proposition 2.2 (i) for All $\alpha \in (0, \pi)$ -/

section DisproofProp22i

private noncomputable def normalVec (α : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-Real.sin α, Real.cos α]

private lemma norm_normalVec (α : ℝ) : ‖normalVec α‖ = 1 := by
  rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    EuclideanSpace.inner_eq_star_dotProduct]
  simp only [normalVec, dotProduct, Fin.sum_univ_two, star_trivial,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [show -Real.sin α * -Real.sin α + Real.cos α * Real.cos α = 1 by
    linarith [Real.sin_sq_add_cos_sq α], Real.sqrt_one]

private lemma flatAsymptoteCurve_zero : flatAsymptoteCurve 0 = 0 := by
  ext i
  rw [flatAsymptoteCurve_def]
  fin_cases i <;> simp

private lemma planarUnitTangent_flatAsymptoteCurve (s : ℝ) :
    EuclideanGeometry.planarUnitTangent flatAsymptoteCurve s =
      WithLp.toLp 2 ![Real.cos (flatAsymptoteAngle s), Real.sin (flatAsymptoteAngle s)] := by
  rw [EuclideanGeometry.planarUnitTangent_of_norm_deriv_eq_one
    ((isUnitSpeedAt_iff _ _).mp (isUnitSpeedAt_flatAsymptoteCurve s))]
  exact (hasDerivAt_flatAsymptoteCurve s).deriv

private lemma inner_evolutoidLine_zero_normalVec (α : ℝ) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ evolutoidLine α flatAsymptoteCurve 0) :
    ⟪x, normalVec α⟫_ℝ = 0 := by
  rw [mem_evolutoidLine_iff] at hx
  obtain ⟨t, rfl⟩ := hx
  rw [flatAsymptoteCurve_zero, zero_add, planarUnitTangent_flatAsymptoteCurve,
    flatAsymptoteAngle_def, intervalIntegral.integral_same, Real.cos_zero, Real.sin_zero,
    real_inner_smul_left, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [normalVec, dotProduct, Fin.sum_univ_two, star_trivial,
    EuclideanGeometry.planarRot_apply_zero, EuclideanGeometry.planarRot_apply_one,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private lemma abs_inner_normalVec_le_infDist (α : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    |⟪p, normalVec α⟫_ℝ| ≤ Metric.infDist p (evolutoidLine α flatAsymptoteCurve 0) := by
  have hne : (evolutoidLine α flatAsymptoteCurve 0).Nonempty :=
    ⟨0, (mem_evolutoidLine_iff _ _ _ _).mpr ⟨0, by simp [flatAsymptoteCurve_zero]⟩⟩
  refine (Metric.le_infDist hne).mpr fun x hx ↦ ?_
  have hsub : ⟪p - x, normalVec α⟫_ℝ = ⟪p, normalVec α⟫_ℝ := by
    rw [inner_sub_left, inner_evolutoidLine_zero_normalVec α hx, sub_zero]
  calc |⟪p, normalVec α⟫_ℝ|
      = |⟪p - x, normalVec α⟫_ℝ| := by rw [hsub]
    _ ≤ ‖p - x‖ * ‖normalVec α‖ := abs_real_inner_le_norm _ _
    _ = dist p x := by rw [norm_normalVec, mul_one, dist_eq_norm]

private lemma inner_evolutoid_normalVec (α s : ℝ) :
    ⟪evolutoid α flatAsymptoteCurve s, normalVec α⟫_ℝ =
      ⟪flatAsymptoteCurve s, normalVec α⟫_ℝ +
        radiusOfCurvature flatAsymptoteCurve s * Real.sin α *
          Real.sin (flatAsymptoteAngle s) := by
  have hrot :
      ⟪EuclideanGeometry.planarRot α (EuclideanGeometry.planarUnitTangent flatAsymptoteCurve s),
        normalVec α⟫_ℝ = Real.sin (flatAsymptoteAngle s) := by
    rw [planarUnitTangent_flatAsymptoteCurve, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [normalVec, dotProduct, Fin.sum_univ_two, star_trivial,
      EuclideanGeometry.planarRot_apply_zero, EuclideanGeometry.planarRot_apply_one,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination Real.sin (flatAsymptoteAngle s) * Real.sin_sq_add_cos_sq α
  rw [evolutoid_def, inner_add_left, real_inner_smul_left, hrot]

private lemma abs_inner_flatAsymptoteCurve_le {s : ℝ} (hs : 0 ≤ s) (α : ℝ) :
    |⟪flatAsymptoteCurve s, normalVec α⟫_ℝ| ≤ 2 * s := by
  have hc : |∫ u in (0 : ℝ)..s, Real.cos (flatAsymptoteAngle u)| ≤ s := by
    simpa [Real.norm_eq_abs, abs_of_nonneg hs] using
      intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun u ↦ Real.cos (flatAsymptoteAngle u)) (a := (0 : ℝ)) (b := s) (C := 1)
        fun u _ ↦ by simpa [Real.norm_eq_abs] using Real.abs_cos_le_one (flatAsymptoteAngle u)
  have hsn : |∫ u in (0 : ℝ)..s, Real.sin (flatAsymptoteAngle u)| ≤ s := by
    simpa [Real.norm_eq_abs, abs_of_nonneg hs] using
      intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun u ↦ Real.sin (flatAsymptoteAngle u)) (a := (0 : ℝ)) (b := s) (C := 1)
        fun u _ ↦ by simpa [Real.norm_eq_abs] using Real.abs_sin_le_one (flatAsymptoteAngle u)
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [flatAsymptoteCurve_def, normalVec, dotProduct, Fin.sum_univ_two, star_trivial,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  calc |(-Real.sin α) * (∫ u in (0 : ℝ)..s, Real.cos (flatAsymptoteAngle u)) +
          Real.cos α * (∫ u in (0 : ℝ)..s, Real.sin (flatAsymptoteAngle u))|
      ≤ |(-Real.sin α) * (∫ u in (0 : ℝ)..s, Real.cos (flatAsymptoteAngle u))| +
          |Real.cos α * (∫ u in (0 : ℝ)..s, Real.sin (flatAsymptoteAngle u))| := abs_add_le _ _
    _ = |Real.sin α| * |∫ u in (0 : ℝ)..s, Real.cos (flatAsymptoteAngle u)| +
          |Real.cos α| * |∫ u in (0 : ℝ)..s, Real.sin (flatAsymptoteAngle u)| := by
        rw [abs_mul, abs_neg, abs_mul]
    _ ≤ 1 * s + 1 * s :=
        add_le_add
          (mul_le_mul (Real.abs_sin_le_one α) hc (abs_nonneg _) zero_le_one)
          (mul_le_mul (Real.abs_cos_le_one α) hsn (abs_nonneg _) zero_le_one)
    _ = 2 * s := by ring

private noncomputable def sampleSeq (k : ℕ) : ℝ :=
  (((k + 2 : ℕ) : ℝ) * Real.pi)⁻¹

private lemma sampleSeq_pos (k : ℕ) : 0 < sampleSeq k := by
  rw [sampleSeq]
  exact inv_pos.mpr (mul_pos (by positivity) Real.pi_pos)

private lemma tendsto_sampleSeq : Tendsto sampleSeq atTop (𝓝[≠] (0 : ℝ)) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, Eventually.of_forall fun k ↦ (sampleSeq_pos k).ne'⟩
  have hgrow : Tendsto (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) * Real.pi) atTop atTop :=
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 2)).atTop_mul_const
      Real.pi_pos
  exact tendsto_inv_atTop_zero.comp hgrow

private lemma radiusOfCurvature_sampleSeq (k : ℕ) :
    radiusOfCurvature flatAsymptoteCurve (sampleSeq k) =
      Real.exp ((((k + 2 : ℕ) : ℝ) * Real.pi) ^ 4) := by
  have hs : sampleSeq k ≠ 0 := (sampleSeq_pos k).ne'
  rw [radiusOfCurvature_def, planarSignedCurvature_flatAsymptoteCurve, flatAsymptoteCurv_def]
  have hsin0 : Real.sin (sampleSeq k)⁻¹ = 0 := by
    rw [sampleSeq, inv_inv]
    exact Real.sin_nat_mul_pi (k + 2)
  have hglue : expNegInvGlue (sampleSeq k ^ 4) =
      Real.exp (-((((k + 2 : ℕ) : ℝ) * Real.pi) ^ 4)) := by
    rw [expNegInvGlue, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr (by positivity))]
    rw [sampleSeq, inv_pow, inv_inv]
  rw [hsin0, zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_add, hglue, Real.exp_neg, inv_inv]

private lemma sin_sq_ge_half_of_mem_Icc {t : ℝ}
    (ht1 : Real.pi / 4 ≤ t) (ht2 : t ≤ 3 * Real.pi / 4) :
    (1 / 2 : ℝ) ≤ Real.sin t ^ 2 := by
  have hsin : Real.sqrt 2 / 2 ≤ Real.sin t := by
    by_cases hmid : t ≤ Real.pi / 2
    · rw [← Real.sin_pi_div_four]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hmid ht1
    · push Not at hmid
      rw [← Real.sin_pi_sub, ← Real.sin_pi_div_four]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
        (by linarith) (by linarith)
  have hsq : (Real.sqrt 2 / 2) ^ 2 ≤ Real.sin t ^ 2 :=
    pow_le_pow_left₀ (by positivity) hsin 2
  have hval : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  linarith

private lemma flatAsymptoteAngle_sampleSeq_le (k : ℕ) :
    flatAsymptoteAngle (sampleSeq k) ≤ 1 / 3 := by
  have hs_pos : 0 < sampleSeq k := sampleSeq_pos k
  have hle : flatAsymptoteAngle (sampleSeq k) ≤ 2 * sampleSeq k := by
    rw [flatAsymptoteAngle_def]
    calc ∫ u in (0 : ℝ)..sampleSeq k, flatAsymptoteCurv u
        ≤ ∫ _ in (0 : ℝ)..sampleSeq k, (2 : ℝ) :=
          intervalIntegral.integral_mono_on hs_pos.le
            (contDiff_flatAsymptoteCurv.continuous.intervalIntegrable _ _)
            intervalIntegrable_const (fun u _ ↦ flatAsymptoteCurv_le_two u)
      _ = 2 * sampleSeq k := by simp [mul_comm]
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hden : (6 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) * Real.pi := by
    have hk : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 2 k
    nlinarith
  have hs_le : sampleSeq k ≤ 1 / 6 := by
    rw [sampleSeq, one_div]
    exact inv_anti₀ (by norm_num : (0 : ℝ) < 6) hden
  linarith

private lemma flatAsymptoteAngle_sampleSeq_ge (k : ℕ) :
    Real.exp (-((((k + 3 : ℕ) : ℝ) * Real.pi) ^ 2)) /
        (4 * ((k + 3 : ℕ) : ℝ) ^ 2 * Real.pi) ≤
      flatAsymptoteAngle (sampleSeq k) := by
  set m : ℝ := ((k + 2 : ℕ) : ℝ) * Real.pi
  set M : ℝ := ((k + 3 : ℕ) : ℝ) * Real.pi
  set a : ℝ := (m + 3 * Real.pi / 4)⁻¹
  set b : ℝ := (m + Real.pi / 4)⁻¹
  have hpi : 0 < Real.pi := Real.pi_pos
  have hm_pos : 0 < m := mul_pos (by positivity) hpi
  have hM_eq : M = m + Real.pi := by
    simp only [M, m, Nat.cast_add, Nat.cast_ofNat]; ring
  have ha_pos : 0 < a := inv_pos.mpr (by linarith)
  have hab : a < b := inv_strictAnti₀ (by linarith) (by linarith)
  have hbs : b < sampleSeq k := by
    rw [sampleSeq]
    exact inv_strictAnti₀ hm_pos (by linarith)
  have hcont : Continuous flatAsymptoteCurv := contDiff_flatAsymptoteCurv.continuous
  have hsplit : flatAsymptoteAngle (sampleSeq k) =
      (∫ u in (0 : ℝ)..a, flatAsymptoteCurv u) +
        (∫ u in a..b, flatAsymptoteCurv u) +
        (∫ u in b..sampleSeq k, flatAsymptoteCurv u) := by
    rw [flatAsymptoteAngle_def,
      ← intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable 0 b) (hcont.intervalIntegrable b (sampleSeq k)),
      ← intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable 0 a) (hcont.intervalIntegrable a b)]
  have hI1 : 0 ≤ ∫ u in (0 : ℝ)..a, flatAsymptoteCurv u :=
    intervalIntegral.integral_nonneg ha_pos.le fun u _ ↦ flatAsymptoteCurv_nonneg u
  have hI3 : 0 ≤ ∫ u in b..sampleSeq k, flatAsymptoteCurv u :=
    intervalIntegral.integral_nonneg hbs.le fun u _ ↦ flatAsymptoteCurv_nonneg u
  have hpt : ∀ u ∈ Set.Icc a b,
      (1 / 2 : ℝ) * Real.exp (-(M ^ 2)) ≤ flatAsymptoteCurv u := by
    intro u hu
    have hu_pos : 0 < u := lt_of_lt_of_le ha_pos hu.1
    have hu_inv_lo : m + Real.pi / 4 ≤ u⁻¹ := by
      have := inv_anti₀ hu_pos hu.2
      rwa [inv_inv] at this
    have hu_inv_hi : u⁻¹ ≤ m + 3 * Real.pi / 4 := by
      have := inv_anti₀ ha_pos hu.1
      rwa [inv_inv] at this
    have hsin_sq : (1 / 2 : ℝ) ≤ Real.sin (u⁻¹) ^ 2 := by
      have hper : Real.sin (u⁻¹) ^ 2 = Real.sin (u⁻¹ - m) ^ 2 := by
        have harg : u⁻¹ = (u⁻¹ - m) + ((k + 2 : ℕ) : ℝ) * Real.pi := by simp [m]
        conv_lhs => rw [harg]
        rw [Real.sin_add_nat_mul_pi, mul_pow, ← pow_mul, mul_comm (k + 2) 2, pow_mul]
        norm_num
      rw [hper]
      exact sin_sq_ge_half_of_mem_Icc (by linarith) (by linarith)
    have hexp : Real.exp (-(M ^ 2)) ≤ expNegInvGlue (u ^ 2) := by
      rw [expNegInvGlue, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr (sq_pos_of_pos hu_pos))]
      apply Real.exp_le_exp.mpr
      rw [neg_le_neg_iff, ← inv_pow]
      exact pow_le_pow_left₀ (inv_nonneg.mpr hu_pos.le) (by linarith) 2
    rw [flatAsymptoteCurv_def]
    have hmul : (1 / 2 : ℝ) * Real.exp (-(M ^ 2)) ≤
        expNegInvGlue (u ^ 2) * Real.sin (u⁻¹) ^ 2 := by
      calc (1 / 2 : ℝ) * Real.exp (-(M ^ 2))
          = Real.exp (-(M ^ 2)) * (1 / 2 : ℝ) := mul_comm _ _
        _ ≤ expNegInvGlue (u ^ 2) * Real.sin (u⁻¹) ^ 2 :=
            mul_le_mul hexp hsin_sq (by norm_num) (expNegInvGlue.nonneg _)
    linarith [expNegInvGlue.nonneg (u ^ 4)]
  have hI2 : (b - a) * ((1 / 2 : ℝ) * Real.exp (-(M ^ 2))) ≤
      ∫ u in a..b, flatAsymptoteCurv u := by
    calc (b - a) * ((1 / 2 : ℝ) * Real.exp (-(M ^ 2)))
        = ∫ _ in a..b, ((1 / 2 : ℝ) * Real.exp (-(M ^ 2))) := by simp; ring
      _ ≤ ∫ u in a..b, flatAsymptoteCurv u :=
          intervalIntegral.integral_mono_on hab.le intervalIntegrable_const
            (hcont.intervalIntegrable a b) hpt
  have hwidth : 1 / (2 * ((k + 3 : ℕ) : ℝ) ^ 2 * Real.pi) ≤ b - a := by
    have hd1 : 0 < m + Real.pi / 4 := by linarith
    have hd2 : 0 < m + 3 * Real.pi / 4 := by linarith
    have hba_eq : b - a = (Real.pi / 2) / ((m + Real.pi / 4) * (m + 3 * Real.pi / 4)) := by
      simp only [a, b]; field_simp [hd1.ne', hd2.ne']; ring
    have hprod_le : (m + Real.pi / 4) * (m + 3 * Real.pi / 4) ≤ M ^ 2 := by
      nlinarith
    have hM2_pos : 0 < M ^ 2 := by positivity
    rw [hba_eq]
    calc 1 / (2 * ((k + 3 : ℕ) : ℝ) ^ 2 * Real.pi)
        = (Real.pi / 2) / M ^ 2 := by
          simp only [M]; field_simp [hpi.ne']
      _ ≤ (Real.pi / 2) / ((m + Real.pi / 4) * (m + 3 * Real.pi / 4)) :=
          div_le_div_of_nonneg_left (by positivity) (mul_pos hd1 hd2) hprod_le
  have hfinal : Real.exp (-(M ^ 2)) / (4 * ((k + 3 : ℕ) : ℝ) ^ 2 * Real.pi) ≤
      (b - a) * ((1 / 2 : ℝ) * Real.exp (-(M ^ 2))) := by
    calc Real.exp (-(M ^ 2)) / (4 * ((k + 3 : ℕ) : ℝ) ^ 2 * Real.pi)
        = (1 / (2 * ((k + 3 : ℕ) : ℝ) ^ 2 * Real.pi)) *
            ((1 / 2 : ℝ) * Real.exp (-(M ^ 2))) := by ring
      _ ≤ (b - a) * ((1 / 2 : ℝ) * Real.exp (-(M ^ 2))) :=
          mul_le_mul_of_nonneg_right hwidth (by positivity)
  linarith

private lemma half_le_sin_of_Icc {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x / 2 ≤ Real.sin x := by
  rcases hx0.eq_or_lt with rfl | hpos
  · simp
  · have hcube := Real.sin_gt_sub_cube hpos
    have hsq : x ^ 2 ≤ 1 := by nlinarith
    have h3 : x ^ 3 ≤ x := by nlinarith
    linarith

private lemma exp_gap_ge_pow_four (k : ℕ) :
    (((k + 3 : ℕ) : ℝ) ^ 4) ≤
      Real.exp ((((k + 2 : ℕ) : ℝ) * Real.pi) ^ 4 - (((k + 3 : ℕ) : ℝ) * Real.pi) ^ 2) := by
  set n : ℝ := (k : ℝ)
  have hn : 0 ≤ n := Nat.cast_nonneg k
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hm : (6 : ℝ) ≤ (n + 2) * Real.pi := by nlinarith
  have hm2 : (36 : ℝ) ≤ ((n + 2) * Real.pi) ^ 2 := by nlinarith
  have hlin : n + 3 ≤ 2 * ((n + 2) * Real.pi) := by nlinarith
  have hcomp1 : ((n + 3) * Real.pi) ^ 2 ≤ 4 * ((n + 2) * Real.pi) ^ 2 := by nlinarith
  have hcomp2 : 2 * (n + 3) ^ 2 ≤ 8 * ((n + 2) * Real.pi) ^ 2 := by nlinarith
  set E : ℝ := (((k + 2 : ℕ) : ℝ) * Real.pi) ^ 4 - (((k + 3 : ℕ) : ℝ) * Real.pi) ^ 2
  have hE : 2 * ((k + 3 : ℕ) : ℝ) ^ 2 ≤ E := by
    have hE' : E = ((n + 2) * Real.pi) ^ 4 - ((n + 3) * Real.pi) ^ 2 := by
      simp only [E, n, Nat.cast_add, Nat.cast_ofNat]
    have hcast : ((k + 3 : ℕ) : ℝ) = n + 3 := by simp [n]
    rw [hE', hcast]
    nlinarith
  have hhalf : ((k + 3 : ℕ) : ℝ) ^ 2 ≤ Real.exp (E / 2) := by
    linarith [Real.add_one_le_exp (E / 2)]
  calc (((k + 3 : ℕ) : ℝ) ^ 4)
      = (((k + 3 : ℕ) : ℝ) ^ 2) ^ 2 := by ring
    _ ≤ (Real.exp (E / 2)) ^ 2 := pow_le_pow_left₀ (by positivity) hhalf 2
    _ = Real.exp E := by rw [sq, ← Real.exp_add]; ring_nf

/-- **Disproof of literal Proposition 2.2 (i)** (`Z_SES_and_EEF_2021.tex` lines 180–183):
without a finite-order curvature-vanishing hypothesis at the undulation point $s = 0$, the
rotated tangent line `evolutoidLine α flatAsymptoteCurve 0` is **not** an asymptote of
`evolutoid α flatAsymptoteCurve` as $s \to 0$, for any $\alpha \in (0, \pi)$. -/
theorem errata_prop_2_2_i_flat_undulation_not_asymptote {α : ℝ}
    (hα0 : 0 < α) (hαπ : α < Real.pi) :
    ¬ IsAsymptoteAt (evolutoidLine α flatAsymptoteCurve 0) (evolutoid α flatAsymptoteCurve) 0 := by
  intro hasymp
  have hsin_pos : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα0 hαπ
  have hlim : Tendsto
      (fun k : ℕ ↦ Metric.infDist (evolutoid α flatAsymptoteCurve (sampleSeq k))
        (evolutoidLine α flatAsymptoteCurve 0))
      atTop (𝓝 0) :=
    ((isAsymptoteAt_def _ _ _).mp hasymp).2.comp tendsto_sampleSeq
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds zero_lt_one))
  let k : ℕ := max N (Nat.ceil (24 * Real.pi / Real.sin α))
  have hkN : N ≤ k := le_max_left _ _
  have hlt1 : Metric.infDist (evolutoid α flatAsymptoteCurve (sampleSeq k))
      (evolutoidLine α flatAsymptoteCurve 0) < 1 := hN k hkN
  have hθ_ge := flatAsymptoteAngle_sampleSeq_ge k
  have hθ_le := flatAsymptoteAngle_sampleSeq_le k
  have hθ_nn : 0 ≤ flatAsymptoteAngle (sampleSeq k) := le_trans (by positivity) hθ_ge
  have hsin_θ : flatAsymptoteAngle (sampleSeq k) / 2 ≤
      Real.sin (flatAsymptoteAngle (sampleSeq k)) :=
    half_le_sin_of_Icc hθ_nn (by linarith)
  have hterm :
      (Real.sin α / (8 * Real.pi)) * ((k + 3 : ℕ) : ℝ) ^ 2 ≤
        radiusOfCurvature flatAsymptoteCurve (sampleSeq k) * Real.sin α *
          Real.sin (flatAsymptoteAngle (sampleSeq k)) := by
    rw [radiusOfCurvature_sampleSeq k]
    set A : ℝ := (((k + 2 : ℕ) : ℝ) * Real.pi) ^ 4
    set B : ℝ := (((k + 3 : ℕ) : ℝ) * Real.pi) ^ 2
    have hden_pos : 0 < 8 * ((k + 3 : ℕ) : ℝ) ^ 2 * Real.pi := by positivity
    calc (Real.sin α / (8 * Real.pi)) * ((k + 3 : ℕ) : ℝ) ^ 2
        = Real.sin α * ((((k + 3 : ℕ) : ℝ) ^ 4) / (8 * ((k + 3 : ℕ) : ℝ) ^ 2 * Real.pi)) := by
          field_simp [Real.pi_pos.ne']
      _ ≤ Real.sin α * (Real.exp (A - B) / (8 * ((k + 3 : ℕ) : ℝ) ^ 2 * Real.pi)) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right (exp_gap_ge_pow_four k) hden_pos.le) hsin_pos.le
      _ = Real.exp A * Real.sin α *
            ((Real.exp (-B) / (4 * ((k + 3 : ℕ) : ℝ) ^ 2 * Real.pi)) / 2) := by
          rw [sub_eq_add_neg, Real.exp_add]; ring
      _ ≤ Real.exp A * Real.sin α * (flatAsymptoteAngle (sampleSeq k) / 2) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ Real.exp A * Real.sin α * Real.sin (flatAsymptoteAngle (sampleSeq k)) :=
          mul_le_mul_of_nonneg_left hsin_θ (by positivity)
  have hbase : |⟪flatAsymptoteCurve (sampleSeq k), normalVec α⟫_ℝ| ≤ 2 := by
    have h1 := abs_inner_flatAsymptoteCurve_le (sampleSeq_pos k).le α
    have h2 : sampleSeq k ≤ 1 := by
      rw [sampleSeq]
      exact inv_le_one_of_one_le₀ (by nlinarith [Real.pi_gt_three,
        show (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) by exact_mod_cast Nat.le_add_left 2 k])
    linarith
  have hdist_ge :
      (Real.sin α / (8 * Real.pi)) * ((k + 3 : ℕ) : ℝ) ^ 2 - 2 ≤
        Metric.infDist (evolutoid α flatAsymptoteCurve (sampleSeq k))
          (evolutoidLine α flatAsymptoteCurve 0) := by
    have h1 := abs_inner_normalVec_le_infDist α (evolutoid α flatAsymptoteCurve (sampleSeq k))
    have h2 := le_abs_self ⟪evolutoid α flatAsymptoteCurve (sampleSeq k), normalVec α⟫_ℝ
    have heq := inner_evolutoid_normalVec α (sampleSeq k)
    have h3 : -2 ≤ ⟪flatAsymptoteCurve (sampleSeq k), normalVec α⟫_ℝ := (abs_le.mp hbase).1
    linarith
  have hk_ge : 24 * Real.pi / Real.sin α ≤ (k : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right N _)
  have hk_sq : 24 * Real.pi / Real.sin α < ((k + 3 : ℕ) : ℝ) ^ 2 := by
    have hcast : ((k + 3 : ℕ) : ℝ) = (k : ℝ) + 3 := by push_cast; ring
    rw [hcast]
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have hgt3 : (3 : ℝ) < (Real.sin α / (8 * Real.pi)) * ((k + 3 : ℕ) : ℝ) ^ 2 := by
    have hc : 0 < Real.sin α / (8 * Real.pi) := div_pos hsin_pos (by positivity)
    calc (3 : ℝ) = (Real.sin α / (8 * Real.pi)) * (24 * Real.pi / Real.sin α) := by
          field_simp [hsin_pos.ne', Real.pi_pos.ne']; ring
      _ < (Real.sin α / (8 * Real.pi)) * ((k + 3 : ℕ) : ℝ) ^ 2 :=
          mul_lt_mul_of_pos_left hk_sq hc
  linarith

end DisproofProp22i

end Papers.arxiv_2107_08605
