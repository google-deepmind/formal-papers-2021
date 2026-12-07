/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raymond Centner, "Optimal Polynomial
   Approximants in $L^p$", arXiv:2112.14002v3, https://arxiv.org/abs/2112.14002. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_14002.Defs

import Mathlib.Analysis.Complex.Arg
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Optimal Polynomial Approximants in $L^p$: Non-Uniqueness in $L^1$ and $L^\infty$

This module formalizes Section 2 (Propositions 2.3 and 2.4) of Raymond Centner's paper
*Optimal Polynomial Approximants in $L^p$* (`arXiv:2112.14002v3`), proving under standard Lean
axioms that optimal polynomial approximants need not be unique in the extreme Banach spaces
$L^1(\mathbb{T})$ and $L^\infty(\mathbb{T})$:

- `lowerHalfCircle`, `halfCircleIndicatorLp`, `halfCircleDualTest`: the lower half-circle
  indicator $g(e^{it}) = \chi_{[-\pi, 0)}(t)$ and the dual test function
  $h_0(e^{it}) = \chi_{[-\pi, 0)}(t) - \chi_{[0, \pi)}(t)$ on $\mathbb{T}$.
- `norm_one_const_sub_halfCircleIndicator`, `isOPA_one_halfCircleIndicator_iff`,
  `isOPA_one_of_mem_Icc`, `exists_not_unique_isOPA_one` (Proposition 2.3): for $f \equiv 1$
  and $g = \chi_{[-\pi, 0)}$ in $L^1(\mathbb{T})$, every constant polynomial $a \in [0, 1]$
  is a $0$-th OPA achieving $\|a f - g\|_1 = 1/2$.
- `norm_sub_one_add_norm_ge_one`, `norm_sub_one_add_norm_eq_one_iff`,
  `norm_top_const_mul_one_sub_X_sub_one`, `isOPA_top_one_sub_X_iff`,
  `exists_not_unique_isOPA_top` (Proposition 2.4): for $f(z) = 1 - z$ and $g \equiv 1$ in
  $L^\infty(\mathbb{T})$, $\|a f - 1\|_\infty = |a - 1| + |a|$ for every $a \in \mathbb{C}$,
  and $a$ is a $0$-th OPA if and only if $a \in [0, 1]$.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real Polynomial

namespace Papers.arxiv_2112_14002

/-! ### Auxiliary Algebra and Circle Measure Facts -/

/-- For every $a \in \mathbb{C}$, $1 \le |a - 1| + |a|$. -/
theorem norm_sub_one_add_norm_ge_one (a : ℂ) : 1 ≤ ‖a - 1‖ + ‖a‖ := by
  have h : ‖(1 : ℂ)‖ ≤ ‖1 - a‖ + ‖a‖ := by
    simpa [sub_add_cancel] using norm_add_le (1 - a) a
  rwa [norm_one, norm_sub_rev] at h

/-- For $a \in \mathbb{C}$, $|a - 1| + |a| = 1$ if and only if $a$ is real and $a \in [0, 1]$. -/
theorem norm_sub_one_add_norm_eq_one_iff (a : ℂ) :
    ‖a - 1‖ + ‖a‖ = 1 ↔ a.im = 0 ∧ a.re ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · intro h
    have h1 : 1 - a.re ≤ ‖a - 1‖ := by
      have hre : (1 - a).re ≤ ‖1 - a‖ := Complex.re_le_norm (1 - a)
      simpa [norm_sub_rev] using hre
    have h2 : a.re ≤ ‖a‖ := Complex.re_le_norm a
    have heq1 : ‖a - 1‖ = 1 - a.re := by linarith
    have heq2 : ‖a‖ = a.re := by linarith
    have hre0 : 0 ≤ a.re := heq2 ▸ norm_nonneg a
    have hre1 : a.re ≤ 1 := by linarith [norm_nonneg (a - 1)]
    have him_sq : a.im ^ 2 = 0 := by
      have hsq : a.re ^ 2 + a.im ^ 2 = ‖a‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        ring
      rw [heq2] at hsq
      linarith
    exact ⟨sq_eq_zero_iff.mp him_sq, hre0, hre1⟩
  · rintro ⟨him, h0, h1⟩
    have ha : a = (a.re : ℂ) := Complex.ext rfl (by simp [him])
    rw [ha, show (a.re : ℂ) - 1 = ((a.re - 1 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonpos (sub_nonpos.mpr h1), abs_of_nonneg h0]
    linarith

private lemma eq_C_of_mem_polySubspace_zero {q : ℂ[X]} (hq : q ∈ polySubspace 0) :
    q = Polynomial.C (q.coeff 0) := by
  have hdeg : q.natDegree = 0 := Nat.eq_zero_of_le_zero (mem_polySubspace_iff_natDegree.mp hq)
  exact Polynomial.eq_C_of_natDegree_eq_zero hdeg

private lemma circleMeasure_eq_volume :
    circleMeasure = (volume : Measure (AddCircle (1 : ℝ))) := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  change PolydiscHardyCore.unitCircleMeasure = _
  rw [PolydiscHardyCore.unitCircleMeasure_def]
  simpa using (AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ))).symm

private lemma isOpenPosMeasure_circleMeasure : Measure.IsOpenPosMeasure circleMeasure := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  change Measure.IsOpenPosMeasure PolydiscHardyCore.unitCircleMeasure
  rw [PolydiscHardyCore.unitCircleMeasure_def]
  infer_instance

private lemma circleZ_coe_real (x : ℝ) :
    circleZ (x : AddCircle (1 : ℝ)) = Complex.exp (2 * Real.pi * Complex.I * (x : ℂ)) :=
  PolydiscHardyCore.circleChar_coe_real x

private lemma circleZ_surjective_unitSphere {w : ℂ} (hw : ‖w‖ = 1) :
    ∃ θ : AddCircle (1 : ℝ), circleZ θ = w := by
  refine ⟨((Complex.arg w / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ)), ?_⟩
  rw [circleZ_coe_real]
  have h2pi : (2 * Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast (mul_ne_zero two_ne_zero Real.pi_ne_zero)
  have hexp : 2 * (Real.pi : ℂ) * Complex.I * ((Complex.arg w / (2 * Real.pi) : ℝ) : ℂ) =
      (Complex.arg w : ℂ) * Complex.I := by
    push_cast
    field_simp [h2pi]
  rw [hexp]
  have h := Complex.norm_mul_exp_arg_mul_I w
  rw [hw, Complex.ofReal_one, one_mul] at h
  exact h

/-! ### Proposition 2.3: Non-Uniqueness in $L^1(\mathbb{T})$ -/

/-- The lower half-circle $\{e^{it} : t \in [-\pi, 0)\}$ represented on `AddCircle (1 : ℝ)` as
the image of $[-1/2, 0)$. -/
noncomputable def lowerHalfCircle : Set (AddCircle (1 : ℝ)) :=
  ((↑) : ℝ → AddCircle (1 : ℝ)) '' Set.Ico (-(1 / 2 : ℝ)) 0

/-- Definitional formula for `lowerHalfCircle`. -/
theorem lowerHalfCircle_def :
    lowerHalfCircle = ((↑) : ℝ → AddCircle (1 : ℝ)) '' Set.Ico (-(1 / 2 : ℝ)) 0 := by
  simp only [lowerHalfCircle]

private lemma circleZ_coe_real_im (x : ℝ) :
    (circleZ (x : AddCircle (1 : ℝ))).im = Real.sin (2 * Real.pi * x) := by
  rw [circleZ_coe_real]
  have hmul :
      2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hmul, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.add_im,
    Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im]
  ring

private lemma lowerHalfCircle_eq_im_neg_union :
    lowerHalfCircle =
      {θ : AddCircle (1 : ℝ) | (circleZ θ).im < 0} ∪
        {((-(1 / 2 : ℝ) : ℝ) : AddCircle (1 : ℝ))} := by
  ext θ
  induction θ using QuotientAddGroup.induction_on with | H x =>
  let y : ℝ := x - ⌊x + (1 / 2 : ℝ)⌋
  have hy_mem : y ∈ Set.Ico (-(1 / 2 : ℝ)) (1 / 2 : ℝ) := by
    constructor
    · linarith [Int.floor_le (x + (1 / 2 : ℝ))]
    · linarith [Int.lt_floor_add_one (x + (1 / 2 : ℝ))]
  have hxy : ((x : ℝ) : AddCircle (1 : ℝ)) = ((y : ℝ) : AddCircle (1 : ℝ)) := by
    rw [QuotientAddGroup.eq]
    refine ⟨-⌊x + (1 / 2 : ℝ)⌋, ?_⟩
    simp only [y, zsmul_eq_mul, mul_one, Int.cast_neg]
    ring
  rw [hxy]
  constructor
  · rintro ⟨t, ht, hty⟩
    have hteq : t = y := by
      rw [QuotientAddGroup.eq] at hty
      obtain ⟨k, hk⟩ := hty
      simp only [zsmul_eq_mul, mul_one] at hk
      have hk1 : (k : ℝ) < 1 := by linarith [ht.1, ht.2, hy_mem.1, hy_mem.2]
      have hk2 : (-1 : ℝ) < (k : ℝ) := by linarith [ht.1, ht.2, hy_mem.1, hy_mem.2]
      have hk0 : k = 0 := by
        have h1 : k < 1 := by exact_mod_cast hk1
        have h2 : (-1 : ℤ) < k := by exact_mod_cast hk2
        omega
      subst hk0
      simp only [Int.cast_zero] at hk
      linarith
    subst hteq
    rcases eq_or_lt_of_le ht.1 with hEq | hgt
    · exact Or.inr (congrArg ((↑) : ℝ → AddCircle (1 : ℝ)) hEq.symm)
    · left
      change (circleZ (y : AddCircle (1 : ℝ))).im < 0
      rw [circleZ_coe_real_im]
      have hpos : 0 < -(2 * Real.pi * y) := by nlinarith [Real.pi_pos, ht.2]
      have hlt : -(2 * Real.pi * y) < Real.pi := by nlinarith [Real.pi_pos, hgt]
      have hsin : 0 < Real.sin (-(2 * Real.pi * y)) := Real.sin_pos_of_pos_of_lt_pi hpos hlt
      rw [Real.sin_neg] at hsin
      linarith
  · rintro (him | hpt)
    · change (circleZ (y : AddCircle (1 : ℝ))).im < 0 at him
      rw [circleZ_coe_real_im] at him
      have hy_neg : y < 0 := by
        by_contra hge
        push Not at hge
        have h0 : 0 ≤ 2 * Real.pi * y := by nlinarith [Real.pi_pos, hge]
        have hpi : 2 * Real.pi * y ≤ Real.pi := by nlinarith [Real.pi_pos, hy_mem.2]
        have hnn : 0 ≤ Real.sin (2 * Real.pi * y) := Real.sin_nonneg_of_nonneg_of_le_pi h0 hpi
        linarith
      exact ⟨y, ⟨hy_mem.1, hy_neg⟩, rfl⟩
    · rw [Set.mem_singleton_iff] at hpt
      exact ⟨-(1 / 2 : ℝ), ⟨le_refl _, by norm_num⟩, hpt.symm⟩

/-- `lowerHalfCircle` is measurable on `AddCircle (1 : ℝ)`. -/
theorem measurableSet_lowerHalfCircle : MeasurableSet lowerHalfCircle := by
  rw [lowerHalfCircle_eq_im_neg_union]
  have hopen : IsOpen {θ : AddCircle (1 : ℝ) | (circleZ θ).im < 0} :=
    isOpen_lt (Complex.continuous_im.comp PolydiscHardyCore.continuous_circleChar) continuous_const
  exact hopen.measurableSet.union (measurableSet_singleton _)

/-- The normalized arc-length measure of `lowerHalfCircle` is $1/2$. -/
theorem circleMeasure_lowerHalfCircle : circleMeasure lowerHalfCircle = (1 / 2 : ℝ≥0∞) := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  rw [circleMeasure_eq_volume, ← (AddCircle.measurePreserving_mk (1 : ℝ) 0).map_eq,
    Measure.map_apply AddCircle.measurable_mk' measurableSet_lowerHalfCircle,
    Measure.restrict_apply (AddCircle.measurable_mk' measurableSet_lowerHalfCircle)]
  have hset :
      (((↑) : ℝ → AddCircle (1 : ℝ)) ⁻¹' lowerHalfCircle) ∩ Set.Ioc (0 : ℝ) (0 + 1) =
        Set.Ico (1 / 2 : ℝ) 1 := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioc, zero_add, Set.mem_Ico]
    constructor
    · rintro ⟨⟨y, hy, hyx⟩, hx0, hx1⟩
      rw [QuotientAddGroup.eq] at hyx
      obtain ⟨k, hk⟩ := hyx
      simp only [zsmul_eq_mul, mul_one] at hk
      have hk_gt : (0 : ℝ) < (k : ℝ) := by linarith [hy.2, hx0]
      have hk_lt : (k : ℝ) < 2 := by linarith [hy.1, hx1]
      have hk1 : k = 1 := by
        have h1 : (0 : ℤ) < k := by exact_mod_cast hk_gt
        have h2 : k < (2 : ℤ) := by exact_mod_cast hk_lt
        omega
      subst hk1
      simp only [Int.cast_one] at hk
      constructor <;> linarith [hy.1, hy.2]
    · rintro ⟨hx1, hx2⟩
      refine ⟨⟨x - 1, ⟨by linarith, by linarith⟩, ?_⟩, by linarith, hx2.le⟩
      rw [QuotientAddGroup.eq]
      refine ⟨1, ?_⟩
      simp only [zsmul_eq_mul, one_mul, Int.cast_one]
      ring
  rw [hset, Real.volume_Ico, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
    ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]

/-- The measure of the complement of `lowerHalfCircle` is $1/2$. -/
theorem circleMeasure_lowerHalfCircle_compl : circleMeasure lowerHalfCircleᶜ = (1 / 2 : ℝ≥0∞) := by
  have hadd : circleMeasure lowerHalfCircle + circleMeasure lowerHalfCircleᶜ = circleMeasure univ :=
    measure_add_measure_compl measurableSet_lowerHalfCircle
  rw [circleMeasure_lowerHalfCircle, measure_univ] at hadd
  have htop : (1 / 2 : ℝ≥0∞) ≠ ⊤ := by simp
  have h1 : (1 : ℝ≥0∞) = (1 / 2 : ℝ≥0∞) + (1 / 2 : ℝ≥0∞) := by
    rw [← ENNReal.add_div, one_add_one_eq_two, ENNReal.div_self (by norm_num) (by norm_num)]
  exact (ENNReal.add_right_inj htop).mp (hadd.trans h1)

private lemma circleMeasure_real_lowerHalfCircle :
    circleMeasure.real lowerHalfCircle = (1 / 2 : ℝ) := by
  rw [Measure.real_def, circleMeasure_lowerHalfCircle]
  simp

private lemma circleMeasure_real_lowerHalfCircle_compl :
    circleMeasure.real lowerHalfCircleᶜ = (1 / 2 : ℝ) := by
  rw [Measure.real_def, circleMeasure_lowerHalfCircle_compl]
  simp

private lemma memLp_halfCircleIndicator :
    MemLp (lowerHalfCircle.indicator (fun _ : AddCircle (1 : ℝ) ↦ (1 : ℂ))) 1 circleMeasure :=
  (memLp_const (1 : ℂ)).indicator measurableSet_lowerHalfCircle.nullMeasurableSet

/-- The indicator function $g(e^{it}) = \chi_{[-\pi, 0)}(t)$ in $L^1(\mathbb{T})$. -/
noncomputable def halfCircleIndicatorLp : LpCircle 1 :=
  memLp_halfCircleIndicator.toLp _

/-- Almost-everywhere evaluation of `halfCircleIndicatorLp`. -/
theorem halfCircleIndicatorLp_ae_eq :
    (halfCircleIndicatorLp : AddCircle (1 : ℝ) → ℂ) =ᵐ[circleMeasure]
      lowerHalfCircle.indicator (fun _ ↦ (1 : ℂ)) :=
  memLp_halfCircleIndicator.coeFn_toLp

/-- The dual test function $h_0(e^{it}) = \chi_{[-\pi, 0)}(t) - \chi_{[0, \pi)}(t)$ from
Proposition 2.3. -/
noncomputable def halfCircleDualTest (θ : AddCircle (1 : ℝ)) : ℂ :=
  lowerHalfCircle.indicator (fun _ ↦ (1 : ℂ)) θ - lowerHalfCircleᶜ.indicator (fun _ ↦ (1 : ℂ)) θ

/-- Definitional formula for `halfCircleDualTest`. -/
theorem halfCircleDualTest_def (θ : AddCircle (1 : ℝ)) :
    halfCircleDualTest θ =
      lowerHalfCircle.indicator (fun _ ↦ (1 : ℂ)) θ -
        lowerHalfCircleᶜ.indicator (fun _ ↦ (1 : ℂ)) θ := by
  simp only [halfCircleDualTest]

/-- Pointwise norm of `halfCircleDualTest` is $1$ everywhere on $\mathbb{T}$. -/
theorem norm_halfCircleDualTest (θ : AddCircle (1 : ℝ)) : ‖halfCircleDualTest θ‖ = 1 := by
  by_cases hθ : θ ∈ lowerHalfCircle
  · simp [halfCircleDualTest_def, hθ]
  · simp [halfCircleDualTest_def, hθ]

/-- The dual test function $h_0$ has mean zero on $\mathbb{T}$. -/
theorem integral_halfCircleDualTest :
    ∫ θ, halfCircleDualTest θ ∂circleMeasure = 0 := by
  have h1 : Integrable (lowerHalfCircle.indicator (fun _ : AddCircle (1 : ℝ) ↦ (1 : ℂ)))
      circleMeasure :=
    (integrable_const (1 : ℂ)).indicator measurableSet_lowerHalfCircle
  have h2 : Integrable (lowerHalfCircleᶜ.indicator (fun _ : AddCircle (1 : ℝ) ↦ (1 : ℂ)))
      circleMeasure :=
    (integrable_const (1 : ℂ)).indicator measurableSet_lowerHalfCircle.compl
  change ∫ θ, (lowerHalfCircle.indicator (fun _ ↦ (1 : ℂ)) θ -
    lowerHalfCircleᶜ.indicator (fun _ ↦ (1 : ℂ)) θ) ∂circleMeasure = 0
  rw [integral_sub h1 h2, integral_indicator_const _ measurableSet_lowerHalfCircle,
    integral_indicator_const _ measurableSet_lowerHalfCircle.compl,
    circleMeasure_real_lowerHalfCircle, circleMeasure_real_lowerHalfCircle_compl, sub_self]

/-- The duality pairing $\int_{\mathbb{T}} g h_0\,dm = 1/2$. -/
theorem integral_halfCircleIndicator_mul_dualTest :
    ∫ θ, halfCircleIndicatorLp θ * halfCircleDualTest θ ∂circleMeasure = (1 / 2 : ℂ) := by
  have hae : (fun θ ↦ halfCircleIndicatorLp θ * halfCircleDualTest θ) =ᵐ[circleMeasure]
      lowerHalfCircle.indicator (fun _ ↦ (1 : ℂ)) := by
    filter_upwards [halfCircleIndicatorLp_ae_eq] with θ hθ
    rw [hθ, halfCircleDualTest_def]
    by_cases hmem : θ ∈ lowerHalfCircle <;> simp [hmem]
  rw [integral_congr_ae hae, integral_indicator_const _ measurableSet_lowerHalfCircle,
    circleMeasure_real_lowerHalfCircle]
  norm_num

/-- Duality lower bound from Proposition 2.3: for every constant polynomial $q \in \mathcal{P}_0$,
$\|q \cdot 1 - g\|_1 \ge 1/2$. -/
theorem half_le_norm_one_sub_halfCircleIndicator {q : ℂ[X]} (hq : q ∈ polySubspace 0) :
    (1 / 2 : ℝ) ≤ ‖polyMulLp 1 (constOneLp 1) q - halfCircleIndicatorLp‖ := by
  have hqC := eq_C_of_mem_polySubspace_zero hq
  set a : ℂ := q.coeff 0
  have hmeas_h0 : AEStronglyMeasurable halfCircleDualTest circleMeasure :=
    (aestronglyMeasurable_const.indicator measurableSet_lowerHalfCircle).sub
      (aestronglyMeasurable_const.indicator measurableSet_lowerHalfCircle.compl)
  have hint_const : Integrable (fun θ ↦ a * halfCircleDualTest θ) circleMeasure :=
    ((integrable_const (1 : ℂ)).indicator measurableSet_lowerHalfCircle |>.sub
      ((integrable_const (1 : ℂ)).indicator measurableSet_lowerHalfCircle.compl)).const_mul a
  have hint_gh0 : Integrable (fun θ ↦ halfCircleIndicatorLp θ * halfCircleDualTest θ)
      circleMeasure := by
    refine (L1.integrable_coeFn halfCircleIndicatorLp).norm.mono'
      ((Lp.aestronglyMeasurable _).mul hmeas_h0) ?_
    exact Eventually.of_forall fun θ ↦ by
      rw [norm_mul, norm_halfCircleDualTest, mul_one]
  have hpair :
      ∫ θ, (polyMulLp 1 (constOneLp 1) q - halfCircleIndicatorLp) θ * halfCircleDualTest θ
        ∂circleMeasure = -(1 / 2 : ℂ) := by
    have hae : (fun θ ↦ (polyMulLp 1 (constOneLp 1) q - halfCircleIndicatorLp) θ *
          halfCircleDualTest θ) =ᵐ[circleMeasure]
        fun θ ↦ a * halfCircleDualTest θ - halfCircleIndicatorLp θ * halfCircleDualTest θ := by
      filter_upwards [Lp.coeFn_sub (polyMulLp 1 (constOneLp 1) q) halfCircleIndicatorLp,
        polyMulLp_ae_eq 1 (constOneLp 1) q, constOneLp_ae_eq 1] with θ hsub hmul h1
      rw [hsub, Pi.sub_apply, hmul, h1, hqC, Polynomial.eval_C, mul_one, sub_mul]
    rw [integral_congr_ae hae, integral_sub hint_const hint_gh0, integral_const_mul,
      integral_halfCircleDualTest, mul_zero, zero_sub,
      integral_halfCircleIndicator_mul_dualTest]
  have hle : ‖∫ θ, (polyMulLp 1 (constOneLp 1) q - halfCircleIndicatorLp) θ *
      halfCircleDualTest θ ∂circleMeasure‖ ≤
      ∫ θ, ‖(polyMulLp 1 (constOneLp 1) q - halfCircleIndicatorLp) θ‖ ∂circleMeasure := by
    calc
      ‖∫ θ, (polyMulLp 1 (constOneLp 1) q - halfCircleIndicatorLp) θ *
          halfCircleDualTest θ ∂circleMeasure‖
        ≤ ∫ θ, ‖(polyMulLp 1 (constOneLp 1) q - halfCircleIndicatorLp) θ *
            halfCircleDualTest θ‖ ∂circleMeasure := norm_integral_le_integral_norm _
      _ = ∫ θ, ‖(polyMulLp 1 (constOneLp 1) q - halfCircleIndicatorLp) θ‖ ∂circleMeasure := by
          refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
          dsimp only
          rw [norm_mul, norm_halfCircleDualTest, mul_one]
  rw [hpair, norm_neg, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num] at hle
  rwa [L1.norm_eq_integral_norm]

/-- Exact $L^1$ norm formula for constant approximants to `halfCircleIndicatorLp`:
$\|a \cdot 1 - g\|_1 = \frac{1}{2}(|a - 1| + |a|)$ for all $a \in \mathbb{C}$. -/
theorem norm_one_const_sub_halfCircleIndicator (a : ℂ) :
    ‖polyMulLp 1 (constOneLp 1) (Polynomial.C a) - halfCircleIndicatorLp‖ =
      (1 / 2 : ℝ) * (‖a - 1‖ + ‖a‖) := by
  rw [L1.norm_eq_integral_norm]
  have hae :
      (fun θ ↦ ‖(polyMulLp 1 (constOneLp 1) (Polynomial.C a) - halfCircleIndicatorLp) θ‖)
        =ᵐ[circleMeasure]
      fun θ ↦ lowerHalfCircle.indicator (fun _ ↦ ‖a - 1‖) θ +
        lowerHalfCircleᶜ.indicator (fun _ ↦ ‖a‖) θ := by
    filter_upwards [Lp.coeFn_sub (polyMulLp 1 (constOneLp 1) (Polynomial.C a))
        halfCircleIndicatorLp,
      polyMulLp_ae_eq 1 (constOneLp 1) (Polynomial.C a), constOneLp_ae_eq 1,
      halfCircleIndicatorLp_ae_eq] with θ hsub hmul h1 hg
    rw [hsub, Pi.sub_apply, hmul, h1, hg, Polynomial.eval_C, mul_one]
    by_cases hmem : θ ∈ lowerHalfCircle <;> simp [hmem]
  have hi1 : Integrable (lowerHalfCircle.indicator (fun _ : AddCircle (1 : ℝ) ↦ ‖a - 1‖))
      circleMeasure :=
    (integrable_const _).indicator measurableSet_lowerHalfCircle
  have hi2 : Integrable (lowerHalfCircleᶜ.indicator (fun _ : AddCircle (1 : ℝ) ↦ ‖a‖))
      circleMeasure :=
    (integrable_const _).indicator measurableSet_lowerHalfCircle.compl
  rw [integral_congr_ae hae, integral_add hi1 hi2,
    integral_indicator_const _ measurableSet_lowerHalfCircle,
    integral_indicator_const _ measurableSet_lowerHalfCircle.compl,
    circleMeasure_real_lowerHalfCircle, circleMeasure_real_lowerHalfCircle_compl,
    smul_eq_mul, smul_eq_mul]
  ring

/-- For every real $a \in [0, 1]$, $\|a \cdot 1 - g\|_1 = 1/2$. -/
theorem norm_one_const_sub_halfCircleIndicator_of_mem_Icc {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    ‖polyMulLp 1 (constOneLp 1) (Polynomial.C (a : ℂ)) - halfCircleIndicatorLp‖ = 1 / 2 := by
  rw [norm_one_const_sub_halfCircleIndicator,
    (norm_sub_one_add_norm_eq_one_iff (a : ℂ)).mpr ⟨by simp, by simpa using ha⟩, mul_one]

/-- Exact characterization of $0$-th OPAs for $f \equiv 1$ and $g = \chi_{[-\pi, 0)}$ in
$L^1(\mathbb{T})$: `Polynomial.C a` is a $0$-th OPA iff $a \in \mathbb{R}$ and $a \in [0, 1]$. -/
theorem isOPA_one_halfCircleIndicator_iff (a : ℂ) :
    IsOPA 1 0 (constOneLp 1) halfCircleIndicatorLp (Polynomial.C a) ↔
      a.im = 0 ∧ a.re ∈ Set.Icc (0 : ℝ) 1 := by
  rw [isOPA_iff_forall_le]
  constructor
  · rintro ⟨_, hmin⟩
    have h0 := hmin (Polynomial.C 0) (C_mem_polySubspace 0 0)
    rw [norm_one_const_sub_halfCircleIndicator, norm_one_const_sub_halfCircleIndicator] at h0
    have hle : ‖a - 1‖ + ‖a‖ ≤ 1 := by
      simp only [zero_sub, norm_neg, norm_one, norm_zero, add_zero, mul_one] at h0
      linarith
    exact (norm_sub_one_add_norm_eq_one_iff a).mp (le_antisymm hle (norm_sub_one_add_norm_ge_one a))
  · intro ha
    refine ⟨C_mem_polySubspace 0 a, fun q hq ↦ ?_⟩
    rw [norm_one_const_sub_halfCircleIndicator,
      (norm_sub_one_add_norm_eq_one_iff a).mpr ha, mul_one]
    exact half_le_norm_one_sub_halfCircleIndicator hq

/-- Every real constant $a \in [0, 1]$ is a $0$-th OPA to $g/1$ in $L^1(\mathbb{T})$. -/
theorem isOPA_one_of_mem_Icc {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    IsOPA 1 0 (constOneLp 1) halfCircleIndicatorLp (Polynomial.C (a : ℂ)) :=
  (isOPA_one_halfCircleIndicator_iff (a : ℂ)).mpr ⟨by simp, by simpa using ha⟩

/-- **Proposition 2.3**: Optimal polynomial approximants in $L^1(\mathbb{T})$ are not necessarily
unique. -/
theorem exists_not_unique_isOPA_one :
    ∃ (n : ℕ) (f g : LpCircle 1) (_ : f ≠ 0) (Q₁ Q₂ : ℂ[X]),
      Q₁ ≠ Q₂ ∧ IsOPA 1 n f g Q₁ ∧ IsOPA 1 n f g Q₂ := by
  have hf : constOneLp 1 ≠ 0 := by
    intro h
    have hn := norm_constOneLp 1
    rw [h, norm_zero] at hn
    norm_num at hn
  refine ⟨0, constOneLp 1, halfCircleIndicatorLp, hf, Polynomial.C 0, Polynomial.C 1, ?_,
    ?_, ?_⟩
  · intro h
    have := congrArg (fun p : ℂ[X] ↦ p.coeff 0) h
    simp at this
  · exact isOPA_one_of_mem_Icc ⟨le_refl 0, zero_le_one⟩
  · exact isOPA_one_of_mem_Icc ⟨zero_le_one, le_refl 1⟩

/-! ### Proposition 2.4: Non-Uniqueness in $L^\infty(\mathbb{T})$ -/

private lemma norm_le_lp_top_of_continuous_ae_eq {u : LpCircle ∞}
    {F : AddCircle (1 : ℝ) → ℂ} (hF : Continuous F)
    (hu : (u : AddCircle (1 : ℝ) → ℂ) =ᵐ[circleMeasure] F) (θ₀ : AddCircle (1 : ℝ)) :
    ‖F θ₀‖ ≤ ‖u‖ := by
  by_contra hlt
  push Not at hlt
  have hopen : IsOpen {θ : AddCircle (1 : ℝ) | ‖u‖ < ‖F θ‖} :=
    isOpen_lt continuous_const hF.norm
  have hne : ({θ : AddCircle (1 : ℝ) | ‖u‖ < ‖F θ‖}).Nonempty := ⟨θ₀, hlt⟩
  have hpos : circleMeasure {θ : AddCircle (1 : ℝ) | ‖u‖ < ‖F θ‖} ≠ 0 := by
    have : Measure.IsOpenPosMeasure circleMeasure := isOpenPosMeasure_circleMeasure
    exact hopen.measure_ne_zero circleMeasure hne
  have hu_bound : ∀ᵐ θ ∂circleMeasure, ‖u θ‖ ≤ ‖u‖ := by
    have htop : eLpNorm (u : AddCircle (1 : ℝ) → ℂ) ∞ circleMeasure =
        eLpNormEssSup (u : AddCircle (1 : ℝ) → ℂ) circleMeasure :=
      eLpNorm_exponent_top (Lp.aestronglyMeasurable u)
    have hne_top : eLpNormEssSup (u : AddCircle (1 : ℝ) → ℂ) circleMeasure ≠ ⊤ := by
      rw [← htop]
      exact Lp.eLpNorm_ne_top u
    filter_upwards [ae_le_eLpNormEssSup (f := (u : AddCircle (1 : ℝ) → ℂ)) (μ := circleMeasure)]
      with θ hθ
    rw [Lp.norm_def, htop]
    have hmono := ENNReal.toReal_mono hne_top hθ
    simpa [eNorm_eq_nnNorm] using hmono
  have hae_le : ∀ᵐ θ ∂circleMeasure, ‖F θ‖ ≤ ‖u‖ := by
    filter_upwards [hu, hu_bound] with θ h1 h2
    rwa [← h1]
  have hzero : circleMeasure {θ : AddCircle (1 : ℝ) | ‖u‖ < ‖F θ‖} = 0 := by
    have hsub : {θ : AddCircle (1 : ℝ) | ‖u‖ < ‖F θ‖} ⊆ {θ | ¬ (‖F θ‖ ≤ ‖u‖)} := fun _ h ↦
      not_le_of_gt h
    exact measure_mono_null hsub (ae_iff.mp hae_le)
  exact hpos hzero

/-- Exact $L^\infty$ norm identity from Proposition 2.4: for $f(z) = 1 - z$ and any
$a \in \mathbb{C}$, $\|a f - 1\|_\infty = |a - 1| + |a|$. -/
theorem norm_top_const_mul_one_sub_X_sub_one (a : ℂ) :
    ‖polyMulLp ∞ (polyToLp ∞ (1 - Polynomial.X)) (Polynomial.C a) - constOneLp ∞‖ =
      ‖a - 1‖ + ‖a‖ := by
  let u : LpCircle ∞ :=
    polyMulLp ∞ (polyToLp ∞ (1 - Polynomial.X)) (Polynomial.C a) - constOneLp ∞
  let F : AddCircle (1 : ℝ) → ℂ := fun θ ↦ (a - 1) - a * circleZ θ
  have hF_cont : Continuous F :=
    continuous_const.sub (continuous_const.mul PolydiscHardyCore.continuous_circleChar)
  have hu_ae : (u : AddCircle (1 : ℝ) → ℂ) =ᵐ[circleMeasure] F := by
    filter_upwards [Lp.coeFn_sub (polyMulLp ∞ (polyToLp ∞ (1 - Polynomial.X)) (Polynomial.C a))
        (constOneLp ∞),
      polyMulLp_ae_eq ∞ (polyToLp ∞ (1 - Polynomial.X)) (Polynomial.C a),
      polyToLp_ae_eq ∞ (1 - Polynomial.X), constOneLp_ae_eq ∞] with θ hsub hmul hf h1
    change ((polyMulLp ∞ (polyToLp ∞ (1 - Polynomial.X)) (Polynomial.C a) - constOneLp ∞ :
      LpCircle ∞) : AddCircle (1 : ℝ) → ℂ) θ = F θ
    simp only [F, hsub, Pi.sub_apply, hmul, hf, h1, Polynomial.eval_C, Polynomial.eval_sub,
      Polynomial.eval_one, Polynomial.eval_X]
    ring
  change ‖u‖ = ‖a - 1‖ + ‖a‖
  apply le_antisymm
  · have hbound : ∀ᵐ θ ∂circleMeasure, ‖u θ‖ ≤ ‖a - 1‖ + ‖a‖ := by
      filter_upwards [hu_ae] with θ hθ
      rw [hθ]
      calc
        ‖(a - 1) - a * circleZ θ‖ ≤ ‖a - 1‖ + ‖a * circleZ θ‖ := norm_sub_le _ _
        _ = ‖a - 1‖ + ‖a‖ := by rw [norm_mul, PolydiscHardyCore.norm_circleChar, mul_one]
    simpa using Lp.norm_le_of_ae_bound (by positivity : 0 ≤ ‖a - 1‖ + ‖a‖) hbound
  · by_cases ha0 : a = 0
    · subst ha0
      have h0 := norm_le_lp_top_of_continuous_ae_eq hF_cont hu_ae 0
      simpa [F] using h0
    · by_cases ha1 : a = 1
      · subst ha1
        have h0 := norm_le_lp_top_of_continuous_ae_eq hF_cont hu_ae 0
        simpa [F, PolydiscHardyCore.circleChar_zero] using h0
      · have ha1_ne : a - 1 ≠ 0 := sub_ne_zero.mpr ha1
        let w : ℂ := -(complexSgn (a - 1) / complexSgn a)
        have hw_norm : ‖w‖ = 1 := by
          simp only [w, norm_neg, norm_div, norm_complexSgn_of_ne_zero ha1_ne,
            norm_complexSgn_of_ne_zero ha0, div_one]
        obtain ⟨θ₀, hθ₀⟩ := circleZ_surjective_unitSphere hw_norm
        have hF_val : ‖F θ₀‖ = ‖a - 1‖ + ‖a‖ := by
          have ha_norm_ne : (‖a‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ha0)
          have ha1_norm_ne : (‖a - 1‖ : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ha1_ne)
          have hcalc : F θ₀ = (((‖a - 1‖ + ‖a‖) / ‖a - 1‖ : ℝ) : ℂ) * (a - 1) := by
            simp only [F, hθ₀, w, complexSgn_of_ne_zero ha1_ne, complexSgn_of_ne_zero ha0]
            push_cast
            field_simp [ha0, ha_norm_ne, ha1_norm_ne]
            ring
          rw [hcalc, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          field_simp [norm_ne_zero_iff.mpr ha1_ne]
        simpa [hF_val] using norm_le_lp_top_of_continuous_ae_eq hF_cont hu_ae θ₀

/-- Exact characterization of $0$-th OPAs for $f(z) = 1 - z$ and $g \equiv 1$ in
$L^\infty(\mathbb{T})$: `Polynomial.C a` is a $0$-th OPA iff $a \in \mathbb{R}$ and
$a \in [0, 1]$. -/
theorem isOPA_top_one_sub_X_iff (a : ℂ) :
    IsOPA ∞ 0 (polyToLp ∞ (1 - Polynomial.X)) (constOneLp ∞) (Polynomial.C a) ↔
      a.im = 0 ∧ a.re ∈ Set.Icc (0 : ℝ) 1 := by
  rw [isOPA_iff_forall_le]
  constructor
  · rintro ⟨_, hmin⟩
    have h0 := hmin (Polynomial.C 0) (C_mem_polySubspace 0 0)
    rw [norm_top_const_mul_one_sub_X_sub_one, norm_top_const_mul_one_sub_X_sub_one] at h0
    have hle : ‖a - 1‖ + ‖a‖ ≤ 1 := by simpa using h0
    exact (norm_sub_one_add_norm_eq_one_iff a).mp (le_antisymm hle (norm_sub_one_add_norm_ge_one a))
  · intro ha
    refine ⟨C_mem_polySubspace 0 a, fun q hq ↦ ?_⟩
    rw [eq_C_of_mem_polySubspace_zero hq, norm_top_const_mul_one_sub_X_sub_one,
      norm_top_const_mul_one_sub_X_sub_one, (norm_sub_one_add_norm_eq_one_iff a).mpr ha]
    exact norm_sub_one_add_norm_ge_one (q.coeff 0)

/-- **Proposition 2.4**: Optimal polynomial approximants in $L^\infty(\mathbb{T})$ are not
necessarily unique. -/
theorem exists_not_unique_isOPA_top :
    ∃ (n : ℕ) (f g : LpCircle ∞) (_ : f ≠ 0) (Q₁ Q₂ : ℂ[X]),
      Q₁ ≠ Q₂ ∧ IsOPA ∞ n f g Q₁ ∧ IsOPA ∞ n f g Q₂ := by
  let f : LpCircle ∞ := polyToLp ∞ (1 - Polynomial.X)
  have hf : f ≠ 0 := by
    intro hf0
    let F : AddCircle (1 : ℝ) → ℂ := fun θ ↦ 1 - circleZ θ
    have hF_cont : Continuous F := continuous_const.sub PolydiscHardyCore.continuous_circleChar
    have hf_ae : (f : AddCircle (1 : ℝ) → ℂ) =ᵐ[circleMeasure] F := by
      filter_upwards [polyToLp_ae_eq ∞ (1 - Polynomial.X)] with θ hθ
      change (polyToLp ∞ (1 - Polynomial.X) : AddCircle (1 : ℝ) → ℂ) θ = F θ
      rw [hθ]
      simp [F]
    have h2 : ‖F ((1 / 2 : ℝ) : AddCircle (1 : ℝ))‖ ≤ ‖f‖ :=
      norm_le_lp_top_of_continuous_ae_eq hF_cont hf_ae ((1 / 2 : ℝ) : AddCircle (1 : ℝ))
    have hval : F ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) = 2 := by
      simp only [F, circleZ_coe_real]
      have hmul :
          2 * (Real.pi : ℂ) * Complex.I * ((1 / 2 : ℝ) : ℂ) = (Real.pi : ℂ) * Complex.I := by
        push_cast; ring
      rw [hmul, Complex.exp_pi_mul_I]
      norm_num
    rw [hval, hf0, norm_zero] at h2
    norm_num at h2
  refine ⟨0, f, constOneLp ∞, hf, Polynomial.C 0, Polynomial.C 1, ?_, ?_, ?_⟩
  · intro h
    have := congrArg (fun p : ℂ[X] ↦ p.coeff 0) h
    simp at this
  · exact (isOPA_top_one_sub_X_iff 0).mpr ⟨by simp, by norm_num⟩
  · exact (isOPA_top_one_sub_X_iff 1).mpr ⟨by simp, by norm_num⟩

end Papers.arxiv_2112_14002
