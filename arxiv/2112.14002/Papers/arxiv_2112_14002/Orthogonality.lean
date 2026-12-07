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
public import Papers.arxiv_2112_14002.L2Theory

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Optimal Polynomial Approximants in $L^p$: Orthogonality Conditions and $L^2$ Reduction

This module formalizes Section 4 (Propositions 4.1, Remark 4.2, and Theorem 4.3) of Raymond
Centner's paper *Optimal Polynomial Approximants in $L^p$* (`arXiv:2112.14002v3`) under standard
Lean axioms (Theorem 4.5 is formalized in `Papers.«arxiv-2112.14002».HardyReduction`):

- **Proposition 4.1 (`eq_opa_iff_integral_eq_zero`)**: Shapiro's $L^p$ orthogonality
  characterization for $1 < p < \infty$, proved directly by differentiating the convex
  functional $t \mapsto \|F + t h\|_p^p$ under the integral sign.
- **Remark 4.2 (`opa_zeroFree_sphere_of_mul_eq_one`, `opa_zeroFree_sphere_of_weight_eq_zero`,
  `opa_zeroFree_closedBall_of_hardy_weight_eq_zero`)**: if $g = \{q_{n,p}[f, 1] f - 1\}^{(p-2)/2}$
  vanishes identically for $2 \le p < \infty$, then $q_{n,p}[f, 1]$ is zero-free on $\mathbb{T}$
  (and on $\overline{\mathbb{D}}$ when $f \in H^p$).
- **Theorem 4.3 (`cor4_counterexample_fg_eq_zero`, `opa_eq_opaTwo_weightMul`)**:
  a Case-1 counterexample showing that $g \not\equiv 0$ alone does not force $fg \not\equiv 0$
  (causing $q_{n,2}[fg, g]$ to be non-unique), together with the sharp repaired theorem
  $q_{n,p}[f, 1] = q_{n,2}[fg, g]$ under $fg \not\equiv 0$.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real ComplexConjugate Polynomial InnerProductSpace

namespace Papers.arxiv_2112_14002

/-! ### Helper Conversions and Measure Lemmas -/

/-- Conversion from `1 < p` to `1 < ENNReal.ofReal p`. -/
theorem one_lt_ofReal {p : ℝ} (hp1 : 1 < p) : (1 : ℝ≥0∞) < ENNReal.ofReal p := by
  rw [← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hp1

private lemma isProbabilityMeasure_circleMeasure : IsProbabilityMeasure circleMeasure := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  change IsProbabilityMeasure PolydiscHardyCore.unitCircleMeasure
  rw [PolydiscHardyCore.unitCircleMeasure_def]
  infer_instance

private lemma circleMeasure_eq_volume :
    circleMeasure = (volume : Measure (AddCircle (1 : ℝ))) := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  change PolydiscHardyCore.unitCircleMeasure = _
  rw [PolydiscHardyCore.unitCircleMeasure_def]
  simpa using (AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ))).symm

private lemma integrable_norm_rpow_of_lp {p : ℝ} (hp : 0 < p)
    (u : LpCircle (ENNReal.ofReal p)) :
    Integrable (fun θ ↦ ‖u θ‖ ^ p) circleMeasure :=
  (Lp.memLp u).integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
    |>.congr (Eventually.of_forall fun θ ↦ by simp [ENNReal.toReal_ofReal hp.le])

private lemma norm_rpow_eq_integral_norm_rpow {p : ℝ} [Fact (1 ≤ p)]
    (u : LpCircle (ENNReal.ofReal p)) :
    ‖u‖ ^ p = ∫ θ, ‖u θ‖ ^ p ∂circleMeasure := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one Fact.out
  rw [Lp.norm_def,
    eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
      (Lp.aestronglyMeasurable u),
    eLpNorm', ENNReal.toReal_ofReal hp0.le]
  have hlint : ∫⁻ θ, ‖u θ‖ₑ ^ p ∂circleMeasure =
      ENNReal.ofReal (∫ θ, ‖u θ‖ ^ p ∂circleMeasure) := by
    rw [ofReal_integral_eq_lintegral_ofReal (integrable_norm_rpow_of_lp hp0 u)
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)]
    exact lintegral_congr fun θ ↦ by
      rw [← ofReal_norm, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
  have hint_nn : 0 ≤ ∫ θ, ‖u θ‖ ^ p ∂circleMeasure :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p
  rw [hlint, ENNReal.ofReal_rpow_of_nonneg hint_nn (by positivity),
    ENNReal.toReal_ofReal (Real.rpow_nonneg hint_nn _), ← Real.rpow_mul hint_nn,
    one_div_mul_cancel hp0.ne', Real.rpow_one]

/-! ### Section 4.1: Proposition 4.1 (Orthogonality Condition in $L^p$) -/

private lemma hasDerivAt_norm_add_smul_rpow {p : ℝ} (hp1 : 1 < p) (u v : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ‖u + (s : ℂ) * v‖ ^ p)
      (p * ‖u + (t : ℂ) * v‖ ^ (p - 1) * (star (complexSgn (u + (t : ℂ) * v)) * v).re) t := by
  set w : ℂ := u + (t : ℂ) * v
  by_cases hw : w = 0
  · simp only [hw, norm_zero, complexSgn_zero, star_zero, zero_mul, Complex.zero_re, mul_zero]
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hrewrite : ∀ s : ℝ, s ≠ 0 →
        s⁻¹ • (‖u + ((t + s : ℝ) : ℂ) * v‖ ^ p - ‖w‖ ^ p) =
          (s⁻¹ * |s| ^ p) * ‖v‖ ^ p := by
      intro s _
      have heq : u + ((t + s : ℝ) : ℂ) * v = (s : ℂ) * v := by
        have : u + ((t + s : ℝ) : ℂ) * v = w + (s : ℂ) * v := by push_cast; ring
        rw [this, hw, zero_add]
      rw [heq, hw, norm_zero, Real.zero_rpow (by linarith), sub_zero, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, Real.mul_rpow (abs_nonneg s) (norm_nonneg v), smul_eq_mul]
      ring
    refine Tendsto.congr' ?_
      (show Tendsto (fun s : ℝ ↦ (s⁻¹ * |s| ^ p) * ‖v‖ ^ p) (𝓝[≠] 0) (𝓝 0) from ?_)
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact (hrewrite s hs).symm
    · have h1 : Tendsto (fun s : ℝ ↦ |s| ^ (p - 1)) (𝓝[≠] 0) (𝓝 0) := by
        have hc : Continuous (fun s : ℝ ↦ |s| ^ (p - 1)) :=
          continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)
        have h0 : |(0 : ℝ)| ^ (p - 1) = 0 := by simp [Real.zero_rpow (show p - 1 ≠ 0 by linarith)]
        exact (hc.tendsto' 0 0 h0).mono_left nhdsWithin_le_nhds
      have h2 : Tendsto (fun s : ℝ ↦ s⁻¹ * |s| ^ p) (𝓝[≠] 0) (𝓝 0) := by
        refine squeeze_zero_norm' ?_ h1
        filter_upwards [self_mem_nhdsWithin] with s hs
        rw [Real.norm_eq_abs, abs_mul, abs_inv, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg s) p)]
        have hspos : 0 < |s| := abs_pos.mpr hs
        have hpow : |s| ^ p = |s| * |s| ^ (p - 1) := by
          conv_lhs => rw [show p = 1 + (p - 1) by ring]
          rw [Real.rpow_add hspos, Real.rpow_one]
        rw [hpow, ← mul_assoc, inv_mul_cancel₀ hspos.ne', one_mul]
      simpa using h2.mul_const (‖v‖ ^ p)
  · set ψ : ℝ → ℝ := fun s ↦ ‖u‖ ^ 2 + 2 * s * (star u * v).re + s ^ 2 * ‖v‖ ^ 2
    have hψ_eq : ∀ s : ℝ, ‖u + (s : ℂ) * v‖ ^ 2 = ψ s := fun s ↦ by
      have h1 : ‖u + (s : ℂ) * v‖ ^ 2 = Complex.normSq (u + (s : ℂ) * v) :=
        (Complex.normSq_eq_norm_sq _).symm
      rw [h1, Complex.normSq_add, Complex.normSq_mul, Complex.normSq_ofReal,
        Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
      simp only [ψ, Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re,
        Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    have hψ_deriv : HasDerivAt ψ (2 * (star w * v).re) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ ‖u‖ ^ 2 + 2 * s * (star u * v).re)
          (0 + 2 * 1 * (star u * v).re) t :=
        (hasDerivAt_const t (‖u‖ ^ 2)).add
          (((hasDerivAt_id t).const_mul 2).mul_const (star u * v).re)
      have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 * ‖v‖ ^ 2) ((2 * t ^ 1) * ‖v‖ ^ 2) t :=
        (hasDerivAt_pow 2 t).mul_const (‖v‖ ^ 2)
      convert h1.add h2 using 1
      have hw_re : (star w * v).re = (star u * v).re + t * ‖v‖ ^ 2 := by
        simp only [w, star_add, star_mul, Complex.star_def, Complex.conj_ofReal, add_mul,
          Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.conj_re, Complex.conj_im, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        ring
      rw [hw_re]
      ring
    have hψ_pos : 0 < ψ t := by rw [← hψ_eq t]; exact sq_pos_of_pos (norm_pos_iff.mpr hw)
    have hcomp := (hψ_deriv.rpow_const (Or.inl hψ_pos.ne') (p := p / 2))
    have hfun_eq : (fun s : ℝ ↦ (ψ s) ^ (p / 2)) = fun s : ℝ ↦ ‖u + (s : ℂ) * v‖ ^ p := by
      funext s
      rw [← hψ_eq s, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
      congr 1; ring
    rw [hfun_eq] at hcomp
    convert hcomp using 1
    rw [← hψ_eq t, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg w), Nat.cast_ofNat,
      show (2 : ℝ) * (p / 2 - 1) = p - 2 by ring, complexSgn_of_ne_zero hw,
      star_div₀, Complex.star_def, Complex.conj_ofReal, div_mul_eq_mul_div,
      Complex.div_ofReal_re]
    have hnw : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
    have hpow : ‖w‖ ^ (p - 1) = ‖w‖ ^ (p - 2) * ‖w‖ := by
      conv_lhs => rw [show p - 1 = (p - 2) + 1 by ring]
      rw [Real.rpow_add (norm_pos_iff.mpr hw), Real.rpow_one]
    rw [hpow]
    field_simp [hnw]

private lemma measurable_complexSgn : Measurable complexSgn := by
  have heq : complexSgn = fun z : ℂ ↦ if z = 0 then 0 else z / (‖z‖ : ℂ) :=
    funext complexSgn_def
  rw [heq]
  exact Measurable.ite (measurableSet_singleton 0) measurable_const
    (measurable_id.div (Complex.measurable_ofReal.comp continuous_norm.measurable))

private lemma norm_complexSgn_le_one (z : ℂ) : ‖complexSgn z‖ ≤ 1 := by
  by_cases hz : z = 0
  · simp [hz]
  · rw [norm_complexSgn_of_ne_zero hz]

private lemma integrable_lp_deriv_bound {p : ℝ} (hp1 : 1 < p)
    (F h : LpCircle (ENNReal.ofReal p)) :
    Integrable (fun θ ↦ p * (‖F θ‖ + ‖h θ‖) ^ (p - 1) * ‖h θ‖) circleMeasure := by
  have hp0 : 0 < p := by linarith
  have hF_int := integrable_norm_rpow_of_lp hp0 F
  have hh_int := integrable_norm_rpow_of_lp hp0 h
  have hmeas : AEStronglyMeasurable (fun θ ↦ p * (‖F θ‖ + ‖h θ‖) ^ (p - 1) * ‖h θ‖)
      circleMeasure :=
    (aestronglyMeasurable_const.mul
      ((Real.continuous_rpow_const (by linarith : 0 ≤ p - 1)).comp_aestronglyMeasurable
        ((Lp.aestronglyMeasurable F).norm.add (Lp.aestronglyMeasurable h).norm))).mul
      (Lp.aestronglyMeasurable h).norm
  refine ((hF_int.add hh_int).const_mul (p * 2 ^ p)).mono' hmeas (Eventually.of_forall fun θ ↦ ?_)
  set a := ‖F θ‖
  set b := ‖h θ‖
  have ha : 0 ≤ a := norm_nonneg _
  have hb : 0 ≤ b := norm_nonneg _
  have hab : 0 ≤ a + b := add_nonneg ha hb
  rw [Real.norm_of_nonneg (by positivity)]
  have h1 : (a + b) ^ (p - 1) * b ≤ (a + b) ^ p := by
    by_cases h0 : a + b = 0
    · have hb0 : b = 0 := by linarith
      rw [hb0, mul_zero]
      exact Real.rpow_nonneg (by linarith) p
    · have hpos : 0 < a + b := lt_of_le_of_ne hab (Ne.symm h0)
      calc
        (a + b) ^ (p - 1) * b ≤ (a + b) ^ (p - 1) * (a + b) :=
          mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg hab _)
        _ = (a + b) ^ p := by
          conv_rhs => rw [show p = (p - 1) + 1 by ring]
          rw [Real.rpow_add hpos, Real.rpow_one]
  have h2 : (a + b) ^ p ≤ 2 ^ p * (a ^ p + b ^ p) := by
    have hmax : a + b ≤ 2 * max a b := by linarith [le_max_left a b, le_max_right a b]
    calc
      (a + b) ^ p ≤ (2 * max a b) ^ p := Real.rpow_le_rpow hab hmax hp0.le
      _ = 2 ^ p * (max a b) ^ p := Real.mul_rpow (by norm_num) (le_max_of_le_left ha)
      _ ≤ 2 ^ p * (a ^ p + b ^ p) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by norm_num) p)
        rcases le_total a b with hle | hle
        · rw [max_eq_right hle]; linarith [Real.rpow_nonneg ha p]
        · rw [max_eq_left hle]; linarith [Real.rpow_nonneg hb p]
  have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) hp0.le
  change p * (a + b) ^ (p - 1) * b ≤ p * 2 ^ p * (a ^ p + b ^ p)
  linarith

private lemma hasDerivAt_norm_rpow_add_smul {p : ℝ} [Fact (1 ≤ p)] (hp1 : 1 < p)
    (F h : LpCircle (ENNReal.ofReal p)) :
    HasDerivAt (fun t : ℝ ↦ ‖F + (t : ℂ) • h‖ ^ p)
      (p * ∫ θ, ‖F θ‖ ^ (p - 1) * (star (complexSgn (F θ)) * h θ).re ∂circleMeasure) 0 := by
  have hp0 : 0 < p := by linarith
  let Φ : ℝ → ℝ := fun t ↦ ∫ θ, ‖F θ + (t : ℂ) * h θ‖ ^ p ∂circleMeasure
  have hΦ_eq : ∀ t : ℝ, ‖F + (t : ℂ) • h‖ ^ p = Φ t := fun t ↦ by
    rw [norm_rpow_eq_integral_norm_rpow]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add F ((t : ℂ) • h), Lp.coeFn_smul (t : ℂ) h] with θ hadd hsmul
    rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul]
  rw [show (fun t : ℝ ↦ ‖F + (t : ℂ) • h‖ ^ p) = Φ from funext hΦ_eq]
  let F' : ℝ → AddCircle (1 : ℝ) → ℝ := fun t θ ↦
    p * ‖F θ + (t : ℂ) * h θ‖ ^ (p - 1) * (star (complexSgn (F θ + (t : ℂ) * h θ)) * h θ).re
  have hdiff := hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ)
    (s := Metric.ball (0 : ℝ) 1)
    (F := fun (t : ℝ) θ ↦ ‖F θ + (t : ℂ) * h θ‖ ^ p)
    (F' := F')
    (bound := fun θ ↦ p * (‖F θ‖ + ‖h θ‖) ^ (p - 1) * ‖h θ‖)
    (x₀ := (0 : ℝ))
    (Metric.ball_mem_nhds 0 zero_lt_one)
    (Eventually.of_forall fun t ↦
      (Real.continuous_rpow_const hp0.le).comp_aestronglyMeasurable
        ((Lp.aestronglyMeasurable F).add
          (aestronglyMeasurable_const.mul (Lp.aestronglyMeasurable h))).norm)
    (by
      simpa using integrable_norm_rpow_of_lp hp0 F)
    (by
      have h1 : AEStronglyMeasurable (fun θ ↦ ‖F θ‖ ^ (p - 1)) circleMeasure :=
        (Real.continuous_rpow_const (by linarith : 0 ≤ p - 1)).comp_aestronglyMeasurable
          (Lp.aestronglyMeasurable F).norm
      have h2 : AEStronglyMeasurable (fun θ ↦ complexSgn (F θ)) circleMeasure :=
        (measurable_complexSgn.comp_aemeasurable
          (Lp.aestronglyMeasurable F).aemeasurable).aestronglyMeasurable
      have h3 : AEStronglyMeasurable (fun θ ↦ (star (complexSgn (F θ)) * h θ).re) circleMeasure :=
        Complex.continuous_re.comp_aestronglyMeasurable
          ((continuous_star.comp_aestronglyMeasurable h2).mul (Lp.aestronglyMeasurable h))
      have hF0 : F' 0 = fun θ ↦
          p * ‖F θ‖ ^ (p - 1) * (star (complexSgn (F θ)) * h θ).re := by
        funext θ; simp [F']
      rw [hF0]
      exact (aestronglyMeasurable_const.mul h1).mul h3)
    (Eventually.of_forall fun θ t ht ↦ by
      have ht_lt : |t| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using ht
      have hw_le : ‖F θ + (t : ℂ) * h θ‖ ≤ ‖F θ‖ + ‖h θ‖ := by
        calc
          ‖F θ + (t : ℂ) * h θ‖ ≤ ‖F θ‖ + ‖(t : ℂ) * h θ‖ := norm_add_le _ _
          _ = ‖F θ‖ + |t| * ‖h θ‖ := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          _ ≤ ‖F θ‖ + 1 * ‖h θ‖ := by gcongr
          _ = ‖F θ‖ + ‖h θ‖ := by rw [one_mul]
      have hre_le : |(star (complexSgn (F θ + (t : ℂ) * h θ)) * h θ).re| ≤ ‖h θ‖ := by
        calc
          |(star (complexSgn (F θ + (t : ℂ) * h θ)) * h θ).re|
              ≤ ‖star (complexSgn (F θ + (t : ℂ) * h θ)) * h θ‖ := Complex.abs_re_le_norm _
          _ = ‖complexSgn (F θ + (t : ℂ) * h θ)‖ * ‖h θ‖ := by rw [norm_mul, norm_star]
          _ ≤ 1 * ‖h θ‖ := mul_le_mul_of_nonneg_right (norm_complexSgn_le_one _) (norm_nonneg _)
          _ = ‖h θ‖ := one_mul _
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hp0,
        abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) (p - 1))]
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (norm_nonneg _) hw_le (by linarith)) hp0.le)
        hre_le (abs_nonneg _) (by positivity))
    (integrable_lp_deriv_bound hp1 F h)
    (Eventually.of_forall fun θ t _ ↦ hasDerivAt_norm_add_smul_rpow hp1 (F θ) (h θ) t)
  simpa [F', integral_const_mul, mul_assoc] using hdiff.2

private lemma integrable_lp_ortho_integrand {p : ℝ} (hp1 : 1 < p)
    (F h : LpCircle (ENNReal.ofReal p)) :
    Integrable (fun θ ↦ ((‖F θ‖ ^ (p - 1) : ℝ) : ℂ) * complexSgn (F θ) * star (h θ))
      circleMeasure := by
  have h1 : AEStronglyMeasurable (fun θ ↦ ((‖F θ‖ ^ (p - 1) : ℝ) : ℂ)) circleMeasure :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable
      ((Real.continuous_rpow_const (by linarith : 0 ≤ p - 1)).comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable F).norm)
  have h2 : AEStronglyMeasurable (fun θ ↦ complexSgn (F θ)) circleMeasure :=
    (measurable_complexSgn.comp_aemeasurable
      (Lp.aestronglyMeasurable F).aemeasurable).aestronglyMeasurable
  have h3 : AEStronglyMeasurable (fun θ ↦ star (h θ)) circleMeasure :=
    continuous_star.comp_aestronglyMeasurable (Lp.aestronglyMeasurable h)
  have hb := (integrable_lp_deriv_bound hp1 F h).const_mul p⁻¹
  refine hb.mono' ((h1.mul h2).mul h3) (Eventually.of_forall fun θ ↦ ?_)
  rw [norm_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), norm_star]
  have hp0 : 0 < p := by linarith
  have hle1 : ‖F θ‖ ^ (p - 1) * ‖complexSgn (F θ)‖ * ‖h θ‖ ≤ ‖F θ‖ ^ (p - 1) * ‖h θ‖ := by
    calc
      ‖F θ‖ ^ (p - 1) * ‖complexSgn (F θ)‖ * ‖h θ‖
          ≤ ‖F θ‖ ^ (p - 1) * 1 * ‖h θ‖ := by
            gcongr; exact norm_complexSgn_le_one _
      _ = ‖F θ‖ ^ (p - 1) * ‖h θ‖ := by ring
  have hle2 : ‖F θ‖ ^ (p - 1) * ‖h θ‖ ≤ (‖F θ‖ + ‖h θ‖) ^ (p - 1) * ‖h θ‖ := by
    gcongr
    linarith [norm_nonneg (h θ)]
  have hinv : p⁻¹ * (p * (‖F θ‖ + ‖h θ‖) ^ (p - 1) * ‖h θ‖) =
      (‖F θ‖ + ‖h θ‖) ^ (p - 1) * ‖h θ‖ := by
    field_simp [hp0.ne']
  rw [hinv]
  exact hle1.trans hle2

private lemma lp_orthogonality_iff {p : ℝ} [Fact (1 ≤ p)] (hp1 : 1 < p)
    (F h : LpCircle (ENNReal.ofReal p)) :
    (∀ c : ℂ, ‖F‖ ≤ ‖F + c • h‖) ↔
      ∫ θ, ((‖F θ‖ ^ (p - 1) : ℝ) : ℂ) * complexSgn (F θ) * star (h θ) ∂circleMeasure = 0 := by
  have hp0 : 0 < p := by linarith
  have hre_eq : ∀ u : LpCircle (ENNReal.ofReal p),
      (∫ θ, ((‖F θ‖ ^ (p - 1) : ℝ) : ℂ) * complexSgn (F θ) * star (u θ) ∂circleMeasure).re =
        ∫ θ, ‖F θ‖ ^ (p - 1) * (star (complexSgn (F θ)) * u θ).re ∂circleMeasure := by
    intro u
    rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM
      (integrable_lp_ortho_integrand hp1 F u)]
    refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
    change (((‖F θ‖ ^ (p - 1) : ℝ) : ℂ) * complexSgn (F θ) * star (u θ)).re = _
    rw [mul_assoc, Complex.re_ofReal_mul]
    congr 1
    have hconj : star (complexSgn (F θ) * star (u θ)) = star (complexSgn (F θ)) * u θ := by
      rw [star_mul, star_star, mul_comm]
    rw [← hconj, Complex.star_def, Complex.conj_re]
  constructor
  · intro hmin
    have hre0 : ∀ u : LpCircle (ENNReal.ofReal p), (∀ t : ℝ, ‖F‖ ≤ ‖F + (t : ℂ) • u‖) →
        (∫ θ, ((‖F θ‖ ^ (p - 1) : ℝ) : ℂ) * complexSgn (F θ) * star (u θ) ∂circleMeasure).re =
          0 := by
      intro u hu
      have hloc : IsLocalMin (fun t : ℝ ↦ ‖F + (t : ℂ) • u‖ ^ p) 0 := by
        refine Filter.Eventually.of_forall fun t ↦ ?_
        simp only [Complex.ofReal_zero, zero_smul, add_zero]
        exact Real.rpow_le_rpow (norm_nonneg F) (hu t) hp0.le
      have hd := hloc.hasDerivAt_eq_zero (hasDerivAt_norm_rpow_add_smul hp1 F u)
      have hzero : ∫ θ, ‖F θ‖ ^ (p - 1) * (star (complexSgn (F θ)) * u θ).re ∂circleMeasure = 0 :=
        (mul_eq_zero.mp hd).resolve_left hp0.ne'
      rw [hre_eq u, hzero]
    have h1 := hre0 h (fun t ↦ hmin (t : ℂ))
    have h2 := hre0 (Complex.I • h) (fun t ↦ by
      rw [smul_smul]; exact hmin ((t : ℂ) * Complex.I))
    have hI : ∫ θ, ((‖F θ‖ ^ (p - 1) : ℝ) : ℂ) * complexSgn (F θ) *
        star ((Complex.I • h : LpCircle (ENNReal.ofReal p)) θ) ∂circleMeasure =
        (-Complex.I) *
          ∫ θ, ((‖F θ‖ ^ (p - 1) : ℝ) : ℂ) * complexSgn (F θ) * star (h θ) ∂circleMeasure := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_smul Complex.I h] with θ hθ
      rw [hθ, Pi.smul_apply, smul_eq_mul, star_mul, Complex.star_def, Complex.conj_I]
      ring
    rw [hI] at h2
    have him : (∫ θ, ((‖F θ‖ ^ (p - 1) : ℝ) : ℂ) * complexSgn (F θ) *
        star (h θ) ∂circleMeasure).im = 0 := by
      simpa [Complex.mul_re] using h2
    exact Complex.ext h1 him
  · intro hint c
    let u : LpCircle (ENNReal.ofReal p) := c • h
    have hint_u : ∫ θ, ((‖F θ‖ ^ (p - 1) : ℝ) : ℂ) * complexSgn (F θ) *
        star (u θ) ∂circleMeasure = 0 := by
      have hscale : ∫ θ, ((‖F θ‖ ^ (p - 1) : ℝ) : ℂ) * complexSgn (F θ) *
          star (u θ) ∂circleMeasure =
          star c * ∫ θ, ((‖F θ‖ ^ (p - 1) : ℝ) : ℂ) * complexSgn (F θ) *
            star (h θ) ∂circleMeasure := by
        rw [← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c h] with θ hθ
        rw [hθ, Pi.smul_apply, smul_eq_mul, star_mul]
        ring
      rw [hscale, hint, mul_zero]
    have hd0 : HasDerivAt (fun t : ℝ ↦ ‖F + (t : ℂ) • u‖ ^ p) 0 0 := by
      have hd := hasDerivAt_norm_rpow_add_smul hp1 F u
      rw [← hre_eq u, hint_u, Complex.zero_re, mul_zero] at hd
      exact hd
    have hconv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        (‖F + (t : ℂ) • u‖ ^ p - ‖F‖ ^ p) / t ≤ ‖F + u‖ ^ p - ‖F‖ ^ p := by
      intro t ⟨ht0, ht1⟩
      have htri : ‖F + (t : ℂ) • u‖ ≤ (1 - t) * ‖F‖ + t * ‖F + u‖ := by
        have hdecomp : F + (t : ℂ) • u = ((1 - t : ℝ) : ℂ) • F + (t : ℂ) • (F + u) := by
          rw [smul_add, ← add_assoc, ← add_smul]
          push_cast
          simp [sub_add_cancel]
        rw [hdecomp]
        calc
          ‖((1 - t : ℝ) : ℂ) • F + (t : ℂ) • (F + u)‖
              ≤ ‖((1 - t : ℝ) : ℂ) • F‖ + ‖(t : ℂ) • (F + u)‖ := norm_add_le _ _
          _ = (1 - t) * ‖F‖ + t * ‖F + u‖ := by
            rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
              Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg ht0.le]
      have hpow_le : ‖F + (t : ℂ) • u‖ ^ p ≤ (1 - t) * ‖F‖ ^ p + t * ‖F + u‖ ^ p := by
        have hc := (convexOn_rpow hp1.le).2 (show ‖F‖ ∈ Set.Ici (0 : ℝ) from norm_nonneg F)
          (show ‖F + u‖ ∈ Set.Ici (0 : ℝ) from norm_nonneg (F + u))
          (by linarith : 0 ≤ 1 - t) ht0.le (by ring : 1 - t + t = 1)
        exact (Real.rpow_le_rpow (norm_nonneg _) htri hp0.le).trans
          (by simpa [smul_eq_mul] using hc)
      rw [div_le_iff₀ ht0]
      linarith
    have htend : Tendsto (fun t : ℝ ↦ (‖F + (t : ℂ) • u‖ ^ p - ‖F‖ ^ p) / t)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hslope := (hasDerivAt_iff_tendsto_slope_zero.mp hd0).mono_left
        (nhdsWithin_mono 0 (fun t (ht : t ∈ Set.Ioi (0 : ℝ)) ↦ (Set.mem_Ioi.mp ht).ne'))
      refine hslope.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t _
      simp [smul_eq_mul, div_eq_inv_mul]
    have hle_rpow : 0 ≤ ‖F + u‖ ^ p - ‖F‖ ^ p :=
      le_of_tendsto htend (by
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
        exact hconv t ht)
    have hnorm_p : ‖F‖ ^ p ≤ ‖F + u‖ ^ p := by linarith
    exact (Real.rpow_le_rpow_iff (norm_nonneg F) (norm_nonneg (F + u)) hp0).mp hnorm_p

/-- **Proposition 4.1 (Orthogonality Condition)**: For $1 < p < \infty$, $f, g \in L^p(\mathbb{T})$
with $f \not\equiv 0$, $n \in \mathbb{N}$, and $Q \in \mathcal{P}_n$, we have $Q = q_{n,p}[f, g]$
if and only if
$\int_{\mathbb{T}} |Qf - g|^{p-1} \mathrm{sgn}(Qf - g) \overline{z^k f} \, d\theta = 0$
for all $0 \le k \le n$. -/
theorem eq_opa_iff_integral_eq_zero {p : ℝ} [Fact (1 ≤ p)] (hp1 : 1 < p) (n : ℕ)
    (f g : LpCircle (ENNReal.ofReal p)) (hf : f ≠ 0) {Q : ℂ[X]} (hQ : Q ∈ polySubspace n) :
    (∀ k ≤ n,
      ∫ θ, ((‖(polyMulLp (ENNReal.ofReal p) f Q - g : AddCircle (1 : ℝ) → ℂ) θ‖ ^ (p - 1) : ℝ) :
        ℂ) *
        complexSgn ((polyMulLp (ENNReal.ofReal p) f Q - g : AddCircle (1 : ℝ) → ℂ) θ) *
        star (circleZ θ ^ k) * star ((f : AddCircle (1 : ℝ) → ℂ) θ) ∂circleMeasure = 0) ↔
      Q = opa (ENNReal.ofReal p) (one_lt_ofReal hp1) ENNReal.ofReal_ne_top n f g hf := by
  let p' : ℝ≥0∞ := ENNReal.ofReal p
  let F : LpCircle p' := polyMulLp p' f Q - g
  have hmono_eq : ∀ k : ℕ,
      ∫ θ, ((‖F θ‖ ^ (p - 1) : ℝ) : ℂ) * complexSgn (F θ) *
        star (circleZ θ ^ k) * star (f θ) ∂circleMeasure =
      ∫ θ, ((‖F θ‖ ^ (p - 1) : ℝ) : ℂ) * complexSgn (F θ) *
        star ((polyMulLp p' f (Polynomial.X ^ k) : AddCircle (1 : ℝ) → ℂ) θ) ∂circleMeasure := by
    intro k
    refine integral_congr_ae ?_
    filter_upwards [polyMulLp_ae_eq p' f (Polynomial.X ^ k)] with θ hθ
    rw [hθ, Polynomial.eval_pow, Polynomial.eval_X, star_mul]
    ring
  rw [eq_opa_iff, isOPA_iff_forall_le]
  constructor
  · intro hint
    refine ⟨hQ, fun q hq ↦ ?_⟩
    set r : ℂ[X] := q - Q
    have hr : r ∈ polySubspace n := Submodule.sub_mem _ hq hQ
    have hr_deg : r.natDegree ≤ n := mem_polySubspace_iff_natDegree.mp hr
    have hFr : polyMulLp p' f q - g = F + polyMulLp p' f r := by
      dsimp [F, r]
      rw [map_sub]
      abel
    change ‖F‖ ≤ ‖polyMulLp p' f q - g‖
    rw [hFr]
    have hr_sum : r = ∑ k ∈ Finset.range (n + 1), r.coeff k • (Polynomial.X ^ k : ℂ[X]) := by
      have h1 := Polynomial.as_sum_range_C_mul_X_pow' (p := r) (n := n + 1)
        (Nat.lt_succ_of_le hr_deg)
      simpa [Polynomial.smul_eq_C_mul] using h1
    have hI_zero : ∫ θ, ((‖F θ‖ ^ (p - 1) : ℝ) : ℂ) * complexSgn (F θ) *
        star ((polyMulLp p' f r : AddCircle (1 : ℝ) → ℂ) θ) ∂circleMeasure = 0 := by
      have hlin : ∀ s : Finset ℕ, (∀ k ∈ s, k ≤ n) →
          ∫ θ, ((‖F θ‖ ^ (p - 1) : ℝ) : ℂ) * complexSgn (F θ) *
            star ((polyMulLp p' f (∑ k ∈ s, r.coeff k • Polynomial.X ^ k) :
              AddCircle (1 : ℝ) → ℂ) θ) ∂circleMeasure = 0 := by
        intro s
        classical
        induction s using Finset.induction_on with
        | empty =>
          intro _
          simp only [Finset.sum_empty, map_zero]
          refine (integral_congr_ae ?_).trans (integral_zero _ _)
          filter_upwards [Lp.coeFn_zero ℂ p' circleMeasure] with θ _
          simp
        | insert a s ha ih =>
          intro hs
          rw [Finset.sum_insert ha, map_add, map_smul]
          set u₁ : LpCircle p' := r.coeff a • polyMulLp p' f (Polynomial.X ^ a)
          set u₂ : LpCircle p' := polyMulLp p' f (∑ k ∈ s, r.coeff k • Polynomial.X ^ k)
          have hadd_int : ∫ θ, ((‖F θ‖ ^ (p - 1) : ℝ) : ℂ) * complexSgn (F θ) *
              star ((u₁ + u₂ : LpCircle p') θ) ∂circleMeasure =
              (∫ θ, ((‖F θ‖ ^ (p - 1) : ℝ) : ℂ) * complexSgn (F θ) *
                star (u₁ θ) ∂circleMeasure) +
              (∫ θ, ((‖F θ‖ ^ (p - 1) : ℝ) : ℂ) * complexSgn (F θ) *
                star (u₂ θ) ∂circleMeasure) := by
            rw [← integral_add (integrable_lp_ortho_integrand hp1 F u₁)
              (integrable_lp_ortho_integrand hp1 F u₂)]
            refine integral_congr_ae ?_
            filter_upwards [Lp.coeFn_add u₁ u₂] with θ hθ
            rw [hθ, Pi.add_apply, star_add, mul_add]
          have h1_zero : ∫ θ, ((‖F θ‖ ^ (p - 1) : ℝ) : ℂ) * complexSgn (F θ) *
              star (u₁ θ) ∂circleMeasure = 0 := by
            have hsc : ∫ θ, ((‖F θ‖ ^ (p - 1) : ℝ) : ℂ) * complexSgn (F θ) *
                star (u₁ θ) ∂circleMeasure =
                star (r.coeff a) * ∫ θ, ((‖F θ‖ ^ (p - 1) : ℝ) : ℂ) * complexSgn (F θ) *
                  star ((polyMulLp p' f (Polynomial.X ^ a) : AddCircle (1 : ℝ) → ℂ) θ)
                    ∂circleMeasure := by
              rw [← integral_const_mul]
              refine integral_congr_ae ?_
              filter_upwards [Lp.coeFn_smul (r.coeff a) (polyMulLp p' f (Polynomial.X ^ a))]
                with θ hθ
              dsimp [u₁]
              rw [hθ, Pi.smul_apply, smul_eq_mul, map_mul]
              ring
            have hF_ae_a : ∫ θ, ((‖F θ‖ ^ (p - 1) : ℝ) : ℂ) * complexSgn (F θ) *
                star (circleZ θ ^ a) * star (f θ) ∂circleMeasure = 0 := by
              rw [← hint a (hs a (Finset.mem_insert_self a s))]
              refine integral_congr_ae ?_
              filter_upwards [Lp.coeFn_sub (polyMulLp p' f Q) g] with θ hθ
              change ((‖(polyMulLp p' f Q - g : LpCircle p') θ‖ ^ (p - 1) : ℝ) : ℂ) *
                  complexSgn ((polyMulLp p' f Q - g : LpCircle p') θ) *
                  star (circleZ θ ^ a) * star (f θ) = _
              rw [hθ]
            rw [hsc, ← hmono_eq a, hF_ae_a, mul_zero]
          have h2_zero : ∫ θ, ((‖F θ‖ ^ (p - 1) : ℝ) : ℂ) * complexSgn (F θ) *
              star (u₂ θ) ∂circleMeasure = 0 :=
            ih fun k hk ↦ hs k (Finset.mem_insert_of_mem hk)
          rw [hadd_int, h1_zero, h2_zero, add_zero]
      rw [hr_sum]
      exact hlin (Finset.range (n + 1)) fun k hk ↦ Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simpa using (lp_orthogonality_iff hp1 F (polyMulLp p' f r)).mpr hI_zero 1
  · rintro ⟨_, hmin⟩ k hk
    have hF_eq : ∫ θ, ((‖(polyMulLp p' f Q - g : AddCircle (1 : ℝ) → ℂ) θ‖ ^ (p - 1) : ℝ) : ℂ) *
        complexSgn ((polyMulLp p' f Q - g : AddCircle (1 : ℝ) → ℂ) θ) *
        star (circleZ θ ^ k) * star (f θ) ∂circleMeasure =
      ∫ θ, ((‖F θ‖ ^ (p - 1) : ℝ) : ℂ) * complexSgn (F θ) *
        star (circleZ θ ^ k) * star (f θ) ∂circleMeasure := by
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (polyMulLp p' f Q) g] with θ hθ
      change _ = ((‖(polyMulLp p' f Q - g : LpCircle p') θ‖ ^ (p - 1) : ℝ) : ℂ) *
        complexSgn ((polyMulLp p' f Q - g : LpCircle p') θ) *
        star (circleZ θ ^ k) * star (f θ)
      rw [hθ]
    rw [hF_eq, hmono_eq k, ← lp_orthogonality_iff hp1 F (polyMulLp p' f (Polynomial.X ^ k))]
    intro c
    have hq_mem : Q + c • Polynomial.X ^ k ∈ polySubspace n :=
      Submodule.add_mem _ hQ (Submodule.smul_mem _ c (X_pow_mem_polySubspace hk))
    have hstep := hmin (Q + c • Polynomial.X ^ k) hq_mem
    have heq : polyMulLp p' f (Q + c • Polynomial.X ^ k) - g =
        F + c • polyMulLp p' f (Polynomial.X ^ k) := by
      dsimp [F]
      rw [map_add, map_smul]
      abel
    change ‖F‖ ≤ ‖polyMulLp p' f (Q + c • Polynomial.X ^ k) - g‖ at hstep
    rwa [heq] at hstep

/-! ### Section 4.2: Remark 4.2 (Zero-Freeness when the Weight Vanishes) -/

private lemma exists_circleZ_eq_of_mem_sphere {z₀ : ℂ} (hz₀ : z₀ ∈ Metric.sphere (0 : ℂ) 1) :
    ∃ t₀ : ℝ, circleZ (t₀ : AddCircle (1 : ℝ)) = z₀ := by
  have hnorm : ‖z₀‖ = 1 := by simpa using hz₀
  refine ⟨Complex.arg z₀ / (2 * Real.pi), ?_⟩
  change PolydiscHardyCore.circleChar _ = z₀
  rw [PolydiscHardyCore.circleChar_coe_real]
  have harg : 2 * (Real.pi : ℂ) * Complex.I * ((Complex.arg z₀ / (2 * Real.pi) : ℝ) : ℂ) =
      (Complex.arg z₀ : ℂ) * Complex.I := by
    push_cast
    have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by simp [Real.pi_ne_zero]
    field_simp [hpi]
  rw [harg]
  have := Complex.norm_mul_exp_arg_mul_I z₀
  simpa [hnorm] using this

private lemma norm_circleZ_sub_le (t₀ t : ℝ) :
    ‖circleZ ((t₀ + t : ℝ) : AddCircle (1 : ℝ)) - circleZ (t₀ : AddCircle (1 : ℝ))‖ ≤
      2 * Real.pi * |t| := by
  have hfac : circleZ ((t₀ + t : ℝ) : AddCircle (1 : ℝ)) - circleZ (t₀ : AddCircle (1 : ℝ)) =
      circleZ (t₀ : AddCircle (1 : ℝ)) * (circleZ (t : AddCircle (1 : ℝ)) - 1) := by
    have hadd : circleZ ((t₀ + t : ℝ) : AddCircle (1 : ℝ)) =
        circleZ (t₀ : AddCircle (1 : ℝ)) * circleZ (t : AddCircle (1 : ℝ)) := by
      rw [QuotientAddGroup.mk_add]
      exact PolydiscHardyCore.circleChar_add _ _
    rw [hadd]
    ring
  rw [hfac, norm_mul, PolydiscHardyCore.norm_circleChar, one_mul]
  change ‖PolydiscHardyCore.circleChar (t : AddCircle (1 : ℝ)) - 1‖ ≤ _
  rw [PolydiscHardyCore.circleChar_coe_real,
    show 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
  have hlip : ‖Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) - 1‖ ≤ |2 * Real.pi * t| := by
    let γ : ℝ → ℂ := fun s ↦ Complex.exp ((s : ℂ) * Complex.I)
    have hderiv : ∀ s ∈ Set.univ, HasDerivAt γ (γ s * Complex.I) s := fun s _ ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ (x : ℂ) * Complex.I) (1 * Complex.I) s :=
        (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const Complex.I
      simpa [γ] using h1.cexp
    have hbound : ∀ s ∈ Set.univ, ‖γ s * Complex.I‖ ≤ (1 : ℝ) := fun s _ ↦ by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_exp_ofReal_mul_I]
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s hs ↦ (hderiv s hs).hasDerivWithinAt) hbound convex_univ (mem_univ 0)
      (mem_univ (2 * Real.pi * t))
    simpa [γ, Real.norm_eq_abs] using hmv
  rwa [abs_mul, abs_of_pos Real.two_pi_pos] at hlip

/-- **Remark 4.2 (Core Nonvanishing on $\mathbb{T}$)**: For $2 \le p < \infty$ and
$f \in L^p(\mathbb{T})$, if $Qf = 1$ in $L^p(\mathbb{T})$ for a polynomial $Q \in \mathbb{C}[X]$,
then $Q$ has no zeros on the unit circle $\mathbb{T}$. -/
theorem opa_zeroFree_sphere_of_mul_eq_one {p : ℝ} [Fact (1 ≤ p)] (hp2 : 2 ≤ p)
    {f : LpCircle (ENNReal.ofReal p)} {Q : ℂ[X]}
    (hQf : polyMulLp (ENNReal.ofReal p) f Q = constOneLp (ENNReal.ofReal p)) :
    ZeroFreeOn (Metric.sphere (0 : ℂ) 1) Q := by
  rw [zeroFreeOn_iff]
  intro z₀ hz₀ hQ0
  obtain ⟨t₀, ht₀⟩ := exists_circleZ_eq_of_mem_sphere hz₀
  obtain ⟨Q₁, hQ_fac⟩ := Polynomial.dvd_iff_isRoot.mpr hQ0
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    Q₁.continuous.continuousOn
  set M : ℝ := max M₀ 0 + 1
  have hM_pos : 0 < M := by positivity
  have hQ₁_le : ∀ θ : AddCircle (1 : ℝ), ‖Q₁.eval (circleZ θ)‖ ≤ M := fun θ ↦ by
    have hmem : circleZ θ ∈ closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff, PolydiscHardyCore.norm_circleChar]
    exact (hM₀ _ hmem).trans (by linarith [le_max_left M₀ 0])
  set C : ℝ := 2 * Real.pi * M
  have hC_pos : 0 < C := mul_pos Real.two_pi_pos hM_pos
  have hQ_bound : ∀ x : ℝ,
      ‖Q.eval (circleZ (x : AddCircle (1 : ℝ)))‖ ≤ C * |x - t₀| := fun x ↦ by
    rw [hQ_fac, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      norm_mul, ← ht₀]
    have hsub : ‖circleZ (x : AddCircle (1 : ℝ)) - circleZ (t₀ : AddCircle (1 : ℝ))‖ ≤
        2 * Real.pi * |x - t₀| := by
      simpa [add_sub_cancel] using norm_circleZ_sub_le t₀ (x - t₀)
    have hmul := mul_le_mul hsub (hQ₁_le (x : AddCircle (1 : ℝ))) (norm_nonneg _) (by positivity)
    linarith
  have hp0 : 0 < p := by linarith
  have hf_int : Integrable (fun θ ↦ ‖f θ‖ ^ p) circleMeasure := integrable_norm_rpow_of_lp hp0 f
  have hmp : MeasurePreserving ((↑) : ℝ → AddCircle (1 : ℝ))
      (volume.restrict (Set.Ioc t₀ (t₀ + 1))) circleMeasure := by
    rw [circleMeasure_eq_volume]
    exact AddCircle.measurePreserving_mk 1 t₀
  have hpull_int : IntegrableOn (fun x : ℝ ↦ ‖f (x : AddCircle (1 : ℝ))‖ ^ p)
      (Set.Ioc t₀ (t₀ + 1)) volume :=
    hmp.integrable_comp_of_integrable hf_int
  have hae_one : ∀ᵐ θ ∂circleMeasure, Q.eval (circleZ θ) * f θ = 1 := by
    filter_upwards [polyMulLp_ae_eq (ENNReal.ofReal p) f Q,
      constOneLp_ae_eq (ENNReal.ofReal p)] with θ h1 h2
    rw [← h1, hQf, h2]
  have hae_pull : ∀ᵐ (x : ℝ) ∂(volume.restrict (Set.Ioc t₀ (t₀ + 1))),
      Q.eval (circleZ (x : AddCircle (1 : ℝ))) * f (x : AddCircle (1 : ℝ)) = 1 := by
    rw [ae_iff]
    exact hmp.quasiMeasurePreserving.preimage_null (ae_iff.mp hae_one)
  have hinv_int : IntegrableOn (fun x : ℝ ↦ (x - t₀)⁻¹) (Set.Ioc t₀ (t₀ + 1)) volume := by
    refine (hpull_int.const_mul (C ^ p)).mono'
      ((measurable_id.sub measurable_const).inv.aestronglyMeasurable) ?_
    filter_upwards [hae_pull, ae_restrict_mem measurableSet_Ioc] with x hx ⟨hxt₀, hxt₁⟩
    have hpos : 0 < x - t₀ := sub_pos.mpr hxt₀
    have hle1 : x - t₀ ≤ 1 := by linarith
    rw [Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
    have h1 : (1 : ℝ) ≤ C * (x - t₀) * ‖f (x : AddCircle (1 : ℝ))‖ := by
      have hnorm1 : ‖Q.eval (circleZ (x : AddCircle (1 : ℝ)))‖ *
          ‖f (x : AddCircle (1 : ℝ))‖ = 1 := by
        rw [← norm_mul, hx, norm_one]
      have hQb := hQ_bound x
      rw [abs_of_pos hpos] at hQb
      nlinarith [norm_nonneg (f (x : AddCircle (1 : ℝ)))]
    have h2 : (x - t₀)⁻¹ ≤ C * ‖f (x : AddCircle (1 : ℝ))‖ := by
      rw [inv_le_iff_one_le_mul₀ hpos]
      linarith
    have h3 : (x - t₀)⁻¹ ≤ (x - t₀)⁻¹ ^ p := by
      have hge1 : 1 ≤ (x - t₀)⁻¹ := one_le_inv₀ hpos |>.mpr hle1
      simpa using Real.rpow_le_rpow_of_exponent_le hge1 (by linarith : (1 : ℝ) ≤ p)
    have h4 : (x - t₀)⁻¹ ^ p ≤ C ^ p * ‖f (x : AddCircle (1 : ℝ))‖ ^ p := by
      rw [← Real.mul_rpow hC_pos.le (norm_nonneg _)]
      exact Real.rpow_le_rpow (inv_nonneg.mpr hpos.le) h2 hp0.le
    exact h3.trans h4
  have hlog_le : ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      -Real.log ε ≤ ∫ x in Set.Ioc t₀ (t₀ + 1), (x - t₀)⁻¹ := by
    intro ε hε hε1
    have hsub : Set.Ioc (t₀ + ε) (t₀ + 1) ⊆ Set.Ioc t₀ (t₀ + 1) :=
      Set.Ioc_subset_Ioc_left (by linarith)
    have hle := setIntegral_mono_set hinv_int
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
        exact inv_nonneg.mpr (sub_nonneg.mpr hx.1.le))
      (Eventually.of_forall hsub)
    have heq : ∫ x in Set.Ioc (t₀ + ε) (t₀ + 1), (x - t₀)⁻¹ = -Real.log ε := by
      rw [← intervalIntegral.integral_of_le (by linarith : t₀ + ε ≤ t₀ + 1),
        intervalIntegral.integral_comp_sub_right (fun u : ℝ ↦ u⁻¹) t₀,
        add_sub_cancel_left, add_sub_cancel_left,
        integral_inv_of_pos hε zero_lt_one, one_div, Real.log_inv]
    linarith
  set I := ∫ x in Set.Ioc t₀ (t₀ + 1), (x - t₀)⁻¹
  have hε_pos : 0 < Real.exp (-(max I 0 + 1)) := Real.exp_pos _
  have hε_le : Real.exp (-(max I 0 + 1)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith [le_max_right I 0])
  have hcontra := hlog_le _ hε_pos hε_le
  rw [Real.log_exp] at hcontra
  linarith [le_max_left I 0]

/-- **Remark 4.2 (Part 1, $L^p$ case)**: For $2 \le p < \infty$,
$f \in L^p(\mathbb{T}) \setminus \{0\}$, and $n \in \mathbb{N}$, if
$g = \{q_{n,p}[f, 1] f - 1\}^{(p-2)/2} \equiv 0$, then $q_{n,p}[f, 1]$
is zero-free on the unit circle $\mathbb{T}$. -/
theorem opa_zeroFree_sphere_of_weight_eq_zero {p : ℝ} [Fact (1 ≤ p)] (hp2 : 2 ≤ p) (n : ℕ)
    (f : LpCircle (ENNReal.ofReal p)) (hf : f ≠ 0)
    (hg : opaWeight p hp2 n f hf = 0) :
    ZeroFreeOn (Metric.sphere (0 : ℂ) 1)
      (opa (ENNReal.ofReal p) (one_lt_ofReal_of_two_le hp2) ENNReal.ofReal_ne_top n f
        (constOneLp (ENNReal.ofReal p)) hf) := by
  set Q := opa (ENNReal.ofReal p) (one_lt_ofReal_of_two_le hp2) ENNReal.ofReal_ne_top n f
    (constOneLp (ENNReal.ofReal p)) hf
  set F : LpCircle (ENNReal.ofReal p) := polyMulLp (ENNReal.ofReal p) f Q -
    constOneLp (ENNReal.ofReal p)
  have hprob : IsProbabilityMeasure circleMeasure := isProbabilityMeasure_circleMeasure
  have hae : ∀ᵐ θ ∂circleMeasure, ‖F θ‖ ^ (p - 2) = 0 := by
    filter_upwards [norm_sq_opaWeight_ae_eq hp2 n f hf,
      (show (opaWeight p hp2 n f hf : AddCircle (1 : ℝ) → ℂ) =ᵐ[circleMeasure] 0 by
        rw [hg]; exact Lp.coeFn_zero ℂ 2 circleMeasure)] with θ h1 h2
    rw [← h1, h2]
    simp
  rcases eq_or_lt_of_le hp2 with rfl | hp_gt
  · exfalso
    have hcontra : ∀ᵐ _ : AddCircle (1 : ℝ) ∂circleMeasure, False := by
      filter_upwards [hae] with θ hθ
      simp at hθ
    rw [ae_iff] at hcontra
    simp at hcontra
  · have hF0 : F = 0 := by
      apply Lp.ext
      filter_upwards [hae, Lp.coeFn_zero ℂ (ENNReal.ofReal p) circleMeasure] with θ h1 h2
      have hnorm0 : ‖F θ‖ = 0 := by
        by_contra hne
        have hpos : 0 < ‖F θ‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
        exact (Real.rpow_pos_of_pos hpos (p - 2)).ne' h1
      rw [norm_eq_zero.mp hnorm0, h2]
      rfl
    exact opa_zeroFree_sphere_of_mul_eq_one hp2 (sub_eq_zero.mp hF0)

/-- **Remark 4.2 (Part 2, $H^p$ case)**: For $2 \le p < \infty$,
$f \in H^p(\mathbb{D}) \setminus \{0\}$, and $n \in \mathbb{N}$, if
$g = \{q_{n,p}[f, 1] f - 1\}^{(p-2)/2} \equiv 0$, then $q_{n,p}[f, 1]$
is zero-free on the closed unit disk $\overline{\mathbb{D}}$. -/
theorem opa_zeroFree_closedBall_of_hardy_weight_eq_zero {p : ℝ} [Fact (1 ≤ p)] (hp2 : 2 ≤ p)
    (n : ℕ) (f : Complex.DiskHardySpace p) (hf : f ≠ 0)
    (hg : opaWeight p hp2 n (Complex.DiskHardySpace.boundaryLp p f)
      (fun h ↦ hf ((Complex.DiskHardySpace.boundaryLp p).injective (by simpa using h))) = 0) :
    ZeroFreeOn (Metric.closedBall (0 : ℂ) 1)
      (opa (ENNReal.ofReal p) (one_lt_ofReal_of_two_le hp2) ENNReal.ofReal_ne_top n
        (Complex.DiskHardySpace.boundaryLp p f) (constOneLp (ENNReal.ofReal p))
        (fun h ↦ hf ((Complex.DiskHardySpace.boundaryLp p).injective (by simpa using h)))) := by
  set f_bd := Complex.DiskHardySpace.boundaryLp p f
  have hf_bd : f_bd ≠ 0 :=
    fun h ↦ hf ((Complex.DiskHardySpace.boundaryLp p).injective (by simpa [f_bd] using h))
  set Q := opa (ENNReal.ofReal p) (one_lt_ofReal_of_two_le hp2) ENNReal.ofReal_ne_top n f_bd
    (constOneLp (ENNReal.ofReal p)) hf_bd
  have hsph : ZeroFreeOn (Metric.sphere (0 : ℂ) 1) Q :=
    opa_zeroFree_sphere_of_weight_eq_zero hp2 n f_bd hf_bd hg
  have hprob : IsProbabilityMeasure circleMeasure := isProbabilityMeasure_circleMeasure
  have hQf_bd : polyMulLp (ENNReal.ofReal p) f_bd Q = constOneLp (ENNReal.ofReal p) := by
    set F : LpCircle (ENNReal.ofReal p) := polyMulLp (ENNReal.ofReal p) f_bd Q -
      constOneLp (ENNReal.ofReal p)
    have hae : ∀ᵐ θ ∂circleMeasure, ‖F θ‖ ^ (p - 2) = 0 := by
      filter_upwards [norm_sq_opaWeight_ae_eq hp2 n f_bd hf_bd,
        (show (opaWeight p hp2 n f_bd hf_bd : AddCircle (1 : ℝ) → ℂ) =ᵐ[circleMeasure] 0 by
          rw [hg]; exact Lp.coeFn_zero ℂ 2 circleMeasure)] with θ h1 h2
      rw [← h1, h2]
      simp
    rcases eq_or_lt_of_le hp2 with rfl | hp_gt
    · exfalso
      have hcontra : ∀ᵐ _ : AddCircle (1 : ℝ) ∂circleMeasure, False := by
        filter_upwards [hae] with θ hθ
        simp at hθ
      rw [ae_iff] at hcontra
      simp at hcontra
    · apply sub_eq_zero.mp
      apply Lp.ext
      filter_upwards [hae, Lp.coeFn_zero ℂ (ENNReal.ofReal p) circleMeasure] with θ h1 h2
      have hnorm0 : ‖F θ‖ = 0 := by
        by_contra hne
        exact (Real.rpow_pos_of_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)) (p - 2)).ne' h1
      rw [norm_eq_zero.mp hnorm0, h2]
      rfl
  have hQf_hardy : polyMulHardy p Q f = constOneHardy p := by
    apply (Complex.DiskHardySpace.boundaryLp p).injective
    rw [boundaryLp_polyMulHardy, boundaryLp_constOneHardy]
    exact hQf_bd
  rw [zeroFreeOn_iff]
  intro z hz
  rcases eq_or_lt_of_le (mem_closedBall_zero_iff.mp hz) with hz_eq | hz_lt
  · exact (zeroFreeOn_iff _ _).mp hsph z (by simpa [mem_sphere_zero_iff_norm] using hz_eq)
  · have hball : z ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hz_lt
    have hev := congrArg (fun h : Complex.DiskHardySpace p ↦ h z) hQf_hardy
    rw [polyMulHardy_apply_of_mem p Q f hball, constOneHardy_apply_of_mem p hball] at hev
    exact left_ne_zero_of_mul_eq_one hev

/-! ### Section 4.3: Theorem 4.3 (Case-1 Counterexample and Sharp Repair) -/

/-- **Case-1 Counterexample to literal Theorem 4.3 (`\label{cor4}`)**: For $p = 4$, $n = 0$, and
$f = \mathbf{1}_{\{\mathrm{Im}(z) > 0\}} \in L^4(\mathbb{T}) \setminus \{0\}$, all literal
hypotheses of Theorem 4.3 hold ($2 \le 4$, $f \neq 0$, $q_{0,4}[f, 1] = 1$, and
$g = q_{0,4}[f, 1] f - 1 \neq 0$), yet $fg = 0$ in $L^2(\mathbb{T})$ and every $q \in \mathcal{P}_0$
is an $L^2$-OPA to $g / (fg)$ (so $q_{0,2}[fg, g]$ fails to be unique). -/
theorem cor4_counterexample_fg_eq_zero :
    let _ : Fact ((1 : ℝ) ≤ 4) := ⟨by norm_num⟩
    ∃ (f : LpCircle (ENNReal.ofReal 4)) (hf : f ≠ 0),
      opa (ENNReal.ofReal 4) (one_lt_ofReal_of_two_le (by norm_num)) ENNReal.ofReal_ne_top 0 f
        (constOneLp (ENNReal.ofReal 4)) hf = 1 ∧
      opaWeight 4 (by norm_num) 0 f hf ≠ 0 ∧
      opaWeightMul 4 (by norm_num) 0 f hf = 0 ∧
      ∀ q ∈ polySubspace 0,
        IsOPA 2 0 (opaWeightMul 4 (by norm_num) 0 f hf) (opaWeight 4 (by norm_num) 0 f hf) q := by
  let _ : Fact ((1 : ℝ) ≤ 4) := ⟨by norm_num⟩
  have hprob : IsProbabilityMeasure circleMeasure := isProbabilityMeasure_circleMeasure
  let A : Set (AddCircle (1 : ℝ)) := {θ | 0 < (circleZ θ).im}
  have hA_open : IsOpen A :=
    isOpen_lt continuous_const (Complex.continuous_im.comp PolydiscHardyCore.continuous_circleChar)
  have hA_meas : MeasurableSet A := hA_open.measurableSet
  have hmp : MeasurePreserving ((↑) : ℝ → AddCircle (1 : ℝ))
      (volume.restrict (Set.Ioc (0 : ℝ) (0 + 1))) circleMeasure := by
    rw [circleMeasure_eq_volume]
    exact AddCircle.measurePreserving_mk 1 0
  have hpre_A : ((↑) : ℝ → AddCircle (1 : ℝ)) ⁻¹' A ∩ Set.Ioc (0 : ℝ) 1 =
      Set.Ioo (0 : ℝ) (1 / 2) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioc, Set.mem_Ioo, A, Set.mem_ofPred_eq]
    change 0 < (PolydiscHardyCore.circleChar (x : AddCircle (1 : ℝ))).im ∧ _ ↔ _
    rw [PolydiscHardyCore.circleChar_coe_real,
      show 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      Complex.exp_ofReal_mul_I_im]
    constructor
    · rintro ⟨hsin, hx0, hx1⟩
      refine ⟨hx0, ?_⟩
      by_contra hge
      push Not at hge
      have hnonpos : Real.sin (2 * Real.pi * x) ≤ 0 := by
        have harg : 2 * Real.pi * x - Real.pi ∈ Set.Icc (0 : ℝ) Real.pi :=
          ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
        have hsin_nn := Real.sin_nonneg_of_nonneg_of_le_pi harg.1 harg.2
        have hshift : Real.sin (2 * Real.pi * x) = -Real.sin (2 * Real.pi * x - Real.pi) := by
          rw [Real.sin_sub_pi]; ring
        linarith
      linarith
    · rintro ⟨hx0, hx_half⟩
      refine ⟨Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos])
        (by nlinarith [Real.pi_pos]), hx0, by linarith⟩
  have hmeas_A : circleMeasure A = ENNReal.ofReal (1 / 2) := by
    rw [← hmp.map_eq, Measure.map_apply AddCircle.measurable_mk' hA_meas,
      Measure.restrict_apply (AddCircle.measurable_mk' hA_meas), zero_add, hpre_A,
      Real.volume_Ioo]
    norm_num
  have hmeas_Ac : circleMeasure Aᶜ = ENNReal.ofReal (1 / 2) := by
    rw [measure_compl hA_meas (measure_ne_top circleMeasure A), hprob.measure_univ, hmeas_A,
      ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]
    norm_num
  have hA_pos : 0 < circleMeasure A := by rw [hmeas_A]; exact ENNReal.ofReal_pos.mpr (by norm_num)
  have hAc_pos : 0 < circleMeasure Aᶜ := by
    rw [hmeas_Ac]; exact ENNReal.ofReal_pos.mpr (by norm_num)
  have hmem_f : MemLp (A.indicator (fun _ ↦ (1 : ℂ))) (ENNReal.ofReal 4) circleMeasure :=
    (memLp_const (1 : ℂ)).indicator hA_meas.nullMeasurableSet
  let f : LpCircle (ENNReal.ofReal 4) := hmem_f.toLp _
  have hf_ae : (f : AddCircle (1 : ℝ) → ℂ) =ᵐ[circleMeasure] A.indicator (fun _ ↦ (1 : ℂ)) :=
    hmem_f.coeFn_toLp
  have hf_ne : f ≠ 0 := by
    intro hf0
    have hzero : A.indicator (fun _ ↦ (1 : ℂ)) =ᵐ[circleMeasure] 0 := by
      filter_upwards [hf_ae, (show (f : AddCircle (1 : ℝ) → ℂ) =ᵐ[circleMeasure] 0 by
        rw [hf0]; exact Lp.coeFn_zero ℂ (ENNReal.ofReal 4) circleMeasure)] with θ h1 h2
      rw [← h1, h2]
    have hsub : A ⊆ {θ | ¬ A.indicator (fun _ ↦ (1 : ℂ)) θ = 0} := fun θ hθ ↦ by
      simp [hθ]
    have hnull : circleMeasure A = 0 := measure_mono_null hsub (ae_iff.mp hzero)
    exact hA_pos.ne' hnull
  have hopa_eq : opa (ENNReal.ofReal 4) (one_lt_ofReal_of_two_le (by norm_num))
      ENNReal.ofReal_ne_top 0 f (constOneLp (ENNReal.ofReal 4)) hf_ne = 1 := by
    rw [opa_eq_iff, isOPA_iff_forall_le]
    refine ⟨by simp, fun q hq ↦ ?_⟩
    have hdeg0 : q.natDegree = 0 := Nat.eq_zero_of_le_zero (mem_polySubspace_iff_natDegree.mp hq)
    have hqC : q = Polynomial.C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
    set c : ℂ := q.coeff 0
    have h4pos : (0 : ℝ) < 4 := by norm_num
    rw [← Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) h4pos,
      norm_rpow_eq_integral_norm_rpow, norm_rpow_eq_integral_norm_rpow]
    refine integral_mono_ae (integrable_norm_rpow_of_lp h4pos _)
      (integrable_norm_rpow_of_lp h4pos _) ?_
    filter_upwards [Lp.coeFn_sub (polyMulLp (ENNReal.ofReal 4) f 1) (constOneLp (ENNReal.ofReal 4)),
      Lp.coeFn_sub (polyMulLp (ENNReal.ofReal 4) f q) (constOneLp (ENNReal.ofReal 4)),
      polyMulLp_ae_eq (ENNReal.ofReal 4) f 1, polyMulLp_ae_eq (ENNReal.ofReal 4) f q,
      constOneLp_ae_eq (ENNReal.ofReal 4), hf_ae] with θ hs1 hsq hm1 hmq h1 hfθ
    rw [hs1, hsq, Pi.sub_apply, Pi.sub_apply, hm1, hmq, h1, hqC, Polynomial.eval_one, one_mul,
      Polynomial.eval_C, hfθ]
    by_cases hθ : θ ∈ A
    · simp only [Set.indicator_of_mem hθ, sub_self, norm_zero,
        Real.zero_rpow (by norm_num : (4 : ℝ) ≠ 0)]
      exact Real.rpow_nonneg (norm_nonneg _) 4
    · simp only [Set.indicator_of_notMem hθ, mul_zero, zero_sub, norm_neg, norm_one, le_rfl]
  have hF_ae : ((polyMulLp (ENNReal.ofReal 4) f
      (opa (ENNReal.ofReal 4) (one_lt_ofReal_of_two_le (by norm_num)) ENNReal.ofReal_ne_top 0 f
        (constOneLp (ENNReal.ofReal 4)) hf_ne) -
      constOneLp (ENNReal.ofReal 4) : LpCircle (ENNReal.ofReal 4)) : AddCircle (1 : ℝ) → ℂ)
      =ᵐ[circleMeasure] fun θ ↦ if θ ∈ A then (0 : ℂ) else -1 := by
    rw [hopa_eq, polyMulLp_one]
    filter_upwards [Lp.coeFn_sub f (constOneLp (ENNReal.ofReal 4)),
      constOneLp_ae_eq (ENNReal.ofReal 4), hf_ae] with θ hsub h1 hfθ
    rw [hsub, Pi.sub_apply, h1, hfθ]
    by_cases hθ : θ ∈ A
    · simp [hθ]
    · simp [hθ]
  have hg_ae : (opaWeight 4 (by norm_num) 0 f hf_ne : AddCircle (1 : ℝ) → ℂ) =ᵐ[circleMeasure]
      fun θ ↦ if θ ∈ A then (0 : ℂ) else -1 := by
    filter_upwards [opaWeight_ae_eq (by norm_num : (2 : ℝ) ≤ 4) 0 f hf_ne, hF_ae] with θ h1 h2
    rw [h1, h2]
    have hexp : (((4 - 2 : ℝ) / 2 : ℝ) : ℂ) = 1 := by norm_num
    rw [hexp, Complex.cpow_one]
  have hg_ne : opaWeight 4 (by norm_num) 0 f hf_ne ≠ 0 := by
    intro hg0
    have hzero : (fun θ ↦ if θ ∈ A then (0 : ℂ) else -1) =ᵐ[circleMeasure] 0 := by
      filter_upwards [hg_ae, (show (opaWeight 4 (by norm_num) 0 f hf_ne :
          AddCircle (1 : ℝ) → ℂ) =ᵐ[circleMeasure] 0 by
        rw [hg0]; exact Lp.coeFn_zero ℂ 2 circleMeasure)] with θ h1 h2
      rw [← h1, h2]
    have hsub : Aᶜ ⊆ {θ | ¬ (if θ ∈ A then (0 : ℂ) else -1) = 0} := fun θ hθ ↦ by
      have hnot : θ ∉ A := hθ
      simp [hnot]
    exact hAc_pos.ne' (measure_mono_null hsub (ae_iff.mp hzero))
  have hfg_eq : opaWeightMul 4 (by norm_num) 0 f hf_ne = 0 := by
    apply Lp.ext
    filter_upwards [opaWeightMul_ae_eq (by norm_num : (2 : ℝ) ≤ 4) 0 f hf_ne, hf_ae, hg_ae,
      Lp.coeFn_zero ℂ 2 circleMeasure] with θ h1 h2 h3 h4
    rw [h1, h2, h3, h4]
    by_cases hθ : θ ∈ A
    · simp [hθ]
    · simp [hθ]
  refine ⟨f, hf_ne, hopa_eq, hg_ne, hfg_eq, fun q hq ↦ ?_⟩
  rw [isOPA_iff_forall_le]
  refine ⟨hq, fun q' _ ↦ ?_⟩
  have hzero_mul : ∀ r : ℂ[X], polyMulLp 2 (opaWeightMul 4 (by norm_num) 0 f hf_ne) r = 0 := by
    intro r
    apply Lp.ext
    filter_upwards [polyMulLp_ae_eq 2 (opaWeightMul 4 (by norm_num) 0 f hf_ne) r,
      (show (opaWeightMul 4 (by norm_num) 0 f hf_ne : AddCircle (1 : ℝ) → ℂ) =ᵐ[circleMeasure] 0 by
        rw [hfg_eq]; exact Lp.coeFn_zero ℂ 2 circleMeasure),
      Lp.coeFn_zero ℂ 2 circleMeasure] with θ h1 h2 h3
    rw [h1, h2, h3]
    simp
  rw [hzero_mul q, hzero_mul q']

/-- **Theorem 4.3 (`\label{cor4}`, repaired)**: For $2 \le p < \infty$,
$f \in L^p(\mathbb{T}) \setminus \{0\}$, and $n \in \mathbb{N}$, let
$g = \{q_{n,p}[f, 1] f - 1\}^{(p-2)/2} \in L^2(\mathbb{T})$. Assuming the necessary uniqueness
prerequisite $fg \neq 0$ in $L^2(\mathbb{T})$ (which cannot be omitted from $g \neq 0$ alone,
as shown by `cor4_counterexample_fg_eq_zero`), we have
$$q_{n,p}[f, 1] = q_{n,2}[fg, g].$$ -/
theorem opa_eq_opaTwo_weightMul {p : ℝ} [Fact (1 ≤ p)] (hp2 : 2 ≤ p) (n : ℕ)
    (f : LpCircle (ENNReal.ofReal p)) (hf : f ≠ 0)
    (hfg : opaWeightMul p hp2 n f hf ≠ 0) :
    opa (ENNReal.ofReal p) (one_lt_ofReal_of_two_le hp2) ENNReal.ofReal_ne_top n f
        (constOneLp (ENNReal.ofReal p)) hf =
      opaTwo n (opaWeightMul p hp2 n f hf) (opaWeight p hp2 n f hf) hfg := by
  let p' : ℝ≥0∞ := ENNReal.ofReal p
  let Q : ℂ[X] := opa p' (one_lt_ofReal_of_two_le hp2) ENNReal.ofReal_ne_top n f
    (constOneLp p') hf
  let F : LpCircle p' := polyMulLp p' f Q - constOneLp p'
  let g : LpCircle 2 := opaWeight p hp2 n f hf
  let fg : LpCircle 2 := opaWeightMul p hp2 n f hf
  have hQ_mem : Q ∈ polySubspace n :=
    opa_mem_polySubspace (one_lt_ofReal_of_two_le hp2) ENNReal.ofReal_ne_top n f (constOneLp p') hf
  change Q = opaTwo n fg g hfg
  rw [← eq_opaTwo_iff_inner_eq_zero n fg g hfg hQ_mem]
  intro k hk
  have horth_p :=
    (eq_opa_iff_integral_eq_zero (by linarith : 1 < p) n f (constOneLp p') hf hQ_mem).mpr rfl k hk
  rw [L2.inner_def, ← horth_p]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (polyMulLp 2 fg Q) g, polyMulLp_ae_eq 2 fg Q,
    polyMulLp_ae_eq 2 fg (Polynomial.X ^ k), opaWeightMul_ae_eq hp2 n f hf,
    opaWeight_mul_conj_ae_eq hp2 n f hf, Lp.coeFn_sub (polyMulLp p' f Q) (constOneLp p'),
    polyMulLp_ae_eq p' f Q, constOneLp_ae_eq p'] with θ hsub2 hQ2 hXk2 hfg_θ hgg_θ hsubp hQp h1p
  rw [RCLike.inner_apply, Complex.star_def, hsub2, Pi.sub_apply, hQ2, hXk2, hfg_θ,
    Polynomial.eval_pow, Polynomial.eval_X, map_mul, map_mul]
  have hF_θ : F θ = Q.eval (circleZ θ) * f θ - 1 := by
    dsimp only [F]
    rw [hsubp, Pi.sub_apply, hQp, h1p]
  have hgnorm : ((‖F θ‖ ^ (p - 1) : ℝ) : ℂ) * complexSgn (F θ) =
      g θ * star (g θ) * F θ := by
    rw [norm_rpow_mul_complexSgn, ← hgg_θ]
  have hF_eq : (polyMulLp p' f Q - constOneLp p' : AddCircle (1 : ℝ) → ℂ) θ = F θ := by
    dsimp only [F]
    rw [hsubp]
  change (Q.eval (circleZ θ) * (f θ * g θ) - g θ) *
      ((starRingEnd ℂ) (circleZ θ ^ k) * ((starRingEnd ℂ) (f θ) * (starRingEnd ℂ) (g θ))) =
    ((‖(polyMulLp p' f Q - constOneLp p' : AddCircle (1 : ℝ) → ℂ) θ‖ ^ (p - 1) : ℝ) : ℂ) *
      complexSgn ((polyMulLp p' f Q - constOneLp p' : AddCircle (1 : ℝ) → ℂ) θ) *
      (starRingEnd ℂ) (circleZ θ ^ k) * (starRingEnd ℂ) (f θ)
  rw [hF_eq, hgnorm, hF_θ, Complex.star_def]
  ring

end Papers.arxiv_2112_14002
