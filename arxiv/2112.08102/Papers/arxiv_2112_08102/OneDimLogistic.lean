module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olof Zetterqvist, Rebecka Jörnsten, Johan
   Jonasson, "Robust Neural Network Classification via Double Regularization", arXiv:2112.08102
   (v1), https://arxiv.org/abs/2112.08102. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Papers.arxiv_2112_08102.Defs

import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import TauCeti.Analysis.SpecialFunctions.Sigmoid

/-!
# One-Dimensional Population Logistic Regression and DRFit Theory

This module formalizes the one-dimensional theoretical results from Section 4 of
`arXiv:2112.08102v2`:

1. **Proposition 2 (`\label{prop:underestimate}`, `main.tex:292-338`)**: existence, uniqueness,
   and strict underestimation `ŝ < ŝ*` for population standard logistic regression under
   contaminated labels, plus the remark (`main.tex:318`) that label-independent mislabelling
   satisfies conditions (iii) and (iv).
2. **Proposition 3 (`\label{prop:overestimate}`, `main.tex:354-375`)**: the `[0, ∞)` density-folding
   identity, monotonicity on `[0, ∞)`, absence of finite global maximizers for `b > 1` or strict
   density asymmetry, and the constant-objective counterexample at `b = 1` with even densities.
3. **Valid Calculus Lemmas for Proposition 4 (`main.tex:396-423`)**: differentiation of
   `drfitSymmOneDimExp` in `s`, differentiation of `drfitStationaryMoment` in `b`, and strict
   positivity of `∂M/∂b` at stationary points `M(b, s) = 0` for `s > 0`, `b > 0`,
   `μ₁ ≠ Measure.dirac 0`.

All proofs use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2112_08102.hasDerivAt_logisticPopLogLik`,
  `Papers.arxiv_2112_08102.strictMono_integral_mul_tanh`,
  `Papers.arxiv_2112_08102.prop_underestimate`,
  `Papers.arxiv_2112_08102.label_independent_mislabelling_satisfies_iii_iv`
- `Papers.arxiv_2112_08102.density_folding_sigmoid_rpow`,
  `Papers.arxiv_2112_08102.drfitOneDimLogObj_monotoneOn_Ici`,
  `Papers.arxiv_2112_08102.prop_overestimate_strict`,
  `Papers.arxiv_2112_08102.prop_overestimate_b_one_symmetric_counterexample`
- `Papers.arxiv_2112_08102.hasDerivAt_drfitSymmOneDimExp`,
  `Papers.arxiv_2112_08102.hasDerivAt_drfitStationaryMoment_b`,
  `Papers.arxiv_2112_08102.drfitStationaryMoment_deriv_b_pos`

## Source correspondence

- Section 4 (`\label{section_theory}`, `main.tex:292-375,
  396-423`): Proposition 2, label-independent mislabelling remark
  (`main.tex:318`), Proposition 3, and first-order derivative
  identities for the symmetric DRFit objective.

## Formalization Notes

- Proposition 3 (`\label{prop:overestimate}`, `main.tex:354-357`) omits the boundary guard that
  either `b > 1` or the density inequalities hold strictly on a set of positive measure; at `b = 1`
  with even densities, `drfitOneDimLogObj` is constant
  (`prop_overestimate_b_one_symmetric_counterexample`, inhabited under all standing hypotheses by
  `exists_prop_overestimate_b_one_counterexample`).
- For `Proposition 4` (`\label{prop:uniqueness}`, `main.tex:385-387`), the proof steps
  (`main.tex:405-413`) omit the factor `1/2` in `M'_s(b, s)`, fold with `r(b, s, x) + r(b, s, -x)`
  instead of `r(b, s, x) - r(b, s, -x)`, and falsely conclude `M'_s(b, s) < 0` at every
  stationary point `M(b, s) = 0`; see `README.md#formalization-notes`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2112_08102

section SharedHelpers

private lemma integral_pos_of_nonneg_of_pos_on_set {μ : Measure ℝ} {S : Set ℝ}
    {f : ℝ → ℝ} (hf_int : Integrable f μ) (hf_nonneg : ∀ x, 0 ≤ f x)
    (hs_pos : ∀ x ∈ S, 0 < f x) (hμ_pos : 0 < μ S) :
    0 < ∫ x, f x ∂μ := by
  have hle : 0 ≤ ∫ x, f x ∂μ := integral_nonneg hf_nonneg
  refine lt_of_le_of_ne hle (fun hzero ↦ ?_)
  have hae : f =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hf_nonneg) hf_int).mp hzero.symm
  have hsub : S ⊆ {x : ℝ | f x ≠ 0} := fun x hx ↦ (hs_pos x hx).ne'
  have hnull : μ {x : ℝ | f x ≠ 0} = 0 := ae_iff.mp hae
  exact hμ_pos.ne' (measure_mono_null hsub hnull)

private lemma pos_measure_ne_zero_of_ne_dirac {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hne : μ ≠ Measure.dirac 0) : 0 < μ {x : ℝ | x ≠ 0} := by
  refine pos_iff_ne_zero.mpr fun hzero ↦ hne ?_
  ext s hs
  by_cases h0 : (0 : ℝ) ∈ s
  · have hsub : sᶜ ⊆ {x : ℝ | x ≠ 0} := fun x hx hxe ↦ hx (hxe ▸ h0)
    have hsc : μ sᶜ = 0 := measure_mono_null hsub hzero
    have huniv : μ s + μ sᶜ = 1 := by
      rw [← measure_union disjoint_compl_right hs.compl, union_compl_self, measure_univ]
    rw [hsc, add_zero] at huniv
    rw [huniv, Measure.dirac_apply' _ hs, Set.indicator_of_mem h0, Pi.one_apply]
  · have hsub : s ⊆ {x : ℝ | x ≠ 0} := fun x hx hxe ↦ h0 (hxe ▸ hx)
    rw [measure_mono_null hsub hzero, Measure.dirac_apply' _ hs, Set.indicator_of_notMem h0]

end SharedHelpers

section Proposition2

private lemma tanh_eq_two_mul_sigmoid_sub_one (y : ℝ) :
    Real.tanh y = 2 * Real.sigmoid (2 * y) - 1 := by
  rw [Real.tanh_eq, Real.sigmoid_def]
  have h1 : 0 < Real.exp y := Real.exp_pos y
  have h2 : 0 < 1 + Real.exp (-(2 * y)) := by positivity
  have h3 : 0 < Real.exp y + Real.exp (-y) := by positivity
  rw [Real.exp_neg]
  have he : Real.exp (-(2 * y)) = (Real.exp y)⁻¹ * (Real.exp y)⁻¹ := by
    rw [← Real.exp_neg, show -(2 * y) = -y + -y by ring, Real.exp_add, Real.exp_neg]
  rw [he]
  field_simp
  ring

private lemma continuous_tanh : Continuous Real.tanh := by
  have heq : Real.tanh = fun y ↦ 2 * Real.sigmoid (2 * y) - 1 :=
    funext tanh_eq_two_mul_sigmoid_sub_one
  rw [heq]
  fun_prop

private lemma tanh_strictMono : StrictMono Real.tanh := by
  intro a b hab
  simp only [tanh_eq_two_mul_sigmoid_sub_one]
  linarith [Real.sigmoid_strictMono (by linarith : 2 * a < 2 * b)]

private lemma abs_tanh_lt_one (y : ℝ) : |Real.tanh y| < 1 := by
  rw [tanh_eq_two_mul_sigmoid_sub_one, abs_lt]
  constructor <;> linarith [Real.sigmoid_pos (2 * y), Real.sigmoid_lt_one (2 * y)]

private lemma tendsto_tanh_atTop : Tendsto Real.tanh atTop (𝓝 1) := by
  have heq : Real.tanh = fun y ↦ 2 * Real.sigmoid (2 * y) - 1 :=
    funext tanh_eq_two_mul_sigmoid_sub_one
  rw [heq]
  have hmul : Tendsto (fun y : ℝ ↦ 2 * y) atTop atTop :=
    tendsto_id.const_mul_atTop zero_lt_two
  have hlim : Tendsto (fun y : ℝ ↦ 2 * Real.sigmoid (2 * y) - 1) atTop (𝓝 (2 * 1 - 1)) :=
    ((Real.tendsto_sigmoid_atTop.comp hmul).const_mul 2).sub_const 1
  norm_num at hlim
  exact hlim

private lemma tendsto_tanh_atBot : Tendsto Real.tanh atBot (𝓝 (-1)) := by
  have heq : Real.tanh = fun y ↦ 2 * Real.sigmoid (2 * y) - 1 :=
    funext tanh_eq_two_mul_sigmoid_sub_one
  rw [heq]
  have hmul : Tendsto (fun y : ℝ ↦ 2 * y) atBot atBot :=
    tendsto_id.const_mul_atBot zero_lt_two
  have hlim : Tendsto (fun y : ℝ ↦ 2 * Real.sigmoid (2 * y) - 1) atBot (𝓝 (2 * 0 - 1)) :=
    ((Real.tendsto_sigmoid_atBot.comp hmul).const_mul 2).sub_const 1
  simpa using hlim

private lemma abs_log_exp_add_exp_neg_le (u : ℝ) :
    |Real.log (Real.exp u + Real.exp (-u))| ≤ |u| + Real.log 2 := by
  have hpos : 0 < Real.exp u + Real.exp (-u) := by positivity
  have hlow : 1 ≤ Real.exp u + Real.exp (-u) := by
    have h1 : 1 ≤ Real.exp |u| := Real.one_le_exp (abs_nonneg u)
    rcases le_total 0 u with hu | hu
    · rw [abs_of_nonneg hu] at h1
      linarith [Real.exp_pos (-u)]
    · rw [abs_of_nonpos hu] at h1
      linarith [Real.exp_pos u]
  have hup : Real.exp u + Real.exp (-u) ≤ 2 * Real.exp |u| := by
    have h1 : Real.exp u ≤ Real.exp |u| := Real.exp_le_exp.mpr (le_abs_self u)
    have h2 : Real.exp (-u) ≤ Real.exp |u| := Real.exp_le_exp.mpr (neg_le_abs u)
    linarith
  have hlog_nonneg : 0 ≤ Real.log (Real.exp u + Real.exp (-u)) := Real.log_nonneg hlow
  have hlog_le : Real.log (Real.exp u + Real.exp (-u)) ≤ |u| + Real.log 2 := by
    calc
      Real.log (Real.exp u + Real.exp (-u))
        ≤ Real.log (2 * Real.exp |u|) := Real.log_le_log hpos hup
      _ = Real.log 2 + Real.log (Real.exp |u|) := Real.log_mul two_ne_zero (Real.exp_pos _).ne'
      _ = |u| + Real.log 2 := by rw [Real.log_exp, add_comm]
  rwa [abs_of_nonneg hlog_nonneg]

private lemma continuous_log_exp_add_exp_neg (s : ℝ) :
    Continuous (fun x : ℝ ↦ Real.log (Real.exp (s * x) + Real.exp (-s * x))) :=
  ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).add
    (Real.continuous_exp.comp (continuous_const.mul continuous_id))).log
    (fun _ ↦ (add_pos (Real.exp_pos _) (Real.exp_pos _)).ne')

private lemma continuous_mul_tanh (s : ℝ) :
    Continuous (fun x : ℝ ↦ x * Real.tanh (s * x)) :=
  continuous_id.mul (continuous_tanh.comp (continuous_const.mul continuous_id))

private lemma integrable_log_exp_add_exp_neg {μX : Measure ℝ} [IsFiniteMeasure μX]
    (hint : Integrable id μX) (s : ℝ) :
    Integrable (fun x : ℝ ↦ Real.log (Real.exp (s * x) + Real.exp (-s * x))) μX := by
  have hbound : Integrable (fun x : ℝ ↦ |s| * |x| + Real.log 2) μX :=
    (hint.norm.const_mul |s|).add (integrable_const (Real.log 2))
  refine hbound.mono' (continuous_log_exp_add_exp_neg s).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  simpa [Real.norm_eq_abs, abs_mul, show -s * x = -(s * x) by ring] using
    abs_log_exp_add_exp_neg_le (s * x)

/-- Integrability of `x ↦ x * Real.tanh (s * x)` under `Integrable id μX`. -/
theorem integrable_mul_tanh {μX : Measure ℝ} (hint : Integrable id μX) (s : ℝ) :
    Integrable (fun x : ℝ ↦ x * Real.tanh (s * x)) μX := by
  refine hint.norm.mono' (continuous_mul_tanh s).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg x) (abs_tanh_lt_one _).le

private lemma hasDerivAt_log_exp_add_exp_neg (s x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.log (Real.exp (t * x) + Real.exp (-t * x)))
      (x * Real.tanh (s * x)) s := by
  have hd1 : HasDerivAt (fun t : ℝ ↦ Real.exp (t * x)) (x * Real.exp (s * x)) s := by
    simpa [mul_comm] using ((hasDerivAt_id s).mul_const x).exp
  have hd2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t * x)) ((-x) * Real.exp (-s * x)) s := by
    have hlin : HasDerivAt (fun t : ℝ ↦ -t * x) (-x) s := by
      simpa using ((hasDerivAt_id s).neg.mul_const x)
    simpa [mul_comm] using hlin.exp
  have hsum : HasDerivAt (fun t : ℝ ↦ Real.exp (t * x) + Real.exp (-t * x))
      (x * Real.exp (s * x) + (-x) * Real.exp (-s * x)) s := hd1.add hd2
  have hpos : Real.exp (s * x) + Real.exp (-s * x) ≠ 0 := by positivity
  convert hsum.log hpos using 1
  rw [show -s * x = -(s * x) by ring, Real.tanh_eq]
  ring

/-- Derivative of the population logistic log-likelihood `logisticPopLogLik a μX`. -/
theorem hasDerivAt_logisticPopLogLik {μX : Measure ℝ} [IsFiniteMeasure μX]
    (hint : Integrable id μX) (a s : ℝ) :
    HasDerivAt (logisticPopLogLik a μX) (a - ∫ x, x * Real.tanh (s * x) ∂μX) s := by
  have hderiv := hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Set.univ) (x₀ := s)
    (F := fun t x ↦ Real.log (Real.exp (t * x) + Real.exp (-t * x)))
    (F' := fun t x ↦ x * Real.tanh (t * x)) (bound := fun x ↦ |x|)
    univ_mem (Eventually.of_forall fun t ↦ (continuous_log_exp_add_exp_neg t).aestronglyMeasurable)
    (integrable_log_exp_add_exp_neg hint s) (continuous_mul_tanh s).aestronglyMeasurable
    (Eventually.of_forall fun x t _ ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg x) (abs_tanh_lt_one _).le)
    hint.norm (Eventually.of_forall fun x t _ ↦ hasDerivAt_log_exp_add_exp_neg t x)
  have hlin : HasDerivAt (fun t : ℝ ↦ t * a) a s := by simpa using (hasDerivAt_id s).mul_const a
  have hsub := hlin.sub hderiv.2
  refine hsub.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
  dsimp only [Pi.sub_apply]
  rw [logisticPopLogLik_def]

private lemma continuous_integral_mul_tanh {μX : Measure ℝ} (hint : Integrable id μX) :
    Continuous (fun s : ℝ ↦ ∫ x, x * Real.tanh (s * x) ∂μX) := by
  refine continuous_of_dominated (fun s ↦ (continuous_mul_tanh s).aestronglyMeasurable)
    (fun s ↦ Eventually.of_forall fun x ↦ ?_) hint.norm (Eventually.of_forall fun x ↦ ?_)
  · rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg x) (abs_tanh_lt_one _).le
  · exact continuous_const.mul (continuous_tanh.comp (continuous_id.mul continuous_const))

/-- Strict monotonicity of `s ↦ ∫ x, x * Real.tanh (s * x) ∂μX` whenever `μX {0}ᶜ > 0`, needing
only a first-moment assumption `Integrable id μX`. -/
theorem strictMono_integral_mul_tanh {μX : Measure ℝ} (hint : Integrable id μX)
    (hsupp : 0 < μX {x : ℝ | x ≠ 0}) :
    StrictMono (fun s : ℝ ↦ ∫ x, x * Real.tanh (s * x) ∂μX) := by
  intro s₁ s₂ hs
  rw [← sub_pos, ← integral_sub (integrable_mul_tanh hint s₂) (integrable_mul_tanh hint s₁)]
  refine integral_pos_of_nonneg_of_pos_on_set
    ((integrable_mul_tanh hint s₂).sub (integrable_mul_tanh hint s₁))
    (fun x ↦ sub_nonneg.mpr ?_) (fun x hx ↦ sub_pos.mpr ?_) hsupp
  · rcases lt_trichotomy x 0 with hx | rfl | hx
    · exact mul_le_mul_of_nonpos_left (tanh_strictMono.monotone (by nlinarith)) hx.le
    · simp
    · exact mul_le_mul_of_nonneg_left (tanh_strictMono.monotone (by nlinarith)) hx.le
  · rcases lt_or_gt_of_ne hx with hx | hx
    · exact mul_lt_mul_of_neg_left (tanh_strictMono (by nlinarith)) hx
    · exact mul_lt_mul_of_pos_left (tanh_strictMono (by nlinarith)) hx

private lemma tendsto_integral_mul_tanh_atTop {μX : Measure ℝ} (hint : Integrable id μX) :
    Tendsto (fun s : ℝ ↦ ∫ x, x * Real.tanh (s * x) ∂μX) atTop (𝓝 (∫ x, |x| ∂μX)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ |x|)
    (Eventually.of_forall fun s ↦ (continuous_mul_tanh s).aestronglyMeasurable)
    (Eventually.of_forall fun _ ↦ Eventually.of_forall fun x ↦ ?_) hint.norm ?_
  · rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg x) (abs_tanh_lt_one _).le
  · refine Eventually.of_forall fun x ↦ ?_
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · rw [abs_of_neg hx]
      have hcomp := tendsto_tanh_atBot.comp (tendsto_id.atTop_mul_const_of_neg hx)
      simpa using hcomp.const_mul x
    · simp
    · rw [abs_of_pos hx]
      have hcomp := tendsto_tanh_atTop.comp (tendsto_id.atTop_mul_const hx)
      simpa using hcomp.const_mul x

private lemma tendsto_integral_mul_tanh_atBot {μX : Measure ℝ} (hint : Integrable id μX) :
    Tendsto (fun s : ℝ ↦ ∫ x, x * Real.tanh (s * x) ∂μX) atBot (𝓝 (-∫ x, |x| ∂μX)) := by
  have hneg : (fun s : ℝ ↦ ∫ x, x * Real.tanh (s * x) ∂μX) =
      fun s ↦ -∫ x, x * Real.tanh ((-s) * x) ∂μX := by
    ext s
    rw [← integral_neg]
    congr 1 with x
    rw [show -s * x = -(s * x) by ring, Real.tanh_neg, mul_neg, neg_neg]
  rw [hneg]
  exact (tendsto_integral_mul_tanh_atTop hint).comp tendsto_neg_atBot_atTop |>.neg

/-- First-order characterization of global maximizers of `logisticPopLogLik a μX`. -/
theorem isMaxOn_logisticPopLogLik_iff {μX : Measure ℝ} [IsFiniteMeasure μX]
    (hint : Integrable id μX) (hsupp : 0 < μX {x : ℝ | x ≠ 0}) (a s : ℝ) :
    IsMaxOn (logisticPopLogLik a μX) Set.univ s ↔ ∫ x, x * Real.tanh (s * x) ∂μX = a := by
  constructor
  · intro hmax
    have hloc : IsLocalMax (logisticPopLogLik a μX) s := hmax.isLocalMax univ_mem
    have hd := hloc.hasDerivAt_eq_zero (hasDerivAt_logisticPopLogLik hint a s)
    linarith
  · intro heq
    have hderiv : ∀ t, deriv (logisticPopLogLik a μX) t = a - ∫ x, x * Real.tanh (t * x) ∂μX :=
      fun t ↦ (hasDerivAt_logisticPopLogLik hint a t).deriv
    have hdiff : Differentiable ℝ (logisticPopLogLik a μX) :=
      fun t ↦ (hasDerivAt_logisticPopLogLik hint a t).differentiableAt
    refine isMaxOn_univ_of_deriv hdiff.continuous.continuousAt hdiff.differentiableOn
      hdiff.differentiableOn (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · rw [hderiv t, sub_nonneg, ← heq]
      exact (strictMono_integral_mul_tanh hint hsupp).monotone ht.le
    · rw [hderiv t, sub_nonpos, ← heq]
      exact (strictMono_integral_mul_tanh hint hsupp).monotone ht.le

/-- Existence and uniqueness of the global maximizer of `logisticPopLogLik a μX` whenever
`|a| < ∫ x, |x| ∂μX`. -/
theorem existsUnique_max_logisticPopLogLik {μX : Measure ℝ} [IsFiniteMeasure μX]
    (hint : Integrable id μX) (hsupp : 0 < μX {x : ℝ | x ≠ 0}) {a : ℝ}
    (ha : |a| < ∫ x, |x| ∂μX) :
    ∃! s : ℝ, IsMaxOn (logisticPopLogLik a μX) Set.univ s := by
  let g : ℝ → ℝ := fun s ↦ ∫ x, x * Real.tanh (s * x) ∂μX
  have hcont : Continuous g := continuous_integral_mul_tanh hint
  have htop : Tendsto g atTop (𝓝 (∫ x, |x| ∂μX)) := tendsto_integral_mul_tanh_atTop hint
  have hbot : Tendsto g atBot (𝓝 (-∫ x, |x| ∂μX)) := tendsto_integral_mul_tanh_atBot hint
  have ha1 : a < ∫ x, |x| ∂μX := (abs_lt.mp ha).2
  have ha2 : -∫ x, |x| ∂μX < a := (abs_lt.mp ha).1
  obtain ⟨s₂, hs₂⟩ := (htop.eventually (lt_mem_nhds ha1)).exists
  obtain ⟨s₁, hs₁⟩ := (hbot.eventually (gt_mem_nhds ha2)).exists
  have hle : min s₁ s₂ ≤ max s₁ s₂ := min_le_max
  have hmem : a ∈ Set.Icc (g (min s₁ s₂)) (g (max s₁ s₂)) := by
    have hg1 : g (min s₁ s₂) ≤ g s₁ :=
      (strictMono_integral_mul_tanh hint hsupp).monotone (min_le_left _ _)
    have hg2 : g s₂ ≤ g (max s₁ s₂) :=
      (strictMono_integral_mul_tanh hint hsupp).monotone (le_max_right _ _)
    exact ⟨hg1.trans hs₁.le, hs₂.le.trans hg2⟩
  obtain ⟨s, -, hs⟩ := intermediate_value_Icc hle hcont.continuousOn hmem
  refine ⟨s, (isMaxOn_logisticPopLogLik_iff hint hsupp a s).mpr hs, fun s' hs' ↦ ?_⟩
  dsimp only at hs'
  rw [isMaxOn_logisticPopLogLik_iff hint hsupp a s'] at hs'
  exact (strictMono_integral_mul_tanh hint hsupp).injective (hs'.trans hs.symm)

private lemma integral_lt_integral_abs_of_Iio {μ : Measure ℝ}
    (hint : Integrable id μ) (hneg : 0 < μ (Set.Iio 0)) :
    ∫ x, x ∂μ < ∫ x, |x| ∂μ := by
  rw [← sub_pos, ← integral_sub (f := fun x : ℝ ↦ |x|) (g := fun x : ℝ ↦ x) hint.norm hint]
  refine integral_pos_of_nonneg_of_pos_on_set (hint.norm.sub hint)
    (fun x ↦ sub_nonneg.mpr (le_abs_self x)) (fun x hx ↦ ?_) hneg
  rw [mem_Iio] at hx
  rw [abs_of_neg hx]
  linarith

private lemma neg_integral_lt_integral_abs_of_Ioi {μ : Measure ℝ}
    (hint : Integrable id μ) (hpos : 0 < μ (Set.Ioi 0)) :
    -∫ x, x ∂μ < ∫ x, |x| ∂μ := by
  rw [← sub_pos, sub_neg_eq_add,
    ← integral_add (f := fun x : ℝ ↦ |x|) (g := fun x : ℝ ↦ x) hint.norm hint]
  refine integral_pos_of_nonneg_of_pos_on_set (hint.norm.add hint)
    (fun x ↦ by linarith [neg_le_abs x]) (fun x hx ↦ ?_) hpos
  rw [mem_Ioi] at hx
  rw [abs_of_pos hx]
  linarith

/-- Under `IsContaminatedBinarySetting`, the overall covariate law `μX` is a finite-first-moment
probability measure not concentrated at `0`, and the clean slope coefficient lies strictly in
`(0, ∫ x, |x| ∂μX)`. -/
theorem clean_slope_bounds_of_isContaminatedBinarySetting
    {p₁s p₀s p₁ p₀ : ℝ} {f₁s f₀s f₁ f₀ : ℝ → ℝ} {μ₁s μ₀s μ₁ μ₀ μX : Measure ℝ}
    (h : IsContaminatedBinarySetting p₁s p₀s p₁ p₀ f₁s f₀s f₁ f₀ μ₁s μ₀s μ₁ μ₀ μX) :
    IsProbabilityMeasure μX ∧ Integrable id μX ∧ 0 < μX {x : ℝ | x ≠ 0} ∧
      0 < p₁s * ∫ x, x ∂μ₁s - p₀s * ∫ x, x ∂μ₀s ∧
      p₁s * ∫ x, x ∂μ₁s - p₀s * ∫ x, x ∂μ₀s < ∫ x, |x| ∂μX := by
  rw [isContaminatedBinarySetting_def] at h
  rcases h with ⟨hp₁s, hp₀s, hp_sum, _, _, _, _, _, _, _, _, _, _, _,
    hprob₁s, hprob₀s, _, _, hint₁s, hint₀s, _, _, hμX, hm₁s, hm₀s, hIio, hIoi, _, _, _⟩
  have hprobX : IsProbabilityMeasure μX := by
    refine ⟨?_⟩
    rw [hμX, add_apply, smul_apply, smul_apply,
      hprob₁s.measure_univ, hprob₀s.measure_univ, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
      ← ENNReal.ofReal_add hp₁s.le hp₀s.le, hp_sum, ENNReal.ofReal_one]
  have hintX : Integrable id μX := by
    rw [hμX]
    exact (hint₁s.smul_measure ENNReal.ofReal_ne_top).add_measure
      (hint₀s.smul_measure ENNReal.ofReal_ne_top)
  have hsuppX : 0 < μX {x : ℝ | x ≠ 0} := by
    have hsub : Set.Iio (0 : ℝ) ⊆ {x : ℝ | x ≠ 0} := fun x hx ↦ hx.ne
    have hpos_Iio : 0 < μX (Set.Iio 0) := by
      rw [hμX, add_apply, smul_apply, smul_eq_mul]
      have hterm : 0 < ENNReal.ofReal p₁s * μ₁s (Set.Iio 0) :=
        ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hp₁s).ne' hIio.ne'
      exact lt_of_lt_of_le hterm le_self_add
    exact lt_of_lt_of_le hpos_Iio (measure_mono hsub)
  have hclean_pos : 0 < p₁s * ∫ x, x ∂μ₁s - p₀s * ∫ x, x ∂μ₀s := by
    have h1 : 0 < p₁s * ∫ x, x ∂μ₁s := mul_pos hp₁s hm₁s
    have h2 : p₀s * ∫ x, x ∂μ₀s < 0 := mul_neg_of_pos_of_neg hp₀s hm₀s
    linarith
  have habs_eq : ∫ x, |x| ∂μX = p₁s * ∫ x, |x| ∂μ₁s + p₀s * ∫ x, |x| ∂μ₀s := by
    rw [hμX, integral_add_measure (f := fun x : ℝ ↦ |x|)
      (hint₁s.norm.smul_measure ENNReal.ofReal_ne_top)
      (hint₀s.norm.smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure,
      ENNReal.toReal_ofReal hp₁s.le, ENNReal.toReal_ofReal hp₀s.le, smul_eq_mul, smul_eq_mul]
  have hclean_lt : p₁s * ∫ x, x ∂μ₁s - p₀s * ∫ x, x ∂μ₀s < ∫ x, |x| ∂μX := by
    rw [habs_eq]
    have h1 := mul_lt_mul_of_pos_left (integral_lt_integral_abs_of_Iio hint₁s hIio) hp₁s
    have h2 := mul_lt_mul_of_pos_left (neg_integral_lt_integral_abs_of_Ioi hint₀s hIoi) hp₀s
    linarith
  exact ⟨hprobX, hintX, hsuppX, hclean_pos, hclean_lt⟩

/-- Existence and uniqueness of the positive global maximizer `ŝ* > 0` of the clean population
logistic log-likelihood under `IsContaminatedBinarySetting`. -/
theorem existsUnique_pos_max_clean_logisticPopLogLik
    {p₁s p₀s p₁ p₀ : ℝ} {f₁s f₀s f₁ f₀ : ℝ → ℝ} {μ₁s μ₀s μ₁ μ₀ μX : Measure ℝ}
    (h : IsContaminatedBinarySetting p₁s p₀s p₁ p₀ f₁s f₀s f₁ f₀ μ₁s μ₀s μ₁ μ₀ μX) :
    ∃! sStar : ℝ, 0 < sStar ∧
      IsMaxOn (logisticPopLogLik (p₁s * ∫ x, x ∂μ₁s - p₀s * ∫ x, x ∂μ₀s) μX) Set.univ sStar := by
  obtain ⟨hprobX, hintX, hsuppX, hclean_pos, hclean_lt⟩ :=
    clean_slope_bounds_of_isContaminatedBinarySetting h
  have habs : |p₁s * ∫ x, x ∂μ₁s - p₀s * ∫ x, x ∂μ₀s| < ∫ x, |x| ∂μX := by
    rwa [abs_of_pos hclean_pos]
  obtain ⟨sStar, hsMax, hsUniq⟩ := existsUnique_max_logisticPopLogLik hintX hsuppX habs
  have hs_pos : 0 < sStar := by
    rw [isMaxOn_logisticPopLogLik_iff hintX hsuppX] at hsMax
    have h0 : (∫ x, x * Real.tanh (0 * x) ∂μX) = 0 := by simp
    have hlt : ∫ x, x * Real.tanh (0 * x) ∂μX < ∫ x, x * Real.tanh (sStar * x) ∂μX := by
      rw [h0, hsMax]
      exact hclean_pos
    exact (strictMono_integral_mul_tanh hintX hsuppX).lt_iff_lt.mp hlt
  exact ⟨sStar, ⟨hs_pos, hsMax⟩, fun s' ⟨_, hs'⟩ ↦ hsUniq s' hs'⟩

/-- **Proposition 2 (`\label{prop:underestimate}`, `main.tex:335-338`)**: under standing
assumptions (i)-(iv), any maximizer `ŝ` of the noisy population logistic log-likelihood is
strictly smaller than the clean maximizer `ŝ*`. -/
theorem prop_underestimate
    {p₁s p₀s p₁ p₀ : ℝ} {f₁s f₀s f₁ f₀ : ℝ → ℝ} {μ₁s μ₀s μ₁ μ₀ μX : Measure ℝ}
    (h : IsContaminatedBinarySetting p₁s p₀s p₁ p₀ f₁s f₀s f₁ f₀ μ₁s μ₀s μ₁ μ₀ μX)
    {sHat sStar : ℝ}
    (hHat : IsMaxOn (logisticPopLogLik (p₁ * ∫ x, x ∂μ₁ - p₀ * ∫ x, x ∂μ₀) μX) Set.univ sHat)
    (hStar :
      IsMaxOn (logisticPopLogLik (p₁s * ∫ x, x ∂μ₁s - p₀s * ∫ x, x ∂μ₀s) μX) Set.univ sStar) :
    sHat < sStar := by
  obtain ⟨hprobX, hintX, hsuppX, _, _⟩ := clean_slope_bounds_of_isContaminatedBinarySetting h
  rw [isContaminatedBinarySetting_def] at h
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, hiv⟩
  rw [isMaxOn_logisticPopLogLik_iff hintX hsuppX] at hHat hStar
  have hlt : ∫ x, x * Real.tanh (sHat * x) ∂μX < ∫ x, x * Real.tanh (sStar * x) ∂μX := by
    rw [hHat, hStar]
    exact hiv
  exact (strictMono_integral_mul_tanh hintX hsuppX).lt_iff_lt.mp hlt

/-- Existence and uniqueness of the noisy population logistic maximizer `ŝ` whenever
`|p₁ E[X₁] - p₀ E[X₀]| < E[|X|]`. -/
theorem existsUnique_max_noisy_logisticPopLogLik
    {p₁s p₀s p₁ p₀ : ℝ} {f₁s f₀s f₁ f₀ : ℝ → ℝ} {μ₁s μ₀s μ₁ μ₀ μX : Measure ℝ}
    (h : IsContaminatedBinarySetting p₁s p₀s p₁ p₀ f₁s f₀s f₁ f₀ μ₁s μ₀s μ₁ μ₀ μX)
    (ha : |p₁ * ∫ x, x ∂μ₁ - p₀ * ∫ x, x ∂μ₀| < ∫ x, |x| ∂μX) :
    ∃! sHat : ℝ,
      IsMaxOn (logisticPopLogLik (p₁ * ∫ x, x ∂μ₁ - p₀ * ∫ x, x ∂μ₀) μX) Set.univ sHat := by
  obtain ⟨_, hintX, hsuppX, _, _⟩ := clean_slope_bounds_of_isContaminatedBinarySetting h
  exact existsUnique_max_logisticPopLogLik hintX hsuppX ha

private lemma withDensity_add_left_ae {μ : Measure ℝ} {f g : ℝ → ℝ≥0∞}
    (hf : AEMeasurable f μ) :
    μ.withDensity (fun x ↦ f x + g x) = μ.withDensity f + μ.withDensity g := by
  let f' := hf.mk f
  calc
    μ.withDensity (fun x ↦ f x + g x) = μ.withDensity (f' + g) :=
      withDensity_congr_ae (hf.ae_eq_mk.mono fun x hx ↦ by dsimp; rw [hx])
    _ = μ.withDensity f' + μ.withDensity g := withDensity_add_left hf.measurable_mk g
    _ = μ.withDensity f + μ.withDensity g := by
      congr 1; exact withDensity_congr_ae hf.ae_eq_mk.symm

private lemma withDensity_linComb_props {c₁ c₀ : ℝ} {f₁s f₀s : ℝ → ℝ} {μ₁s μ₀s : Measure ℝ}
    (hc₁ : 0 ≤ c₁) (hc₀ : 0 ≤ c₀) (hcsum : c₁ + c₀ = 1)
    (hf₁s : ∀ x, 0 ≤ f₁s x) (hf₀s : ∀ x, 0 ≤ f₀s x)
    (hm₁s : AEMeasurable (fun x ↦ ENNReal.ofReal (f₁s x)) volume)
    (hμ₁s : μ₁s = volume.withDensity (fun x ↦ ENNReal.ofReal (f₁s x)))
    (hμ₀s : μ₀s = volume.withDensity (fun x ↦ ENNReal.ofReal (f₀s x)))
    (hprob₁s : IsProbabilityMeasure μ₁s) (hprob₀s : IsProbabilityMeasure μ₀s)
    (hint₁s : Integrable id μ₁s) (hint₀s : Integrable id μ₀s) :
    let μ := volume.withDensity (fun x ↦ ENNReal.ofReal (c₁ * f₁s x + c₀ * f₀s x))
    IsProbabilityMeasure μ ∧ Integrable id μ ∧
      ∫ x, x ∂μ = c₁ * ∫ x, x ∂μ₁s + c₀ * ∫ x, x ∂μ₀s := by
  intro μ
  have hμ_eq : μ = ENNReal.ofReal c₁ • μ₁s + ENNReal.ofReal c₀ • μ₀s := by
    have hcongr : (fun x ↦ ENNReal.ofReal (c₁ * f₁s x + c₀ * f₀s x)) =
        fun x ↦ ENNReal.ofReal c₁ * ENNReal.ofReal (f₁s x) +
          ENNReal.ofReal c₀ * ENNReal.ofReal (f₀s x) := by
      ext x
      rw [ENNReal.ofReal_add (mul_nonneg hc₁ (hf₁s x)) (mul_nonneg hc₀ (hf₀s x)),
        ENNReal.ofReal_mul hc₁, ENNReal.ofReal_mul hc₀]
    dsimp [μ]
    rw [hcongr, withDensity_add_left_ae (hm₁s.const_mul _), hμ₁s, hμ₀s,
      ← withDensity_smul' _ _ ENNReal.ofReal_ne_top,
      ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
    rfl
  have hprob : IsProbabilityMeasure μ := ⟨by
    rw [hμ_eq, add_apply, smul_apply, smul_apply, hprob₁s.measure_univ, hprob₀s.measure_univ,
      smul_eq_mul, smul_eq_mul, mul_one, mul_one, ← ENNReal.ofReal_add hc₁ hc₀, hcsum,
      ENNReal.ofReal_one]⟩
  have hint : Integrable id μ := by
    rw [hμ_eq]
    exact (hint₁s.smul_measure ENNReal.ofReal_ne_top).add_measure
      (hint₀s.smul_measure ENNReal.ofReal_ne_top)
  have hm : ∫ x, x ∂μ = c₁ * ∫ x, x ∂μ₁s + c₀ * ∫ x, x ∂μ₀s := by
    rw [hμ_eq, integral_add_measure (f := fun x : ℝ ↦ x)
      (hint₁s.smul_measure ENNReal.ofReal_ne_top) (hint₀s.smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal hc₁,
      ENNReal.toReal_ofReal hc₀, smul_eq_mul, smul_eq_mul]
  exact ⟨hprob, hint, hm⟩

/-- Remark at `main.tex:318`: label-independent mislabelling with rates `q₁, q₀ ∈ [0, 1)` and
`q₁ + q₀ > 0` automatically satisfies conditions (iii) and (iv) of `IsContaminatedBinarySetting`,
together with `|p₁ E[X₁] - p₀ E[X₀]| < E[|X|]`. -/
theorem label_independent_mislabelling_satisfies_iii_iv
    {p₁s p₀s q₁ q₀ : ℝ} {f₁s f₀s : ℝ → ℝ} {μ₁s μ₀s μX : Measure ℝ}
    (hp₁s : 0 < p₁s) (hp₀s : 0 < p₀s) (hp_sum : p₁s + p₀s = 1)
    (hq₁_nonneg : 0 ≤ q₁) (hq₁_lt : q₁ < 1) (hq₀_nonneg : 0 ≤ q₀) (hq₀_lt : q₀ < 1)
    (hq_pos : 0 < q₁ + q₀)
    (hf₁s_nonneg : ∀ x, 0 ≤ f₁s x) (hf₀s_nonneg : ∀ x, 0 ≤ f₀s x)
    (hf₁s_meas : AEStronglyMeasurable f₁s volume)
    (hμ₁s : μ₁s = volume.withDensity (fun x ↦ ENNReal.ofReal (f₁s x)))
    (hμ₀s : μ₀s = volume.withDensity (fun x ↦ ENNReal.ofReal (f₀s x)))
    (hprob₁s : IsProbabilityMeasure μ₁s) (hprob₀s : IsProbabilityMeasure μ₀s)
    (hint₁s : Integrable id μ₁s) (hint₀s : Integrable id μ₀s)
    (hμX : μX = ENNReal.ofReal p₁s • μ₁s + ENNReal.ofReal p₀s • μ₀s)
    (hm₁s : 0 < ∫ x, x ∂μ₁s) (hm₀s : ∫ x, x ∂μ₀s < 0)
    (hIio : 0 < μ₁s (Set.Iio 0)) (hIoi : 0 < μ₀s (Set.Ioi 0)) :
    let p₁ := (1 - q₁) * p₁s + q₀ * p₀s
    let p₀ := q₁ * p₁s + (1 - q₀) * p₀s
    let f₁ : ℝ → ℝ := fun x ↦
      ((1 - q₁) * p₁s / p₁) * f₁s x + (q₀ * p₀s / p₁) * f₀s x
    let f₀ : ℝ → ℝ := fun x ↦
      (q₁ * p₁s / p₀) * f₁s x + ((1 - q₀) * p₀s / p₀) * f₀s x
    let μ₁ := volume.withDensity (fun x ↦ ENNReal.ofReal (f₁ x))
    let μ₀ := volume.withDensity (fun x ↦ ENNReal.ofReal (f₀ x))
    IsContaminatedBinarySetting p₁s p₀s p₁ p₀ f₁s f₀s f₁ f₀ μ₁s μ₀s μ₁ μ₀ μX ∧
      |p₁ * ∫ x, x ∂μ₁ - p₀ * ∫ x, x ∂μ₀| < ∫ x, |x| ∂μX := by
  intro p₁ p₀ f₁ f₀ μ₁ μ₀
  have hp₁ : 0 < p₁ := by dsimp [p₁]; nlinarith
  have hp₀ : 0 < p₀ := by dsimp [p₀]; nlinarith
  have hp_noisy_sum : p₁ + p₀ = 1 := by dsimp [p₁, p₀]; linarith
  let c₁₁ : ℝ := (1 - q₁) * p₁s / p₁
  let c₁₀ : ℝ := q₀ * p₀s / p₁
  let c₀₁ : ℝ := q₁ * p₁s / p₀
  let c₀₀ : ℝ := (1 - q₀) * p₀s / p₀
  have hc₁₁ : 0 ≤ c₁₁ := by dsimp [c₁₁]; positivity
  have hc₁₀ : 0 ≤ c₁₀ := by dsimp [c₁₀]; positivity
  have hc₀₁ : 0 ≤ c₀₁ := by dsimp [c₀₁]; positivity
  have hc₀₀ : 0 ≤ c₀₀ := by dsimp [c₀₀]; positivity
  have hc₁_sum : c₁₁ + c₁₀ = 1 := by
    dsimp [c₁₁, c₁₀]; rw [← add_div, div_eq_one_iff_eq hp₁.ne']
  have hc₀_sum : c₀₁ + c₀₀ = 1 := by
    dsimp [c₀₁, c₀₀]; rw [← add_div, div_eq_one_iff_eq hp₀.ne']
  have hf₁_nonneg : ∀ x, 0 ≤ f₁ x := fun x ↦
    add_nonneg (mul_nonneg hc₁₁ (hf₁s_nonneg x)) (mul_nonneg hc₁₀ (hf₀s_nonneg x))
  have hf₀_nonneg : ∀ x, 0 ≤ f₀ x := fun x ↦
    add_nonneg (mul_nonneg hc₀₁ (hf₁s_nonneg x)) (mul_nonneg hc₀₀ (hf₀s_nonneg x))
  have hm_f₁s : AEMeasurable (fun x ↦ ENNReal.ofReal (f₁s x)) volume :=
    hf₁s_meas.aemeasurable.ennreal_ofReal
  obtain ⟨hprob₁, hint₁, hm₁⟩ := withDensity_linComb_props hc₁₁ hc₁₀ hc₁_sum
    hf₁s_nonneg hf₀s_nonneg hm_f₁s hμ₁s hμ₀s hprob₁s hprob₀s hint₁s hint₀s
  obtain ⟨hprob₀, hint₀, hm₀⟩ := withDensity_linComb_props hc₀₁ hc₀₀ hc₀_sum
    hf₁s_nonneg hf₀s_nonneg hm_f₁s hμ₁s hμ₀s hprob₁s hprob₀s hint₁s hint₀s
  have hiii₁ : ∫ x, x ∂μ₁ ≤ ∫ x, x ∂μ₁s := by
    rw [hm₁]
    have hdiff : ∫ x, x ∂μ₁s - (c₁₁ * ∫ x, x ∂μ₁s + c₁₀ * ∫ x, x ∂μ₀s) =
        c₁₀ * (∫ x, x ∂μ₁s - ∫ x, x ∂μ₀s) := by
      have : c₁₁ = 1 - c₁₀ := by linarith
      rw [this]; ring
    linarith [mul_nonneg hc₁₀ (by linarith : 0 ≤ ∫ x, x ∂μ₁s - ∫ x, x ∂μ₀s)]
  have hiii₀ : ∫ x, x ∂μ₀s ≤ ∫ x, x ∂μ₀ := by
    rw [hm₀]
    have hdiff : c₀₁ * ∫ x, x ∂μ₁s + c₀₀ * ∫ x, x ∂μ₀s - ∫ x, x ∂μ₀s =
        c₀₁ * (∫ x, x ∂μ₁s - ∫ x, x ∂μ₀s) := by
      have : c₀₀ = 1 - c₀₁ := by linarith
      rw [this]; ring
    linarith [mul_nonneg hc₀₁ (by linarith : 0 ≤ ∫ x, x ∂μ₁s - ∫ x, x ∂μ₀s)]
  have hslope_eq : p₁ * ∫ x, x ∂μ₁ - p₀ * ∫ x, x ∂μ₀ =
      (1 - 2 * q₁) * p₁s * ∫ x, x ∂μ₁s - (1 - 2 * q₀) * p₀s * ∫ x, x ∂μ₀s := by
    rw [hm₁, hm₀]; dsimp [c₁₁, c₁₀, c₀₁, c₀₀]; field_simp [hp₁.ne', hp₀.ne']; ring
  have hiv : p₁ * ∫ x, x ∂μ₁ - p₀ * ∫ x, x ∂μ₀ < p₁s * ∫ x, x ∂μ₁s - p₀s * ∫ x, x ∂μ₀s := by
    rw [hslope_eq]
    have hstrict : 0 < 2 * q₁ * (p₁s * ∫ x, x ∂μ₁s) + 2 * q₀ * (p₀s * (-∫ x, x ∂μ₀s)) := by
      have h0neg : 0 < -∫ x, x ∂μ₀s := neg_pos.mpr hm₀s
      rcases lt_or_eq_of_le hq₁_nonneg with hq₁ | hq₁
      · linarith [show 0 < 2 * q₁ * (p₁s * ∫ x, x ∂μ₁s) by positivity,
          show 0 ≤ 2 * q₀ * (p₀s * (-∫ x, x ∂μ₀s)) by positivity]
      · have hq₀_pos : 0 < q₀ := by linarith
        linarith [show 0 ≤ 2 * q₁ * (p₁s * ∫ x, x ∂μ₁s) by positivity,
          show 0 < 2 * q₀ * (p₀s * (-∫ x, x ∂μ₀s)) by positivity]
    linarith
  have hsetting : IsContaminatedBinarySetting p₁s p₀s p₁ p₀ f₁s f₀s f₁ f₀ μ₁s μ₀s μ₁ μ₀ μX := by
    rw [isContaminatedBinarySetting_def]
    exact ⟨hp₁s, hp₀s, hp_sum, hp₁, hp₀, hp_noisy_sum, hf₁s_nonneg, hf₀s_nonneg, hf₁_nonneg,
      hf₀_nonneg, hμ₁s, hμ₀s, rfl, rfl, hprob₁s, hprob₀s, hprob₁, hprob₀, hint₁s, hint₀s,
      hint₁, hint₀, hμX, hm₁s, hm₀s, hIio, hIoi, hiii₁, hiii₀, hiv⟩
  refine ⟨hsetting, ?_⟩
  have h1_bound : |1 - 2 * q₁| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have h0_bound : |1 - 2 * q₀| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have habs_eq : ∫ x, |x| ∂μX = p₁s * ∫ x, |x| ∂μ₁s + p₀s * ∫ x, |x| ∂μ₀s := by
    rw [hμX, integral_add_measure (f := fun x : ℝ ↦ |x|)
      (hint₁s.norm.smul_measure ENNReal.ofReal_ne_top)
      (hint₀s.norm.smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure,
      ENNReal.toReal_ofReal hp₁s.le, ENNReal.toReal_ofReal hp₀s.le, smul_eq_mul, smul_eq_mul]
  rw [hslope_eq, habs_eq]
  have hm₁s_lt := integral_lt_integral_abs_of_Iio hint₁s hIio
  have hm₀s_lt := neg_integral_lt_integral_abs_of_Ioi hint₀s hIoi
  have htri : |(1 - 2 * q₁) * p₁s * ∫ x, x ∂μ₁s - (1 - 2 * q₀) * p₀s * ∫ x, x ∂μ₀s| ≤
      |1 - 2 * q₁| * (p₁s * ∫ x, x ∂μ₁s) + |1 - 2 * q₀| * (p₀s * (-∫ x, x ∂μ₀s)) := by
    calc
      |(1 - 2 * q₁) * p₁s * ∫ x, x ∂μ₁s - (1 - 2 * q₀) * p₀s * ∫ x, x ∂μ₀s|
        = |(1 - 2 * q₁) * (p₁s * ∫ x, x ∂μ₁s) + (1 - 2 * q₀) * (p₀s * (-∫ x, x ∂μ₀s))| := by
          congr 1; ring
      _ ≤ |(1 - 2 * q₁) * (p₁s * ∫ x, x ∂μ₁s)| + |(1 - 2 * q₀) * (p₀s * (-∫ x, x ∂μ₀s))| :=
          abs_add_le _ _
      _ = |1 - 2 * q₁| * (p₁s * ∫ x, x ∂μ₁s) + |1 - 2 * q₀| * (p₀s * (-∫ x, x ∂μ₀s)) := by
          rw [abs_mul (1 - 2 * q₁), abs_mul (1 - 2 * q₀), abs_of_pos (mul_pos hp₁s hm₁s),
            abs_of_pos (mul_pos hp₀s (neg_pos.mpr hm₀s))]
  have hbound1 : |1 - 2 * q₁| * (p₁s * ∫ x, x ∂μ₁s) ≤ 1 * (p₁s * ∫ x, x ∂μ₁s) :=
    mul_le_mul_of_nonneg_right h1_bound (mul_pos hp₁s hm₁s).le
  have hbound2 : |1 - 2 * q₀| * (p₀s * (-∫ x, x ∂μ₀s)) ≤ 1 * (p₀s * (-∫ x, x ∂μ₀s)) :=
    mul_le_mul_of_nonneg_right h0_bound (mul_pos hp₀s (neg_pos.mpr hm₀s)).le
  nlinarith

end Proposition2

section Proposition3

private lemma integral_withDensity_ofReal_mul {f : ℝ → ℝ} {μ : Measure ℝ}
    (hf_nonneg : ∀ x, 0 ≤ f x) (hf_int : Integrable f)
    (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) (g : ℝ → ℝ) :
    ∫ x, g x ∂μ = ∫ x, g x * f x := by
  have hm : AEMeasurable (fun x ↦ ENNReal.ofReal (f x)) volume :=
    hf_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hlt : ∀ᵐ x ∂volume, ENNReal.ofReal (f x) < ∞ :=
    Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  rw [hμ, integral_withDensity_eq_integral_toReal_smul₀ hm hlt]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [smul_eq_mul, ENNReal.toReal_ofReal (hf_nonneg x), mul_comm]

private lemma integral_density_eq_one {f : ℝ → ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hf_nonneg : ∀ x, 0 ≤ f x) (hf_int : Integrable f)
    (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) :
    ∫ x, f x = 1 := by
  have h1 := integral_withDensity_ofReal_mul hf_nonneg hf_int hμ (fun _ ↦ 1)
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one, one_mul] at h1
  exact h1.symm

private lemma integrable_sigmoid_rpow_mul {f : ℝ → ℝ} (hf : Integrable f) {b : ℝ} (hb : 0 ≤ b)
    (s : ℝ) : Integrable (fun x : ℝ ↦ (Real.sigmoid (2 * s * x)) ^ b * f x) := by
  have hcont : Continuous fun x : ℝ ↦ (Real.sigmoid (2 * s * x)) ^ b :=
    (_root_.continuous_sigmoid.comp (continuous_const.mul continuous_id)).rpow_const
      (fun _ ↦ Or.inr hb)
  refine hf.norm.mono' (hcont.aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (Real.rpow_nonneg (Real.sigmoid_nonneg _) _)]
  exact mul_le_of_le_one_left (abs_nonneg _)
    (Real.rpow_le_one (Real.sigmoid_nonneg _) (Real.sigmoid_le_one _) hb)

private lemma integrableOn_fold_symm {f : ℝ → ℝ} (hf : Integrable f) {b : ℝ} (hb : 0 ≤ b)
    (s : ℝ) : IntegrableOn (fun x ↦
      ((Real.sigmoid (2 * s * x)) ^ b + (Real.sigmoid (-2 * s * x)) ^ b) * f (-x))
      (Set.Ioi 0) :=
  ((integrable_sigmoid_rpow_mul hf.comp_neg hb s).add
    (by simpa [mul_comm, mul_assoc, neg_mul] using
      integrable_sigmoid_rpow_mul hf.comp_neg hb (-s))).integrableOn.congr_fun
    (fun x _ ↦ by dsimp; ring_nf) measurableSet_Ioi

private lemma integrableOn_fold_diff {f : ℝ → ℝ} (hf : Integrable f) {b : ℝ} (hb : 0 ≤ b)
    (s : ℝ) : IntegrableOn (fun x ↦ (Real.sigmoid (2 * s * x)) ^ b * (f x - f (-x)))
      (Set.Ioi 0) :=
  ((integrable_sigmoid_rpow_mul hf hb s).sub
    (integrable_sigmoid_rpow_mul hf.comp_neg hb s)).integrableOn.congr_fun
    (fun x _ ↦ by dsimp; ring) measurableSet_Ioi

/-- `[0, ∞)` density-folding identity (`main.tex:367-372`). -/
theorem density_folding_sigmoid_rpow {f : ℝ → ℝ} (hf : Integrable f) {b : ℝ} (hb : 0 ≤ b)
    (s : ℝ) :
    ∫ x, (Real.sigmoid (2 * s * x)) ^ b * f x =
      (∫ x in Set.Ioi 0,
        ((Real.sigmoid (2 * s * x)) ^ b + (Real.sigmoid (-2 * s * x)) ^ b) * f (-x)) +
      (∫ x in Set.Ioi 0, (Real.sigmoid (2 * s * x)) ^ b * (f x - f (-x))) := by
  have hpos_int : Integrable (fun x ↦ (Real.sigmoid (2 * s * x)) ^ b * f x) :=
    integrable_sigmoid_rpow_mul hf hb s
  have hneg_int : Integrable (fun x ↦ (Real.sigmoid (-2 * s * x)) ^ b * f (-x)) := by
    simpa [mul_comm, mul_assoc, neg_mul] using integrable_sigmoid_rpow_mul hf.comp_neg hb (-s)
  have hsplit : ∫ x, (Real.sigmoid (2 * s * x)) ^ b * f x =
      (∫ x in Set.Iic 0, (Real.sigmoid (2 * s * x)) ^ b * f x) +
      (∫ x in Set.Ioi 0, (Real.sigmoid (2 * s * x)) ^ b * f x) := by
    rw [← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hpos_int.integrableOn hpos_int.integrableOn, Iic_union_Ioi, Measure.restrict_univ]
  have hfold : ∫ x in Set.Iic 0, (Real.sigmoid (2 * s * x)) ^ b * f x =
      ∫ x in Set.Ioi 0, (Real.sigmoid (-2 * s * x)) ^ b * f (-x) := by
    have hcomp := integral_comp_neg_Iic (0 : ℝ) (fun x ↦ (Real.sigmoid (-2 * s * x)) ^ b * f (-x))
    simp only [neg_zero] at hcomp
    rw [← hcomp]
    exact setIntegral_congr_fun measurableSet_Iic fun x _ ↦ by ring_nf
  rw [hsplit, hfold, ← integral_add hneg_int.integrableOn hpos_int.integrableOn,
    ← integral_add (integrableOn_fold_symm hf hb s) (integrableOn_fold_diff hf hb s)]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
  ring

private lemma rpow_add_one_sub_monotoneOn {b : ℝ} (hb : 1 ≤ b) :
    MonotoneOn (fun u : ℝ ↦ u ^ b + (1 - u) ^ b) (Set.Ico (1 / 2) 1) := by
  have hcont : Continuous (fun u : ℝ ↦ u ^ b + (1 - u) ^ b) :=
    (continuous_id.rpow_const (fun _ ↦ Or.inr (by linarith))).add
      ((continuous_const.sub continuous_id).rpow_const (fun _ ↦ Or.inr (by linarith)))
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico _ _) hcont.continuousOn
    (f' := fun u ↦ b * (u ^ (b - 1) - (1 - u) ^ (b - 1))) (fun u hu ↦ ?_) (fun u hu ↦ ?_)
  · rw [interior_Ico] at hu
    have hd1 := (hasDerivAt_id u).rpow_const (p := b) (Or.inl (by linarith [hu.1] : u ≠ 0))
    have hd2 := ((hasDerivAt_id u).const_sub 1).rpow_const (p := b)
      (Or.inl (by linarith [hu.2] : 1 - u ≠ 0))
    exact ((hd1.add hd2).congr_deriv (by simp; ring)).hasDerivWithinAt
  · rw [interior_Ico] at hu
    exact mul_nonneg (by linarith) (sub_nonneg.mpr (Real.rpow_le_rpow
      (by linarith [hu.2]) (by linarith [hu.1]) (sub_nonneg.mpr hb)))

private lemma rpow_add_one_sub_strictMonoOn {b : ℝ} (hb : 1 < b) :
    StrictMonoOn (fun u : ℝ ↦ u ^ b + (1 - u) ^ b) (Set.Ico (1 / 2) 1) := by
  have hcont : Continuous (fun u : ℝ ↦ u ^ b + (1 - u) ^ b) :=
    (continuous_id.rpow_const (fun _ ↦ Or.inr (by linarith))).add
      ((continuous_const.sub continuous_id).rpow_const (fun _ ↦ Or.inr (by linarith)))
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ico _ _) hcont.continuousOn
    (f' := fun u ↦ b * (u ^ (b - 1) - (1 - u) ^ (b - 1))) (fun u hu ↦ ?_) (fun u hu ↦ ?_)
  · rw [interior_Ico] at hu
    have hd1 := (hasDerivAt_id u).rpow_const (p := b) (Or.inl (by linarith [hu.1] : u ≠ 0))
    have hd2 := ((hasDerivAt_id u).const_sub 1).rpow_const (p := b)
      (Or.inl (by linarith [hu.2] : 1 - u ≠ 0))
    exact ((hd1.add hd2).congr_deriv (by simp; ring)).hasDerivWithinAt
  · rw [interior_Ico] at hu
    exact mul_pos (by linarith) (sub_pos.mpr (Real.rpow_lt_rpow
      (by linarith [hu.2]) (by linarith [hu.1]) (sub_pos.mpr hb)))

private lemma single_exp_pos {μ : Measure ℝ} [IsProbabilityMeasure μ] {b : ℝ} (hb : 0 ≤ b)
    (c s : ℝ) : 0 < ∫ x, (Real.sigmoid (c * s * x)) ^ b ∂μ := by
  have hcont : Continuous fun x : ℝ ↦ (Real.sigmoid (c * s * x)) ^ b :=
    (_root_.continuous_sigmoid.comp (continuous_const.mul continuous_id)).rpow_const
      (fun _ ↦ Or.inr hb)
  have hint : Integrable (fun x : ℝ ↦ (Real.sigmoid (c * s * x)) ^ b) μ :=
    (integrable_const (1 : ℝ)).mono' hcont.aestronglyMeasurable (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Real.sigmoid_nonneg _) _)]
      exact Real.rpow_le_one (Real.sigmoid_nonneg _) (Real.sigmoid_le_one _) hb)
  exact integral_pos_of_nonneg_of_pos_on_set (S := Set.univ) hint
    (fun x ↦ Real.rpow_nonneg (Real.sigmoid_nonneg _) _)
    (fun x _ ↦ Real.rpow_pos_of_pos (Real.sigmoid_pos _) _) (by simp)

/-- Relation between `drfitOneDimExpObj` and `drfitOneDimLogObj` for probability laws (`b ≥ 0`). -/
theorem drfitOneDimExpObj_eq_exp_logObj (p₁ p₀ : ℝ) {μ₁ μ₀ : Measure ℝ}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₀] {b : ℝ} (hb : 0 ≤ b) (s : ℝ) :
    0 < ∫ x, (Real.sigmoid (2 * s * x)) ^ b ∂μ₁ ∧
      0 < ∫ x, (Real.sigmoid (-2 * s * x)) ^ b ∂μ₀ ∧
      drfitOneDimExpObj p₁ p₀ μ₁ μ₀ b s = Real.exp (drfitOneDimLogObj p₁ p₀ μ₁ μ₀ b s) := by
  have h1 : 0 < ∫ x, (Real.sigmoid (2 * s * x)) ^ b ∂μ₁ := single_exp_pos hb 2 s
  have h2 : 0 < ∫ x, (Real.sigmoid (-2 * s * x)) ^ b ∂μ₀ := by
    simpa [neg_mul] using single_exp_pos hb (-2) s
  refine ⟨h1, h2, ?_⟩
  rw [drfitOneDimExpObj_def, drfitOneDimLogObj_def, Real.exp_add,
    Real.rpow_def_of_pos h1, Real.rpow_def_of_pos h2, mul_comm p₁, mul_comm p₀]

private lemma neg_sigmoid_integral_eq {f : ℝ → ℝ} {μ : Measure ℝ}
    (hf_nonneg : ∀ x, 0 ≤ f x) (hf_int : Integrable f)
    (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) (b s : ℝ) :
    ∫ x, (Real.sigmoid (-2 * s * x)) ^ b ∂μ =
      ∫ x, (Real.sigmoid (2 * s * x)) ^ b * f (-x) := by
  rw [integral_withDensity_ofReal_mul hf_nonneg hf_int hμ,
    ← integral_neg_eq_self (fun x ↦ (Real.sigmoid (2 * s * x)) ^ b * f (-x))]
  congr 1 with x; ring_nf

private lemma single_integral_le_abs {f : ℝ → ℝ} (hf : Integrable f)
    (hf_sym : ∀ x ≥ 0, f (-x) ≤ f x) {b : ℝ} (hb : 0 ≤ b) (s : ℝ) :
    ∫ x, (Real.sigmoid (2 * s * x)) ^ b * f x ≤
      ∫ x, (Real.sigmoid (2 * |s| * x)) ^ b * f x := by
  rcases le_total 0 s with hs | hs
  · rw [abs_of_nonneg hs]
  · rw [abs_of_nonpos hs, density_folding_sigmoid_rpow hf hb s,
      density_folding_sigmoid_rpow hf hb (-s)]
    have hfirst :
        (∫ x in Set.Ioi 0,
          ((Real.sigmoid (2 * s * x)) ^ b + (Real.sigmoid (-2 * s * x)) ^ b) * f (-x)) =
        (∫ x in Set.Ioi 0,
          ((Real.sigmoid (2 * (-s) * x)) ^ b + (Real.sigmoid (-2 * (-s) * x)) ^ b) * f (-x)) :=
      setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by ring_nf
    have hsecond :
        (∫ x in Set.Ioi 0, (Real.sigmoid (2 * s * x)) ^ b * (f x - f (-x))) ≤
        (∫ x in Set.Ioi 0, (Real.sigmoid (2 * (-s) * x)) ^ b * (f x - f (-x))) := by
      refine integral_mono_ae (integrableOn_fold_diff hf hb s) (integrableOn_fold_diff hf hb (-s))
        ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx ↦ ?_))
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (Real.sigmoid_nonneg _)
          (Real.sigmoid_le (by nlinarith [hx.out])) hb)
        (sub_nonneg.mpr (hf_sym x hx.le))
    linarith

private lemma single_integral_monotoneOn {f : ℝ → ℝ} (hf : Integrable f) (hf_nonneg : ∀ x, 0 ≤ f x)
    (hf_sym : ∀ x ≥ 0, f (-x) ≤ f x) {b : ℝ} (hb : 1 ≤ b) :
    MonotoneOn (fun s ↦ ∫ x, (Real.sigmoid (2 * s * x)) ^ b * f x) (Set.Ici 0) := by
  intro s₁ hs₁ s₂ hs₂ h12
  have hb0 : 0 ≤ b := by linarith
  dsimp only
  rw [density_folding_sigmoid_rpow hf hb0 s₁, density_folding_sigmoid_rpow hf hb0 s₂]
  have hterm1 :
      (∫ x in Set.Ioi 0,
        ((Real.sigmoid (2 * s₁ * x)) ^ b + (Real.sigmoid (-2 * s₁ * x)) ^ b) * f (-x)) ≤
      (∫ x in Set.Ioi 0,
        ((Real.sigmoid (2 * s₂ * x)) ^ b + (Real.sigmoid (-2 * s₂ * x)) ^ b) * f (-x)) := by
    refine integral_mono_ae (integrableOn_fold_symm hf hb0 s₁) (integrableOn_fold_symm hf hb0 s₂)
      ((ae_restrict_iff' measurableSet_Ioi).mpr
        (Eventually.of_forall fun x hx ↦ mul_le_mul_of_nonneg_right ?_ (hf_nonneg (-x))))
    rw [show -2 * s₁ * x = -(2 * s₁ * x) by ring, Real.sigmoid_neg,
      show -2 * s₂ * x = -(2 * s₂ * x) by ring, Real.sigmoid_neg]
    have hm1 : Real.sigmoid (2 * s₁ * x) ∈ Set.Ico (1 / 2) 1 :=
      ⟨by simpa using Real.sigmoid_le (by nlinarith [hs₁.out, hx.out] : 0 ≤ 2 * s₁ * x),
       Real.sigmoid_lt_one _⟩
    have hm2 : Real.sigmoid (2 * s₂ * x) ∈ Set.Ico (1 / 2) 1 :=
      ⟨by simpa using Real.sigmoid_le (by nlinarith [hs₂.out, hx.out] : 0 ≤ 2 * s₂ * x),
       Real.sigmoid_lt_one _⟩
    exact rpow_add_one_sub_monotoneOn hb hm1 hm2 (Real.sigmoid_le (by nlinarith [hx.out]))
  have hterm2 :
      (∫ x in Set.Ioi 0, (Real.sigmoid (2 * s₁ * x)) ^ b * (f x - f (-x))) ≤
      (∫ x in Set.Ioi 0, (Real.sigmoid (2 * s₂ * x)) ^ b * (f x - f (-x))) :=
    integral_mono_ae (integrableOn_fold_diff hf hb0 s₁) (integrableOn_fold_diff hf hb0 s₂)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx ↦
        mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (Real.sigmoid_nonneg _)
            (Real.sigmoid_le (by nlinarith [hx.out])) hb0)
          (sub_nonneg.mpr (hf_sym x hx.le))))
  exact add_le_add hterm1 hterm2

private lemma half_le_setIntegral_Ioi_of_sym {f : ℝ → ℝ} (hf : Integrable f)
    (hf_sym : ∀ x ≥ 0, f (-x) ≤ f x) (hf_one : ∫ x, f x = 1) :
    1 / 2 ≤ ∫ x in Set.Ioi 0, f x := by
  have hsplit : ∫ x, f x = (∫ x in Set.Iic 0, f x) + (∫ x in Set.Ioi 0, f x) := by
    rw [← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hf.integrableOn hf.integrableOn, Iic_union_Ioi, Measure.restrict_univ]
  have hneg : ∫ x in Set.Iic 0, f x = ∫ x in Set.Ioi 0, f (-x) := by
    have hcomp := integral_comp_neg_Iic (0 : ℝ) (fun x ↦ f (-x))
    simp only [neg_zero, neg_neg] at hcomp
    exact hcomp
  have hle : ∫ x in Set.Ioi 0, f (-x) ≤ ∫ x in Set.Ioi 0, f x :=
    integral_mono_ae hf.comp_neg.integrableOn hf.integrableOn
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx ↦ hf_sym x hx.le))
  linarith

private lemma single_integral_strictMonoOn {f : ℝ → ℝ} (hf : Integrable f)
    (hf_nonneg : ∀ x, 0 ≤ f x) (hf_sym : ∀ x ≥ 0, f (-x) ≤ f x) (hf_one : ∫ x, f x = 1)
    {b : ℝ} (hb_strict : 1 < b ∨ (1 ≤ b ∧ 0 < ∫ x in Set.Ioi 0, (f x - f (-x)))) :
    StrictMonoOn (fun s ↦ ∫ x, (Real.sigmoid (2 * s * x)) ^ b * f x) (Set.Ici 0) := by
  intro s₁ hs₁ s₂ hs₂ h12
  have hb1 : 1 ≤ b := hb_strict.elim le_of_lt And.left
  have hb0 : 0 ≤ b := by linarith
  have hb_pos : 0 < b := by linarith
  have hmono := single_integral_monotoneOn hf hf_nonneg hf_sym hb1 hs₁ hs₂ h12.le
  refine lt_of_le_of_ne hmono fun heq ↦ ?_
  dsimp only at heq
  rw [density_folding_sigmoid_rpow hf hb0 s₁, density_folding_sigmoid_rpow hf hb0 s₂] at heq
  let A : ℝ → ℝ := fun x ↦
    (((Real.sigmoid (2 * s₂ * x)) ^ b + (Real.sigmoid (-2 * s₂ * x)) ^ b) -
      ((Real.sigmoid (2 * s₁ * x)) ^ b + (Real.sigmoid (-2 * s₁ * x)) ^ b)) * f (-x)
  let B : ℝ → ℝ := fun x ↦
    ((Real.sigmoid (2 * s₂ * x)) ^ b - (Real.sigmoid (2 * s₁ * x)) ^ b) * (f x - f (-x))
  have hA_int : IntegrableOn A (Set.Ioi 0) :=
    ((integrableOn_fold_symm hf hb0 s₂).sub (integrableOn_fold_symm hf hb0 s₁)).congr_fun
      (fun x _ ↦ by dsimp [A]; ring) measurableSet_Ioi
  have hB_int : IntegrableOn B (Set.Ioi 0) :=
    ((integrableOn_fold_diff hf hb0 s₂).sub (integrableOn_fold_diff hf hb0 s₁)).congr_fun
      (fun x _ ↦ by dsimp [B]; ring) measurableSet_Ioi
  have hA_nn : ∀ᵐ x ∂(volume.restrict (Set.Ioi 0)), 0 ≤ A x := by
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx ↦ ?_)
    have hm1 : Real.sigmoid (2 * s₁ * x) ∈ Set.Ico (1 / 2) 1 :=
      ⟨by simpa using Real.sigmoid_le (by nlinarith [hs₁.out, hx.out] : 0 ≤ 2 * s₁ * x),
       Real.sigmoid_lt_one _⟩
    have hm2 : Real.sigmoid (2 * s₂ * x) ∈ Set.Ico (1 / 2) 1 :=
      ⟨by simpa using Real.sigmoid_le (by nlinarith [hs₂.out, hx.out] : 0 ≤ 2 * s₂ * x),
       Real.sigmoid_lt_one _⟩
    have hPhi := rpow_add_one_sub_monotoneOn hb1 hm1 hm2 (Real.sigmoid_le (by nlinarith [hx.out]))
    dsimp only at hPhi
    rw [← Real.sigmoid_neg, ← Real.sigmoid_neg,
      show -(2 * s₁ * x) = -2 * s₁ * x by ring,
      show -(2 * s₂ * x) = -2 * s₂ * x by ring] at hPhi
    exact mul_nonneg (sub_nonneg.mpr hPhi) (hf_nonneg (-x))
  have hB_nn : ∀ᵐ x ∂(volume.restrict (Set.Ioi 0)), 0 ≤ B x :=
    (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx ↦
      mul_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow (Real.sigmoid_nonneg _)
        (Real.sigmoid_le (by nlinarith [hx.out])) hb0)) (sub_nonneg.mpr (hf_sym x hx.le)))
  have hint_zero : ∫ x in Set.Ioi 0, (A x + B x) = 0 := by
    have hsA : (∫ x in Set.Ioi 0, A x) =
        (∫ x in Set.Ioi 0,
          ((Real.sigmoid (2 * s₂ * x)) ^ b + (Real.sigmoid (-2 * s₂ * x)) ^ b) * f (-x)) -
        (∫ x in Set.Ioi 0,
          ((Real.sigmoid (2 * s₁ * x)) ^ b + (Real.sigmoid (-2 * s₁ * x)) ^ b) * f (-x)) := by
      rw [← integral_sub (integrableOn_fold_symm hf hb0 s₂) (integrableOn_fold_symm hf hb0 s₁)]
      exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by dsimp [A]; ring
    have hsB : (∫ x in Set.Ioi 0, B x) =
        (∫ x in Set.Ioi 0, (Real.sigmoid (2 * s₂ * x)) ^ b * (f x - f (-x))) -
        (∫ x in Set.Ioi 0, (Real.sigmoid (2 * s₁ * x)) ^ b * (f x - f (-x))) := by
      rw [← integral_sub (integrableOn_fold_diff hf hb0 s₂) (integrableOn_fold_diff hf hb0 s₁)]
      exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by dsimp [B]; ring
    rw [integral_add hA_int hB_int, hsA, hsB]
    linarith
  have hae_zero : ∀ᵐ x ∂(volume.restrict (Set.Ioi 0)), A x + B x = 0 := by
    have h0 := (integral_eq_zero_iff_of_nonneg_ae
      ((hA_nn.and hB_nn).mono fun _ ⟨h1, h2⟩ ↦ add_nonneg h1 h2)
      (hA_int.add hB_int)).mp hint_zero
    exact h0.mono fun x hx ↦ by simpa using hx
  rcases hb_strict with hb_gt | ⟨_, h_asym⟩
  · have hf_ae : f =ᵐ[volume.restrict (Set.Ioi 0)] fun _ ↦ 0 := by
      filter_upwards [hae_zero, hA_nn, hB_nn, ae_restrict_mem measurableSet_Ioi]
        with x hAB hA hB hx
      have hm1 : Real.sigmoid (2 * s₁ * x) ∈ Set.Ico (1 / 2) 1 :=
        ⟨by simpa using Real.sigmoid_le (by nlinarith [hs₁.out, hx.out] : 0 ≤ 2 * s₁ * x),
         Real.sigmoid_lt_one _⟩
      have hm2 : Real.sigmoid (2 * s₂ * x) ∈ Set.Ico (1 / 2) 1 :=
        ⟨by simpa using Real.sigmoid_le (by nlinarith [hs₂.out, hx.out] : 0 ≤ 2 * s₂ * x),
         Real.sigmoid_lt_one _⟩
      have hPhi := rpow_add_one_sub_strictMonoOn hb_gt hm1 hm2
        (Real.sigmoid_lt (by nlinarith [hx.out]))
      dsimp only at hPhi
      rw [← Real.sigmoid_neg, ← Real.sigmoid_neg,
        show -(2 * s₁ * x) = -2 * s₁ * x by ring,
        show -(2 * s₂ * x) = -2 * s₂ * x by ring] at hPhi
      have hpsi : (Real.sigmoid (2 * s₁ * x)) ^ b < (Real.sigmoid (2 * s₂ * x)) ^ b :=
        Real.rpow_lt_rpow (Real.sigmoid_nonneg _) (Real.sigmoid_lt (by nlinarith [hx.out])) hb_pos
      have hA_eq0 : A x = 0 := by linarith
      have hB_eq0 : B x = 0 := by linarith
      dsimp only [A] at hA_eq0
      dsimp only [B] at hB_eq0
      have hfneg0 : f (-x) = 0 := by
        rcases mul_eq_zero.mp hA_eq0 with h | h <;> [linarith; exact h]
      have hdiff0 : f x - f (-x) = 0 := by
        rcases mul_eq_zero.mp hB_eq0 with h | h <;> [linarith; exact h]
      linarith
    have hI0 : ∫ x in Set.Ioi 0, f x = 0 := by rw [integral_congr_ae hf_ae]; simp
    linarith [half_le_setIntegral_Ioi_of_sym hf hf_sym hf_one]
  · have hdiff_ae : (fun x ↦ f x - f (-x)) =ᵐ[volume.restrict (Set.Ioi 0)] fun _ ↦ 0 := by
      filter_upwards [hae_zero, hA_nn, hB_nn, ae_restrict_mem measurableSet_Ioi]
        with x hAB hA hB hx
      have hB0 : B x = 0 := by linarith
      dsimp only [B] at hB0
      have hpsi : (Real.sigmoid (2 * s₁ * x)) ^ b < (Real.sigmoid (2 * s₂ * x)) ^ b :=
        Real.rpow_lt_rpow (Real.sigmoid_nonneg _) (Real.sigmoid_lt (by nlinarith [hx.out])) hb_pos
      rcases mul_eq_zero.mp hB0 with h | h <;> [linarith; exact h]
    have hI0 : ∫ x in Set.Ioi 0, (f x - f (-x)) = 0 := by
      rw [integral_congr_ae hdiff_ae]; simp
    linarith

/-- For `b ≥ 0`, `0 ≤ p₁`, `0 ≤ p₀`, under the Proposition 3 density conditions,
`drfitOneDimLogObj` satisfies `𝒪_b(s) ≤ 𝒪_b(|s|)` for all `s : ℝ`. -/
theorem drfitOneDimLogObj_le_abs {p₁ p₀ : ℝ} (hp₁ : 0 ≤ p₁) (hp₀ : 0 ≤ p₀)
    {f₁ f₀ : ℝ → ℝ} {μ₁ μ₀ : Measure ℝ} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₀]
    (hf₁_nonneg : ∀ x, 0 ≤ f₁ x) (hf₀_nonneg : ∀ x, 0 ≤ f₀ x)
    (hf₁_int : Integrable f₁) (hf₀_int : Integrable f₀)
    (hμ₁ : μ₁ = volume.withDensity (fun x ↦ ENNReal.ofReal (f₁ x)))
    (hμ₀ : μ₀ = volume.withDensity (fun x ↦ ENNReal.ofReal (f₀ x)))
    (hf₁_sym : ∀ x ≥ 0, f₁ (-x) ≤ f₁ x) (hf₀_sym : ∀ x ≥ 0, f₀ x ≤ f₀ (-x))
    {b : ℝ} (hb : 0 ≤ b) (s : ℝ) :
    drfitOneDimLogObj p₁ p₀ μ₁ μ₀ b s ≤ drfitOneDimLogObj p₁ p₀ μ₁ μ₀ b |s| := by
  have h1s : 0 < ∫ x, (Real.sigmoid (2 * s * x)) ^ b ∂μ₁ := single_exp_pos hb 2 s
  have h2s : 0 < ∫ x, (Real.sigmoid (-2 * s * x)) ^ b ∂μ₀ := by
    simpa [neg_mul] using single_exp_pos hb (-2) s
  have h1 : ∫ x, (Real.sigmoid (2 * s * x)) ^ b ∂μ₁ ≤
      ∫ x, (Real.sigmoid (2 * |s| * x)) ^ b ∂μ₁ := by
    rw [integral_withDensity_ofReal_mul hf₁_nonneg hf₁_int hμ₁,
      integral_withDensity_ofReal_mul hf₁_nonneg hf₁_int hμ₁]
    exact single_integral_le_abs hf₁_int hf₁_sym hb s
  have h2 : ∫ x, (Real.sigmoid (-2 * s * x)) ^ b ∂μ₀ ≤
      ∫ x, (Real.sigmoid (-2 * |s| * x)) ^ b ∂μ₀ := by
    rw [neg_sigmoid_integral_eq hf₀_nonneg hf₀_int hμ₀ b s,
      neg_sigmoid_integral_eq hf₀_nonneg hf₀_int hμ₀ b |s|]
    exact single_integral_le_abs hf₀_int.comp_neg (fun x hx ↦ by simpa using hf₀_sym x hx) hb s
  rw [drfitOneDimLogObj_def, drfitOneDimLogObj_def]
  exact add_le_add (mul_le_mul_of_nonneg_left (Real.log_le_log h1s h1) hp₁)
    (mul_le_mul_of_nonneg_left (Real.log_le_log h2s h2) hp₀)

/-- Exponentiated counterpart of `drfitOneDimLogObj_le_abs`. -/
theorem drfitOneDimExpObj_le_abs {p₁ p₀ : ℝ} (hp₁ : 0 ≤ p₁) (hp₀ : 0 ≤ p₀)
    {f₁ f₀ : ℝ → ℝ} {μ₁ μ₀ : Measure ℝ} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₀]
    (hf₁_nonneg : ∀ x, 0 ≤ f₁ x) (hf₀_nonneg : ∀ x, 0 ≤ f₀ x)
    (hf₁_int : Integrable f₁) (hf₀_int : Integrable f₀)
    (hμ₁ : μ₁ = volume.withDensity (fun x ↦ ENNReal.ofReal (f₁ x)))
    (hμ₀ : μ₀ = volume.withDensity (fun x ↦ ENNReal.ofReal (f₀ x)))
    (hf₁_sym : ∀ x ≥ 0, f₁ (-x) ≤ f₁ x) (hf₀_sym : ∀ x ≥ 0, f₀ x ≤ f₀ (-x))
    {b : ℝ} (hb : 0 ≤ b) (s : ℝ) :
    drfitOneDimExpObj p₁ p₀ μ₁ μ₀ b s ≤ drfitOneDimExpObj p₁ p₀ μ₁ μ₀ b |s| := by
  rw [(drfitOneDimExpObj_eq_exp_logObj p₁ p₀ hb s).2.2,
    (drfitOneDimExpObj_eq_exp_logObj p₁ p₀ hb |s|).2.2, Real.exp_le_exp]
  exact drfitOneDimLogObj_le_abs hp₁ hp₀ hf₁_nonneg hf₀_nonneg hf₁_int hf₀_int hμ₁ hμ₀
    hf₁_sym hf₀_sym hb s

/-- On `[0, ∞)`, `drfitOneDimLogObj` is monotone for `b ≥ 1` under the Proposition 3 density
conditions. -/
theorem drfitOneDimLogObj_monotoneOn_Ici {p₁ p₀ : ℝ} (hp₁ : 0 ≤ p₁) (hp₀ : 0 ≤ p₀)
    {f₁ f₀ : ℝ → ℝ} {μ₁ μ₀ : Measure ℝ} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₀]
    (hf₁_nonneg : ∀ x, 0 ≤ f₁ x) (hf₀_nonneg : ∀ x, 0 ≤ f₀ x)
    (hf₁_int : Integrable f₁) (hf₀_int : Integrable f₀)
    (hμ₁ : μ₁ = volume.withDensity (fun x ↦ ENNReal.ofReal (f₁ x)))
    (hμ₀ : μ₀ = volume.withDensity (fun x ↦ ENNReal.ofReal (f₀ x)))
    (hf₁_sym : ∀ x ≥ 0, f₁ (-x) ≤ f₁ x) (hf₀_sym : ∀ x ≥ 0, f₀ x ≤ f₀ (-x))
    {b : ℝ} (hb : 1 ≤ b) :
    MonotoneOn (drfitOneDimLogObj p₁ p₀ μ₁ μ₀ b) (Set.Ici 0) := by
  intro s₁ hs₁ s₂ hs₂ h12
  have hb0 : 0 ≤ b := by linarith
  have h1s : 0 < ∫ x, (Real.sigmoid (2 * s₁ * x)) ^ b ∂μ₁ := single_exp_pos hb0 2 s₁
  have h2s : 0 < ∫ x, (Real.sigmoid (-2 * s₁ * x)) ^ b ∂μ₀ := by
    simpa [neg_mul] using single_exp_pos hb0 (-2) s₁
  have h1 : ∫ x, (Real.sigmoid (2 * s₁ * x)) ^ b ∂μ₁ ≤
      ∫ x, (Real.sigmoid (2 * s₂ * x)) ^ b ∂μ₁ := by
    rw [integral_withDensity_ofReal_mul hf₁_nonneg hf₁_int hμ₁,
      integral_withDensity_ofReal_mul hf₁_nonneg hf₁_int hμ₁]
    exact single_integral_monotoneOn hf₁_int hf₁_nonneg hf₁_sym hb hs₁ hs₂ h12
  have h2 : ∫ x, (Real.sigmoid (-2 * s₁ * x)) ^ b ∂μ₀ ≤
      ∫ x, (Real.sigmoid (-2 * s₂ * x)) ^ b ∂μ₀ := by
    rw [neg_sigmoid_integral_eq hf₀_nonneg hf₀_int hμ₀ b s₁,
      neg_sigmoid_integral_eq hf₀_nonneg hf₀_int hμ₀ b s₂]
    exact single_integral_monotoneOn hf₀_int.comp_neg (fun x ↦ hf₀_nonneg (-x))
      (fun x hx ↦ by simpa using hf₀_sym x hx) hb hs₁ hs₂ h12
  rw [drfitOneDimLogObj_def, drfitOneDimLogObj_def]
  exact add_le_add (mul_le_mul_of_nonneg_left (Real.log_le_log h1s h1) hp₁)
    (mul_le_mul_of_nonneg_left (Real.log_le_log h2s h2) hp₀)

/-- Exponentiated counterpart of `drfitOneDimLogObj_monotoneOn_Ici`. -/
theorem drfitOneDimExpObj_monotoneOn_Ici {p₁ p₀ : ℝ} (hp₁ : 0 ≤ p₁) (hp₀ : 0 ≤ p₀)
    {f₁ f₀ : ℝ → ℝ} {μ₁ μ₀ : Measure ℝ} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₀]
    (hf₁_nonneg : ∀ x, 0 ≤ f₁ x) (hf₀_nonneg : ∀ x, 0 ≤ f₀ x)
    (hf₁_int : Integrable f₁) (hf₀_int : Integrable f₀)
    (hμ₁ : μ₁ = volume.withDensity (fun x ↦ ENNReal.ofReal (f₁ x)))
    (hμ₀ : μ₀ = volume.withDensity (fun x ↦ ENNReal.ofReal (f₀ x)))
    (hf₁_sym : ∀ x ≥ 0, f₁ (-x) ≤ f₁ x) (hf₀_sym : ∀ x ≥ 0, f₀ x ≤ f₀ (-x))
    {b : ℝ} (hb : 1 ≤ b) :
    MonotoneOn (drfitOneDimExpObj p₁ p₀ μ₁ μ₀ b) (Set.Ici 0) := by
  intro s₁ hs₁ s₂ hs₂ h12
  have hb0 : 0 ≤ b := by linarith
  rw [(drfitOneDimExpObj_eq_exp_logObj p₁ p₀ hb0 s₁).2.2,
    (drfitOneDimExpObj_eq_exp_logObj p₁ p₀ hb0 s₂).2.2, Real.exp_le_exp]
  exact drfitOneDimLogObj_monotoneOn_Ici hp₁ hp₀ hf₁_nonneg hf₀_nonneg hf₁_int hf₀_int hμ₁ hμ₀
    hf₁_sym hf₀_sym hb hs₁ hs₂ h12

/-- Strict monotonicity on `[0, ∞)` of `drfitOneDimLogObj` under `b > 1` or under `b ≥ 1` with
strict density asymmetry (`main.tex:354-375`). -/
theorem drfitOneDimLogObj_strictMonoOn_Ici {p₁ p₀ : ℝ} (hp₁ : 0 < p₁) (hp₀ : 0 < p₀)
    {f₁ f₀ : ℝ → ℝ} {μ₁ μ₀ : Measure ℝ} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₀]
    (hf₁_nonneg : ∀ x, 0 ≤ f₁ x) (hf₀_nonneg : ∀ x, 0 ≤ f₀ x)
    (hf₁_int : Integrable f₁) (hf₀_int : Integrable f₀)
    (hμ₁ : μ₁ = volume.withDensity (fun x ↦ ENNReal.ofReal (f₁ x)))
    (hμ₀ : μ₀ = volume.withDensity (fun x ↦ ENNReal.ofReal (f₀ x)))
    (hf₁_sym : ∀ x ≥ 0, f₁ (-x) ≤ f₁ x) (hf₀_sym : ∀ x ≥ 0, f₀ x ≤ f₀ (-x))
    {b : ℝ} (hb_strict : 1 < b ∨ (1 ≤ b ∧
      ((0 < ∫ x in Set.Ioi 0, (f₁ x - f₁ (-x))) ∨
        (0 < ∫ x in Set.Ioi 0, (f₀ (-x) - f₀ x))))) :
    StrictMonoOn (drfitOneDimLogObj p₁ p₀ μ₁ μ₀ b) (Set.Ici 0) := by
  intro s₁ hs₁ s₂ hs₂ h12
  have hb1 : 1 ≤ b := hb_strict.elim le_of_lt And.left
  have hb0 : 0 ≤ b := by linarith
  have h1s : 0 < ∫ x, (Real.sigmoid (2 * s₁ * x)) ^ b ∂μ₁ := single_exp_pos hb0 2 s₁
  have h2s : 0 < ∫ x, (Real.sigmoid (-2 * s₁ * x)) ^ b ∂μ₀ := by
    simpa [neg_mul] using single_exp_pos hb0 (-2) s₁
  have hf₁_one : ∫ x, f₁ x = 1 := integral_density_eq_one hf₁_nonneg hf₁_int hμ₁
  have hf₀_one : ∫ x, f₀ (-x) = 1 := by
    rw [integral_neg_eq_self]
    exact integral_density_eq_one hf₀_nonneg hf₀_int hμ₀
  have h1_le : ∫ x, (Real.sigmoid (2 * s₁ * x)) ^ b ∂μ₁ ≤
      ∫ x, (Real.sigmoid (2 * s₂ * x)) ^ b ∂μ₁ := by
    rw [integral_withDensity_ofReal_mul hf₁_nonneg hf₁_int hμ₁,
      integral_withDensity_ofReal_mul hf₁_nonneg hf₁_int hμ₁]
    exact single_integral_monotoneOn hf₁_int hf₁_nonneg hf₁_sym hb1 hs₁ hs₂ h12.le
  have h2_le : ∫ x, (Real.sigmoid (-2 * s₁ * x)) ^ b ∂μ₀ ≤
      ∫ x, (Real.sigmoid (-2 * s₂ * x)) ^ b ∂μ₀ := by
    rw [neg_sigmoid_integral_eq hf₀_nonneg hf₀_int hμ₀ b s₁,
      neg_sigmoid_integral_eq hf₀_nonneg hf₀_int hμ₀ b s₂]
    exact single_integral_monotoneOn hf₀_int.comp_neg (fun x ↦ hf₀_nonneg (-x))
      (fun x hx ↦ by simpa using hf₀_sym x hx) hb1 hs₁ hs₂ h12.le
  rw [drfitOneDimLogObj_def, drfitOneDimLogObj_def]
  have hlog1 : p₁ * Real.log (∫ x, (Real.sigmoid (2 * s₁ * x)) ^ b ∂μ₁) ≤
      p₁ * Real.log (∫ x, (Real.sigmoid (2 * s₂ * x)) ^ b ∂μ₁) :=
    mul_le_mul_of_nonneg_left (Real.log_le_log h1s h1_le) hp₁.le
  have hlog2 : p₀ * Real.log (∫ x, (Real.sigmoid (-2 * s₁ * x)) ^ b ∂μ₀) ≤
      p₀ * Real.log (∫ x, (Real.sigmoid (-2 * s₂ * x)) ^ b ∂μ₀) :=
    mul_le_mul_of_nonneg_left (Real.log_le_log h2s h2_le) hp₀.le
  rcases hb_strict with hb_gt | ⟨_, hasym1 | hasym0⟩
  · have h1_lt : ∫ x, (Real.sigmoid (2 * s₁ * x)) ^ b ∂μ₁ <
        ∫ x, (Real.sigmoid (2 * s₂ * x)) ^ b ∂μ₁ := by
      rw [integral_withDensity_ofReal_mul hf₁_nonneg hf₁_int hμ₁,
        integral_withDensity_ofReal_mul hf₁_nonneg hf₁_int hμ₁]
      exact single_integral_strictMonoOn hf₁_int hf₁_nonneg hf₁_sym hf₁_one (Or.inl hb_gt)
        hs₁ hs₂ h12
    linarith [mul_lt_mul_of_pos_left (Real.log_lt_log h1s h1_lt) hp₁]
  · have h1_lt : ∫ x, (Real.sigmoid (2 * s₁ * x)) ^ b ∂μ₁ <
        ∫ x, (Real.sigmoid (2 * s₂ * x)) ^ b ∂μ₁ := by
      rw [integral_withDensity_ofReal_mul hf₁_nonneg hf₁_int hμ₁,
        integral_withDensity_ofReal_mul hf₁_nonneg hf₁_int hμ₁]
      exact single_integral_strictMonoOn hf₁_int hf₁_nonneg hf₁_sym hf₁_one
        (Or.inr ⟨hb1, hasym1⟩) hs₁ hs₂ h12
    linarith [mul_lt_mul_of_pos_left (Real.log_lt_log h1s h1_lt) hp₁]
  · have h2_lt : ∫ x, (Real.sigmoid (-2 * s₁ * x)) ^ b ∂μ₀ <
        ∫ x, (Real.sigmoid (-2 * s₂ * x)) ^ b ∂μ₀ := by
      rw [neg_sigmoid_integral_eq hf₀_nonneg hf₀_int hμ₀ b s₁,
        neg_sigmoid_integral_eq hf₀_nonneg hf₀_int hμ₀ b s₂]
      exact single_integral_strictMonoOn hf₀_int.comp_neg (fun x ↦ hf₀_nonneg (-x))
        (fun x hx ↦ by simpa using hf₀_sym x hx) hf₀_one
        (Or.inr ⟨hb1, by simpa using hasym0⟩) hs₁ hs₂ h12
    linarith [mul_lt_mul_of_pos_left (Real.log_lt_log h2s h2_lt) hp₀]

/-- Exponentiated counterpart of `drfitOneDimLogObj_strictMonoOn_Ici`. -/
theorem drfitOneDimExpObj_strictMonoOn_Ici {p₁ p₀ : ℝ} (hp₁ : 0 < p₁) (hp₀ : 0 < p₀)
    {f₁ f₀ : ℝ → ℝ} {μ₁ μ₀ : Measure ℝ} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₀]
    (hf₁_nonneg : ∀ x, 0 ≤ f₁ x) (hf₀_nonneg : ∀ x, 0 ≤ f₀ x)
    (hf₁_int : Integrable f₁) (hf₀_int : Integrable f₀)
    (hμ₁ : μ₁ = volume.withDensity (fun x ↦ ENNReal.ofReal (f₁ x)))
    (hμ₀ : μ₀ = volume.withDensity (fun x ↦ ENNReal.ofReal (f₀ x)))
    (hf₁_sym : ∀ x ≥ 0, f₁ (-x) ≤ f₁ x) (hf₀_sym : ∀ x ≥ 0, f₀ x ≤ f₀ (-x))
    {b : ℝ} (hb_strict : 1 < b ∨ (1 ≤ b ∧
      ((0 < ∫ x in Set.Ioi 0, (f₁ x - f₁ (-x))) ∨
        (0 < ∫ x in Set.Ioi 0, (f₀ (-x) - f₀ x))))) :
    StrictMonoOn (drfitOneDimExpObj p₁ p₀ μ₁ μ₀ b) (Set.Ici 0) := by
  intro s₁ hs₁ s₂ hs₂ h12
  have hb0 : 0 ≤ b := by rcases hb_strict with h | ⟨h, _⟩ <;> linarith
  rw [(drfitOneDimExpObj_eq_exp_logObj p₁ p₀ hb0 s₁).2.2,
    (drfitOneDimExpObj_eq_exp_logObj p₁ p₀ hb0 s₂).2.2, Real.exp_lt_exp]
  exact drfitOneDimLogObj_strictMonoOn_Ici hp₁ hp₀ hf₁_nonneg hf₀_nonneg hf₁_int hf₀_int hμ₁ hμ₀
    hf₁_sym hf₀_sym hb_strict hs₁ hs₂ h12

/-- **Proposition 3 (`\label{prop:overestimate}`, `main.tex:354-375`)**: under `b > 1`, or `b ≥ 1`
with strict density asymmetry, `drfitOneDimLogObj` has no finite global maximizer
(`ŝ_w(b) = ∞`). -/
theorem prop_overestimate_strict {p₁ p₀ : ℝ} (hp₁ : 0 < p₁) (hp₀ : 0 < p₀)
    {f₁ f₀ : ℝ → ℝ} {μ₁ μ₀ : Measure ℝ} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₀]
    (hf₁_nonneg : ∀ x, 0 ≤ f₁ x) (hf₀_nonneg : ∀ x, 0 ≤ f₀ x)
    (hf₁_int : Integrable f₁) (hf₀_int : Integrable f₀)
    (hμ₁ : μ₁ = volume.withDensity (fun x ↦ ENNReal.ofReal (f₁ x)))
    (hμ₀ : μ₀ = volume.withDensity (fun x ↦ ENNReal.ofReal (f₀ x)))
    (hf₁_sym : ∀ x ≥ 0, f₁ (-x) ≤ f₁ x) (hf₀_sym : ∀ x ≥ 0, f₀ x ≤ f₀ (-x))
    {b : ℝ} (hb_strict : 1 < b ∨ (1 ≤ b ∧
      ((0 < ∫ x in Set.Ioi 0, (f₁ x - f₁ (-x))) ∨
        (0 < ∫ x in Set.Ioi 0, (f₀ (-x) - f₀ x))))) :
    ¬ ∃ s : ℝ, IsMaxOn (drfitOneDimLogObj p₁ p₀ μ₁ μ₀ b) Set.univ s := by
  rintro ⟨s, hs⟩
  have hb0 : 0 ≤ b := by rcases hb_strict with h | ⟨h, _⟩ <;> linarith
  have h1 := drfitOneDimLogObj_le_abs hp₁.le hp₀.le hf₁_nonneg hf₀_nonneg hf₁_int hf₀_int
    hμ₁ hμ₀ hf₁_sym hf₀_sym hb0 s
  have h2 := drfitOneDimLogObj_strictMonoOn_Ici hp₁ hp₀ hf₁_nonneg hf₀_nonneg hf₁_int hf₀_int
    hμ₁ hμ₀ hf₁_sym hf₀_sym hb_strict (abs_nonneg s)
    (by linarith [abs_nonneg s] : 0 ≤ |s| + 1) (by linarith)
  have hmax : drfitOneDimLogObj p₁ p₀ μ₁ μ₀ b (|s| + 1) ≤ drfitOneDimLogObj p₁ p₀ μ₁ μ₀ b s :=
    hs (mem_univ (|s| + 1))
  linarith

/-- Exponentiated counterpart of `prop_overestimate_strict`: `drfitOneDimExpObj` has no finite
global maximizer. -/
theorem prop_overestimate_exp_strict {p₁ p₀ : ℝ} (hp₁ : 0 < p₁) (hp₀ : 0 < p₀)
    {f₁ f₀ : ℝ → ℝ} {μ₁ μ₀ : Measure ℝ} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₀]
    (hf₁_nonneg : ∀ x, 0 ≤ f₁ x) (hf₀_nonneg : ∀ x, 0 ≤ f₀ x)
    (hf₁_int : Integrable f₁) (hf₀_int : Integrable f₀)
    (hμ₁ : μ₁ = volume.withDensity (fun x ↦ ENNReal.ofReal (f₁ x)))
    (hμ₀ : μ₀ = volume.withDensity (fun x ↦ ENNReal.ofReal (f₀ x)))
    (hf₁_sym : ∀ x ≥ 0, f₁ (-x) ≤ f₁ x) (hf₀_sym : ∀ x ≥ 0, f₀ x ≤ f₀ (-x))
    {b : ℝ} (hb_strict : 1 < b ∨ (1 ≤ b ∧
      ((0 < ∫ x in Set.Ioi 0, (f₁ x - f₁ (-x))) ∨
        (0 < ∫ x in Set.Ioi 0, (f₀ (-x) - f₀ x))))) :
    ¬ ∃ s : ℝ, IsMaxOn (drfitOneDimExpObj p₁ p₀ μ₁ μ₀ b) Set.univ s := by
  rintro ⟨s, hs⟩
  have hb0 : 0 ≤ b := by rcases hb_strict with h | ⟨h, _⟩ <;> linarith
  have h1 := drfitOneDimExpObj_le_abs hp₁.le hp₀.le hf₁_nonneg hf₀_nonneg hf₁_int hf₀_int
    hμ₁ hμ₀ hf₁_sym hf₀_sym hb0 s
  have h2 := drfitOneDimExpObj_strictMonoOn_Ici hp₁ hp₀ hf₁_nonneg hf₀_nonneg hf₁_int hf₀_int
    hμ₁ hμ₀ hf₁_sym hf₀_sym hb_strict (abs_nonneg s)
    (by linarith [abs_nonneg s] : 0 ≤ |s| + 1) (by linarith)
  have hmax : drfitOneDimExpObj p₁ p₀ μ₁ μ₀ b (|s| + 1) ≤ drfitOneDimExpObj p₁ p₀ μ₁ μ₀ b s :=
    hs (mem_univ (|s| + 1))
  linarith

/-- Boundary omission at `b = 1` in Proposition 3 (`main.tex:354-357`): when `b = 1` and
both densities `f₁, f₀` are even, `drfitOneDimLogObj` is constant in `s` and every `s ∈ ℝ` is a
global maximizer. -/
theorem prop_overestimate_b_one_symmetric_counterexample (p₁ p₀ : ℝ)
    {f₁ f₀ : ℝ → ℝ} {μ₁ μ₀ : Measure ℝ} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₀]
    (hf₁_nonneg : ∀ x, 0 ≤ f₁ x) (hf₀_nonneg : ∀ x, 0 ≤ f₀ x)
    (hf₁_int : Integrable f₁) (hf₀_int : Integrable f₀)
    (hμ₁ : μ₁ = volume.withDensity (fun x ↦ ENNReal.ofReal (f₁ x)))
    (hμ₀ : μ₀ = volume.withDensity (fun x ↦ ENNReal.ofReal (f₀ x)))
    (hf₁_even : ∀ x, f₁ (-x) = f₁ x) (hf₀_even : ∀ x, f₀ (-x) = f₀ x) :
    (∀ s : ℝ, drfitOneDimLogObj p₁ p₀ μ₁ μ₀ 1 s = (p₁ + p₀) * Real.log (1 / 2)) ∧
      ∀ s : ℝ, IsMaxOn (drfitOneDimLogObj p₁ p₀ μ₁ μ₀ 1) Set.univ s := by
  have hhalf : ∀ {f : ℝ → ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ],
      (∀ x, 0 ≤ f x) → Integrable f → μ = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)) →
      (∀ x, f (-x) = f x) → ∀ s : ℝ, ∫ x, (Real.sigmoid (2 * s * x)) ^ (1 : ℝ) ∂μ = 1 / 2 := by
    intro f μ hprob hf_nn hf_i hμ hf_ev s
    rw [integral_withDensity_ofReal_mul hf_nn hf_i hμ,
      density_folding_sigmoid_rpow hf_i zero_le_one s]
    have h1 : (∫ x in Set.Ioi 0,
        ((Real.sigmoid (2 * s * x)) ^ (1 : ℝ) + (Real.sigmoid (-2 * s * x)) ^ (1 : ℝ)) * f (-x)) =
        ∫ x in Set.Ioi 0, f x := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
      rw [Real.rpow_one, Real.rpow_one, show -2 * s * x = -(2 * s * x) by ring,
        Real.sigmoid_neg, hf_ev x]
      ring
    have h2 : (∫ x in Set.Ioi 0, (Real.sigmoid (2 * s * x)) ^ (1 : ℝ) * (f x - f (-x))) = 0 := by
      have hzero : (fun x ↦ (Real.sigmoid (2 * s * x)) ^ (1 : ℝ) * (f x - f (-x))) =
          fun _ ↦ (0 : ℝ) := by
        ext x; rw [hf_ev x, sub_self, mul_zero]
      rw [hzero, integral_zero]
    rw [h1, h2, add_zero]
    have hsplit : ∫ x, f x = (∫ x in Set.Iic 0, f x) + (∫ x in Set.Ioi 0, f x) := by
      rw [← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hf_i.integrableOn hf_i.integrableOn, Iic_union_Ioi, Measure.restrict_univ]
    have hfold : ∫ x in Set.Iic 0, f x = ∫ x in Set.Ioi 0, f x := by
      have hcomp := integral_comp_neg_Iic (0 : ℝ) f
      simp only [neg_zero, hf_ev] at hcomp
      exact hcomp
    have hone := integral_density_eq_one hf_nn hf_i hμ
    linarith
  have hconst : ∀ s : ℝ, drfitOneDimLogObj p₁ p₀ μ₁ μ₀ 1 s = (p₁ + p₀) * Real.log (1 / 2) := by
    intro s
    rw [drfitOneDimLogObj_def]
    have hi1 := hhalf hf₁_nonneg hf₁_int hμ₁ hf₁_even s
    have hi0 : ∫ x, (Real.sigmoid (-2 * s * x)) ^ (1 : ℝ) ∂μ₀ = 1 / 2 := by
      simpa [neg_mul] using hhalf hf₀_nonneg hf₀_int hμ₀ hf₀_even (-s)
    rw [hi1, hi0]
    ring
  refine ⟨hconst, fun s y _ ↦ ?_⟩
  change drfitOneDimLogObj p₁ p₀ μ₁ μ₀ 1 y ≤ drfitOneDimLogObj p₁ p₀ μ₁ μ₀ 1 s
  rw [hconst y, hconst s]

end Proposition3

section Proposition4Calculus

/-- Positivity of `drfitGradKernel t b`. -/
theorem drfitGradKernel_pos (t b : ℝ) : 0 < drfitGradKernel t b := by
  rw [drfitGradKernel_def]; positivity

/-- Bound `drfitGradKernel t b < 1` for `b ≥ 0`. -/
theorem drfitGradKernel_lt_one (t : ℝ) {b : ℝ} (hb : 0 ≤ b) : drfitGradKernel t b < 1 := by
  rw [drfitGradKernel_def, div_lt_one (by positivity)]
  have h1 : 1 ≤ 1 + Real.exp (-2 * t) := by linarith [Real.exp_pos (-2 * t)]
  have hle : 1 + Real.exp (-2 * t) ≤ (1 + Real.exp (-2 * t)) ^ (b + 1) :=
    Real.self_le_rpow_of_one_le h1 (by linarith)
  linarith [Real.exp_pos (-2 * t)]

private lemma continuous_drfitGradKernel_s (s b : ℝ) :
    Continuous (fun x : ℝ ↦ x * drfitGradKernel (s * x) b) := by
  have h : (fun x : ℝ ↦ x * drfitGradKernel (s * x) b) =
      fun x ↦ x * (Real.exp (-2 * s * x) / (1 + Real.exp (-2 * s * x)) ^ (b + 1)) := by
    ext x; rw [drfitGradKernel_def, show -2 * (s * x) = -2 * s * x by ring]
  rw [h]
  have hexp : Continuous fun x : ℝ ↦ Real.exp (-2 * s * x) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hden : Continuous fun x : ℝ ↦ (1 + Real.exp (-2 * s * x)) ^ (b + 1) :=
    (continuous_const.add hexp).rpow_const
      (fun x ↦ Or.inl (by positivity : 1 + Real.exp (-2 * s * x) ≠ 0))
  exact continuous_id.mul (hexp.div hden fun x ↦ by positivity)

private lemma continuous_log_one_add_exp_s (s : ℝ) :
    Continuous (fun x : ℝ ↦ Real.log (1 + Real.exp (-2 * s * x))) :=
  (continuous_const.add (Real.continuous_exp.comp (continuous_const.mul continuous_id))).log
    fun _ ↦ (add_pos one_pos (Real.exp_pos _)).ne'

/-- Integrability of `x ↦ x * drfitGradKernel (s * x) b` under `Integrable id μ₁` and `0 ≤ b`. -/
theorem integrable_drfitStationaryMoment {μ₁ : Measure ℝ} (hint : Integrable id μ₁)
    {b : ℝ} (hb : 0 ≤ b) (s : ℝ) :
    Integrable (fun x : ℝ ↦ x * drfitGradKernel (s * x) b) μ₁ := by
  refine hint.norm.mono' (continuous_drfitGradKernel_s s b).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (drfitGradKernel_pos _ _)]
  exact mul_le_of_le_one_right (abs_nonneg x) (drfitGradKernel_lt_one _ hb).le

/-- Exact derivative of `drfitSymmOneDimExp μ₁ b` with respect to `s` (`main.tex:396-398`). -/
theorem hasDerivAt_drfitSymmOneDimExp {μ₁ : Measure ℝ} [IsFiniteMeasure μ₁]
    (hint : Integrable id μ₁) {b : ℝ} (hb : 0 < b) (s : ℝ) :
    HasDerivAt (drfitSymmOneDimExp μ₁ b) (2 * b * drfitStationaryMoment μ₁ b s) s := by
  have hF_meas : ∀ t : ℝ, AEStronglyMeasurable (fun x : ℝ ↦ (Real.sigmoid (2 * t * x)) ^ b) μ₁ :=
    fun t ↦ ((_root_.continuous_sigmoid.comp (continuous_const.mul continuous_id)).rpow_const
      (fun _ ↦ Or.inr hb.le)).aestronglyMeasurable
  have hF_int : Integrable (fun x : ℝ ↦ (Real.sigmoid (2 * s * x)) ^ b) μ₁ :=
    (integrable_const (1 : ℝ)).mono' (hF_meas s) (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Real.sigmoid_nonneg _) _)]
      exact Real.rpow_le_one (Real.sigmoid_nonneg _) (Real.sigmoid_le_one _) hb.le)
  have hderiv := hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Set.univ) (x₀ := s)
    (F := fun t x ↦ (Real.sigmoid (2 * t * x)) ^ b)
    (F' := fun t x ↦ 2 * b * (x * drfitGradKernel (t * x) b))
    (bound := fun x ↦ (2 * b) * |x|) univ_mem (Eventually.of_forall hF_meas) hF_int
    ((continuous_drfitGradKernel_s s b).const_mul (2 * b)).aestronglyMeasurable
    (Eventually.of_forall fun x t _ ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 2 * b), abs_mul,
        abs_of_pos (drfitGradKernel_pos _ _)]
      exact mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_right (abs_nonneg x) (drfitGradKernel_lt_one _ hb.le).le) (by positivity))
    (hint.norm.const_mul (2 * b))
    (Eventually.of_forall fun x t _ ↦ by
      have hu : (fun u : ℝ ↦ (Real.sigmoid (2 * u * x)) ^ b) =
          fun u ↦ (1 + Real.exp (-2 * (u * x))) ^ (-b) := by
        ext u
        rw [Real.sigmoid_def, show -(2 * u * x) = -2 * (u * x) by ring,
          ← Real.rpow_neg_one, ← Real.rpow_mul (by positivity)]
        ring_nf
      have hlin : HasDerivAt (fun u : ℝ ↦ -2 * (u * x)) (-2 * x) t := by
        simpa using (((hasDerivAt_id t).mul_const x).const_mul (-2))
      have hbase : HasDerivAt (fun u : ℝ ↦ 1 + Real.exp (-2 * (u * x)))
          ((-2 * x) * Real.exp (-2 * (t * x))) t := by
        simpa [mul_comm] using hlin.exp.const_add 1
      have hpow := hbase.rpow_const (p := -b)
        (Or.inl (by positivity : 1 + Real.exp (-2 * (t * x)) ≠ 0))
      rw [hu]
      refine hpow.congr_deriv ?_
      rw [drfitGradKernel_def, show (-b - 1 : ℝ) = -(b + 1) by ring, Real.rpow_neg (by positivity)]
      ring)
  have heq : (∫ x, 2 * b * (x * drfitGradKernel (s * x) b) ∂μ₁) =
      2 * b * drfitStationaryMoment μ₁ b s := by
    rw [integral_const_mul, drfitStationaryMoment_def]
  rw [heq] at hderiv
  refine hderiv.2.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [drfitSymmOneDimExp_def]

private lemma gradKernel_mul_log_le {t b₀ b : ℝ} (hb₀ : 0 < b₀) (hb : b₀ / 2 < b) :
    drfitGradKernel t b * Real.log (1 + Real.exp (-2 * t)) ≤ 2 / b₀ := by
  let u : ℝ := Real.exp (-2 * t)
  have hu : 0 < u := Real.exp_pos _
  have h1u : 1 ≤ 1 + u := by linarith
  have hlog : Real.log (1 + u) ≤ (2 / b₀) * (1 + u) ^ (b₀ / 2) := by
    have hpow := Real.log_le_sub_one_of_pos
      (Real.rpow_pos_of_pos (by positivity : 0 < 1 + u) (b₀ / 2))
    rw [Real.log_rpow (by positivity)] at hpow
    have h2 : (b₀ / 2) * Real.log (1 + u) ≤ (1 + u) ^ (b₀ / 2) := by linarith
    calc
      Real.log (1 + u) = (2 / b₀) * ((b₀ / 2) * Real.log (1 + u)) := by field_simp [hb₀.ne']
      _ ≤ (2 / b₀) * (1 + u) ^ (b₀ / 2) := mul_le_mul_of_nonneg_left h2 (by positivity)
  have hrpow : (1 + u) ^ (b₀ / 2 + 1) ≤ (1 + u) ^ (b + 1) :=
    Real.rpow_le_rpow_of_exponent_le h1u (by linarith)
  rw [drfitGradKernel_def]
  change u / (1 + u) ^ (b + 1) * Real.log (1 + u) ≤ 2 / b₀
  calc
    u / (1 + u) ^ (b + 1) * Real.log (1 + u)
      ≤ (1 + u) / (1 + u) ^ (b₀ / 2 + 1) * ((2 / b₀) * (1 + u) ^ (b₀ / 2)) := by
        refine mul_le_mul (div_le_div₀ (by positivity) (by linarith) (by positivity) hrpow)
          hlog (Real.log_nonneg h1u) (by positivity)
    _ = 2 / b₀ := by
        rw [Real.rpow_add (by positivity), Real.rpow_one]
        have hp1 : 0 < (1 + u) ^ (b₀ / 2) := by positivity
        have hp2 : 0 < 1 + u := by positivity
        field_simp [hp1.ne', hp2.ne']

/-- Differentiation of `drfitStationaryMoment μ₁ b s` with respect to `b` (`main.tex:419`). -/
theorem hasDerivAt_drfitStationaryMoment_b {μ₁ : Measure ℝ} (hint : Integrable id μ₁)
    {b : ℝ} (hb : 0 < b) (s : ℝ) :
    HasDerivAt (fun b' : ℝ ↦ drfitStationaryMoment μ₁ b' s)
      (-∫ x, x * drfitGradKernel (s * x) b * Real.log (1 + Real.exp (-2 * s * x)) ∂μ₁) b := by
  have hF_meas : ∀ b' : ℝ, AEStronglyMeasurable (fun x : ℝ ↦ x * drfitGradKernel (s * x) b') μ₁ :=
    fun b' ↦ (continuous_drfitGradKernel_s s b').aestronglyMeasurable
  have hF'_cont : ∀ b' : ℝ, Continuous fun x : ℝ ↦
      -(x * drfitGradKernel (s * x) b' * Real.log (1 + Real.exp (-2 * s * x))) := fun b' ↦
    ((continuous_drfitGradKernel_s s b').mul (continuous_log_one_add_exp_s s)).neg
  have hderiv := hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Set.Ioi (b / 2)) (x₀ := b)
    (F := fun b' x ↦ x * drfitGradKernel (s * x) b')
    (F' := fun b' x ↦ -(x * drfitGradKernel (s * x) b' * Real.log (1 + Real.exp (-2 * s * x))))
    (bound := fun x ↦ (2 / b) * |x|) (Ioi_mem_nhds (by linarith))
    (Eventually.of_forall hF_meas) (integrable_drfitStationaryMoment hint hb.le s)
    (hF'_cont b).aestronglyMeasurable
    (Eventually.of_forall fun x b' hb' ↦ by
      rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_mul,
        abs_of_pos (drfitGradKernel_pos _ _),
        abs_of_nonneg (Real.log_nonneg (by linarith [Real.exp_pos (-2 * s * x)])),
        mul_assoc, show -2 * s * x = -2 * (s * x) by ring]
      exact mul_le_mul_of_nonneg_left (gradKernel_mul_log_le hb hb') (abs_nonneg x) |>.trans_eq
        (mul_comm _ _))
    (hint.norm.const_mul (2 / b))
    (Eventually.of_forall fun x b' _ ↦ by
      have hu : (fun u : ℝ ↦ x * drfitGradKernel (s * x) u) =
          fun u ↦ (x * Real.exp (-2 * (s * x))) * (1 + Real.exp (-2 * (s * x))) ^ (-(u + 1)) := by
        ext u
        rw [drfitGradKernel_def, Real.rpow_neg (by positivity), div_eq_mul_inv, mul_assoc]
      have hlin : HasDerivAt (fun u : ℝ ↦ -(u + 1)) (-1) b' :=
        (hasDerivAt_id b').add_const (1 : ℝ) |>.neg
      have hpow := hlin.const_rpow (by positivity : 0 < 1 + Real.exp (-2 * (s * x)))
      have hmul := hpow.const_mul (x * Real.exp (-2 * (s * x)))
      rw [hu]
      refine hmul.congr_deriv ?_
      rw [Real.rpow_neg (by positivity), drfitGradKernel_def,
        show -2 * s * x = -2 * (s * x) by ring]
      ring)
  have heq : (∫ x, -(x * drfitGradKernel (s * x) b * Real.log (1 + Real.exp (-2 * s * x))) ∂μ₁) =
      -∫ x, x * drfitGradKernel (s * x) b * Real.log (1 + Real.exp (-2 * s * x)) ∂μ₁ :=
    integral_neg _
  rw [heq] at hderiv
  refine hderiv.2.congr_of_eventuallyEq (Eventually.of_forall fun b' ↦ ?_)
  dsimp only
  rw [drfitStationaryMoment_def]

/-- Strict positivity of `∂M/∂b` at any stationary point `M(b, s) = 0` with `s > 0`, `b > 0`,
and `μ₁ ≠ Measure.dirac 0` (`main.tex:419-423`). -/
theorem drfitStationaryMoment_deriv_b_pos {μ₁ : Measure ℝ} [IsProbabilityMeasure μ₁]
    (hint : Integrable id μ₁) {s b : ℝ} (hs : 0 < s) (hb : 0 < b)
    (hstat : drfitStationaryMoment μ₁ b s = 0) (hne : μ₁ ≠ Measure.dirac 0) :
    0 < -∫ x, x * drfitGradKernel (s * x) b * Real.log (1 + Real.exp (-2 * s * x)) ∂μ₁ := by
  have hint_m : Integrable (fun x : ℝ ↦ x * drfitGradKernel (s * x) b) μ₁ :=
    integrable_drfitStationaryMoment hint hb.le s
  have hint_mlog : Integrable
      (fun x : ℝ ↦ x * drfitGradKernel (s * x) b * Real.log (1 + Real.exp (-2 * s * x))) μ₁ := by
    have hcont : Continuous fun x : ℝ ↦
        x * drfitGradKernel (s * x) b * Real.log (1 + Real.exp (-2 * s * x)) :=
      (continuous_drfitGradKernel_s s b).mul (continuous_log_one_add_exp_s s)
    refine (hint.norm.const_mul (2 / b)).mono' hcont.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (drfitGradKernel_pos _ _),
      abs_of_nonneg (Real.log_nonneg (by linarith [Real.exp_pos (-2 * s * x)])),
      mul_assoc, show -2 * s * x = -2 * (s * x) by ring]
    exact (mul_le_mul_of_nonneg_left
      (gradKernel_mul_log_le hb (by linarith : b / 2 < b)) (abs_nonneg x)).trans_eq (mul_comm _ _)
  have hint_diff : Integrable (fun x : ℝ ↦
      Real.log 2 * (x * drfitGradKernel (s * x) b) -
        x * drfitGradKernel (s * x) b * Real.log (1 + Real.exp (-2 * s * x))) μ₁ :=
    (hint_m.const_mul (Real.log 2)).sub hint_mlog
  have heq : -∫ x, x * drfitGradKernel (s * x) b * Real.log (1 + Real.exp (-2 * s * x)) ∂μ₁ =
      ∫ x, (Real.log 2 * (x * drfitGradKernel (s * x) b) -
        x * drfitGradKernel (s * x) b * Real.log (1 + Real.exp (-2 * s * x))) ∂μ₁ := by
    rw [integral_sub (hint_m.const_mul _) hint_mlog, integral_const_mul,
      ← drfitStationaryMoment_def, hstat, mul_zero, zero_sub]
  rw [heq]
  refine integral_pos_of_nonneg_of_pos_on_set hint_diff (fun x ↦ ?_) (fun x hx ↦ ?_)
    (pos_measure_ne_zero_of_ne_dirac hne)
  · have hfac : Real.log 2 * (x * drfitGradKernel (s * x) b) -
        x * drfitGradKernel (s * x) b * Real.log (1 + Real.exp (-2 * s * x)) =
        (x * drfitGradKernel (s * x) b) *
          (Real.log 2 - Real.log (1 + Real.exp (-2 * s * x))) := by ring
    rw [hfac]
    rcases le_total 0 x with hx | hx
    · refine mul_nonneg (mul_nonneg hx (drfitGradKernel_pos _ _).le) (sub_nonneg.mpr ?_)
      exact Real.log_le_log (by positivity)
        (by linarith [Real.exp_le_one_iff.mpr (by nlinarith : -2 * s * x ≤ 0)])
    · refine mul_nonneg_of_nonpos_of_nonpos
        (mul_nonpos_of_nonpos_of_nonneg hx (drfitGradKernel_pos _ _).le) (sub_nonpos.mpr ?_)
      exact Real.log_le_log (by positivity)
        (by linarith [Real.one_le_exp (by nlinarith : 0 ≤ -2 * s * x)])
  · have hfac : Real.log 2 * (x * drfitGradKernel (s * x) b) -
        x * drfitGradKernel (s * x) b * Real.log (1 + Real.exp (-2 * s * x)) =
        (x * drfitGradKernel (s * x) b) *
          (Real.log 2 - Real.log (1 + Real.exp (-2 * s * x))) := by ring
    rw [hfac]
    rcases lt_or_gt_of_ne hx with hx | hx
    · refine mul_pos_of_neg_of_neg
        (mul_neg_of_neg_of_pos hx (drfitGradKernel_pos _ _)) (sub_neg.mpr ?_)
      exact Real.log_lt_log (by positivity)
        (by linarith [Real.one_lt_exp_iff.mpr (by nlinarith : 0 < -2 * s * x)])
    · refine mul_pos (mul_pos hx (drfitGradKernel_pos _ _)) (sub_pos.mpr ?_)
      exact Real.log_lt_log (by positivity)
        (by linarith [Real.exp_lt_one_iff.mpr (by nlinarith : -2 * s * x < 0)])

end Proposition4Calculus

end Papers.arxiv_2112_08102
