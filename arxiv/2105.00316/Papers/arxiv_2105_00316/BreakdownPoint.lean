module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saptarshi Chakraborty, Debolina Paul,
   Swagatam Das, "t-Entropy: A New Measure of Uncertainty with Some Applications",
   arXiv:2105.00316 (v2), https://arxiv.org/abs/2105.00316. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_00316.Defs
public import Papers.arxiv_2105_00316.Convexity
public import Papers.arxiv_2105_00316.DivergenceAndEstimator
public import Mathlib.Analysis.Normed.Group.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Breakdown Point of the Minimum $t$-Divergence Estimator

Formalization of Section 5.2 (Theorem 2 and robustness analysis) of Saptarshi Chakraborty,
Debolina Paul, and Swagatam Das, *"t-Entropy: A New Measure of Uncertainty with Some
Applications"* (`arXiv:2105.00316v2`), proved under standard Lean axioms.

## Main declarations

- `tDivKern_mono_left`, `tDivKern_sub_pi_div_two_mul_ge`, `abs_tDivKern_sub_le_pi_div_two`,
  `integral_tDivKern_scale_ge`: elementary monotonicity, tangent-line, and $(\pi / 2)$-Lipschitz
  kernel estimates.
- `tDivDensity_contaminated_at_model_upper_bound`, `tDivDensity_contaminated_lower_bound`:
  non-asymptotic bounds comparing `D_t((1 - ε) g + ε k ‖ g)` against `breakdownUpperBound ε`
  and `D_t((1 - ε) g + ε k ‖ f)` against `breakdownLowerBound ε` (`main.tex:832-878`).
- `tDivDensity_contaminated_at_fixed_param_bound`,
  `tDivDensity_contaminated_at_fixed_param_lower_bound`,
  `tDivDensity_contaminated_at_fixed_param_tendsto`: general Park–Basu fixed-parameter upper,
  lower, and convergence bounds (`main.tex:857-873`) under `A1` and `A2`.
- `tEstimator_breakdown_point_ge_half`, `tEstimator_no_breakdown_general`: Theorem 2
  (`main.tex:828-830`), proving under Park–Basu assumptions `A1` and `A3'`
  (`∫ min g f_{θ_n} → 0`) that no contaminating sequence drives a minimizer sequence to
  infinity when `0 ≤ ε < 1 / 2`.
- `tentDensity`, `witness_theorem2_joint`: non-degenerate location-family witness jointly
  satisfying all hypotheses of `tEstimator_breakdown_point_ge_half` on `(ℝ, volume)`.
  The literal-`A3` counterexample lives in `BreakdownCounterexample.lean`.

## Source correspondence

- `main.tex:820-885` (`Theorem 2`): `tDivDensity_contaminated_at_model_upper_bound`,
  `tDivDensity_contaminated_lower_bound`, `tDivDensity_contaminated_at_fixed_param_bound`,
  `tDivDensity_contaminated_at_fixed_param_lower_bound`,
  `tDivDensity_contaminated_at_fixed_param_tendsto`, `tEstimator_breakdown_point_ge_half`,
  `tEstimator_no_breakdown_general`.

## Formalization notes

- `main.tex:825` states assumption `A3` as $\int \min\{f_{\theta_n}, k_n\} \to 0$, whereas the
  proof (`main.tex:840, 848`) uses Park–Basu's $\int \min\{g, f_{\theta_n}\} \to 0$ (`A3'`).
  See `BreakdownCounterexample.lean` (`breakdown_literal_A3_counterexample`) for a continuous
  identifiable family on `(ℝ, volume)` satisfying literal `A1`–`A3` that breaks down for
  every `ε ∈ (0, 1 / 2)`.
-/

public section

noncomputable section

open scoped BigOperators Topology
open Filter MeasureTheory Real Set

namespace Papers.arxiv_2105_00316

section KernelEstimates

/-- Monotonicity of `tDivKern` in its first argument: for `0 ≤ p₁ ≤ p₂` and `0 ≤ q`,
`tDivKern p₁ q ≤ tDivKern p₂ q`. -/
theorem tDivKern_mono_left {p₁ p₂ q : ℝ} (hp₁ : 0 ≤ p₁) (hq : 0 ≤ q) (h : p₁ ≤ p₂) :
    tDivKern p₁ q ≤ tDivKern p₂ q := by
  rcases hp₁.eq_or_lt with rfl | hp₁_pos
  · rw [tDivKern_zero_left]
    exact tDivKern_nonneg (hp₁.trans h)
  · have hp₂_pos : 0 < p₂ := hp₁_pos.trans_le h
    rw [tDivKern_def, tDivKern_def]
    have hdiv : q / p₂ ≤ q / p₁ := div_le_div_of_nonneg_left hq hp₁_pos h
    have harc : Real.pi / 2 - Real.arctan (q / p₁) ≤ Real.pi / 2 - Real.arctan (q / p₂) :=
      sub_le_sub_left (Real.arctan_mono hdiv) _
    exact mul_le_mul h harc (sub_nonneg.mpr (Real.arctan_lt_pi_div_two _).le) hp₂_pos.le

/-- Tangent lower bound at `0` for `Real.arctan`: `p * (Real.pi / 2) - q ≤ tDivKern p q`
for all `p, q ≥ 0`. -/
theorem tDivKern_sub_pi_div_two_mul_ge {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    p * (Real.pi / 2) - q ≤ tDivKern p q := by
  rcases hp.eq_or_lt with rfl | hp_pos
  · simp only [zero_mul, zero_sub, tDivKern_zero_left, neg_nonpos]; exact hq
  · rw [tDivKern_def]
    have harc_le : Real.arctan (q / p) ≤ q / p := by
      have h0 : Real.arctan 0 = 0 := Real.arctan_zero
      rcases (div_nonneg hq hp_pos.le).eq_or_lt with h0' | hu_pos
      · rw [← h0']; simp
      · obtain ⟨ξ, _, hslope⟩ := exists_hasDerivAt_eq_slope Real.arctan
          (fun t ↦ 1 / (1 + t ^ 2)) hu_pos Real.continuous_arctan.continuousOn
          fun t _ ↦ Real.hasDerivAt_arctan t
        have hdiv_le : 1 / (1 + ξ ^ 2) ≤ 1 := div_le_one_of_le₀ (by linarith [sq_nonneg ξ])
          (by positivity)
        have harc_eq : Real.arctan (q / p) = (1 / (1 + ξ ^ 2)) * (q / p) := by
          have hs : (Real.arctan (q / p) - 0) / (q / p - 0) = 1 / (1 + ξ ^ 2) := by
            simpa only [h0] using hslope.symm
          rw [sub_zero, sub_zero] at hs
          calc Real.arctan (q / p)
              = (Real.arctan (q / p) / (q / p)) * (q / p) := (div_mul_cancel₀ _ hu_pos.ne').symm
            _ = (1 / (1 + ξ ^ 2)) * (q / p) := by rw [hs]
        nlinarith [div_nonneg hq hp_pos.le]
    have hmul : p * Real.arctan (q / p) ≤ q := by
      calc p * Real.arctan (q / p) ≤ p * (q / p) := mul_le_mul_of_nonneg_left harc_le hp_pos.le
        _ = q := mul_div_cancel₀ _ hp_pos.ne'
    linarith

/-- Sharp `(Real.pi / 2)`-Lipschitz bound in the first argument of `tDivKern` on `[0, ∞)`:
for `0 ≤ p₁, p₂, q`, `|tDivKern p₁ q - tDivKern p₂ q| ≤ (Real.pi / 2) * |p₁ - p₂|`. -/
theorem abs_tDivKern_sub_le_pi_div_two {p₁ p₂ q : ℝ} (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂)
    (hq : 0 ≤ q) :
    |tDivKern p₁ q - tDivKern p₂ q| ≤ (Real.pi / 2) * |p₁ - p₂| := by
  rcases hq.eq_or_lt with rfl | hq_pos
  · simp only [tDivKern_zero_right]
    rw [← sub_mul, abs_mul, abs_of_pos Real.pi_div_two_pos, mul_comm]
  · set φ : ℝ → ℝ := fun u ↦ u * Real.arctan u
    have hlip : ∀ {a b : ℝ}, 0 ≤ a → a < b → |φ b - φ a| ≤ (Real.pi / 2) * (b - a) := by
      intro a b ha hab
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope φ
        (fun t ↦ Real.arctan t + t / (1 + t ^ 2)) hab
        (continuous_id.mul Real.continuous_arctan).continuousOn
        fun t _ ↦ hasDerivAt_mul_arctan t
      have hbd := mul_arctan_deriv_mem_Ico (ha.trans hξ.1.le)
      have hdiff : φ b - φ a = (Real.arctan ξ + ξ / (1 + ξ ^ 2)) * (b - a) := by
        rw [hslope, div_mul_cancel₀ _ (sub_pos.mpr hab).ne']
      rw [hdiff, abs_mul, abs_of_nonneg hbd.1, abs_of_pos (sub_pos.mpr hab)]
      exact mul_le_mul_of_nonneg_right hbd.2.le (sub_pos.mpr hab).le
    rw [tDivKern_eq_perspective hp₁ hq_pos, tDivKern_eq_perspective hp₂ hq_pos, ← mul_sub,
      abs_mul, abs_of_pos hq_pos]
    rcases lt_trichotomy (p₁ / q) (p₂ / q) with hlt | heq | hlt
    · rw [abs_sub_comm]
      have hsub := hlip (div_nonneg hp₁ hq_pos.le) hlt
      calc q * |φ (p₂ / q) - φ (p₁ / q)|
          ≤ q * ((Real.pi / 2) * (p₂ / q - p₁ / q)) := mul_le_mul_of_nonneg_left hsub hq_pos.le
        _ = (Real.pi / 2) * (p₂ - p₁) := by field_simp [hq_pos.ne']
        _ ≤ (Real.pi / 2) * |p₂ - p₁| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) Real.pi_div_two_pos.le
        _ = (Real.pi / 2) * |p₁ - p₂| := by rw [abs_sub_comm]
    · rw [heq, sub_self, abs_zero, mul_zero]; positivity
    · have hsub := hlip (div_nonneg hp₂ hq_pos.le) hlt
      calc q * |φ (p₁ / q) - φ (p₂ / q)|
          ≤ q * ((Real.pi / 2) * (p₁ / q - p₂ / q)) := mul_le_mul_of_nonneg_left hsub hq_pos.le
        _ = (Real.pi / 2) * (p₁ - p₂) := by field_simp [hq_pos.ne']
        _ ≤ (Real.pi / 2) * |p₁ - p₂| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) Real.pi_div_two_pos.le

private lemma arctan_inv_tangent_ineq {ε u : ℝ} (hε : 0 < ε) (hu : 0 ≤ u) :
    Real.arctan ε - (ε ^ 2 / (1 + ε ^ 2)) * (u - 1 / ε) ≤
      Real.pi / 2 - Real.arctan u := by
  let ψ : ℝ → ℝ := fun t ↦ Real.pi / 2 - Real.arctan t
  have hderiv : ∀ t : ℝ, HasDerivAt ψ (-(1 / (1 + t ^ 2))) t := fun t ↦
    (Real.hasDerivAt_arctan t).const_sub (Real.pi / 2)
  have hcont : Continuous ψ := continuous_const.sub Real.continuous_arctan
  set u₀ : ℝ := 1 / ε
  have hu₀_pos : 0 < u₀ := one_div_pos.mpr hε
  have hval0 : ψ u₀ = Real.arctan ε := by
    dsimp [ψ, u₀]; rw [one_div, Real.arctan_inv_of_pos hε]; ring
  have hslope0 : -(1 / (1 + u₀ ^ 2)) = -(ε ^ 2 / (1 + ε ^ 2)) := by
    dsimp [u₀]; field_simp [hε.ne']; ring
  rcases lt_trichotomy u u₀ with hlt | rfl | hgt
  · obtain ⟨ξ, hξ, hs⟩ := exists_hasDerivAt_eq_slope ψ (fun t ↦ -(1 / (1 + t ^ 2))) hlt
      hcont.continuousOn fun t _ ↦ hderiv t
    have hξ2 : ξ ^ 2 < u₀ ^ 2 := by nlinarith [hu.trans hξ.1.le, hξ.2]
    have hd : -(1 / (1 + ξ ^ 2)) ≤ -(1 / (1 + u₀ ^ 2)) := by
      rw [neg_le_neg_iff, one_div_le_one_div (by positivity) (by positivity)]
      linarith
    have hdiff : ψ u₀ - ψ u = -(1 / (1 + ξ ^ 2)) * (u₀ - u) := by
      rw [hs, div_mul_cancel₀ _ (sub_pos.mpr hlt).ne']
    have hpos : 0 < u₀ - u := sub_pos.mpr hlt
    dsimp [ψ] at hdiff hval0 ⊢
    nlinarith [hval0, hslope0]
  · rw [show Real.pi / 2 - Real.arctan u₀ = ψ u₀ from rfl, hval0]
    simp
  · obtain ⟨ξ, hξ, hs⟩ := exists_hasDerivAt_eq_slope ψ (fun t ↦ -(1 / (1 + t ^ 2))) hgt
      hcont.continuousOn fun t _ ↦ hderiv t
    have hξ2 : u₀ ^ 2 < ξ ^ 2 := by nlinarith [hu₀_pos, hξ.1]
    have hd : -(1 / (1 + u₀ ^ 2)) ≤ -(1 / (1 + ξ ^ 2)) := by
      rw [neg_le_neg_iff, one_div_le_one_div (by positivity) (by positivity)]
      linarith
    have hdiff : ψ u - ψ u₀ = -(1 / (1 + ξ ^ 2)) * (u - u₀) := by
      rw [hs, div_mul_cancel₀ _ (sub_pos.mpr hgt).ne']
    have hpos : 0 < u - u₀ := sub_pos.mpr hgt
    dsimp [ψ] at hdiff hval0 ⊢
    nlinarith [hval0, hslope0]

private lemma tDivKern_scale_pointwise {ε k f : ℝ} (hε : 0 < ε) (hk : 0 ≤ k) (hf : 0 ≤ f) :
    ε * Real.arctan ε * k - (ε ^ 2 / (1 + ε ^ 2)) * (f - k) ≤ tDivKern (ε * k) f := by
  rcases hk.eq_or_lt with rfl | hk_pos
  · simp only [mul_zero, tDivKern_zero_left, sub_zero]
    have hpos : 0 ≤ (ε ^ 2 / (1 + ε ^ 2)) * f := by positivity
    linarith
  · have hεk : 0 < ε * k := mul_pos hε hk_pos
    have hineq := arctan_inv_tangent_ineq hε (div_nonneg hf hεk.le)
    have hmul := mul_le_mul_of_nonneg_left hineq hεk.le
    have hleft : (ε * k) * (Real.arctan ε - (ε ^ 2 / (1 + ε ^ 2)) * (f / (ε * k) - 1 / ε)) =
        ε * Real.arctan ε * k - (ε ^ 2 / (1 + ε ^ 2)) * (f - k) := by
      field_simp [hε.ne', hk_pos.ne']
    rw [tDivKern_def]
    linarith

/-- Jensen-via-tangent lower bound (`main.tex:848-852`): for `ε ≥ 0` and probability densities
`k, f` integrating to `1`, `ε * Real.arctan ε ≤ ∫ x, tDivKern (ε * k x) (f x) ∂μ`. -/
theorem integral_tDivKern_scale_ge {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ε : ℝ} (hε : 0 ≤ ε) {k f : α → ℝ}
    (hk_nn : ∀ᵐ x ∂μ, 0 ≤ k x) (hf_nn : ∀ᵐ x ∂μ, 0 ≤ f x)
    (hk_int : Integrable k μ) (hf_int : Integrable f μ)
    (hk_one : ∫ x, k x ∂μ = 1) (hf_one : ∫ x, f x ∂μ = 1) :
    ε * Real.arctan ε ≤ ∫ x, tDivKern (ε * k x) (f x) ∂μ := by
  rcases hε.eq_or_lt with rfl | hε_pos
  · simp
  · have hint1 : Integrable (fun x ↦ ε * Real.arctan ε * k x) μ := hk_int.const_mul _
    have hint2 : Integrable (fun x ↦ (ε ^ 2 / (1 + ε ^ 2)) * (f x - k x)) μ :=
      (hf_int.sub hk_int).const_mul _
    have hint_lhs : Integrable (fun x ↦ ε * Real.arctan ε * k x -
        (ε ^ 2 / (1 + ε ^ 2)) * (f x - k x)) μ := hint1.sub hint2
    have hint_rhs : Integrable (fun x ↦ tDivKern (ε * k x) (f x)) μ :=
      tDivDensity_integrable (hk_int.const_mul ε) hf_int.aestronglyMeasurable
    have hae : (fun x ↦ ε * Real.arctan ε * k x - (ε ^ 2 / (1 + ε ^ 2)) * (f x - k x)) ≤ᵐ[μ]
        fun x ↦ tDivKern (ε * k x) (f x) := by
      filter_upwards [hk_nn, hf_nn] with x hk hf
      exact tDivKern_scale_pointwise hε_pos hk hf
    have hmono := integral_mono_ae hint_lhs hint_rhs hae
    rw [integral_sub hint1 hint2, integral_const_mul, integral_const_mul,
      integral_sub hf_int hk_int, hk_one, hf_one, sub_self, mul_zero, sub_zero, mul_one] at hmono
    exact hmono

end KernelEstimates

section BreakdownTheorem

/-- Non-asymptotic upper bound at the model `g` (`main.tex:857-877`): for `0 ≤ ε ≤ 1` and
probability densities `g, k`,
`tDivDensity μ (fun x ↦ (1 - ε) * g x + ε * k x) g ≤`
`breakdownUpperBound ε + (Real.pi / 2) * ∫ min g k`. -/
theorem tDivDensity_contaminated_at_model_upper_bound {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) {g k : α → ℝ}
    (hg_nn : ∀ᵐ x ∂μ, 0 ≤ g x) (hk_nn : ∀ᵐ x ∂μ, 0 ≤ k x)
    (hg_int : Integrable g μ) (hk_int : Integrable k μ)
    (hg_one : ∫ x, g x ∂μ = 1) (hk_one : ∫ x, k x ∂μ = 1) :
    tDivDensity μ (fun x ↦ (1 - ε) * g x + ε * k x) g ≤
      breakdownUpperBound ε + (Real.pi / 2) * ∫ x, min (g x) (k x) ∂μ := by
  let h : α → ℝ := fun x ↦ (1 - ε) * g x + ε * k x
  have h1ε : 0 ≤ 1 - ε := sub_nonneg.mpr hε1
  have hh_int : Integrable h μ := (hg_int.const_mul _).add (hk_int.const_mul _)
  have hkern_int : Integrable (fun x ↦ tDivKern (h x) (g x)) μ :=
    tDivDensity_integrable hh_int hg_int.aestronglyMeasurable
  have hmin_int : Integrable (fun x ↦ min (g x) (k x)) μ := hg_int.inf hk_int
  let rhs : α → ℝ := fun x ↦
    (1 - ε) * Real.arctan (1 - ε) * g x + (Real.pi / 2) * (ε * k x) +
      (Real.pi / 2) * min (g x) (k x)
  have h1 : Integrable (fun x ↦ (1 - ε) * Real.arctan (1 - ε) * g x) μ := hg_int.const_mul _
  have h2 : Integrable (fun x ↦ (Real.pi / 2) * (ε * k x)) μ := (hk_int.const_mul ε).const_mul _
  have h3 : Integrable (fun x ↦ (Real.pi / 2) * min (g x) (k x)) μ := hmin_int.const_mul _
  have h12 : Integrable (fun x ↦ (1 - ε) * Real.arctan (1 - ε) * g x +
      (Real.pi / 2) * (ε * k x)) μ := h1.add h2
  have hrhs_int : Integrable rhs μ := h12.add h3
  have hae : (fun x ↦ tDivKern (h x) (g x)) ≤ᵐ[μ] rhs := by
    filter_upwards [hg_nn, hk_nn] with x hg hk
    dsimp only [h, rhs]
    have hdiff : tDivKern ((1 - ε) * g x + ε * k x) (g x) - tDivKern ((1 - ε) * g x) (g x) ≤
        (Real.pi / 2) * (ε * k x) := by
      have hlip := abs_tDivKern_sub_le_pi_div_two
        (add_nonneg (mul_nonneg h1ε hg) (mul_nonneg hε0 hk)) (mul_nonneg h1ε hg) hg
      have hsub_eq : (1 - ε) * g x + ε * k x - (1 - ε) * g x = ε * k x := by ring
      rw [hsub_eq, abs_of_nonneg (mul_nonneg hε0 hk)] at hlip
      exact (le_abs_self _).trans hlip
    have hbase : tDivKern ((1 - ε) * g x) (g x) ≤
        (1 - ε) * Real.arctan (1 - ε) * g x := by
      rcases hg.eq_or_lt with hg0 | hg_pos
      · simp [← hg0]
      · rcases h1ε.eq_or_lt with h1ε0 | h1ε_pos
        · simp [← h1ε0]
        · rw [tDivKern_eq_mul_arctan_div (mul_pos h1ε_pos hg_pos) hg_pos]
          rw [mul_div_cancel_right₀ _ hg_pos.ne']
          linarith
    have hmin_le : 0 ≤ (Real.pi / 2) * min (g x) (k x) :=
      mul_nonneg Real.pi_div_two_pos.le (le_min hg hk)
    linarith
  have hmono := integral_mono_ae hkern_int hrhs_int hae
  have hrhs_eval : ∫ x, rhs x ∂μ =
      (1 - ε) * Real.arctan (1 - ε) * (∫ x, g x ∂μ) +
        (Real.pi / 2) * (ε * ∫ x, k x ∂μ) + (Real.pi / 2) * ∫ x, min (g x) (k x) ∂μ := by
    dsimp only [rhs]
    rw [integral_add h12 h3, integral_add h1 h2,
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
  rw [hrhs_eval, hg_one, hk_one, mul_one, mul_one] at hmono
  rw [tDivDensity_def, breakdownUpperBound_def]
  linarith

/-- Non-asymptotic lower bound for contaminated divergence at `f` (`main.tex:832-856`):
for `0 ≤ ε ≤ 1` and probability densities `g, k, f`,
`breakdownLowerBound ε - Real.pi * ∫ min g k - (Real.pi / 2 + 1) * ∫ min g f ≤
  tDivDensity μ (fun x ↦ (1 - ε) * g x + ε * k x) f`. -/
theorem tDivDensity_contaminated_lower_bound {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) {g k f : α → ℝ}
    (hg_nn : ∀ᵐ x ∂μ, 0 ≤ g x) (hk_nn : ∀ᵐ x ∂μ, 0 ≤ k x) (hf_nn : ∀ᵐ x ∂μ, 0 ≤ f x)
    (hg_int : Integrable g μ) (hk_int : Integrable k μ) (hf_int : Integrable f μ)
    (hg_one : ∫ x, g x ∂μ = 1) (hk_one : ∫ x, k x ∂μ = 1) (hf_one : ∫ x, f x ∂μ = 1) :
    breakdownLowerBound ε - Real.pi * ∫ x, min (g x) (k x) ∂μ -
        (Real.pi / 2 + 1) * ∫ x, min (g x) (f x) ∂μ ≤
      tDivDensity μ (fun x ↦ (1 - ε) * g x + ε * k x) f := by
  let h : α → ℝ := fun x ↦ (1 - ε) * g x + ε * k x
  have h1ε : 0 ≤ 1 - ε := sub_nonneg.mpr hε1
  have hh_int : Integrable h μ := (hg_int.const_mul _).add (hk_int.const_mul _)
  have hkern_int : Integrable (fun x ↦ tDivKern (h x) (f x)) μ :=
    tDivDensity_integrable hh_int hf_int.aestronglyMeasurable
  have hmin_gk : Integrable (fun x ↦ min (g x) (k x)) μ := hg_int.inf hk_int
  have hmin_gf : Integrable (fun x ↦ min (g x) (f x)) μ := hg_int.inf hf_int
  have hkern_scale_int : Integrable (fun x ↦ tDivKern (ε * k x) (f x)) μ :=
    tDivDensity_integrable (hk_int.const_mul ε) hf_int.aestronglyMeasurable
  have hscale := integral_tDivKern_scale_ge hε0 hk_nn hf_nn hk_int hf_int hk_one hf_one
  let low : α → ℝ := fun x ↦
    (1 - ε) * (Real.pi / 2) * g x + tDivKern (ε * k x) (f x) -
      (1 - ε) * (Real.pi / 2) * (min (g x) (k x) + min (g x) (f x)) -
      (Real.pi / 2) * min (g x) (k x) - min (g x) (f x)
  have h1 : Integrable (fun x ↦ (1 - ε) * (Real.pi / 2) * g x) μ := hg_int.const_mul _
  have h2 : Integrable (fun x ↦ tDivKern (ε * k x) (f x)) μ := hkern_scale_int
  have h12 : Integrable (fun x ↦ (1 - ε) * (Real.pi / 2) * g x +
      tDivKern (ε * k x) (f x)) μ := h1.add h2
  have h3 : Integrable (fun x ↦ (1 - ε) * (Real.pi / 2) * (min (g x) (k x) + min (g x) (f x))) μ :=
    (hmin_gk.add hmin_gf).const_mul _
  have h123 : Integrable (fun x ↦ (1 - ε) * (Real.pi / 2) * g x + tDivKern (ε * k x) (f x) -
      (1 - ε) * (Real.pi / 2) * (min (g x) (k x) + min (g x) (f x))) μ := h12.sub h3
  have h4 : Integrable (fun x ↦ (Real.pi / 2) * min (g x) (k x)) μ := hmin_gk.const_mul _
  have h1234 : Integrable (fun x ↦ (1 - ε) * (Real.pi / 2) * g x + tDivKern (ε * k x) (f x) -
      (1 - ε) * (Real.pi / 2) * (min (g x) (k x) + min (g x) (f x)) -
      (Real.pi / 2) * min (g x) (k x)) μ := h123.sub h4
  have hlow_int : Integrable low μ := h1234.sub hmin_gf
  have hae : low ≤ᵐ[μ] fun x ↦ tDivKern (h x) (f x) := by
    filter_upwards [hg_nn, hk_nn, hf_nn] with x hg hk hf
    dsimp only [low, h]
    have hmin_gk_nn : 0 ≤ min (g x) (k x) := le_min hg hk
    have hmin_gf_nn : 0 ≤ min (g x) (f x) := le_min hg hf
    have hk_bd : tDivKern (ε * k x) (f x) ≤ (Real.pi / 2) * (ε * k x) := by
      linarith [tDivKern_le_pi_div_two_mul (mul_nonneg hε0 hk) hf]
    have hk_bd' : (Real.pi / 2) * (ε * k x) ≤ (Real.pi / 2) * k x :=
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hk hε1) Real.pi_div_two_pos.le
    by_cases hA : k x < g x ∧ f x < g x
    · have hleft_ge : (1 - ε) * (Real.pi / 2) * g x - f x ≤ tDivKern ((1 - ε) * g x) (f x) := by
        linarith [tDivKern_sub_pi_div_two_mul_ge (mul_nonneg h1ε hg) hf]
      have hmono_k : tDivKern ((1 - ε) * g x) (f x) ≤
          tDivKern ((1 - ε) * g x + ε * k x) (f x) :=
        tDivKern_mono_left (mul_nonneg h1ε hg) hf (by linarith [mul_nonneg hε0 hk])
      have hmin_k : min (g x) (k x) = k x := min_eq_right hA.1.le
      have hmin_f : min (g x) (f x) = f x := min_eq_right hA.2.le
      have hnonneg1 : 0 ≤ (1 - ε) * (Real.pi / 2) * (min (g x) (k x) + min (g x) (f x)) :=
        mul_nonneg (mul_nonneg h1ε Real.pi_div_two_pos.le) (add_nonneg hmin_gk_nn hmin_gf_nn)
      rw [hmin_k, hmin_f] at hnonneg1 ⊢
      linarith
    · have hnotA : g x ≤ k x ∨ g x ≤ f x := by
        by_contra hcon
        push Not at hcon
        exact hA hcon
      have hg_le : g x ≤ min (g x) (k x) + min (g x) (f x) := by
        rcases hnotA with hgk | hgf
        · rw [min_eq_left hgk]; linarith
        · rw [min_eq_left hgf]; linarith
      have hmono_k : tDivKern (ε * k x) (f x) ≤ tDivKern ((1 - ε) * g x + ε * k x) (f x) :=
        tDivKern_mono_left (mul_nonneg hε0 hk) hf (by linarith [mul_nonneg h1ε hg])
      have hmul_le : (1 - ε) * (Real.pi / 2) * g x ≤
          (1 - ε) * (Real.pi / 2) * (min (g x) (k x) + min (g x) (f x)) :=
        mul_le_mul_of_nonneg_left hg_le (mul_nonneg h1ε Real.pi_div_two_pos.le)
      have hmin_nonneg : 0 ≤ (Real.pi / 2) * min (g x) (k x) + min (g x) (f x) := by positivity
      linarith
  have hmono := integral_mono_ae hlow_int hkern_int hae
  have hlow_eval : ∫ x, low x ∂μ =
      (1 - ε) * (Real.pi / 2) + ∫ x, tDivKern (ε * k x) (f x) ∂μ -
        ((1 - ε) * (Real.pi / 2) + Real.pi / 2) * ∫ x, min (g x) (k x) ∂μ -
        ((1 - ε) * (Real.pi / 2) + 1) * ∫ x, min (g x) (f x) ∂μ := by
    dsimp only [low]
    rw [integral_sub h1234 hmin_gf, integral_sub h123 h4, integral_sub h12 h3, integral_add h1 h2,
      integral_const_mul, integral_const_mul, integral_add hmin_gk hmin_gf,
      integral_const_mul, hg_one, mul_one]
    ring
  rw [hlow_eval] at hmono
  have hmin_gk_int_nn : 0 ≤ ∫ x, min (g x) (k x) ∂μ := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [hg_nn, hk_nn] with x hg hk using le_min hg hk
  have hmin_gf_int_nn : 0 ≤ ∫ x, min (g x) (f x) ∂μ := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [hg_nn, hf_nn] with x hg hf using le_min hg hf
  have hc1 : (1 - ε) * (Real.pi / 2) + Real.pi / 2 ≤ Real.pi := by
    nlinarith [Real.pi_pos]
  have hc2 : (1 - ε) * (Real.pi / 2) + 1 ≤ Real.pi / 2 + 1 := by
    nlinarith [Real.pi_pos]
  rw [tDivDensity_def, breakdownLowerBound_def]
  nlinarith

/-- General fixed-parameter upper bound (`main.tex:857-872`): under `A1` and `A2` at a fixed
parameter `θ*`, `D_t((1 - ε) g + ε k ‖ f θ*) ≤ ε π / 2 + ∫ tDivKern ((1 - ε) g) (f θ*) - π/4
  + (π/2) ∫ min g k`. -/
theorem tDivDensity_contaminated_at_fixed_param_bound {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) {g k fθ : α → ℝ}
    (hg_nn : ∀ᵐ x ∂μ, 0 ≤ g x) (hk_nn : ∀ᵐ x ∂μ, 0 ≤ k x) (hfθ_nn : ∀ᵐ x ∂μ, 0 ≤ fθ x)
    (hg_int : Integrable g μ) (hk_int : Integrable k μ) (hfθ_int : Integrable fθ μ)
    (hk_one : ∫ x, k x ∂μ = 1) :
    tDivDensity μ (fun x ↦ (1 - ε) * g x + ε * k x) fθ ≤
      ε * (Real.pi / 2) + (∫ x, tDivKern ((1 - ε) * g x) (fθ x) ∂μ) - Real.pi / 4 +
        (Real.pi / 2) * ∫ x, min (g x) (k x) ∂μ := by
  let h : α → ℝ := fun x ↦ (1 - ε) * g x + ε * k x
  have h1ε : 0 ≤ 1 - ε := sub_nonneg.mpr hε1
  have hh_int : Integrable h μ := (hg_int.const_mul _).add (hk_int.const_mul _)
  have hkern_int : Integrable (fun x ↦ tDivKern (h x) (fθ x)) μ :=
    tDivDensity_integrable hh_int hfθ_int.aestronglyMeasurable
  have hg_kern_int : Integrable (fun x ↦ tDivKern ((1 - ε) * g x) (fθ x)) μ :=
    tDivDensity_integrable (hg_int.const_mul _) hfθ_int.aestronglyMeasurable
  have hmin_gk : Integrable (fun x ↦ min (g x) (k x)) μ := hg_int.inf hk_int
  let rhs : α → ℝ := fun x ↦
    (Real.pi / 2) * (ε * k x) + tDivKern ((1 - ε) * g x) (fθ x) + (Real.pi / 2) * min (g x) (k x)
  have h1 : Integrable (fun x ↦ (Real.pi / 2) * (ε * k x)) μ := (hk_int.const_mul ε).const_mul _
  have h12 : Integrable (fun x ↦ (Real.pi / 2) * (ε * k x) +
      tDivKern ((1 - ε) * g x) (fθ x)) μ := h1.add hg_kern_int
  have h3 : Integrable (fun x ↦ (Real.pi / 2) * min (g x) (k x)) μ := hmin_gk.const_mul _
  have hrhs_int : Integrable rhs μ := h12.add h3
  have hae : (fun x ↦ tDivKern (h x) (fθ x)) ≤ᵐ[μ] rhs := by
    filter_upwards [hg_nn, hk_nn, hfθ_nn] with x hg hk hf
    dsimp only [h, rhs]
    have hlip := abs_tDivKern_sub_le_pi_div_two
      (add_nonneg (mul_nonneg h1ε hg) (mul_nonneg hε0 hk)) (mul_nonneg h1ε hg) hf
    have hsub_eq : (1 - ε) * g x + ε * k x - (1 - ε) * g x = ε * k x := by ring
    rw [hsub_eq, abs_of_nonneg (mul_nonneg hε0 hk)] at hlip
    have hmin_nn : 0 ≤ (Real.pi / 2) * min (g x) (k x) :=
      mul_nonneg Real.pi_div_two_pos.le (le_min hg hk)
    linarith [(le_abs_self _).trans hlip]
  have hmono := integral_mono_ae hkern_int hrhs_int hae
  have hrhs_eval : ∫ x, rhs x ∂μ =
      ε * (Real.pi / 2) + (∫ x, tDivKern ((1 - ε) * g x) (fθ x) ∂μ) +
        (Real.pi / 2) * ∫ x, min (g x) (k x) ∂μ := by
    dsimp only [rhs]
    rw [integral_add h12 h3, integral_add h1 hg_kern_int,
      integral_const_mul, integral_const_mul, hk_one, integral_const_mul]
    ring
  rw [hrhs_eval] at hmono
  rw [tDivDensity_def]
  linarith

/-- Non-asymptotic fixed-parameter lower bound (`main.tex:857-872`): for `0 ≤ ε ≤ 1` and
nonnegative integrable densities `g, k, fθ` with `∫ k = 1`,
`ε π / 2 + ∫ tDivKern ((1 - ε) g) fθ - π / 4 - (π / 2) ∫ min g k - (π / 2) ∫ min fθ k ≤
  D_t((1 - ε) g + ε k ‖ fθ)`. -/
theorem tDivDensity_contaminated_at_fixed_param_lower_bound {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) {g k fθ : α → ℝ}
    (hg_nn : ∀ᵐ x ∂μ, 0 ≤ g x) (hk_nn : ∀ᵐ x ∂μ, 0 ≤ k x) (hfθ_nn : ∀ᵐ x ∂μ, 0 ≤ fθ x)
    (hg_int : Integrable g μ) (hk_int : Integrable k μ) (hfθ_int : Integrable fθ μ)
    (hk_one : ∫ x, k x ∂μ = 1) :
    ε * (Real.pi / 2) + (∫ x, tDivKern ((1 - ε) * g x) (fθ x) ∂μ) - Real.pi / 4 -
        (Real.pi / 2) * (∫ x, min (g x) (k x) ∂μ) -
        (Real.pi / 2) * (∫ x, min (fθ x) (k x) ∂μ) ≤
      tDivDensity μ (fun x ↦ (1 - ε) * g x + ε * k x) fθ := by
  let h : α → ℝ := fun x ↦ (1 - ε) * g x + ε * k x
  have h1ε : 0 ≤ 1 - ε := sub_nonneg.mpr hε1
  have hh_int : Integrable h μ := (hg_int.const_mul _).add (hk_int.const_mul _)
  have hkern_int : Integrable (fun x ↦ tDivKern (h x) (fθ x)) μ :=
    tDivDensity_integrable hh_int hfθ_int.aestronglyMeasurable
  have hg_kern_int : Integrable (fun x ↦ tDivKern ((1 - ε) * g x) (fθ x)) μ :=
    tDivDensity_integrable (hg_int.const_mul _) hfθ_int.aestronglyMeasurable
  have hmin_gk : Integrable (fun x ↦ min (g x) (k x)) μ := hg_int.inf hk_int
  have hmin_fk : Integrable (fun x ↦ min (fθ x) (k x)) μ := hfθ_int.inf hk_int
  let low : α → ℝ := fun x ↦
    (Real.pi / 2) * (ε * k x) + tDivKern ((1 - ε) * g x) (fθ x) -
      (Real.pi / 2) * min (g x) (k x) - (Real.pi / 2) * min (fθ x) (k x)
  have h1 : Integrable (fun x ↦ (Real.pi / 2) * (ε * k x)) μ := (hk_int.const_mul ε).const_mul _
  have h12 : Integrable (fun x ↦ (Real.pi / 2) * (ε * k x) +
      tDivKern ((1 - ε) * g x) (fθ x)) μ := h1.add hg_kern_int
  have h3 : Integrable (fun x ↦ (Real.pi / 2) * min (g x) (k x)) μ := hmin_gk.const_mul _
  have h123 : Integrable (fun x ↦ (Real.pi / 2) * (ε * k x) +
      tDivKern ((1 - ε) * g x) (fθ x) - (Real.pi / 2) * min (g x) (k x)) μ := h12.sub h3
  have h4 : Integrable (fun x ↦ (Real.pi / 2) * min (fθ x) (k x)) μ := hmin_fk.const_mul _
  have hlow_int : Integrable low μ := h123.sub h4
  have hae : low ≤ᵐ[μ] fun x ↦ tDivKern (h x) (fθ x) := by
    filter_upwards [hg_nn, hk_nn, hfθ_nn] with x hg hk hf
    dsimp only [low, h]
    by_cases hB : g x < k x ∧ fθ x < k x
    · have hmin1 : min (g x) (k x) = g x := min_eq_left hB.1.le
      have hmin2 : min (fθ x) (k x) = fθ x := min_eq_left hB.2.le
      have hgk_bd : tDivKern ((1 - ε) * g x) (fθ x) ≤ (Real.pi / 2) * g x := by
        have h1 := tDivKern_le_pi_div_two_mul (mul_nonneg h1ε hg) hf
        have h2 : (1 - ε) * g x ≤ g x := mul_le_of_le_one_left hg (by linarith)
        nlinarith [Real.pi_div_two_pos]
      have hmono := tDivKern_mono_left (mul_nonneg hε0 hk) hf
        (show ε * k x ≤ (1 - ε) * g x + ε * k x by linarith [mul_nonneg h1ε hg])
      have htan := tDivKern_sub_pi_div_two_mul_ge (mul_nonneg hε0 hk) hf
      have hf_le : fθ x ≤ (Real.pi / 2) * fθ x := by nlinarith [Real.two_le_pi]
      rw [hmin1, hmin2]
      linarith
    · have hnotB : k x ≤ g x ∨ k x ≤ fθ x := by
        by_contra hcon
        push Not at hcon
        exact hB hcon
      have hk_le : k x ≤ min (g x) (k x) + min (fθ x) (k x) := by
        rcases hnotB with hkg | hkf
        · rw [min_eq_right hkg]; linarith [le_min hf hk]
        · rw [min_eq_right hkf]; linarith [le_min hg hk]
      have hεk_le : (Real.pi / 2) * (ε * k x) ≤
          (Real.pi / 2) * min (g x) (k x) + (Real.pi / 2) * min (fθ x) (k x) := by
        have h1 : ε * k x ≤ k x := mul_le_of_le_one_left hk hε1
        nlinarith [Real.pi_div_two_pos]
      have hmono := tDivKern_mono_left (mul_nonneg h1ε hg) hf
        (show (1 - ε) * g x ≤ (1 - ε) * g x + ε * k x by linarith [mul_nonneg hε0 hk])
      linarith
  have hmono := integral_mono_ae hlow_int hkern_int hae
  have hlow_eval : ∫ x, low x ∂μ =
      ε * (Real.pi / 2) + (∫ x, tDivKern ((1 - ε) * g x) (fθ x) ∂μ) -
        (Real.pi / 2) * (∫ x, min (g x) (k x) ∂μ) -
        (Real.pi / 2) * (∫ x, min (fθ x) (k x) ∂μ) := by
    dsimp only [low]
    rw [integral_sub h123 h4, integral_sub h12 h3, integral_add h1 hg_kern_int,
      integral_const_mul, integral_const_mul, hk_one, integral_const_mul, integral_const_mul]
    ring
  rw [hlow_eval] at hmono
  rw [tDivDensity_def]
  linarith

/-- Fixed-parameter contamination limit (`main.tex:868-873`, Equation `(eq23)`): under `A1`
(`∫ min g k_n → 0`) and `A2` at `fθ` (`∫ min fθ k_n → 0`),
`D_t((1 - ε) g + ε k_n ‖ fθ) → ε π / 2 + ∫ tDivKern ((1 - ε) g) fθ - π / 4`. -/
theorem tDivDensity_contaminated_at_fixed_param_tendsto {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) {g fθ : α → ℝ}
    (hg_nn : ∀ᵐ x ∂μ, 0 ≤ g x) (hfθ_nn : ∀ᵐ x ∂μ, 0 ≤ fθ x)
    (hg_int : Integrable g μ) (hfθ_int : Integrable fθ μ)
    {k : ℕ → α → ℝ} (hk_nn : ∀ n, ∀ᵐ x ∂μ, 0 ≤ k n x)
    (hk_int : ∀ n, Integrable (k n) μ) (hk_one : ∀ n, ∫ x, k n x ∂μ = 1)
    (hA1 : Tendsto (fun n ↦ ∫ x, min (g x) (k n x) ∂μ) atTop (𝓝 0))
    (hA2 : Tendsto (fun n ↦ ∫ x, min (fθ x) (k n x) ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n ↦ tDivDensity μ (fun x ↦ (1 - ε) * g x + ε * k n x) fθ) atTop
      (𝓝 (ε * (Real.pi / 2) + (∫ x, tDivKern ((1 - ε) * g x) (fθ x) ∂μ) - Real.pi / 4)) := by
  let L : ℝ := ε * (Real.pi / 2) + (∫ x, tDivKern ((1 - ε) * g x) (fθ x) ∂μ) - Real.pi / 4
  have hlow_lim : Tendsto (fun n ↦ L - (Real.pi / 2) * (∫ x, min (g x) (k n x) ∂μ) -
      (Real.pi / 2) * (∫ x, min (fθ x) (k n x) ∂μ)) atTop (𝓝 L) := by
    have h1 : Tendsto (fun n ↦ (Real.pi / 2) * ∫ x, min (g x) (k n x) ∂μ) atTop (𝓝 0) := by
      simpa only [mul_zero] using hA1.const_mul (Real.pi / 2)
    have h2 : Tendsto (fun n ↦ (Real.pi / 2) * ∫ x, min (fθ x) (k n x) ∂μ) atTop (𝓝 0) := by
      simpa only [mul_zero] using hA2.const_mul (Real.pi / 2)
    simpa only [sub_zero] using (tendsto_const_nhds.sub h1).sub h2
  have hup_lim : Tendsto (fun n ↦ L + (Real.pi / 2) * ∫ x, min (g x) (k n x) ∂μ)
      atTop (𝓝 L) := by
    have h1 : Tendsto (fun n ↦ (Real.pi / 2) * ∫ x, min (g x) (k n x) ∂μ) atTop (𝓝 0) := by
      simpa only [mul_zero] using hA1.const_mul (Real.pi / 2)
    simpa only [add_zero] using tendsto_const_nhds.add h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow_lim hup_lim (fun n ↦ ?_) (fun n ↦ ?_)
  · exact tDivDensity_contaminated_at_fixed_param_lower_bound hε0 hε1 hg_nn (hk_nn n) hfθ_nn
      hg_int (hk_int n) hfθ_int (hk_one n)
  · exact tDivDensity_contaminated_at_fixed_param_bound hε0 hε1 hg_nn (hk_nn n) hfθ_nn
      hg_int (hk_int n) hfθ_int (hk_one n)

/-- **Theorem 2** (`main.tex:828-830`, repaired under Park–Basu `A1`, `A3'`):
at the model `g = f θ₀` (`θ₀ ∈ Θ`), under `A1` (`∫ min g k_n → 0`) and Park–Basu `A3'`
(`‖s_n‖ → ∞ → ∫ min g (f (s_n)) → 0`), for every `ε ∈ [0, 1 / 2)` no sequence of
minimum-$t$-divergence estimators `θ_n` under `(1 - ε) g + ε k_n` can diverge (`‖θ_n - θ₀‖ → ∞`
is impossible). -/
theorem tEstimator_breakdown_point_ge_half {α P : Type*} [MeasurableSpace α]
    [NormedAddCommGroup P] {μ : Measure α} {Θ : Set P} {f : P → α → ℝ} {θ₀ : P}
    (hθ₀ : θ₀ ∈ Θ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε_half : ε < 1 / 2)
    (hf_nn : ∀ t ∈ Θ, ∀ᵐ x ∂μ, 0 ≤ f t x) (hf_int : ∀ t ∈ Θ, Integrable (f t) μ)
    (hf_one : ∀ t ∈ Θ, ∫ x, f t x ∂μ = 1)
    {k : ℕ → α → ℝ} (hk_nn : ∀ n, ∀ᵐ x ∂μ, 0 ≤ k n x)
    (hk_int : ∀ n, Integrable (k n) μ) (hk_one : ∀ n, ∫ x, k n x ∂μ = 1)
    (hA1 : Tendsto (fun n ↦ ∫ x, min (f θ₀ x) (k n x) ∂μ) atTop (𝓝 0))
    (hA3' : ∀ {s : ℕ → P}, (∀ n, s n ∈ Θ) → Tendsto (fun n ↦ ‖s n‖) atTop atTop →
      Tendsto (fun n ↦ ∫ x, min (f θ₀ x) (f (s n) x) ∂μ) atTop (𝓝 0))
    {θ_n : ℕ → P}
    (hθn : ∀ n, IsTEstimatorMinimizer μ (fun x ↦ (1 - ε) * f θ₀ x + ε * k n x) f Θ (θ_n n)) :
    ¬ Tendsto (fun n ↦ ‖θ_n n - θ₀‖) atTop atTop := by
  intro hdiv
  have hnorm : Tendsto (fun n ↦ ‖θ_n n‖) atTop atTop := by
    rw [tendsto_atTop_atTop] at hdiv ⊢
    intro B
    obtain ⟨N, hN⟩ := hdiv (B + ‖θ₀‖)
    refine ⟨N, fun n hn ↦ ?_⟩
    have htri : ‖θ_n n - θ₀‖ ≤ ‖θ_n n‖ + ‖θ₀‖ := norm_sub_le _ _
    linarith [hN n hn]
  have hθn_mem : ∀ n, θ_n n ∈ Θ := fun n ↦
    ((isTEstimatorMinimizer_def _ _ _ _ _).mp (hθn n)).1
  have ha3' := hA3' hθn_mem hnorm
  have hgap : 0 < breakdownLowerBound ε - breakdownUpperBound ε :=
    sub_pos.mpr ((breakdownUpperBound_lt_lowerBound_iff hε0 (by linarith)).mpr hε_half)
  set δ : ℝ := (breakdownLowerBound ε - breakdownUpperBound ε) / 4
  have hδ : 0 < δ := by positivity
  have hev1 : ∀ᶠ n in atTop, (Real.pi / 2) * ∫ x, min (f θ₀ x) (k n x) ∂μ < δ := by
    have ht : Tendsto (fun n ↦ (Real.pi / 2) * ∫ x, min (f θ₀ x) (k n x) ∂μ) atTop (𝓝 0) := by
      simpa only [mul_zero] using hA1.const_mul (Real.pi / 2)
    exact ht.eventually_lt_const hδ
  have hev2 : ∀ᶠ n in atTop, Real.pi * ∫ x, min (f θ₀ x) (k n x) ∂μ < δ := by
    have ht : Tendsto (fun n ↦ Real.pi * ∫ x, min (f θ₀ x) (k n x) ∂μ) atTop (𝓝 0) := by
      simpa only [mul_zero] using hA1.const_mul Real.pi
    exact ht.eventually_lt_const hδ
  have hev3 : ∀ᶠ n in atTop, (Real.pi / 2 + 1) * ∫ x, min (f θ₀ x) (f (θ_n n) x) ∂μ < δ := by
    have ht : Tendsto (fun n ↦ (Real.pi / 2 + 1) * ∫ x, min (f θ₀ x) (f (θ_n n) x) ∂μ)
        atTop (𝓝 0) := by
      simpa only [mul_zero] using ha3'.const_mul (Real.pi / 2 + 1)
    exact ht.eventually_lt_const hδ
  obtain ⟨n, hn1, hn2, hn3⟩ := (hev1.and (hev2.and hev3)).exists
  have hmin := ((isTEstimatorMinimizer_def _ _ _ _ _).mp (hθn n)).2 θ₀ hθ₀
  rw [tDivObj_def, tDivObj_def] at hmin
  have hub := tDivDensity_contaminated_at_model_upper_bound hε0 (by linarith)
    (hf_nn θ₀ hθ₀) (hk_nn n) (hf_int θ₀ hθ₀) (hk_int n) (hf_one θ₀ hθ₀) (hk_one n)
  have hlb := tDivDensity_contaminated_lower_bound hε0 (by linarith)
    (hf_nn θ₀ hθ₀) (hk_nn n) (hf_nn (θ_n n) (hθn_mem n))
    (hf_int θ₀ hθ₀) (hk_int n) (hf_int (θ_n n) (hθn_mem n))
    (hf_one θ₀ hθ₀) (hk_one n) (hf_one (θ_n n) (hθn_mem n))
  dsimp only [δ] at hn1 hn2 hn3
  linarith

/-- General (possibly misspecified) breakdown threshold theorem (`main.tex:868-884`):
if some `θ_star ∈ Θ` satisfies
`ε π / 2 + ∫ tDivKern ((1 - ε) g) (f θ_star) - π / 4 < breakdownLowerBound ε`, then `A1` and
`A3'` preclude `‖θ_n‖ → ∞`. -/
theorem tEstimator_no_breakdown_general {α P : Type*} [MeasurableSpace α]
    [NormedAddCommGroup P] {μ : Measure α} {Θ : Set P} {g : α → ℝ} {f : P → α → ℝ}
    {θ_star : P} (hθs : θ_star ∈ Θ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hg_nn : ∀ᵐ x ∂μ, 0 ≤ g x) (hg_int : Integrable g μ) (hg_one : ∫ x, g x ∂μ = 1)
    (hf_nn : ∀ t ∈ Θ, ∀ᵐ x ∂μ, 0 ≤ f t x) (hf_int : ∀ t ∈ Θ, Integrable (f t) μ)
    (hf_one : ∀ t ∈ Θ, ∫ x, f t x ∂μ = 1)
    {k : ℕ → α → ℝ} (hk_nn : ∀ n, ∀ᵐ x ∂μ, 0 ≤ k n x)
    (hk_int : ∀ n, Integrable (k n) μ) (hk_one : ∀ n, ∫ x, k n x ∂μ = 1)
    (hA1 : Tendsto (fun n ↦ ∫ x, min (g x) (k n x) ∂μ) atTop (𝓝 0))
    (hA3' : ∀ {s : ℕ → P}, (∀ n, s n ∈ Θ) → Tendsto (fun n ↦ ‖s n‖) atTop atTop →
      Tendsto (fun n ↦ ∫ x, min (g x) (f (s n) x) ∂μ) atTop (𝓝 0))
    (hstrict : ε * (Real.pi / 2) + (∫ x, tDivKern ((1 - ε) * g x) (f θ_star x) ∂μ) -
        Real.pi / 4 < breakdownLowerBound ε)
    {θ_n : ℕ → P}
    (hθn : ∀ n, IsTEstimatorMinimizer μ (fun x ↦ (1 - ε) * g x + ε * k n x) f Θ (θ_n n)) :
    ¬ Tendsto (fun n ↦ ‖θ_n n‖) atTop atTop := by
  intro hnorm
  have hθn_mem : ∀ n, θ_n n ∈ Θ := fun n ↦
    ((isTEstimatorMinimizer_def _ _ _ _ _).mp (hθn n)).1
  have ha3' := hA3' hθn_mem hnorm
  let δ : ℝ := (breakdownLowerBound ε -
    (ε * (Real.pi / 2) + (∫ x, tDivKern ((1 - ε) * g x) (f θ_star x) ∂μ) - Real.pi / 4)) / 4
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hev1 : ∀ᶠ n in atTop, (Real.pi / 2) * ∫ x, min (g x) (k n x) ∂μ < δ := by
    have ht : Tendsto (fun n ↦ (Real.pi / 2) * ∫ x, min (g x) (k n x) ∂μ) atTop (𝓝 0) := by
      simpa only [mul_zero] using hA1.const_mul (Real.pi / 2)
    exact ht.eventually_lt_const hδ
  have hev2 : ∀ᶠ n in atTop, Real.pi * ∫ x, min (g x) (k n x) ∂μ < δ := by
    have ht : Tendsto (fun n ↦ Real.pi * ∫ x, min (g x) (k n x) ∂μ) atTop (𝓝 0) := by
      simpa only [mul_zero] using hA1.const_mul Real.pi
    exact ht.eventually_lt_const hδ
  have hev3 : ∀ᶠ n in atTop, (Real.pi / 2 + 1) * ∫ x, min (g x) (f (θ_n n) x) ∂μ < δ := by
    have ht : Tendsto (fun n ↦ (Real.pi / 2 + 1) * ∫ x, min (g x) (f (θ_n n) x) ∂μ)
        atTop (𝓝 0) := by
      simpa only [mul_zero] using ha3'.const_mul (Real.pi / 2 + 1)
    exact ht.eventually_lt_const hδ
  obtain ⟨n, hn1, hn2, hn3⟩ := (hev1.and (hev2.and hev3)).exists
  have hmin := ((isTEstimatorMinimizer_def _ _ _ _ _).mp (hθn n)).2 θ_star hθs
  rw [tDivObj_def, tDivObj_def] at hmin
  have hub := tDivDensity_contaminated_at_fixed_param_bound hε0 hε1 hg_nn (hk_nn n)
    (hf_nn θ_star hθs) hg_int (hk_int n) (hf_int θ_star hθs) (hk_one n)
  have hlb := tDivDensity_contaminated_lower_bound hε0 hε1 hg_nn (hk_nn n)
    (hf_nn (θ_n n) (hθn_mem n)) hg_int (hk_int n) (hf_int (θ_n n) (hθn_mem n))
    hg_one (hk_one n) (hf_one (θ_n n) (hθn_mem n))
  dsimp only [δ] at hn1 hn2 hn3
  linarith

end BreakdownTheorem

section TentDensityAndWitness2

/-- Symmetric triangular ("tent") probability density `max 0 (1 - |x|)` on `ℝ`. -/
def tentDensity (x : ℝ) : ℝ := max 0 (1 - |x|)

/-- Definitional unfolding of `tentDensity`. -/
theorem tentDensity_def (x : ℝ) : tentDensity x = max 0 (1 - |x|) := by rfl

/-- Nonnegativity of `tentDensity`. -/
lemma tentDensity_nonneg (x : ℝ) : 0 ≤ tentDensity x := le_max_left 0 _

/-- Upper bound `tentDensity x ≤ 1`. -/
lemma tentDensity_le_one (x : ℝ) : tentDensity x ≤ 1 := by
  rw [tentDensity_def]; exact max_le zero_le_one (by linarith [abs_nonneg x])

/-- Continuity of `tentDensity`. -/
lemma tentDensity_continuous : Continuous tentDensity := by
  rw [show tentDensity = fun x : ℝ ↦ max 0 (1 - |x|) from rfl]
  exact continuous_const.max (continuous_const.sub continuous_abs)

/-- `tentDensity x = 0` whenever `1 ≤ |x|`. -/
lemma tentDensity_eq_zero_of_one_le_abs {x : ℝ} (hx : 1 ≤ |x|) : tentDensity x = 0 := by
  rw [tentDensity_def]; exact max_eq_left (by linarith)

/-- `0 < tentDensity x` whenever `|x| < 1`. -/
lemma tentDensity_pos_of_abs_lt_one {x : ℝ} (hx : |x| < 1) : 0 < tentDensity x := by
  rw [tentDensity_def]; exact lt_max_of_lt_right (by linarith)

/-- Integrability of `tentDensity` with respect to Lebesgue measure `volume` on `ℝ`. -/
lemma tentDensity_integrable : Integrable tentDensity volume := by
  have h1 : IntegrableOn tentDensity (Set.Icc (-1 : ℝ) 1) volume :=
    tentDensity_continuous.continuousOn.integrableOn_compact isCompact_Icc
  rw [← integrable_indicator_iff measurableSet_Icc] at h1
  refine h1.congr (ae_of_all _ fun x ↦ ?_)
  by_cases hx : x ∈ Set.Icc (-1 : ℝ) 1
  · simp [hx]
  · simp only [Set.indicator_of_notMem hx]
    symm
    apply tentDensity_eq_zero_of_one_le_abs
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
    rcases hx with h | h
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith

/-- Normalization `∫ x, tentDensity x ∂volume = 1`. -/
lemma tentDensity_integral_one : ∫ x, tentDensity x ∂volume = 1 := by
  have hsupp : ∀ x ∉ Set.Icc (-1 : ℝ) 1, tentDensity x = 0 := fun x hx ↦ by
    apply tentDensity_eq_zero_of_one_le_abs
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
    rcases hx with h | h
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  have hind : tentDensity = (Set.Icc (-1 : ℝ) 1).indicator tentDensity := by
    ext x
    by_cases hx : x ∈ Set.Icc (-1 : ℝ) 1
    · simp [hx]
    · simp [hx, hsupp x hx]
  rw [hind, integral_indicator measurableSet_Icc, setIntegral_congr_fun measurableSet_Icc
      (fun x _ ↦ rfl), MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (tentDensity_continuous.intervalIntegrable (-1) 0 (μ := volume))
    (tentDensity_continuous.intervalIntegrable 0 1 (μ := volume))
  rw [← hsplit]
  have hleft : ∫ x in (-1 : ℝ)..0, tentDensity x = 1 / 2 := by
    have heq : Set.EqOn tentDensity (fun x : ℝ ↦ 1 + x) (Set.uIcc (-1) 0) := fun x hx ↦ by
      rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at hx
      rw [tentDensity_def, abs_of_nonpos hx.2, max_eq_right (by linarith [hx.1])]
      ring
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_add intervalIntegrable_const
        intervalIntegral.intervalIntegrable_id]
    simp only [intervalIntegral.integral_const, smul_eq_mul, integral_id]
    norm_num
  have hright : ∫ x in (0 : ℝ)..1, tentDensity x = 1 / 2 := by
    have heq : Set.EqOn tentDensity (fun x : ℝ ↦ 1 - x) (Set.uIcc 0 1) := fun x hx ↦ by
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
      rw [tentDensity_def, abs_of_nonneg hx.1, max_eq_right (by linarith [hx.2])]
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_sub intervalIntegrable_const
        intervalIntegral.intervalIntegrable_id]
    simp only [intervalIntegral.integral_const, smul_eq_mul, integral_id]
    norm_num
  rw [hleft, hright]
  norm_num

/-- Integrability of shifted `tentDensity (x - a)`. -/
lemma tentDensity_shift_integrable (a : ℝ) : Integrable (fun x ↦ tentDensity (x - a)) volume :=
  tentDensity_integrable.comp_sub_right a

/-- Normalization `∫ x, tentDensity (x - a) ∂volume = 1`. -/
lemma tentDensity_shift_integral_one (a : ℝ) :
    ∫ x, tentDensity (x - a) ∂volume = 1 :=
  (integral_sub_right_eq_self tentDensity a (μ := volume)).trans tentDensity_integral_one

private lemma integral_min_tent_shift_eq_zero {a b : ℝ} (hsep : 2 ≤ |a - b|) :
    ∫ x, min (tentDensity (x - a)) (tentDensity (x - b)) ∂volume = 0 := by
  refine integral_eq_zero_of_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [Pi.zero_apply]
  by_cases ha : 1 ≤ |x - a|
  · rw [tentDensity_eq_zero_of_one_le_abs ha, min_eq_left (tentDensity_nonneg _)]
  · push Not at ha
    have hb : 1 ≤ |x - b| := by
      have htri : |a - b| ≤ |x - a| + |x - b| := by
        have : a - b = (x - b) - (x - a) := by ring
        rw [this]
        exact (abs_sub _ _).trans_eq (add_comm _ _)
      linarith
    rw [tentDensity_eq_zero_of_one_le_abs hb, min_eq_right (tentDensity_nonneg _)]

/-- **Joint non-vacuity witness for Theorem 2**: the shifted-tent location family
`f θ x = tentDensity (x - θ)` on `(ℝ, volume)` with `Θ = Set.univ`, `θ₀ = 0`, and moving outlier
sequence `k n x = tentDensity (x - n)` jointly satisfies all hypotheses of
`tEstimator_breakdown_point_ge_half` (`hθ₀`, probability densities, `A1`, `A3'`), identifiability,
`A2`, and existence of global minimizers `θ_n` for every `ε ∈ [0, 1 / 2)` (so no breakdown occurs).
-/
theorem witness_theorem2_joint :
    let f : ℝ → ℝ → ℝ := fun θ x ↦ tentDensity (x - θ)
    let k : ℕ → ℝ → ℝ := fun n x ↦ tentDensity (x - (n : ℝ))
    let θ₀ : ℝ := 0
    (θ₀ ∈ (Set.univ : Set ℝ)) ∧
    (∀ t : ℝ, (∀ᵐ x ∂volume, 0 ≤ f t x) ∧ Integrable (f t) volume ∧ ∫ x, f t x ∂volume = 1) ∧
    (∀ t₁ t₂ : ℝ, f t₁ =ᵐ[volume] f t₂ → t₁ = t₂) ∧
    (∀ n : ℕ, (∀ᵐ x ∂volume, 0 ≤ k n x) ∧ Integrable (k n) volume ∧ ∫ x, k n x ∂volume = 1) ∧
    Tendsto (fun n ↦ ∫ x, min (f θ₀ x) (k n x) ∂volume) atTop (𝓝 0) ∧
    (∀ c : ℝ, 0 ≤ c → ∀ᶠ n in atTop, ∀ θ ∈ Set.Icc (-c) c,
      ∫ x, min (f θ x) (k n x) ∂volume = 0) ∧
    (∀ {s : ℕ → ℝ}, Tendsto (fun n ↦ |s n|) atTop atTop →
      Tendsto (fun n ↦ ∫ x, min (f θ₀ x) (f (s n) x) ∂volume) atTop (𝓝 0)) ∧
    (∀ {ε : ℝ}, 0 ≤ ε → ε < 1 / 2 →
      ∃ θ_n : ℕ → ℝ,
        (∀ n, IsTEstimatorMinimizer volume (fun x ↦ (1 - ε) * f θ₀ x + ε * k n x) f Set.univ
          (θ_n n)) ∧
        ¬ Tendsto (fun n ↦ ‖θ_n n - θ₀‖) atTop atTop) := by
  dsimp only
  let f : ℝ → ℝ → ℝ := fun θ x ↦ tentDensity (x - θ)
  let k : ℕ → ℝ → ℝ := fun n x ↦ tentDensity (x - (n : ℝ))
  have hf_nn : ∀ t : ℝ, ∀ᵐ x ∂volume, 0 ≤ f t x := fun t ↦
    ae_of_all _ fun x ↦ tentDensity_nonneg (x - t)
  have hf_int : ∀ t : ℝ, Integrable (f t) volume := fun t ↦ tentDensity_shift_integrable t
  have hf_one : ∀ t : ℝ, ∫ x, f t x ∂volume = 1 := fun t ↦ tentDensity_shift_integral_one t
  have hident : ∀ t₁ t₂ : ℝ, f t₁ =ᵐ[volume] f t₂ → t₁ = t₂ := by
    intro t₁ t₂ hae
    have hcont₁ : Continuous (f t₁) :=
      tentDensity_continuous.comp (continuous_id.sub continuous_const)
    have hcont₂ : Continuous (f t₂) :=
      tentDensity_continuous.comp (continuous_id.sub continuous_const)
    have heq : f t₁ = f t₂ := (hcont₁.ae_eq_iff_eq volume hcont₂).mp hae
    have hval := congrFun heq t₁
    dsimp only [f] at hval
    have h1 : tentDensity (t₁ - t₁) = 1 := by simp [tentDensity_def]
    rw [h1, tentDensity_def] at hval
    have hpos : 0 < 1 - |t₁ - t₂| := by
      by_contra hle; push Not at hle
      rw [max_eq_left hle] at hval
      norm_num at hval
    have habs : |t₁ - t₂| = 0 := by linarith [abs_nonneg (t₁ - t₂), max_eq_right hpos.le]
    exact sub_eq_zero.mp (abs_eq_zero.mp habs)
  have hk_nn : ∀ n : ℕ, ∀ᵐ x ∂volume, 0 ≤ k n x := fun n ↦
    ae_of_all _ fun x ↦ tentDensity_nonneg (x - (n : ℝ))
  have hk_int : ∀ n : ℕ, Integrable (k n) volume := fun n ↦ tentDensity_shift_integrable n
  have hk_one : ∀ n : ℕ, ∫ x, k n x ∂volume = 1 := fun n ↦ tentDensity_shift_integral_one n
  have hA1 : Tendsto (fun n ↦ ∫ x, min (f 0 x) (k n x) ∂volume) atTop (𝓝 0) := by
    have hev : ∀ᶠ n in atTop, ∫ x, min (f 0 x) (k n x) ∂volume = 0 := by
      filter_upwards [Filter.eventually_ge_atTop 2] with n hn
      refine integral_min_tent_shift_eq_zero ?_
      have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
      rw [zero_sub, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
      exact hn2
    exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  have hA2 : ∀ c : ℝ, 0 ≤ c → ∀ᶠ n in atTop, ∀ θ ∈ Set.Icc (-c) c,
      ∫ x, min (f θ x) (k n x) ∂volume = 0 := by
    intro c _
    obtain ⟨N, hN⟩ := exists_nat_gt (c + 2)
    filter_upwards [Filter.eventually_ge_atTop N] with n hn θ hθ
    refine integral_min_tent_shift_eq_zero ?_
    have hθ_abs : |θ| ≤ c := abs_le.mpr hθ
    have hN_le : (N : ℝ) ≤ n := by exact_mod_cast hn
    rw [abs_sub_comm, abs_of_pos (by linarith [(abs_le.mp hθ_abs).2])]
    linarith [(abs_le.mp hθ_abs).2]
  have hA3' : ∀ {s : ℕ → ℝ}, Tendsto (fun n ↦ |s n|) atTop atTop →
      Tendsto (fun n ↦ ∫ x, min (f 0 x) (f (s n) x) ∂volume) atTop (𝓝 0) := by
    intro s hs
    have hev : ∀ᶠ n in atTop, ∫ x, min (f 0 x) (f (s n) x) ∂volume = 0 := by
      filter_upwards [hs.eventually_ge_atTop 2] with n hn
      refine integral_min_tent_shift_eq_zero ?_
      simpa only [zero_sub, abs_neg] using hn
    exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  refine ⟨trivial, fun t ↦ ⟨hf_nn t, hf_int t, hf_one t⟩, hident,
    fun n ↦ ⟨hk_nn n, hk_int n, hk_one n⟩, hA1, hA2, hA3', ?_⟩
  intro ε hε0 hε_half
  have hε1 : ε ≤ 1 := by linarith
  have h1ε : 0 < 1 - ε := by linarith
  have hex_min : ∀ n : ℕ, ∃ θ : ℝ, IsTEstimatorMinimizer volume
      (fun x ↦ (1 - ε) * f 0 x + ε * k n x) f Set.univ θ := by
    intro n
    let h : ℝ → ℝ := fun x ↦ (1 - ε) * f 0 x + ε * k n x
    let S : Set ℝ := Set.Icc (-((n : ℝ) + 2)) ((n : ℝ) + 2)
    have hS_ne : S.Nonempty := ⟨0, by
      dsimp [S]; constructor <;> linarith [show (0 : ℝ) ≤ n by positivity]⟩
    have hh_int : Integrable h volume := ((hf_int 0).const_mul _).add ((hk_int n).const_mul _)
    have hh_one : ∫ x, h x ∂volume = 1 := by
      dsimp only [h]
      rw [integral_add ((hf_int 0).const_mul _) ((hk_int n).const_mul _),
        integral_const_mul, integral_const_mul, hf_one 0, hk_one n]
      ring
    have hcont_on : ∀ᵐ x ∂volume, ContinuousOn (fun θ ↦ f θ x) S :=
      ae_of_all _ fun x ↦
        (tentDensity_continuous.comp (continuous_const.sub continuous_id)).continuousOn
    obtain ⟨θ_loc, hθ_loc⟩ := exists_isTEstimatorMinimizer hS_ne isCompact_Icc hh_int
      (fun θ _ ↦ (hf_int θ).aestronglyMeasurable) hcont_on
    have ⟨_, hθ_loc_min⟩ := (isTEstimatorMinimizer_def _ _ _ _ _).mp hθ_loc
    refine ⟨θ_loc, (isTEstimatorMinimizer_def _ _ _ _ _).mpr ⟨trivial, fun t _ ↦ ?_⟩⟩
    by_cases ht : t ∈ S
    · exact hθ_loc_min t ht
    · have h0_mem : (0 : ℝ) ∈ S := by
        dsimp [S]; constructor <;> linarith [show (0 : ℝ) ≤ n by positivity]
      have hgt : (n : ℝ) + 2 < |t| := by
        dsimp only [S] at ht
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
        rcases ht with h1 | h2
        · rw [abs_of_neg (by linarith [show (0 : ℝ) ≤ n by positivity])]; linarith
        · rw [abs_of_pos (by linarith [show (0 : ℝ) ≤ n by positivity])]; linarith
      have hdisj : ∀ x : ℝ, f t x ≠ 0 → h x = 0 := fun x hfx ↦ by
        have hxt : |x - t| < 1 := by
          by_contra hge; push Not at hge; exact hfx (tentDensity_eq_zero_of_one_le_abs hge)
        have h1 : 1 ≤ |x - 0| := by
          have := abs_sub_abs_le_abs_sub t x
          rw [abs_sub_comm] at this
          simp only [sub_zero]; linarith
        have h2 : 1 ≤ |x - (n : ℝ)| := by
          have hteq : |t| = |-(x - t) + ((x - (n : ℝ)) + (n : ℝ))| := by ring_nf
          have htri1 := abs_add_le (-(x - t)) ((x - (n : ℝ)) + (n : ℝ))
          have htri2 := abs_add_le (x - (n : ℝ)) (n : ℝ)
          rw [abs_neg] at htri1
          rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)] at htri2
          linarith
        dsimp only [h, f, k]
        rw [tentDensity_eq_zero_of_one_le_abs h1, tentDensity_eq_zero_of_one_le_abs h2,
          mul_zero, mul_zero, add_zero]
      have ht_eval : tDivObj volume h f t = Real.pi / 4 := by
        have hae : (fun x ↦ tDivKern (h x) (f t x)) =ᵐ[volume] fun x ↦ h x * (Real.pi / 2) :=
          ae_of_all _ fun x ↦ by
            dsimp only
            by_cases hfx : f t x = 0
            · rw [hfx, tDivKern_zero_right]
            · rw [hdisj x hfx, tDivKern_zero_left, zero_mul]
        rw [tDivObj_def, tDivDensity_def, integral_congr_ae hae, integral_mul_const, hh_one]
        ring
      let I : Set ℝ := Set.Icc (-1 / 2 : ℝ) (1 / 2)
      let c₀ : ℝ := (1 / 4 : ℝ) * Real.arctan (1 / 2)
      have hc₀ : 0 < c₀ := by
        have harc : 0 < Real.arctan (1 / 2 : ℝ) := Real.arctan_pos.mpr (by norm_num)
        dsimp only [c₀]; positivity
      have h0_lt : tDivObj volume h f 0 < Real.pi / 4 := by
        have hkern_int : Integrable (fun x ↦ tDivKern (h x) (f 0 x)) volume :=
          tDivDensity_integrable hh_int (hf_int 0).aestronglyMeasurable
        have hind_int : Integrable (I.indicator (fun _ : ℝ ↦ c₀)) volume :=
          (integrable_indicator_iff measurableSet_Icc).mpr
            (integrableOn_const (C := c₀) (hs := isCompact_Icc.measure_lt_top.ne))
        have hrhs_int : Integrable (fun x ↦ h x * (Real.pi / 2) -
            I.indicator (fun _ : ℝ ↦ c₀) x) volume := (hh_int.mul_const _).sub hind_int
        have hae_le : (fun x ↦ tDivKern (h x) (f 0 x)) ≤ᵐ[volume]
            fun x ↦ h x * (Real.pi / 2) - I.indicator (fun _ : ℝ ↦ c₀) x := by
          filter_upwards with x
          have hh_nn : 0 ≤ h x := add_nonneg
            (mul_nonneg h1ε.le (tentDensity_nonneg _)) (mul_nonneg hε0 (tentDensity_nonneg _))
          have hh_le1 : h x ≤ 1 := by
            dsimp only [h, f, k]
            have h1 := tentDensity_le_one (x - 0)
            have h2 := tentDensity_le_one (x - (n : ℝ))
            nlinarith
          by_cases hx : x ∈ I
          · rw [Set.indicator_of_mem hx]
            have hx_abs : |x| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
            have hf0_ge : (1 / 2 : ℝ) ≤ f 0 x := by
              dsimp only [f]; rw [sub_zero, tentDensity_def, le_max_iff]; right; linarith
            have hh_ge : (1 / 4 : ℝ) ≤ h x := by
              dsimp only [h]; nlinarith [tentDensity_nonneg (x - (n : ℝ))]
            have hh_pos : 0 < h x := by linarith
            have hdiv_ge : (1 / 2 : ℝ) ≤ f 0 x / h x := by
              rw [le_div_iff₀ hh_pos]; nlinarith
            have harc_ge : Real.arctan (1 / 2) ≤ Real.arctan (f 0 x / h x) :=
              Real.arctan_mono hdiv_ge
            have hmul_ge : c₀ ≤ h x * Real.arctan (f 0 x / h x) := by
              have harc_pos : 0 < Real.arctan (1 / 2 : ℝ) := Real.arctan_pos.mpr (by norm_num)
              dsimp only [c₀]
              calc (1 / 4 : ℝ) * Real.arctan (1 / 2)
                  ≤ h x * Real.arctan (1 / 2) := mul_le_mul_of_nonneg_right hh_ge harc_pos.le
                _ ≤ h x * Real.arctan (f 0 x / h x) := mul_le_mul_of_nonneg_left harc_ge hh_nn
            rw [tDivKern_def]
            linarith
          · rw [Set.indicator_of_notMem hx, sub_zero]
            exact tDivKern_le_pi_div_two_mul hh_nn (tentDensity_nonneg _)
        have hmono := integral_mono_ae hkern_int hrhs_int hae_le
        have hind_eval : ∫ x, I.indicator (fun _ : ℝ ↦ c₀) x ∂volume = c₀ := by
          rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
            show volume.real I = 1 by
              dsimp only [I]; rw [Measure.real, Real.volume_Icc]; norm_num, one_mul]
        rw [integral_sub (hh_int.mul_const _) hind_int, integral_mul_const, hh_one,
          hind_eval] at hmono
        rw [tDivObj_def, tDivDensity_def]
        linarith
      have hmin_0 := hθ_loc_min 0 h0_mem
      linarith
  let θ_n : ℕ → ℝ := fun n ↦ Classical.choose (hex_min n)
  have hθ_n : ∀ n, IsTEstimatorMinimizer volume
      (fun x ↦ (1 - ε) * f 0 x + ε * k n x) f Set.univ (θ_n n) :=
    fun n ↦ Classical.choose_spec (hex_min n)
  refine ⟨θ_n, hθ_n, tEstimator_breakdown_point_ge_half (Θ := Set.univ) (Set.mem_univ (0 : ℝ))
    hε0 hε_half (fun t _ ↦ hf_nn t) (fun t _ ↦ hf_int t) (fun t _ ↦ hf_one t)
    hk_nn hk_int hk_one hA1 (fun {_} _ hs ↦ hA3' hs) hθ_n⟩

end TentDensityAndWitness2

end Papers.arxiv_2105_00316
